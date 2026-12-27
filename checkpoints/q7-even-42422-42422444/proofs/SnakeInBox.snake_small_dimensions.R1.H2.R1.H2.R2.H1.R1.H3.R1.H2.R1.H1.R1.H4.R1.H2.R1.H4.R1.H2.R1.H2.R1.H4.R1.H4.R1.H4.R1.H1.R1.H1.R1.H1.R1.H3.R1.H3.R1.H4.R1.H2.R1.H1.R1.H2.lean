import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s32053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506539) (lf 57349) (lf 57349)) (node (lf 56628003282983) (lf 1008923970718318632) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301387) (lf 8191029983444245594120) (lf 121510062301387) (lf 121510062301387)) (lf 13355938164155175485482)) (node (node (lf 614411) (lf 918828887084204043) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 8043744281021662281772) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 8191246163922941165590) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 974931)) (node (node (lf 7748434236364146507923) (lf 1053959969609433174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685277862) (lf 1117010363385823284) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610379350219) (lf 8191327257303536304202) (lf 122610379350219) (lf 122610379350219)) (lf 3383707)) (node (node (lf 2214830107) (lf 8855301932278463594524) (lf 2214830107) (lf 2214830107)) (node (lf 13758931139) (lf 9150566950839874437184) (lf 13758931139) (lf 13758931139)) (lf 123710025179345) (lf 3309887))) (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 819749693805723692) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 8191246156226359771144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726061)) (node (node (lf 918828892453732493) (lf 117656804573236) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35737416605737) (lf 8855473077860397006892) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 999917870841004064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147479)) (node (node (lf 47832446984211) (lf 1144040758250029158) (lf 47832446984211) (lf 47832446984211)) (node (lf 532533) (lf 1144040757645852724) (lf 532533) (lf 532533)) (lf 14832853149) (lf 3293455)) (node (node (lf 1302559) (lf 9150593952646429409308) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 9150666036628746534988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15504007363) (lf 3342667))) (node (node (node (lf 4630814725) (lf 126452897726475) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 8264961094718503436332) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226540220432) (lf 7969660049559096819724) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 69826438291535)) (node (node (lf 95668115996806) (lf 981884783385329718) (lf 95668115996806) (lf 95668115996806)) (node (lf 1080969475564880044) (lf 918839882200645684) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798002144061472918) (lf 972878685722574886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781943)) (node (node (lf 12416376969) (lf 6715389547731715719196) (lf 12416376969) (lf 12416376969)) (node (lf 4362477601) (lf 9371909859828724056118) (lf 4362477601) (lf 4362477601)) (lf 69825498701855) (lf 3277083)) (node (node (lf 53330676293663) (lf 100059182432296) (lf 53330676293663) (lf 53330676293663)) (node (lf 118761216065732) (lf 9150566962934502342742) (lf 118761216065732) (lf 118761216065732)) (lf 6912794663) (lf 3359063))) (node (node (node (lf 581639) (lf 100064618266664) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 7896125292435443646508) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 828753600833699860) (lf 6107619411) (lf 6107619411)) (lf 1144046262788341934)) (node (node (lf 14026940553) (lf 1080969472745799744) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 1080976068271767604) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 909834889216999492) (lf 1777879) (lf 1777879)) (lf 140204310388959)) (node (node (lf 10404368998033204142090) (lf 1008892084880834588) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15235326147) (lf 8486457142587358347328) (lf 15235326147) (lf 15235326147)) (lf 140202699579551) (lf 3162411)) (node (node (lf 15235063971) (lf 954868679756480552) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 9150666044325327929434) (lf 129207314768067) (lf 129207314768067)) (lf 1108016365720617126) (lf 3277151)))) (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1080983764853276712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 828752500516749320) (lf 112713566560397) (lf 112713566560397)) (lf 131407411962059)) (node (node (lf 81000834017446539126980612) (lf 981879282806915083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 972894631594852500) (lf 828753601236353050) (lf 972894631594852500) (lf 972894631594852500)) (lf 679987)) (node (node (lf 46732801122309) (lf 1035947767908483083) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986125593821334) (lf 1053962166686400564) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 122610245066955) (lf 3260681)) (node (node (lf 18143888187405) (lf 7896161312436369653788) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931077) (lf 8634112159970596012096) (lf 13758931077) (lf 13758931077)) (lf 123709958062288) (lf 3227973))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 963864884029063212) (lf 2751782921) (lf 2751782921)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (lf 1941709)) (node (node (lf 647185) (lf 126450682724363) (lf 647185) (lf 647185)) (node (lf 91880723694654925561987088) (lf 9371999926323713490988) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881943) (lf 828759099465662500) (lf 122610110881943) (lf 122610110881943)) (lf 8523800631)) (node (node (lf 10256777044239291965446) (lf 85765396955164) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 434205) (lf 1117024657037197364) (lf 434205) (lf 434205)) (lf 14832804045) (lf 3227925)) (node (node (lf 6375612447) (lf 9150666010240467468316) (lf 6375612447) (lf 6375612447)) (node (lf 127008023044291) (lf 8855401042256591503444) (lf 127008023044291) (lf 127008023044291)) (lf 15906660549) (lf 3490125))) (node (node (node (lf 13221568645) (lf 85770967089180) (lf 13221568645) (lf 13221568645)) (node (lf 15771984035) (lf 9371765739143089799212) (lf 15771984035) (lf 15771984035)) (node (lf 16174948557) (lf 101164465258508) (lf 16174948557) (lf 16174948557)) (lf 140203907735787)) (node (node (lf 3288473613) (lf 1144014369970962486) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564863632) (lf 1008911876090232884) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426882133) (lf 972868784883220518) (lf 66526426882133) (lf 66526426882133)) (lf 206716307161176)) (node (node (lf 14563844233) (lf 8043555121041219354652) (lf 14563844233) (lf 14563844233)) (node (lf 1581232) (lf 8855473083357955145782) (lf 1581232) (lf 1581232)) (lf 105784551419033653416149022) (lf 3211553)) (node (node (lf 10625756950164884652048) (lf 117653515960360) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118761216049288) (lf 9150593984532266614870) (lf 118761216049288) (lf 118761216049288)) (lf 108203214782563297027211302) (lf 3178841))) (node (node (node (lf 1630343) (lf 117656804573224) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 8633995055385167888428) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 8191237155624174780436) (lf 14295916739) (lf 14295916739)) (lf 7584210993)) (node (node (lf 1543675923) (lf 1117004866834595916) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 981901273039798324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885013) (lf 1071965575314260038) (lf 16711885013) (lf 16711885013)) (lf 17114710238)) (node (node (lf 120407194837147) (lf 1116978477548339228) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 9371900858127027437632) (lf 14161633475) (lf 14161633475)) (lf 1144037465621446814) (lf 3391789)) (node (node (lf 12013887651) (lf 1053947873035026472) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173263995074) (lf 9372063005305799114848) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 8121016361) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 1080987063388209192) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 7305658325498614562824) (lf 121510062301325) (lf 121510062301325)) (lf 1071986469458690250)) (node (node (lf 112711552868493) (lf 1116987274648551468) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 8855419034664868462636) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 891803990382395424) (lf 52232775721031) (lf 52232775721031)) (lf 2023603)) (node (node (lf 14295408787) (lf 1035951066443415563) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 1035951066443415604) (lf 16711688377) (lf 16711688377)) (lf 999920078253867210) (lf 3195149)) (node (node (lf 121506572230805) (lf 8265105201110486532124) (lf 121506572230805) (lf 121506572230805)) (node (lf 13758931077) (lf 8855491103254022799424) (lf 13758931077) (lf 13758931077)) (lf 6913024035) (lf 3211591))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 3288670217) (lf 1053936877918650412) (lf 3288670217) (lf 3288670217)) (node (lf 7449731147) (lf 6272559594774731063308) (lf 7449731147) (lf 7449731147)) (lf 62129856929895)) (node (node (lf 647215) (lf 131950455947316) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 864791188308672564) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 828759099599880230) (lf 118211661586583) (lf 118211661586583)) (lf 17114800375)) (node (node (lf 12282224791) (lf 963856087935942684) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 8486367065097252634678) (lf 69823350956063) (lf 69823350956063)) (lf 1826911) (lf 3211543)) (node (node (lf 4228112407) (lf 864785690750451752) (lf 4228112407) (lf 4228112407)) (node (lf 13356277897) (lf 9371927890719907987540) (lf 13356277897) (lf 13356277897)) (lf 15839543460) (lf 3260753))) (node (node (node (lf 11074183301) (lf 954848891969896476) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948497) (lf 909828289194442764) (lf 16174948497) (lf 16174948497)) (lf 140203907735727)) (node (node (lf 5435957257) (lf 963875882433953856) (lf 5435957257) (lf 5435957257)) (node (lf 3691405331) (lf 1116998268757737524) (lf 3691405331) (lf 3691405331)) (node (lf 1549304248956297302) (lf 8781587019075087368230) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 16711876792)) (node (node (lf 118757323341960) (lf 8855211860285916020764) (lf 118757323341960) (lf 118757323341960)) (node (lf 5033730115) (lf 7822338327135587500096) (lf 5033730115) (lf 5033730115)) (lf 140202833862875) (lf 3195173)) (node (node (lf 2617548835) (lf 128649974415400) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 9150666042126304673878) (lf 58829979623499) (lf 58829979623499)) (lf 135805726941383) (lf 3359067))) (node (node (node (lf 9740061023700435124228) (lf 126450682626059) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907596) (lf 7896161321232462676012) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 6494001593950499291158) (lf 14430134419) (lf 14430134419)) (lf 132507192107185)) (node (node (lf 10403094675) (lf 1035944471588290644) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1080980466318344244) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 972886377069330494) (lf 16711950553) (lf 16711950553)) (lf 3227907)) (node (node (lf 10671579283) (lf 8855256896282189807644) (lf 10671579283) (lf 10671579283)) (node (lf 46734412128323) (lf 8634040102376557953088) (lf 46734412128323) (lf 46734412128323)) (lf 53332690018337) (lf 3326257)) (node (node (lf 29140078370853) (lf 1080976068271767592) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 9372026979807314968678) (lf 44535388921869) (lf 44535388921869)) (lf 197920146980904) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1117021358502264872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 7969786148149640167432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1071985919098699946)) (node (node (lf 112711552966797) (lf 100064618266676) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8634085127377715462188) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 972885277557686304) (lf 47834326425623) (lf 47834326425623)) (lf 135255098540210)) (node (node (lf 14295408773) (lf 1053968763756265483) (lf 14295408773) (lf 14295408773)) (node (lf 1458330) (lf 1144037459110920244) (lf 1458330) (lf 1458330)) (lf 999919527894007962) (lf 3162383)) (node (node (lf 120956816408724) (lf 8486484144393913319452) (lf 120956816408724) (lf 120956816408724)) (node (lf 12027664488512300269574) (lf 9372062987713613070400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1925347) (lf 3342663))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783114616842) (lf 7084369473998944649260) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (lf 69826572574799)) (node (node (lf 1433745) (lf 139646432870411) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 1053942375476805684) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571270) (lf 882806693175001126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783975)) (node (node (lf 118209782145171) (lf 1080949679992406044) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251527134608588390430) (lf 9150539923744552026166) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 53332690001999) (lf 3326231)) (node (node (lf 14966579355) (lf 1008900880973791272) (lf 14966579355) (lf 14966579355)) (node (lf 14564335813) (lf 8855473099850629562452) (lf 14564335813) (lf 14564335813)) (lf 1892455) (lf 3391829))) (node (node (node (lf 1105927) (lf 1116978478555529244) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 8855301941074556616748) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 8191327223218675843084) (lf 5839167571) (lf 5839167571)) (lf 140203773452463)) (node (node (lf 9731940489) (lf 1008911876090232843) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 981896874993221684) (lf 1466531) (lf 1466531)) (node (lf 14564384981) (lf 909828291610361904) (lf 14564384981) (lf 14564384981)) (lf 69826438225983)) (node (node (lf 118759605043336) (lf 918820090991247388) (lf 118759605043336) (lf 118759605043336)) (node (lf 6644359235) (lf 9150503900445091135552) (lf 6644359235) (lf 6644359235)) (lf 140202833862815) (lf 3227943)) (node (node (lf 6644097059) (lf 1008906378532012072) (lf 6644097059) (lf 6644097059)) (node (lf 99740291179273090748661770) (lf 8855473103149164445786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1108016365720846534) (lf 3490139))) (node (node (node (lf 1187977) (lf 136348502523944) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 8634031084182186917932) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 7969741119849947774998) (lf 1744981) (lf 1744981)) (lf 132507124990128)) (node (node (lf 12013723795) (lf 981902375571374166) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 1008923970718318644) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275530) (lf 8191327254005001420868) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3318163)) (node (node (lf 981871590655615122) (lf 7896071240443822080028) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1459212463387459588) (lf 8265123235300205346880) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1585320401457315872) (lf 3424567)) (node (node (lf 94569074278532) (lf 1035944469373550632) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 9372063014101892137072) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1630363545429098570) (lf 3359083))))) (node (node (node (node (node (lf 90117) (lf 3162479) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 1080981565829988392) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323595) (lf 999873890375434248) (lf 130306155323595) (lf 130306155323595)) (lf 131407546245323)) (node (node (lf 1155085) (lf 954857688062918700) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 8265105209906579554348) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 8781587010278994346006) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 974899)) (node (node (lf 1220629) (lf 1117010364392734806) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277846) (lf 1144031961552699444) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610379350171) (lf 8191327260602071187536) (lf 122610379350171) (lf 122610379350171)) (lf 3178761)) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295802051) (lf 9371927879724791709760) (lf 14295802051) (lf 14295802051)) (lf 1013431976714764496) (lf 3350935))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 864785690750517292) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898083468) (lf 8191327221019652587528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974509)) (node (node (lf 918828892453707908) (lf 119855827861556) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62125695672361) (lf 9150620983040286703660) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511405016791359471638) (lf 6494001601647080685604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147447)) (node (node (lf 47832447049751) (lf 1144040757645852683) (lf 47832447049751) (lf 47832447049751)) (node (lf 532525) (lf 1080992560946430004) (lf 532525) (lf 532525)) (lf 15101305045) (lf 3326223)) (node (node (lf 2214846491) (lf 8855473069064303984668) (lf 2214846491) (lf 2214846491)) (node (lf 14430036163) (lf 8043744303011894837332) (lf 14430036163) (lf 14430036163)) (lf 15504007331) (lf 3375437))) (node (node (node (lf 9463472261) (lf 136348502523915) (lf 9463472261) (lf 9463472261)) (node (lf 129204227498147) (lf 8633895976193365557292) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396716473473078771728) (lf 8191020978444014092300) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 110620845065368920025317422)) (node (node (lf 1187857) (lf 1008906381149601846) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 954868679756480564) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798001593970114710) (lf 999900283486847014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577650871)) (node (node (lf 14563860617) (lf 7084324429206577840156) (lf 14563860617) (lf 14563860617)) (node (lf 12953518256) (lf 9150566945342316298294) (lf 12953518256) (lf 12953518256)) (lf 69825364451415) (lf 3293467)) (node (node (lf 53330676293661) (lf 105557411659816) (lf 53330676293661) (lf 53330676293661)) (node (lf 114362498449544) (lf 9371927891819419615318) (lf 114362498449544) (lf 114362498449544)) (lf 61029808365639) (lf 3408215))) (node (node (node (lf 1122439) (lf 100059182333963) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 8043699245025388494892) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151123) (lf 7305658332095684329492) (lf 5839151123) (lf 5839151123)) (lf 1144045712696983726)) (node (node (lf 14027202705) (lf 1116998269764829248) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 1117004865827602484) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885015) (lf 936856486981271620) (lf 16711885015) (lf 16711885015)) (lf 140204243271902)) (node (node (lf 10404368998033136959498) (lf 1035913683047710748) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 8634031095177303195712) (lf 13624729795) (lf 13624729795)) (lf 1144037465621479638) (lf 3195179)) (node (node (lf 11476983971) (lf 963875879145439272) (lf 11476983971) (lf 11476983971)) (node (lf 119860459299010) (lf 9372063002007264231514) (lf 119860459299010) (lf 119860459299010)) (lf 9076870067985174806694) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1117012562409111592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 8781388844198808289288) (lf 121509793849485) (lf 121509793849485)) (lf 131407411962027)) (node (node (lf 86321394720901) (lf 1035922479140667403) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449600047) (lf 8265123224305089069100) (lf 7449600047) (lf 7449600047)) (node (lf 990909030104334484) (lf 8191102050933888303130) (lf 990909030104334484) (lf 990909030104334484)) (lf 1666396739890462770)) (node (node (lf 10182836931262867980292) (lf 1117012563415990362) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 1080983764853276724) (lf 12953526455) (lf 12953526455)) (lf 122610245066907) (lf 3293449)) (node (node (lf 2214830101) (lf 8265096193911231774748) (lf 2214830101) (lf 2214830101)) (node (lf 1745093) (lf 8855473088855513284672) (lf 1745093) (lf 1745093)) (lf 123709823844560) (lf 3260741))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 981879282806980652) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 666609712812425228) (lf 7449747535) (lf 7449747535)) (lf 1941677)) (node (node (lf 385035) (lf 128649974415367) (lf 385035) (lf 385035)) (node (lf 91882494582086001678942224) (lf 9150666019036560490540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 8781442902787499622436) (lf 119311441649815) (lf 119311441649815)) (lf 7986798679)) (node (node (lf 84023517546408279781031942) (lf 819740897712603164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 368669) (lf 1144046255204073524) (lf 368669) (lf 368669)) (lf 14832803997) (lf 3277077)) (node (node (lf 2080595991) (lf 9372026939125384740892) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575395639430) (lf 9150548947436481200212) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15235326117) (lf 3178833))) (node (node (node (lf 10000375941) (lf 819740903148535836) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981860438178) (lf 7527136367765052981292) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027432081) (lf 828753600296828940) (lf 14027432081) (lf 14027432081)) (lf 132507192090799)) (node (node (lf 5435957261) (lf 918839882200645639) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1035933474257109044) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 7969885243834116915238) (lf 66526963769431) (lf 66526963769431)) (lf 16712122584)) (node (node (lf 14564139157) (lf 8264916049926136627228) (lf 14564139157) (lf 14564139157)) (node (lf 12953518256) (lf 9150620988537844842550) (lf 12953518256) (lf 12953518256)) (lf 105785658228184424664121374) (lf 3244321)) (node (node (lf 87046201075363972919820304) (lf 119852807651368) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 8855473100950141190230) (lf 1663051) (lf 1663051)) (lf 131407143526599) (lf 3211609))) (node (node (node (lf 1122313) (lf 119855827861544) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 8855355984270085161004) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 8191246162823429537812) (lf 14295916691) (lf 14295916691)) (lf 62129856716849)) (node (node (lf 1812111379) (lf 963886877550231636) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1008922871206674484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777877) (lf 936859785516154954) (lf 1777877) (lf 1777877)) (lf 3162371)) (node (node (lf 10537361555) (lf 1144000075715215388) (lf 10537361555) (lf 10537361555)) (node (lf 15235375299) (lf 8043744292016778559552) (lf 15235375299) (lf 15235375299)) (lf 1144036915530088606) (lf 3178801)) (node (node (lf 15235113123) (lf 1080969471201902632) (lf 15235113123) (lf 15235113123)) (node (lf 128657491845314) (lf 8855491124144743727206) (lf 128657491845314) (lf 128657491845314)) (lf 8121098281) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 1117015860944044072) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 8191102041038283653128) (lf 130306155323533) (lf 130306155323533)) (lf 1071986469458690218)) (node (node (lf 95118293049477) (lf 1116987273641295883) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 9150566939844758159404) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 936839987327189024) (lf 52232775720983) (lf 52232775720983)) (lf 1859795)) (node (node (lf 117108525670547) (lf 1080987064931844192) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 1053965465221333044) (lf 136352328261814) (lf 136352328261814)) (lf 999920078253867162) (lf 3244301)) (node (node (lf 121506572230797) (lf 8486466129995403804700) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295801989) (lf 9150639008433912496192) (lf 14295801989) (lf 14295801989)) (lf 7181459523) (lf 3227975))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1080958476085526572) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (lf 69826572574827)) (node (node (lf 81605370723245044590002182) (lf 136348502523956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 918834384642424884) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068487) (lf 7305703377987562766374) (lf 135804653068487) (lf 135804653068487)) (lf 16712130791)) (node (node (lf 14429708439) (lf 981870486713860124) (lf 14429708439) (lf 14429708439)) (node (lf 69823216672815) (lf 8855301946572114755638) (lf 69823216672815) (lf 69823216672815)) (lf 53332690034775) (lf 3227927)) (node (node (lf 6375596055) (lf 918828887084204072) (lf 6375596055) (lf 6375596055)) (node (lf 14564335815) (lf 8486511196778003169364) (lf 14564335815) (lf 14564335815)) (lf 15168209060) (lf 3293521))) (node (node (node (lf 13221666949) (lf 963856091224653852) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 936849886958714892) (lf 132506252353681) (lf 132506252353681)) (lf 140203773485287)) (node (node (lf 3288604689) (lf 981890280943468608) (lf 3288604689) (lf 3288604689)) (node (lf 1499315) (lf 1144019866924613684) (lf 1499315) (lf 1499315)) (node (lf 1549304248956297300) (lf 8191327237512327004198) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 1941725)) (node (node (lf 118759605059732) (lf 9150359765465805717532) (lf 118759605059732) (lf 118759605059732)) (node (lf 5570601027) (lf 7896125303430559924288) (lf 5570601027) (lf 5570601027)) (lf 123710025195679) (lf 3227941)) (node (node (lf 2885984291) (lf 131948911951912) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 9372026971011221946454) (lf 58829979639883) (lf 58829979639883)) (lf 135805726941351) (lf 3391835))) (node (node (node (lf 1188972292462395396) (lf 131948911853575) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062944631225090188) (lf 8043735273822407524396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 828753600967917590) (lf 14698569923) (lf 14698569923)) (lf 132507191877809)) (node (node (lf 12013707411) (lf 1035944469373550603) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 1117009263874179124) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040025) (lf 999907975236206654) (lf 2040025) (lf 2040025)) (lf 3252619)) (node (node (lf 120407194820755) (lf 9150404801462079504412) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412128261) (lf 8855401031261475225664) (lf 46734412128261) (lf 46734412128261)) (lf 53332689952801) (lf 3391797)) (node (node (lf 10773096719422698307588) (lf 1117004865827602472) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 42336231399437) (lf 9372063008604333998182) (lf 42336231399437) (lf 42336231399437)) (lf 1925227) (lf 3228009)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1117024657037197352) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8117504253868195217548) (lf 8781442887394336833544) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175177963)) (node (node (lf 774704907479523460) (lf 105562176487476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416622121) (lf 8855446056262632734764) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 999906875724562464) (lf 52232641372183) (lf 52232641372183)) (lf 2023543)) (node (node (lf 117108525670533) (lf 1080990361923141643) (lf 117108525670533) (lf 117108525670533)) (node (lf 1392794) (lf 1053968763756265524) (lf 1392794) (lf 1392794)) (lf 15101305051) (lf 3211535)) (node (node (lf 120956816408716) (lf 8855419025868775440412) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736546106338197510) (lf 9150548943038434689100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859779) (lf 3162443))) (node (node (node (lf 2483134469) (lf 9060122635) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 7527091331768779194412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192781) (lf 7305577262904345001996) (lf 62128917192781) (lf 62128917192781)) (lf 69826572574767)) (node (node (lf 1302663) (lf 864791193073483830) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 1080963973643681844) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 891813892429758502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783959)) (node (node (lf 7896026205551422750854) (lf 1116978477548240924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732696719070564040734) (lf 8486466144289054965814) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 69825498701911) (lf 3162395)) (node (node (lf 14966579351) (lf 1035922479140667432) (lf 14966579351) (lf 14966579351)) (node (lf 14027366537) (lf 9150621005030519259220) (lf 14027366537) (lf 14027366537)) (lf 6913024071) (lf 3424597))) (node (node (node (lf 73735) (lf 1144000076319801372) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 9150449846254446313516) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 828747003763834900) (lf 6107603027) (lf 6107603027)) (lf 1144046262788374758)) (node (node (lf 11879456909) (lf 1035933476472012864) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 1008918473160097844) (lf 1466515) (lf 1466515)) (node (lf 15101272279) (lf 936849889374634032) (lf 15101272279) (lf 15101272279)) (lf 1720444884563640414)) (node (node (lf 1269787) (lf 954848888547082268) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 7896161332227578953792) (lf 13356277955) (lf 13356277955)) (lf 140202699612375) (lf 3260711)) (node (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 9150621008329054142554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1108016365720846502) (lf 3162463))) (node (node (node (lf 106507) (lf 139647037456424) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 8855392013067104190508) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 8191102048734865047574) (lf 46734814781461) (lf 46734814781461)) (lf 132507124760752)) (node (node (lf 14161207443) (lf 1008923973335646294) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1035945568885194804) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 8191327255104513048646) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3482023)) (node (node (lf 1286173) (lf 8043645193033766928412) (lf 1286173) (lf 1286173)) (node (lf 1459212463857246212) (lf 8486484164185122619456) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1585320401054597152) (lf 3522871)) (node (node (lf 1368103) (lf 1080980466318344232) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 5460866824533992112136) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1630363545429098538) (lf 3391851))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 1117010363385823272) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 6125057697579801018376) (lf 114912724082829) (lf 114912724082829)) (lf 131407546245291)) (node (node (lf 80999653353768227677749252) (lf 981879282806915079) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 8486466138791496826924) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573217476) (lf 8191327228716233981974) (lf 990910679573217476) (lf 990910679573217476)) (lf 811091)) (node (node (lf 46732801122323) (lf 1144031962157006934) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 1008926169741606964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439179) (lf 8781650092559614853200) (lf 121510733439179) (lf 121510733439179)) (lf 3211529)) (node (node (lf 1946378261) (lf 9371810766343270563868) (lf 1946378261) (lf 1946378261)) (node (lf 14295867589) (lf 8486511185782886891584) (lf 14295867589) (lf 14295867589)) (lf 123709958095064) (lf 3178821))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 918828887084269612) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 8781650052977196253192) (lf 5436465227) (lf 5436465227)) (lf 16175177933)) (node (node (lf 253969) (lf 123154362794036) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 8855491092258906521644) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110882003) (lf 828753601907441700) (lf 122610110882003) (lf 122610110882003)) (lf 8523800679)) (node (node (lf 10256632915856606773254) (lf 1144050653854679160) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532509) (lf 1117021358502264884) (lf 532509) (lf 532509)) (lf 15101305037) (lf 3178773)) (node (node (lf 2214846487) (lf 9150620974244193681436) (lf 2214846487) (lf 2214846487)) (node (lf 15503777987) (lf 8265105231896812109908) (lf 15503777987) (lf 15503777987)) (lf 15772442819) (lf 3391821))) (node (node (node (lf 10000343173) (lf 85770966990876) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 8855256905078282829868) (lf 15772000427) (lf 15772000427)) (node (lf 12396716473473078755344) (lf 8781316788803793485836) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 110621361578709332299202606)) (node (node (lf 1140957193) (lf 1035927978913873974) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 963875879145439284) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1777753) (lf 1071957877524906022) (lf 1777753) (lf 1777753)) (lf 9372063017957162926262)) (node (node (lf 14564139159) (lf 7822194192156302082076) (lf 14564139159) (lf 14564139159)) (node (lf 12953518256) (lf 8486511180285328752694) (lf 12953518256) (lf 12953518256)) (lf 69825364418639) (lf 3326235)) (node (node (lf 53330676293649) (lf 112155286732840) (lf 53330676293649) (lf 53330676293649)) (node (lf 118760544960648) (lf 8486511197877514797142) (lf 118760544960648) (lf 118760544960648)) (lf 56631493189671) (lf 3424599))) (node (node (node (lf 1237127) (lf 105562176487464) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 8265060173910305767468) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 8191102047635353419796) (lf 14430150867) (lf 14430150867)) (lf 1974385)) (node (node (lf 936845489248239752) (lf 1144019867529101376) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34638307581975) (lf 1144026463994478644) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 1071964475802632260) (lf 15101272277) (lf 15101272277)) (lf 17114775790)) (node (node (lf 87421711769747) (lf 1053928081825628188) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161600707) (lf 8855392024062220468288) (lf 14161600707) (lf 14161600707)) (lf 1008928926708973726) (lf 3244331)) (node (node (lf 12013854883) (lf 1008911876090232872) (lf 12013854883) (lf 12013854883)) (node (lf 128656552321218) (lf 8855473106447699329120) (lf 128656552321218) (lf 128656552321218)) (lf 8121098343) (lf 3342687)))) (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 1144034160575987752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886871693) (lf 6494001586253917896712) (lf 130305886871693) (lf 130305886871693)) (lf 131407411765419)) (node (node (lf 95118293082253) (lf 1080958477629521964) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 8486484153190006341676) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573102740) (lf 8191327230915257237530) (lf 990910679573102740) (lf 990910679573102740)) (lf 2023651)) (node (node (lf 10182981046450943836164) (lf 1144034161180262490) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 1117012562409111604) (lf 136902151184567) (lf 136902151184567)) (lf 122610245001371) (lf 3326217)) (node (node (lf 2214830093) (lf 8855392004271011168284) (lf 2214830093) (lf 2214830093)) (node (lf 14295801989) (lf 9150620994035402981440) (lf 14295801989) (lf 14295801989)) (lf 1859683) (lf 3342661))) (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288670245) (lf 1008900880973856812) (lf 3288670245) (lf 3288670245)) (node (lf 5302214727) (lf 6051198665889813790732) (lf 5302214727) (lf 5302214727)) (lf 15906480301)) (node (node (lf 385055) (lf 128651921014836) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191824) (lf 9372026947921477763116) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609976631495) (lf 8191327236412815376420) (lf 122609976631495) (lf 122609976631495)) (lf 7986798647)) (node (node (lf 12282159251) (lf 864776894657396764) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 1144050653250650164) (lf 35738356211759) (lf 35738356211759)) (lf 14832738461) (lf 3326229)) (node (node (lf 4228112411) (lf 9372062967922403770396) (lf 4228112411) (lf 4228112411)) (node (lf 14027382981) (lf 8265123246295321624660) (lf 14027382981) (lf 14027382981)) (lf 15906414757) (lf 3211601))) (node (node (node (lf 11074117765) (lf 864776899422322716) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 16175079633) (lf 828759097855049740) (lf 16175079633) (lf 16175079633)) (lf 140203907735783)) (node (node (lf 2214731785) (lf 918839886160166976) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 1053947873035026484) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 8191246172719034187814) (lf 66526963769429) (lf 66526963769429)) (lf 16712122552)) (node (node (lf 14564139145) (lf 8486276978811053899804) (lf 14564139145) (lf 14564139145)) (node (lf 1597507) (lf 9371999931821271629878) (lf 1597507) (lf 1597507)) (lf 105785658228184424395685918) (lf 3277089)) (node (node (lf 10625756967207516225552) (lf 123151745187880) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 50033081294923) (lf 9150621006130030886998) (lf 50033081294923) (lf 50033081294923)) (lf 131407143526567) (lf 3227993))) (node (node (node (lf 9740061023700435124228) (lf 123154362794024) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 792728653582860428) (lf 9150503889449974857772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 7674755343157132083220) (lf 14698602707) (lf 14698602707)) (lf 7583965233)) (node (node (lf 1812127763) (lf 981901276059746388) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 1035944469373550644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950553) (lf 972891881070067792) (lf 16711950553) (lf 16711950553)) (lf 3187075)) (node (node (lf 120407060603027) (lf 7084369465202851627036) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 8265105220901695832128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1843297) (lf 3244337)) (node (node (lf 8338730055520019054755) (lf 1116998268757737512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 9150639029324633423974) (lf 1679437) (lf 1679437)) (lf 197920146980966) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 1080990361923141672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 8781397851398063046664) (lf 121509793800333) (lf 121509793800333)) (lf 1071986469458493610)) (node (node (lf 112710479093893) (lf 1144008871808172039) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 9371927868729675431980) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 999890383049900064) (lf 48934106488855) (lf 48934106488855)) (lf 1859763)) (node (node (lf 10537312389) (lf 1117015861950873696) (lf 10537312389) (lf 10537312389)) (node (lf 12013887643) (lf 1080987063388209204) (lf 12013887643) (lf 12013887643)) (lf 999920078253801626) (lf 3260685)) (node (node (lf 121506572181645) (lf 8855401011470265925660) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 9150666030031676768320) (lf 1630279) (lf 1630279)) (lf 7181459491) (lf 3260743))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 1116987273641361452) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 828743704692031500) (lf 7449731143) (lf 7449731143)) (lf 69826572574823)) (node (node (lf 1187975) (lf 139646432870407) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 981884780365135924) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 7969786164642314584102) (lf 122609976533143) (lf 122609976533143)) (lf 16712130775)) (node (node (lf 14429905047) (lf 1008892084880736284) (lf 14429905047) (lf 14429905047)) (node (lf 11732417495893667069982) (lf 9150503894947532996662) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 69825498701915) (lf 3277079)) (node (node (lf 6375858207) (lf 954857684640038952) (lf 6375858207) (lf 6375858207)) (node (lf 14027382921) (lf 8855446078252865290324) (lf 14027382921) (lf 14027382921)) (lf 129757540286628) (lf 3342673))) (node (node (node (lf 13221798021) (lf 1035913685262712860) (lf 13221798021) (lf 13221798021)) (node (lf 3020251149) (lf 8486367059599694495788) (lf 3020251149) (lf 3020251149)) (node (lf 1080987069898653840) (lf 972878683977744396) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 131407411994799)) (node (node (lf 5436088337) (lf 1008911876090232839) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 954875276826345524) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 8781623047872106397734) (lf 123709622509781) (lf 123709622509781)) (lf 1933532)) (node (node (lf 972878684649324680) (lf 9371720694350722990108) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6644342851) (lf 8486421113790339317824) (lf 6644342851) (lf 6644342851)) (lf 140202833862871) (lf 3162407)) (node (node (lf 2886000675) (lf 136347495333928) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 9372062999808240975958) (lf 58829979607107) (lf 58829979607107)) (lf 131407143297191) (lf 3440987))) (node (node (node (lf 1188972292932182022) (lf 131950455947304) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1062946280693858444) (lf 8265096202707324796972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 747680005676646422) (lf 14698569875) (lf 14698569875)) (lf 132507057660081)) (node (node (lf 14161191059) (lf 1117009264881107028) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1144030862041055284) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1071971067906097214) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 14698143899) (lf 7527136358968959959068) (lf 14698143899) (lf 14698143899)) (node (lf 11953868503918561476612) (lf 9150548936441364922432) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 53332287299617) (lf 3359031)) (node (node (lf 11611185315) (lf 963886874261880872) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 9150666053121420951658) (lf 44535388872717) (lf 44535388872717)) (lf 61030076801099) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1144046255204073512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 909828288926007304) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941739)) (node (node (lf 918820095555379332) (lf 112159246352436) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62125695688745) (lf 9150593961442522431532) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426780905495) (lf 999907975236206624) (lf 65426780905495) (lf 65426780905495)) (lf 8523817079)) (node (node (lf 954848892909928580) (lf 1117019160485757030) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11946770586) (lf 1080990361923141684) (lf 11946770586) (lf 11946770586)) (lf 14832853205) (lf 3244303)) (node (node (lf 990878240020267148) (lf 9150566931048665137180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 8855473095452583051340) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1859747) (lf 3195211))) (node (node (node (lf 4630618117) (lf 105562176487435) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 7822239236948668891180) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395921) (lf 7453151215494289850380) (lf 53331750395921) (lf 53331750395921)) (lf 69826438324327)) (node (node (lf 1433735) (lf 954863185621057590) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 1116992771199516724) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571222) (lf 909828290939273254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783927)) (node (node (lf 10134659209) (lf 1144000075715117084) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (lf 53332690001951) (lf 3195163)) (node (node (lf 122056462254230) (lf 1080958476085461032) (lf 122056462254230) (lf 122056462254230)) (node (lf 14564237449) (lf 9150666041026793046100) (lf 14564237449) (lf 14564237449)) (lf 7449927751) (lf 3473749))) (node (node (node (lf 188423) (lf 94567060045864) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 9371810775139363586092) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 101165002129428) (lf 5704933443) (lf 5704933443)) (lf 1080995317913796782)) (node (node (lf 14026940557) (lf 1035933474257109003) (lf 14026940557) (lf 14026940557)) (node (lf 3557187605) (lf 1035940071326974004) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930391) (lf 7969885249331675054128) (lf 136904298930391) (lf 136904298930391)) (lf 1720444884563640382)) (node (node (lf 10404098780955983101962) (lf 963856087936040988) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 8043735284817523802176) (lf 13624713411) (lf 13624713411)) (lf 122610245099679) (lf 3309863)) (node (node (lf 11476967587) (lf 1080963973643681832) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 9371981937213971415130) (lf 129206375243971) (lf 129206375243971)) (lf 1071983720075411622) (lf 3211615))) (node (node (node (lf 221195) (lf 139646432772107) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 7969786155846221561878) (lf 48933972254741) (lf 48933972254741)) (lf 132506990543024)) (node (node (lf 12013756563) (lf 1035945571099918422) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1053959967663112244) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224209946) (lf 8781623065464292442182) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3514795)) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 8634058116775067467840) (lf 14295802051) (lf 14295802051)) (lf 123710025212121) (lf 3244351)) (node (node (lf 30239321546787) (lf 1117009263874179112) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495239061920055308) (lf 6124949611188743929864) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1630363545428901930) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 1035947767908483112) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 6493992579054663139336) (lf 121509793849541) (lf 121509793849541)) (lf 130307900137643)) (node (node (lf 81000833945388945089052676) (lf 981879285827190828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 8634040091381441675308) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573217428) (lf 101165404782618) (lf 990910679573217428) (lf 990910679573217428)) (lf 811059)) (node (node (lf 46732801187861) (lf 1035947770123173978) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685179542) (lf 1035947767908483124) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733373595) (lf 8781650096957661364312) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 1946378253) (lf 9150503880653881835548) (lf 1946378253) (lf 1946378253)) (node (lf 1679557) (lf 9150593972437638709312) (lf 1679557) (lf 1679557)) (lf 123709958095056) (lf 3195205))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 954857684640104492) (lf 3288670247) (lf 3288670247)) (node (lf 5436465223) (lf 5534689831825006821388) (lf 5436465223) (lf 5436465223)) (lf 16175177901)) (node (node (lf 385041) (lf 126452897726516) (lf 385041) (lf 385041)) (node (lf 62126769446953) (lf 9150638997438796218412) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881991) (lf 8781397866791225835556) (lf 122610110881991) (lf 122610110881991)) (lf 8523800663)) (node (node (lf 10256777031044682629126) (lf 774704900767809564) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 434221) (lf 1144042956669141044) (lf 434221) (lf 434221)) (lf 15101304989) (lf 3195157)) (node (node (lf 4228128799) (lf 9150638988642703196188) (lf 4228128799) (lf 4228128799)) (node (lf 15503909063) (lf 8486466160781729382484) (lf 15503909063) (lf 15503909063)) (lf 15772442787) (lf 3457357))) (node (node (node (lf 11074084997) (lf 774704900767711243) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 9150404810258172526636) (lf 15772016811) (lf 15772016811)) (node (lf 15101206733) (lf 828747003226963980) (lf 15101206733) (lf 15101206733)) (lf 132507192090855)) (node (node (lf 2214731789) (lf 1116992772206690358) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880016) (lf 981890277923356724) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287348821) (lf 891803990382592038) (lf 53332287348821) (lf 53332287348821)) (lf 2039929)) (node (node (lf 12416360585) (lf 7895981168451274506268) (lf 12416360585) (lf 12416360585)) (node (lf 1581240) (lf 9150593966940080570422) (lf 1581240) (lf 1581240)) (lf 105785658228184424664186958) (lf 3178785)) (node (node (lf 10625612834976808796176) (lf 116553870114856) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 118761216065672) (lf 8855446079352376918102) (lf 118761216065672) (lf 118761216065672)) (lf 61029808136231) (lf 3490135))) (node (node (node (lf 1368199) (lf 116557292929064) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 8486421102795223040044) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 8781397857995132813332) (lf 14698586323) (lf 14698586323)) (lf 7584211025)) (node (node (lf 1204243) (lf 1035940071326973963) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 963886874261880884) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101272277) (lf 999907981276201030) (lf 15101272277) (lf 15101272277)) (lf 17114775774)) (node (node (lf 10671595675) (lf 1080949679992504348) (lf 10671595675) (lf 10671595675)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (lf 1144037465621479582) (lf 3309867)) (node (node (lf 15235080355) (lf 1035933474257109032) (lf 15235080355) (lf 15235080355)) (node (lf 128657491853515) (lf 9150621011627589025888) (lf 128657491853515) (lf 128657491853515)) (lf 7584145449) (lf 3375457)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1035951066443415592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 828753600028393480) (lf 114912724033677) (lf 114912724033677)) (lf 129207851638955)) (node (node (lf 112710479126669) (lf 1116987273641295879) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 8634058105779951190060) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 101166210138144) (lf 1761367) (lf 1761367)) (lf 2023635)) (node (node (lf 10537312403) (lf 1035951068658057312) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 1144034160575987764) (lf 16711622839) (lf 16711622839)) (lf 120410684874907) (lf 3178765)) (node (node (lf 86322065875085) (lf 9150539909450900865052) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613957) (lf 9371981922920320254016) (lf 1613957) (lf 1613957)) (lf 7181492323) (lf 3162439))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 2751766537) (lf 1035922479140732972) (lf 2751766537) (lf 2751766537)) (node (lf 6375989323) (lf 6124985642184786214924) (lf 6375989323) (lf 6375989323)) (lf 1957999)) (node (node (lf 647199) (lf 128649974415371) (lf 647199) (lf 647199)) (node (lf 91882494649641645491159056) (lf 9372062976718496792620) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976631447) (lf 828755801064947750) (lf 122609976631447) (lf 122609976631447)) (lf 7986667575)) (node (node (lf 14429642899) (lf 954848888546983964) (lf 14429642899) (lf 14429642899)) (node (lf 69823350956087) (lf 7896071254737473241142) (lf 69823350956087) (lf 69823350956087)) (lf 8265136760400524181660) (lf 3162391)) (node (node (lf 6375596059) (lf 94561490010152) (lf 6375596059) (lf 6375596059)) (node (lf 14564253893) (lf 9150566961834990714964) (lf 14564253893) (lf 14564253893)) (lf 15839543492) (lf 3244369))) (node (node (node (lf 13221601413) (lf 918820094950866972) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 7896071249239915102252) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 882806691430170636) (lf 15101206673) (lf 15101206673)) (lf 132507192058031)) (node (node (lf 3288473609) (lf 954868683179196480) (lf 3288473609) (lf 3288473609)) (node (lf 3691405347) (lf 1080969471201902644) (lf 3691405347) (lf 3691405347)) (node (lf 1549291054346977364) (lf 8781559997477323096102) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 136905708208312)) (node (node (lf 101165137297544) (lf 8633850931400998748188) (lf 101165137297544) (lf 101165137297544)) (node (lf 4765294659) (lf 9150666024534118629430) (lf 4765294659) (lf 4765294659)) (lf 123710025195735) (lf 3326241)) (node (node (lf 1335331) (lf 126450682724392) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 9371981935014948159574) (lf 58829174317131) (lf 58829174317131)) (lf 127008828350631) (lf 3277145))) (node (node (node (lf 1188959098322862084) (lf 126452897726504) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062946280693907620) (lf 9371864818334892130348) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 999881586956828694) (lf 14430134467) (lf 14430134467)) (lf 1657386792661942320)) (node (node (lf 10134659219) (lf 1008922873824018516) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 1053958868151468084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843417) (lf 999917876880851032) (lf 1843417) (lf 1843417)) (lf 3195139)) (node (node (lf 14698127515) (lf 8043600157037493141532) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 8486466149786613104704) (lf 1613893) (lf 1613893)) (lf 53332690018385) (lf 3309873)) (node (node (lf 1351717) (lf 1144019866924613672) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 9150666050922397696102) (lf 44535388921925) (lf 44535388921925)) (lf 197919610028072) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 1080992560946429992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 828759097586614280) (lf 130305886822541) (lf 130305886822541)) (lf 1062978719843958954)) (node (node (lf 112711552835717) (lf 1144008871808172043) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 8486511174787770613804) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 108863999754272) (lf 52232641470535) (lf 52232641470535)) (lf 1728691)) (node (node (lf 14295474325) (lf 1144037459715145824) (lf 14295474325) (lf 14295474325)) (node (lf 1458346) (lf 1117015860944044084) (lf 1458346) (lf 1458346)) (lf 990912328639266970) (lf 3326221)) (node (node (lf 86321998758028) (lf 9150548916650155622428) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687883331) (lf 9372026958916594040896) (lf 56630687883331) (lf 56630687883331)) (lf 1892579) (lf 3293511))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1144008871808237612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 666609714825691148) (lf 7449862223) (lf 7449862223)) (lf 62129856897071)) (node (node (lf 1302673) (lf 139647037456436) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 1008906378532012084) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804116066455) (lf 101166210334758) (lf 135804116066455) (lf 135804116066455)) (lf 16712130743)) (node (node (lf 100615985488019) (lf 1035913683047612444) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732696719620923834398) (lf 8265096208204882935862) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 53332690034719) (lf 3293463)) (node (node (lf 10671579287) (lf 981879282806915112) (lf 10671579287) (lf 10671579287)) (node (lf 14564253833) (lf 9150593983432754987092) (lf 14564253833) (lf 14564253833)) (lf 15839297700) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 1035913683047514123) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 8633941012189639344172) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8191264172823892541452) (lf 1728595) (lf 1728595)) (lf 140203773485231)) (node (node (lf 5436219409) (lf 1008911878707740736) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 963882476215304244) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 891813893100847152) (lf 14564384981) (lf 14564384981)) (lf 2089087)) (node (node (lf 118759605059720) (lf 864776894657495068) (lf 118759605059720) (lf 118759605059720)) (node (lf 5033746499) (lf 8855355995265201438784) (lf 5033746499) (lf 5033746499)) (lf 123710025162911) (lf 3211559)) (node (node (lf 3422871587) (lf 139646432870440) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 9150593986731289870426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 135805189808295) (lf 3473755))) (node (node (node (lf 1122437) (lf 131948911853579) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 8486457131592242069548) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 7305658333195195957270) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507124990160)) (node (node (lf 10403111059) (lf 1144030862645379156) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 981902372551442484) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 999917870841004094) (lf 52232909840411) (lf 52232909840411)) (lf 3285391)) (node (node (lf 14698111123) (lf 7822284264148849655836) (lf 14698111123) (lf 14698111123)) (node (lf 1459208065340948484) (lf 9371909865326282195008) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 1585320401457315920) (lf 3408183)) (node (node (lf 11611185285) (lf 1008922871206674472) (lf 11611185285) (lf 11611185285)) (node (lf 1495239061920104516) (lf 9372063010803357253738) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 61030076604459) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 1144050653250650152) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132620) (lf 972878683709308936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726093)) (node (node (lf 918828891648401540) (lf 116557292929076) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62126769446959) (lf 9371954890327439704108) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151174) (lf 999910174259494944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147495)) (node (node (lf 1237015) (lf 1117019159478976523) (lf 1237015) (lf 1237015)) (node (lf 11946770586) (lf 1117019159478976564) (lf 11946770586) (lf 11946770586)) (lf 14832853197) (lf 3260687)) (node (node (lf 120956816359564) (lf 8855446047466539712540) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027736550504854511622) (lf 9150621000632472748108) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15772475619) (lf 3244363))) (node (node (node (lf 4630683653) (lf 117656804573195) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 8043600165833586163756) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644407632502292496) (lf 7674512144379207122956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 69826438324303)) (node (node (lf 1433759) (lf 963870384875814966) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 1144014369366392884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076770979996205891734) (lf 936849888703545382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577781975)) (node (node (lf 14563860629) (lf 774704901304713244) (lf 14563860629) (lf 14563860629)) (node (lf 35738356162593) (lf 9150548930943806783542) (lf 35738356162593) (lf 35738356162593)) (lf 69825498701903) (lf 3244315)) (node (node (lf 35736342749213) (lf 1116987273641295912) (lf 35736342749213) (lf 35736342749213)) (node (lf 14564335753) (lf 8855419057754612645974) (lf 14564335753) (lf 14564335753)) (lf 7449927719) (lf 3490133))) (node (node (node (lf 319495) (lf 9060122664) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 7822338316140471222316) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933395) (lf 999880487445200916) (lf 5704933395) (lf 5704933395)) (lf 1144046262788374702)) (node (node (lf 11879456905) (lf 1053947874981527616) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 1053954470104891444) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101272279) (lf 8191327243009885143088) (lf 15101272279) (lf 15101272279)) (lf 1720444884563509310)) (node (node (lf 85232590831888008332066826) (lf 981870486713958428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 8265096213702441074752) (lf 14161584323) (lf 14161584323)) (lf 140202699612319) (lf 3326247)) (node (node (lf 12013838499) (lf 918839882200645672) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 9150639022727563657306) (lf 129207314784459) (lf 129207314784459)) (lf 1108012517094375590) (lf 3244383))) (node (node (node (lf 352267) (lf 918828887084204039) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 9371900847131911159852) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 999900282413105174) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 974947)) (node (node (lf 14161240211) (lf 1035945568885194763) (lf 14161240211) (lf 14161240211)) (node (lf 828762948696850582) (lf 1080981565829988404) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1558295504352788506) (lf 7969930299621600002122) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567)) (node (node (lf 18143888236557) (lf 8633941003393546321948) (lf 18143888236557) (lf 18143888236557)) (node (lf 1614019) (lf 8855419045659984740416) (lf 1614019) (lf 1614019)) (lf 123710025212113) (lf 3277119)) (node (node (lf 30239724216359) (lf 1144030862041055272) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082885) (lf 8191020976244990836744) (lf 114912724082885) (lf 114912724082885)) (lf 1630361895557480490) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p32053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc37a47f990661fe23c1c78310151fde3c187f68fcb1e0c3f247b58f061ed23c6c7830f191f8e3f188088feb1f8c3fa47e1900e1f823e7c8070f9d1d36403874c8ddf20b43774787905a1e1a3a8c82d0ea11a2e40c868a8deb204c34540198dea0062378c6f100311bbe37780188dd71bac00c4e5d835a0a0c19a4d9780be365a6dcc0ed00ba36e272cc1a31cb1379e0338de69a2b019c68a421580ce085210ec067043908660338218842f019c10b421b80ce086a09dc0650275396e35986ca9a17019c6854e5980fa03ac0be815c9c4315d47104e578b4a00b272ac6290da9394e13e80d3067e0aa2728c62d08310eae03483aa9c9f371c3be4e4d8c4209c2725c6490dd139266e487818fc61e023d0c7830f411cee415873a9c8f01ec064825700760212722c0e90249390e0dc8e129c83062c0e44e3f825a040271ec3a7097d38ee14a86628e3f15b40e640b38e3e02ca71cc141061138de277858a9c27038c060473382161cae403872a8e3b016c059805b0e3a206c3998e13024938d633584409c670cfc0e34e31889a19f2717c07f1ba538b63c787029c5737ac0e643db86ae0f6a6e1cdc30165365e1408d968f3b20b43ce4e29851a030238cc05b00e302cc38c882b0e0601c40038d989c4f0aec0604e2580b638926e2c0b31b8a049a3c9c0b30e321c74415881b0e061e4c712c06f00120e62711c067051e0302710c0751baa073270fc2e50eb9387601880889c371c1c3b24e1980b60e6a707c0cf086617047074e178f561102391c7230165385602d812687b717dc1ed4e1385c20852693c5731a4d384638387ae9c1f08c4379c05b0de5383638c80b29b3336641054815905e20543454e0b80b6088401a806c9c131c1c3b64e07819a089413d875c9c0b016c01b806e9c070cfc1574e018ae6110a6d4c1a1016e02fc36c86450672199419e82c68ebb016c6e487e30eba082400980071b51372602d870b0e6e37226e1cdc304191dfe403877e9b5f02cc6d781cc9bff371c39f4db3803202cc6d986ee8ecf1f8c3b34dfd8522198a3c4c81b0f111e663c187989bf707740fc471b8e3602ca6dac0b31b6a0572693c0b30886349c38c4df9852219da6fbcdd5038d37d60288dda9be7016c062808500de37c638387129bdf118429984fa901f019c4074ded88b611fa11ac07f046937ae6e3874a9bd31ed43c187169b97036c1328dca9bcf0a3c10a46fd8dfa1efa407c28f101d379641a87d3905e1f4a6f1cdc70ec937862bc8d4f9a9e1b22410c82310411c8639080b29bbf1f1c3f788388f7320bc3dc4ddd8d4e14ec36f4831906620c46bd47278e4e20b438246f981b21be26edc1db03f11d8641587609bb3160425f4dd783aa171c107475990361d626eac74b0e0f206c3834dd380ba02cc6e2812a8e2320b43884dd19b260aaa6e5c04d01351d8e41687629b87370c3ac4dbf80be372a3aac1a302fe02cc043871910561c3a37cc04301351bb63aa875d0dda1be438187971b7d373e38e80b28de702cc38c871d0dda1bcc38187931b7f36fc0384dcd90361e4a6e5c1d5041537260368005024937066e080b28def1bdc0594dc790361cca6e2c7331b87206c38e46f78dee1c7a6e0c721055a1dbe37c876e9b7f00241cd472f90561cba6dec05d006a03346ddc06d1b2302cc6c887028e83201c3a047358f1e1d1a37bc6f70e6a04926d2cda50ea936e60d581249b6f20ac3aa473d905a1cf23c7c82b0f1d36d639e8db3905a1c6a6d8c747039136be6c887469b5b02dc15f4dab8e6a201c3ad4da9824a01b46d3c72f1b4b20ac3814da38e92368641687269b2b034c6ca4d9f8df21d726cec8350ff720bc3fd4d9b81aa071a6ccc75d01661be43904d9783aa08226cac2a91b2702cc3b58d9190561c626c7c04b0135203e0ed82148df71bec4074d8d803e00ac0fc4d8b8d3a362626286c89b0f1934372477b8d860c2c09a82d506050e161c2852909091bfe37f877a9b0b07940f3869898f3080c63c4d8389d21b2a6c0c7bf0d921bf637e88268e031c044184d7f826a0c126bec08f084535ee34e86de8ee720bc3b947018e0220743644d798d3a1b226bbc1e1005935d62bc84590fd635ce3dd84809ae31aa436f477590661dd26b7c46509b235b62958117090d35ae08f81509ad310e433b4d6788b612026b2c51f0da9358e35a84e30d95205e40b868a8f77208c3dd4d618f6e1f4641987d09abf1a2c3ea8823102d1f0641987c09abb0c6418d82d90495356e1a48d59857a0ad40604d5783d6355614a824a9aa70a4c1254d518aee353e41088230fd535362d78d4b8da612126a4c6a9065e0ba26a3c45908fd35160ef81dd0639350e25a84ad020135061b183e29a7f0d8c1f54d3d8eaa20ac3b54d3b837612d42b24d398f2a34de403873483c3077c0f086989a6b19dc33e8d3385220302698c68d0d2612f23edc82b0fb534be29284229a5b13b43684d2b8c5a1b52694c43f0f1e349e41587aa89830a4433044bb89821a3c25d4d258afe1b52691c35d07fe0f8a690c62d1a3f14b436a4d1d87a217f268dc62d1a33149436a4d1787a213fa68ac5d51a15344e22780c09a2320cc4184d0f81fe05e25e3c6930d1e177c2ec829704292ea65d48bb509922f1a5d4c4cb099a2ea2686c6a30d9111ae234846b0059342e0f1829304393426299846109f1) (ReplayFast.packedGroup 6 0x15da794c117115135361c58d4c9e4f14d427e4f1b80fa020422b84671e353c8e08184cd1e4e242479188a89e4f01f40408eeb08b635ce6b987d49e471484266858312461a740b7819b00963c8c3644f2586de020403f843b123617fc3118e9712313c8e0818841010201fc40f87b90ff6120422b86850a2e0c6407982d9005a0f84790c5ff12313c7e2c18d7912453c7640f86c89cab147c72a4f178a423c0e0b7851290af16742cd802c8b073c7436a8f1d1e06160c3eb87ff0f4e1f5441088571222020403d807f0c3a18a448c88e70bfe0fe433f84390dca3c5c2c54f1d90ae3c744884f0390ae24447818f1d8a4e22a2781c5830fae1ffc3178f1d12323c0c36a4f1d810201fc2fe4e278566389a78dc4ff12113c6632880c09e2f1ac426286c9123d160e42b89111e12160c4848f1711e6215c48885511e363c62438c5eb10e13c6e30e86d49e33020403f89190dd218bc2fe87fd10421b9c34d86bb0d6223fc48f84c90d913c5e42b891108ce13941c584848b07215c4888f0900fa020477584fd09fe23cc298845708c223fc35d84d50972160c1d684849e1301f4040851b0a46242477588f29dfb0ae41a44ef1848a184a42bcefd0daa3bf4778807d01023c2440087a90fb2215c48484fd11bb14c43734857810201ec290851f10ae239c192832b1df60fe446e888b123610e4787c2b90cf93c2678789191de2020403f8f089e2b052c0cc4f138b3216c2787cf0f1dfa1b52788c245062d3c3e77886e50c92246c78788a99152215a787c07d010214ac290852d11e624244738eeb1df61e9c3eb48a9865222a277ecefd1e1b246c3138f009e1707741254efd9de23bf47854efb810201ec77d4f0b810201fc30e89191e1317f4783c62f0dc93c1648c8f038c423c0277ec08100f620043d48efd0c5a3c064458eff864e22a277cc8210ff93bc677886bb11fe1ac448f84cb0d361a4403e808100f60c6477c890902de215c364881f0f4a188c48d832b111618b477ec8e71df710ec1fc4ef989963bd277bc16f06313bc635d88ff0d62247c265869b0d2201f477889091deb37bc779ceef0fa93bc647f83190daa05bc28e885711e61164364881f0f72120408388a89ddf20843644eed88a60302775c45b09fd3ba602f87971b9a367c6e7800f04153b9e040843110053b9600e81f89d0f071c74380849dc7013c04e4ee18e221e4276fc3571dbb0e6c716806c9db706240424ed984fa0cfc19a4ed7806e033c118806c9dab09f419f8ed38e421e0419a4ed18a4e067a767c03707363b36716806e9d97146c2928179003a0272764c04301393b1e14886730cb93b1631684209a1f142c6874ec38cce16f43214ec18d761b9275fc4ef0b113af60428e8703913aee0d882e502493ae6065803d07ea022275bc61d1d050c1e14081d505ca0c1a72bc5a71cad3ad601480f301ea0eac2e5c5cb0ba21a62759c52b0da93ac61d583c286cb0d9c1b286989b6b01fc1418db49d5f36941054e3584d238d26f1cde304750c1e183823a9d5b116c27c4eab85221b92705c1d11c1636941044ea9864e042a753c17f038d3a9621488029d471aec2aa86e69d4300c41fa8e9f80de3a766f880869d371ed42214e998c3e185a6d8c72f1b613a5e2cc85ae8c2b186c32486148ceb19d436a4e9589ea058a749c6250da93a46163862704e53a3e3a680189d1b15d421f4e8b869e0e62744c0ef02753a1e38887489d0b082c00b839a9d07166430b4e818e521c4a73fc57500ea37540e44e7b8e521c4473d4e7d87ea021a73dc10b064e021273cc575039139de0938dab041d39d60938e739a6e00620cac0dd032a104404e4deb8ae2124c0e48deb024d39c624d812a9cdf200c6d84e179006385a736c47d021939ae6a281f89cd3049c6ff815e9ccf1cac00c4e6586b60eaa731c48f0b720eaa730c5290da90c1e18387649cbf1704722c34f073538d6209809e9c43112433e4e1d8f5610fa3e3c49f0f8e1a2a70cc0851c1a1c4a70ac70700e90d8606e840f013d0d7e1b0835f0d31105e026826b082e027a707c06d1b4e36e2706c70700d9381e3f68576860f1d646cb42ff85fe1a44183471d80ce1c726d4c4371b51380e02d8e209b33017c6cc4dc380be370a3aac0c70ea9380606b8e349be709ec70746ed80c21bb26dec1a51b79375e068843e906710a4700482f84fa380a1edc08107b520b60308dd6905701ec6f94823834a391240dc0691c2520660d28e14902f06947034813884e3862408c07b1c39202e02881f880db016c036407380b601ca037c05b00dd01d602d807482bb01f40ae420980be0822044c07b011108de03f823682bf01f40af416380fa058a1cec06107390e6e030839a810b01ec04243d981020f621ccc06107310e8603083a0873f01841cf416180fa0582107c05f041d082e02f820a841b017c106412b80ba04aa093c05d024d04a602e8128824b017409243d781020f5a043c07b010d202621d83f6847701fc11d423980fe08e2403c823102d1fc641187f08f8b208c3e2477990461de23d2c82f0f491da641787688de3206c37847f390361fca3e6c81b0f991d4e40d87528e53206c394480390563832375c82b0dd51fbe41588028f3720ac3cd47ed8fde1fb23ecc7ef0fb11f1e3f787c68f7f1fbc3df47a98fde1ea23ffc8110ffd1e9e40887a68deb)) (q (ReplayFast.packedGroup 6 0x3dde4788203117933ce05d86b51fcd1b3e2798cf300ce334c0328c851eee3fac367830f045221847f8c2e519ed33ce2798f7719e601940348c8100ce31ec7f585c10452396c4374fed9186243c101886c99e7019c0348f77092a33342798feb0d9e0c3c7f6886105ca33ca7f7c6b10d953fb60338069045233327f5c06900ca018c6118c01092a30827bbc6cf062201942798069097633be468832111411b3e2798f7700ca01a425d806719de339c63f8cc3092a1b3c35986b711fa22fc10188689fd311b425f4f7781761b3c7bb8fe78d6215a2488c9110fcd3f9670386de9fc71b6c703ce0710713f86290816f03313f7e03480670c9a17827eec8651fb70c8442f4fd98aca1b9a7ebc5210da93f5616983089fa708941108ca89fa30cb41744fcf8c5616da7e6c8db0642229a7e5c06900ce3f262cb85de9acb18b46b24e258e121e547124ed9834e3b62376c6ed041507b6349869703d93f1e16983189f8b14840cf41d183a20a241054e0d9c1a1eba7e1c7890f3d3f062048fbf86ba0f8a7dec6bd0dc93eee13f80c91b9d3ee66c282149f6f06ac076812a9f6b14346a04fb38502083a7d8c0fb096204ea7d7c1b102553eb61908aba9f570dac1f24fa99a3a3e9e3ff87d69f4b0c2c1a34fa380ca018c0a84fa18c9a1ae43714f9f8d861a627cec3ab0789161e29385868d0314d47ce86850d0217e46ce86da9f3b14d47808f949f371b4c0cd81990096027a7ccc5970b5d3e5e2cc823f0c253e5629a84f89f2718c42c785f89f230dfc1c7802c9f1f139c6c440a3809e028a7c6c38b07893abe757806c9f171f042504d878d72361a7c4c6b30d993e1e34587bf08fd107e296841e9f0b191c33c4c5d89c212f262dcc5d18b605fc61a4f8389ca1212698c52309aa34c27c0c3d10bf13dfe1e884f89efb0f442ff4edf8da6066a414c62704e11bfe2168ede85d71a8c17586c90dfe20a27bdc7bf104e34327bcc5550b0937c629a84fa902300c40378df110213dde35a86ce89c71ad427186ce9eeb0a4c0f182169ee738147b8cda702493dbe1478f689edb013c04f4f6b80fe09e43904f6983b6085a7b3c0e308a93d962e3839e8f530f941f5851f0f513d8e040842f10053d8614381b51b9d3d7e0258f5c99f315bc2a64c9b99f215bc2ba8c9a99f333e42b98c98993f15bc2ba8c9e9ebb036c12e809e906320c440e4f5b88b613ea177c06505dd3d662368f029d9b3b341cc46839bca13ea30cc6190c3e0f8a177c06909750b9e173868305dd3d5e01883f1010d3d562ea821c9ea71d0438a80869ea306ac7a7c0ed02b939b601f8e6c9e9b34fc6a0861f0c253d2e6918c3c9e9311f4267472788fa1c9c0374f4781d203b461447278e4e0432209c413013e189c22a4f458dde1c126e2c05d1b893d0e0d5815d1bfe049a70dce1b04693d0602a802c9e7f1b0434c4f3584f2074c12782369e4310d42de839a9e3719ac1574f0d836e03dc09d4f05851e0b0a780c7d910721f5c3ff86330bf219fc36d4d7584d20b2606d809e85830b2405c82c092470b4c18b491f8a5a3c8248dc3ef0aed244668886da9213131c6ba48ff88b2131c24048f388b2131c6ee84810f7620da473c4f11153149c2c248018a461b523fcc52309091ea623685128b07160c45447a38c661b722c1c7f91e1a1e8c40087f90b06248c040807f1e091e8e3d189110a4e3cfc780890900fa020403d87a90fb23bac4798f1b070a1214473836f07f51fe679a87a39e7e3c044848583124601f40408f270faa1f5c3dd87a70ff223cc22d891b0f46247c6b186cb11fe1a342638efb8b5e0dbc23f491b8c4618a448d8efb11cd1fe6040807d0b06248c78089091e4e1f5c3ff8f3f0a561fe41c584850d2616ba79fc7a309e6247a79ec46707093c062908f010da93ce623384849e0b3cbc7824f318c361b52792c62b0da93c26311867c9dff188436a4d8b81ba027a6c4c51d08ce121a445c45910831ee423f47a39082207c3fd87a30ff3160c491808100fe188c30e8f3112351e8e420881f0fa61e8c4888f090da91e8e420881f0ff61e946c587f911ce0dbc3d1808100f60fe42d7858d1e491fe60408841103e1f4c03e87f91b1223cc77589090a3e3bfc44588a91e4302640cf4d8b8102210440f87d300fa1fe46c488f31dd624243d184cd103a34443fd87b90b06248c03f847f08ae1a146c588e71e42147c34e859907be144479c86109b17210440f87a5010201ec1fd4d898b06248c03e80811e363c9c484851d12330e2c24548718d860c0a420c58312461a746c488408f47160c491808100fe18a4311861d11ce246c48c8efb0f463cba420c84112221fe42c189230d3a1b2426684cb11e623fc1c58465091121064208d8b10e13cee1c5848c9b17160c6c5892290e33c7c438891a9e3f11342c548419082239c3698f090fae1f643d387ff10723c7c26285831246020403d807f1e76246c79783fb12320dbc74b4f3b8d3a113433b85891e7318bc29886da9a63119424348419e3e131431485250ff2210422383870832123447984c911fe0f241e085af0b6e011c1d185990b3a0fac016854f025e34c279bc6c3026a0c0a3fcc8a91e021fe479ac9111e67149c36a4f018c563c02798c9191e5f18cc2fe4f298b321842791c51b0da91fe67948f2311e51e8e3fc87a29e5b1ee429d8f2b8fd2) (ReplayFast.packedGroup 6 0x24fe49f832312ad456e27686caa2b318bc2fc5157864e254a8aac58f0c7a17e28a9c44d0ced288e1928a2294f30c9c53c5151864229361938a4ca29f0cac5184a57864e295a8a6c4570901288e1958a22a297013404e5149864225828a3c62f1ad14516190897ca2870d741f2495992b20c9456051419c7619e289fc4e1097144f635f85d8a22b4454593513b86c60f9289cc3c100920f1a89bd0a10dcd44d62648990812f025c13851338386328287dd10f21f544c634e8eee9e571f4c795512f86422d92896c32116fd44ae22580c0a25304d484b4b8386422e0a5c0c321170144265949109162d18062c786a50c01449e35c85e283d707ac0ee85b0a1fb2ba487e8aeea24b1a7c77c8f92a2471a742668ef321e944864b183251595447e238802ca23b0e1c7cc511b86de16ba88cc303222f06dc07b8178a22b0cbc55c511386de3e62888c35d0b5d1a2634484809ac334246b088fea21f0ca41908982a1f725a41928ad0a1b743ec86d510d865226a2885c329134d35ce87a845b099a35ca87ed0fd15e9442658686811659441e0ad8318a17f165c85f51058bce2c1a881c15b100e0b2c18c510186221b3287fc6a50c6a1b6a87ecaf10d022baa85fc6b30bb125fe4bf90be92f70ca44bd50fb86520c844c0497b864225ea87cc311068d2e8e29a853b174543de319863d163943d622d8f94a1e700b416d90f188e21a62877c45b1dd6358423f50ed89e61b2a875c691063143a606b8e16a1cf0d74872c36b0b5d438e3e887e6a1c30c4c0a750df899a120a869d08302ad18068698600906320c436446018b1e18f430050dd8b1e1bd286dc967064a2b3a86cc39103ee16d286bc449070e0f0a86ac9a9020e2ef2869c8070ff9434618582fea07b131426684c72079433e0a983bd029d25de8678329064225da867c95b064a2b0a85fc965064a2b32426c84d217d433614a8678a1971ba437386b91db9432635886e6a18f03c408e43898712108a428c32910a143164288329113d21361948321109925fe190832912fd430e14a865ea18313342638b00a17f2124192889a9d7b031c75e4deb835237aa6dac1ad1b6939fe0688e7e9c07034470150bd81a241ca821c0d3208538960688e249f7701ec7dd4f1b81ae3c6a7b0c05f1ec142ee06681c899f310a467c4ec3886a3b0a831c62120c540ce01d90328d0318cc340441381ba104a7b2c4351ec939f60658e7c9e8703b47a14ecb8a4e3b2a76dc0391db538863128e209d43032c75050b9850608d2419c0d5106520be069882e87b710b41ed482d850a20b2415c03110553e0e2918f82a1270794849506d884a41b2833c1b920cd42de0dc904ea08300e482050098a5a40227cbc6211f2d3c1606f8f049eab0a5c7aa50b5865e35c27acc5211eb13c4e3118f129c6b037471a482380ba208a794c61d1e51343e0dc8d0e832b012c0ca4d578c16355a781c3e707ca0da478150b38b8e1bb2858c697063942be14a80c0a15b045c24550ab84d20d22854c43b0aed429e0b790a58a26428e34b8318a1431a4418b509f83b6085284ec2d30601426e26b84848bff19fc2ff50998d721b9284bc4e109754256147821a8f271e4c00180111d99424e1788218a123076c10c508f87c63ada77ccef90d9142362cc861d0b61186630c8612a117033c37650898d2e0c12843cda700dd42161a7839ca1073a240ac40a181ba0282729c24f1ca53b7614a860d0cb91bb676e86ec9f6707547d9508180a2047283fc329065628d283ec6ab0d421a9c5f9507b81c6162283cc6c10b2e176283bc0df058d41d608388f29c3300c470c50738aea110a764c0d91d9141c62338512a0df1a641af85a38b4600b2836c35107de0f5a835c60d0f51354e0f18d529c33031470c506980820dda833c50d0acd419615f8627058d0bf62ee85d905fa1afc09d5063848a09ba830c28f042d37fe6ff8162a0bf01f407681ab1b65417682d88ef099623aa82dc4cd099223ea82cc52d033d410e0c49042a0af18a468c505588b62102380c7010db5414e2c0905189ea1592827c50d02f1413611a87671ed53a1e0638e86a09702f405a82c2a093219c422810710bd411e3478697061141160d9849b024d410e12b8084a08306240638086a07f1b0c184503d85de240a81dc5251d2540e61f980869d0300e40638e80a06f01a403386bf0bbd205e1728816a06b1afc261503384ae0222818c06900ca1a4c34684c2a05f1a84364502d8e0601b2815c32910a540a60ea8d989b7f0a046df4e0b8442382a813c6270da940960d281cca047194c37244dd8d6a137436541d783b2075c37a50218f2a373469b8dcf001a049a80fc20310f140762cb85b0a0371a4c34684bea03321640e188e28eab01f43aa50178f3a1d5a80ac2871c3d404e45985e1865221622eec5e10d1a1772808c1a5184d3a060c48e80a01f1cbc092500d8d7e3f2a805c69d0db54026316809908453f7e35c8fdea00b0094802500786ae0f5a740c0871d020432802c6250c360f9276ec017000e3b72801c6b10d99400631185ae9fff00dc0378ffd86ee1e1c3824f779eee219a770cee1010d3fee35b830d0d993fe60348063078d3fde3598fca9d9f0d3c76746cf89e61b3c67986ca9feb0c8444f4ff3864222c245dc32111753fa605d806900ca15a47f485669fcf01a40328465097d))) (q (q (ReplayFast.packedGroup 6 0x3a1c1fe43d58f722054240847f0b1a163c081836f151a3e642d986d3237a067a16ed1c5064e29cc266832114a22a3c169921d12462a541198d530d3a0b7422b86851e7e2a3431e8ef90bf50b7634e84cd0d920c9c1908a51103e20743dc848105ba1bd4185858f213a1b0454641fb83ba478a00cd1ab02f6220c0fd84cd064e006429b83d50b261f543eb8eef0ffe19fc34d86a314860f448f0459388b6164c1e884fe8b270c9c266845b14861a8c27f8eef0d921fac40f87b908fe0fbc2bb85310a661b9c35d8a8687ab0c9c22d8a3b10fe29a444082cd0d463bbc36487d5103e13fc3dc881507aa11fc2408595020a0424375878506ed14de190832708b63f1c491921d02b608cc52b85ff1495006619384cd08b642c42fa8a7907a2448c44a8a49059a1a8c77786c9103e1ee440a847f0902164c2ca88970faa0dcc08280191de613e43a0853702b929e619384cd169a2aa477786c90fd6207c53c90549de70c9c22d8ef31a2e2aa2858c327099a116c7e3892302b608cc7798aa914de17fe1e88d170faa1f5c77787ff0bfd2a0e2cb85b294f3133429a891b224507ee22d81fb15320c9c5298a6507a213fc3ea921d14820b3435188070b1e2a5c6c391b494ef0e9c89e41fb88b62a641938a5314ca2a7c1e8869d1f4a29041668601152e165c53b87d50fb21de4777883909922a0c1d386bf0bbe44f40fd862f05da402c08f8531212d29de1e88d1709f2056c2988543150629c62708a708c03116c8b682330c0129c68af83a70d7e177c25c8d53216128f6311901c91074714915922d14ee48cc53c83d122a20c9c4418a3d0d46456440f86c9099629c41a486bb136a1b9c2f585611ab229ea8acc7d30ff6342427f8a711d821a148ac52358c4616da919d1c5243a454253fc3a70bbd29de916922b238a29e41e88a7f0a6a1a046ce832714f629dc44192318c4648be8cc838f06fe479c9058316a45b47141938a5ea457471490a52298a62489e35d86e6a3db0a341a444ff89f247b427f522582ce356a911c8dd0aed17d622d84cd064e28ec5378a69059a1a8c89185351dde1b2441b881f0db617d440a4d519aa21b22910cdf11dd62b941e88b26a07f04d481f4ef3899a1a74779521f83d6478c1a4521d9246354c35e91ba9e7f165c79f521b87a2448a779cef31be3116c6f852198b3a166c8f552178ab63d628d1d17b234510868a8920c872314b4314801f012a0e442105215864e29d2909cdfb03f2484616c8316a41f0b3435182e8a063059c0b7859d0b3640c48f551fb86320c6c16c91faa41b289c1918ac2a41707ac8fd5209a3ce0c5a8fdd1fb23d5481e59385351611477e35886e723be1592795cdef0a663caa510c32314412b065608a24a3db056c8f652058b1e18c42fd520394520c8c5625201a4022c3c2998b02a40314ec29a8af6a063159c81851ff960a2be456d8b1316322c548d8c3d1236147f64e18323135d47ee05e824aa3f328cc8fbc323159d47d66868aba95b32c1456d8d1716252b5e56f8ad715b147ce14680db05852b5e6f78d1715ad47c62f585e9163944265928b0d15c60f4488451efa3ce0c628f6c53123c933fe5498a6d15560f4421d8cfea3d7479c01691e982d60c628f3c2d905b600b2597c6c90d461a8459751e5a1d61b9a210c3eb0841478e146824aa3c33c1c2fc51df837246ca8eecd5d0636476e14a86e4a3b306e42b24d57862e355c34c51d7821a368c0e451c18c6610ec8e051d58c5216ba8e9c633201547461e88681239f0c9c55551cd87a21a028e5c3271539472618886d0a38f14cc7958d08a38b0e2c8df51c38a76132c8e0ce072015426e232909aa37f14ac08b84eb091946f60268d75069146ee185909ca373457c2d751b7864e46d654d85eb137146ce05f8d5ca23b18a488e51b188c2150c78084f8a35f07840fc4a53864e0c8452951ad82b613fa853c2970cbd3c0e29090a71e0546ae3148d1ea197432c89b4b4d8d3a1a8c5a651a98c52398252bc32114ad469e1978ddca34b0a3c33c51a3a2ea2b424d2c32913492f262a18535179142b629590aca343354c18b519f8d2a0c5a83fd07f12d146761949156a337188c36a51998c463e6253fc32714fd46565748af515d646545765197864e29f28cac5351b394576169831e9b3b45546ce918494474574518494388b22f0249fc943144624fa4a1c3210652250a6bec52d1af9064e0c98272a3270c845255191864229428c7cacb064628ba8c6cb1b0bd227428c5c69d21ea14d426687d90fa620e43f491478db6451c2bb4a99864e2a628c4c327154d45b622d858f0d4a45548b687fca2f70c848bd49838646260a4a4c3271291461e8b8917321ea14d489187d9163e20e48c25173a2e62b228c2c63d0d4a1b6a8c1c32715253c7616688151e3946061938a8aa2db45b4403517f864e2a7a8bec327152945ee1938a5aa2f30c848bbc32714a145d61918a34a2e70c8c5165171958e0c8c5154a5d86420c9c52e516f946e0c8c569516d85960c5a5c3c321170d45ae3e890f4a2d3056c18d5167804e092a8b2c4c5078d458e2268ebe861b0b4c49186b7061a354c1804ac186462b02880c6b32201458629d86da9bf337e433e4dfd9bfa19f2853c51f214d457e34a8318a2bb0c8c56644bd8d8604d425e4c5d8d8604d462e495788da12e24a1c3271285) (ReplayFast.packedGroup 6 0x295c52885352356292c1e890f50d0236743ea8a5914aa1eec72d9199098a0dbc6f646f19f2216ba300c3190d2e145c1f2801f06ba39ac28a85b4861b17d4186854102de358c8ef45fd871e16ca186d17f0bea1bc452987ff23560c348e28a99064e299453a8a9b14820b3435486011516148416885310bfe20dc2fe858f1b3a201c1e588208c030f44300482188ae145a3ffd15f0c4646e42d880551cd51f66314838723711bc62fa91c502de294c18691ab153248541938a65153e2a2c52083d1059a180630085fda2022a5a1fcd1ab238a00642fd816f0a423f1c2a082d10a6217f48e5832714fa2a9c5368aaf1556291c21d85ff106a20e43d287ed0aee131c544819b08da020c28b83cb07f117fe31986a90db517f68e2801902de150416885311f8e46ac2fd85fd064e17fc26686f10fb21ffc35186c9103a209c68887ed23a615dc21d8a6e8fff28ec8e08a488fb31bc48af8a45155a1a8c364881d1a22402c8c2862f15420c6c18c8d530d22176a378cb4d154a29a421d8d508bff29ec2f589b48bfb00648db85fb8a42466a2fac0190a4246ac36a816f0a2b357405c8f9a88bf0f9428b42d182de14847818514803300641688b0d08be2c2c2c9c5eb1395117e451862308be48bc583445f8bd2272a168c45f238a00641688af308b62c948d58ae307a228d458b917515a213fc2fd87d716521e9c3ff843b1f260fe458f82550d723c1c68e445f80320b4459291ab15c60f4458b91c515e622cc59691090a6a43d42fa8d9d0fae056c0b38b1f0f4e46641f3836f21de0fdc2b38c9e85a346ac00c91c50bfa0b4422f921d0bfe1bc422d84cd0fb20f4427f87d50fae1f4c41087bb0f4e1fa42408ded02060dbc2c991f508760fe4041819f0da6488c3468efa8fb3133422d8ab30a821a8c0ad86c9103e1f4c7ad922915ad1bc644f8541244a2bc42f589c68bff2bbc4568adf08b613342a0815b244a2c8c21d8f2b15fa1aec37385310aee438c27d445f8bfa4714511920d08b6133456083d108be17fc3ea87d70f761e9c2408ded23f2040c1b7843b224a0fe48c780831f321b4c0cf45ff87a2117c266845b1dd6342427c815b0a6247e4892918f14e2480a22fc4cd0c46117c3ea87d70fa61eec3ff87e91bda0dbc800858d0d1a17e431786770dc610e4298857688bf188c22d8eeb09f2056c29891b906323e841b782cb1bda463c3db869f21b90dc62cb8a7685a346ac00c91c50bfa17fc378887f099a0b441b883d124362cac21d91c7160644945908373874e1afc2cb85df214e44f21b8c4cd08b62b9457085350c66402c2f2883515ba1ee43e9859709023bec91081030da60b760ad819885a3133422d817b0c460b743ec83d1231622dc45a88b9157e17d4351815b244243bc3ea836f06e60dc43dd845f09020b441678e6702151f66266889d15662b942fa853502b63dec9108ded0fb20dbc41c9199230a2b7243fd1c515aa227c1e89195246243f2378caef115a2b7c593920708b613343788b23087615dc2f287e916361ee43e98597090237b477d922102060dbc369815b0b6646f40ce46f1899a188c2fa918b02b648843ea87d30f761fa448d8dec8bff46ac00c91c50bfa288c90684cd0bfe1a548b787eb06de400437847eb9bda2b043db83d122d517fe8e291ab003248342ff86f1a3f219fe8b791cd158117fe18c815b24421f543dd8ded22de2b041b783d12332461a2fed1c515b622945758b1307a2116c2ff9173243a150427f81670fae1ffc9128b151f262c442cb86b90dce1b9431786590bfa159411983a7062e177c34b8fb88bff4714575845b16262b6c1e88b190bfe47fc58a867f22be2c4c18d8d5d0632354c14a82cb0d22176c3008b108cff2c4c0ad8ad90fae3c043ff853122aa3cbc58882330d7e0e9c18b8697227d17fe58988a50c4617d40ad8ad90fae1ffc8aa8b11233240741c792128bf746ac8e286230b260dbc1c7837f241647ec9128317226e056c0b3806500d223a447a86970d22159425f83d1098a43ba2fac6230b2b0c648dc82d905b63e422c9c623237216bc2db859d244a006c0fc4541a1d6477229bc6bf14fd117e8dc85af02b616346af8d1685bb487c4914019a356006416e918288bb44f41eac29704290b768e28327064245ec53e8a9d112229b416e8aaf243a291c1ea84c5098e2a2435d8ec106924774373829102ce390c0608d590cba01e41fec3a7078d0f561668aa714da0f4422d84ff0fa61fa43ea87bb1126223c448817b1bda12041b98371020a0d241ea8a8909c21aec76091dd0dce0a440b38e4307ce356467f43d58f8a0f4429986af0942471c2bc8807034a10f40e385951d1d0b7655383d11122474429a90f50c4636743eb8aa30f4e3e6480e836f071e0dfc1fb91eb0872351433e81671ab100668e291ab00324604193832114e6298c4438a8f14a2133416e8a3f059a1a8c364881f104e1fb41fe83d508b22a0435d86e70a6215842bb843b1ab62a421fec4cd0d922074688881f0ff61ee43d2877314a222144448a63152a0f54342845d08be0ff486f82df06de0dcc29b863d0c662a348cc8a908a6f17ec36e828303a61bc43b2823487fb1164540868508ae2a54443810908f613841fe8a8d074e1afc25f84b90266159a1fec17b0c7a46142fd85310a8208cc18d831702d60b647c88c991936)) (q (ReplayFast.packedGroup 6 0xbbc2b38c7587163ce248bc6bb0176138417785670d22019403180210036054477b811c922b17a443348fb899a3782477c6bb00d20194236855b0985235e03480671976126c66148c39e8a01b2436c86d11de245436688ef122a43b47fb88d7118623bc48a8d6311f61b3c034806700ca1ac435989171fda0cbc663849b18e93fde47790f912292eae1698f1091df23bc5d5490f8c4e0ae433c48ef921e46d47ef88ef122e40342cb900120b623ec1b789139af2222c40f490f9226243c2f58914921f3fdc48751c19de246f6122919e9de31884778490f9226179c48751b986de46de21c83c2a36b17ac48991b38c4646861c58f98a213123c82e88f5098e2452878c5d51749410e01c90429c4b109c7124f1b84fe3c6a86cc61b21e12efe04c8bbe952b148454a50338c5a4362064c0c920653b6e0638eda95af148456b50218c56442279cc51d1e7136a61458da88def017437b4ed5834e3b5220ec05d2041106e20e86d3083546560d28fa69d9b389469b8819002a0014766518f808e35da8c5cf330031461e1d384e1078d460615b82b1018145fe35c86590dc93de626f8f78a2f73b1c3744a738dca0a54539831b01fa05e28bcc6e505220d228bbc4e70b0945d60e185789bfb37f433b517384b60c6a6b8c5351ae145c6491916f84b60d228b6c0b90cbd45ae05f865ea2b3437416151558272406a733cd7f1ccd45460968304a28f1a3c3488100a27f036404f51318b360e0c2d751258e7a1c12891c5d30d31444636085dea21316740fa85b0a1fb0c84579507d8b3a39f23ecc6c30fb138fe0b5810f1c7d2b5683e8ad4a1eb07e40ed8c9894c711945314f8f822e3e3a878c6470c25438e35f90f0a1bf2f4c33d4f9f9afe3e7a56bc16d15ad3e7e2368f9ea1bb0a34148861294430c845104e198b3216c48588e189f0b188c7c24dad817e36b273ec6230b61180601e8e7c83bf1a540ef86009dcb009c77250b180aa16ba837c35d0059353e34e8d4ea0ab27dc1018bb29fa70a2c36c85790aee069c06a81c70e961d1c3a68dc71fa60174826c127206300344014fd3990238946004fa781d2049a7d0c5f7046d3e2e1b483e29e3b3c74189436d8d2e1a541b64f7b816e15aa797c3011e3b05141844f079fd20bba781c18f02b129de2908a769df311c40804a7788ea05b422f494394ee250c5d7416982d2144a77ac6c11afe1a62779c03300dd3bbe0d28dc4843f087c6048fd319493b166bf83009ccf1b0c8784e198b32185c6fd85b09aff0b546bf4361809e0d826f2c1bb02ad377e096815097a702e4331421f843e2f4a6bfc2d700592e9614b82168e031a743804ba397462e9210fc22b043e303a6afc917121a14cc4824d4991ee131c482416582ca043c0cb4d1d8d8611c416b869899ff14ac235802d0226121a64fc32113d9326e098815099331b0c6bf441f8132107a60bc13505fd2eb634b8300974b2e942a18bac97a732c47e98c168f2701843c94bcf81e603d434c4abf957e32c41148c16977f14b476246cd8d6e1b325d5c86d0bd2243a5c0c8e3169b21942f488da965f0c844724b0784063522572ca1304062f9a56cc08d03352b5e23a851295ab1a7c5e74ac1864227aa55fc2270462303a559c5531d7d2ab62e286f495532b4459482a713a92a963b08746953f18847eb8a9f0c42347a54fc2450b32188430b911107c52a6e14682c28807100c36a4a998d3a1a845e94a978a4e162a54ac16f0a2d2a4e12b8e1886db0db48f3489588b611645df4887912a221a547c527151b13bc78f4a8b82ce46ca532c6a714ca1b6a53cc0190a4e29e2544c5310b0d2a1e359915a8d071a9c2a184610d061b6a540c167063129fe32886e494f70c8c5c94a79888e38da53bc45b08c22eaa539d1db062d29c67d38d1694d319b46e845a38d7e1a642d085a294cb377c2504a638d7e41ba4d8c321064e26c252ecafd1ade2bba52bc45b103e1f4c88384fa94a71a8418c815b1de920c634e883085a3056c1684a519bba44c441b4a4b9f16207251fca3f152529265c08b0c85a3132c1684a45874e0f02521c5351be237946b84a419bd210fa51fc32716191f463e88f5a947709e48264a23864e2baa4dac6a31e39246e1938a8892230c9c57948e9903e2cba45cc2d32342427245aca5322e522961908b5e913b14b474946cd861e1b3244bc4f31cb5225619091f8910f221c5674893922215e2447c321171522261908887864e2962442cfb90bb9220e77588819f4e17e243fc06901810fde1e883f6904345dc56347ffa2f245c23f5ca5714450d961b283aa8f770dbc800467f852e3ee2300c5af0beb01540fc4019a35600640b7915f0a421802168c6a11de900662fa830d0cfe006487c82d1144519fe33f801905a21eea1fcc7e9106a0fe23ddd0f922e119fe33f801905a243e48b9467f803243e4168867f070e0e443148019237216bc818921924021b3a33fc67f05a245ba33fc01905a2471490687bb0d221a5433f91f90d964004262836f0fd51eee3dd84c71ac6480a3ddc5350fd61eec1b78835230a19fc8c7919923f11f6623786988fab36843c847bb8fa6441c6f843f98d4e14ec8a342d187f243e416845958622400a28ac53b21fd0b462fa82d1061b13cc7f742d18bea0c340b782d10a621b3c3ec85150b290c3618685f5238a0c9c1908a5d22a2) (q (ReplayFast.packedGroup 6 0x128e032806311fe040c8704397804a1a4405d806900ca33bc35d90970ace3bdc42642eb8642234212fc3cb0c21009636284a3122e02ec12f856905d6319c43683970d8e0cf434d8025066e22f4364881d1a223fdc0ecc6c9104e1fb440e87c1103e1f4c3dc8059120a23dc486887b11fe116447d8d091bde15dc08489b50942127c06a81a506ae10b40ad853d03b207fc82f48bd919222f446088be90a3241c67b4025817615a434780b500d2019c032806300b20094010801b09d60e146698c85184633ec6b683e3013a05e46808c59191a02041ab842d006203140d5806f0e061e3c39788030736081c6dc46c598ce245c1cb886d09961a3c262905d1ada40aa251cc6710da0e5c48b86c5098a132c25146c584be319c42886c509d636242e2c1170b891b1648b825f05d60e5c36383370d8a1c0403380690c5e1772483c06700ca334c1728c8491db18341f24851922e02ec12f856905d6319c436839718ee0cdc34788ed1e2e2142476c68f0a72230636386c50b720cf434d86c910d7116440f881d104e1ee468887c10fda23fc6a38d7b2016127c2bb8579020e0d3c0d3843501aa071c39a839a866f019c03290d084bf245c34880bb066e159412f83190a061b5212fc34904be188430d904a84bf1a4405e8023062e092c12f83488c0b01a40318c210b8e309229ec06700c6304c645806f02fa37da19bc6b905d60e5c48b869b0d2221b405d802123ca44dc0ad86e9066e05e429e86050a5641744768a5311d5181605e86d50c0a1974427d027003114f60348063099a1b2440f88270f721f4c3f68f5b0aee23e421c8d4706de0f0a19bd1e505d6319c4368397122e1a6c34788c11e2e147428f850720ba1b2440f88270f721fb42bb88512056006c05a809d11fe351c083884f07ea0fbc62b42eb98ce21b41cb891705d614f419b86b90a6614c443589070d721a3c78b832910a921ae34d86bd09961b2440f849b0a6606cc298886b0d1e02ec01091e5122a05e447689198a56045c48c49159182147448a48c18d1e4012435c7b9099623fc083886b0d1e230478b884a90d70cf4347806900ce324443582031822332a435c47920923c5c4354f7780ca018c0a743378d720cda29ec9171eee357c298853d18cd3dde43689170a76357c2988c6718ef1a3c63b45c58652216a175c53118ce21b448b868f05d6357c2e2853b18ef0ca478b885a98c721b4032806311ee318c47f45c5922e319c1758d5f0a6214f634785399e2e40aa251d05d1b12125e08b902a85d70e5c48b86b905d60cde47e85e910d10bae35e86b90dae14c4633886d072e1a6c265853d0a6614e424b88c5120e0b3481782eb103a1dd4176833708b240344784337867a0a1c3e084a30dea0d641cd87950efe0cda24bc86d0a660e5c265853118ce1a6c24b86c9103a1dd43e084a318ee0b3417685c5136931de35e88c10d7a1a3c78b83291095125e43685330d7a1ae4298806900ce019422c849718ee416c8068f76a0b701a4032806718ee1af4460820310d54036347851d200b144436a90052195319e63383970d72229c2f4885e98ff116424f4c67872e21b448b88a1099602ec2b488b70a76319c0338069199a0194640883119ce0b94185889898cf21b448b88a1116e14ec05d8569072e132c033806518ce334c63d88a10932132c36388a1116e14ec275900d113d319e34d85c1114e1b0444c8a4b08b21264633889e98d318bc3804c6780ca13ac6424a4b90620b94525902e955b01941728c7e872f245c43683971166228436786b10a7622da1cbc91710da02ec7c690f912064424634905b072e15943708aad0d72247435e88c7059a23d422c869b00ce0194031834718ce33542e186f50f6e23fc081815098cf1a6c05e80b500ce006c0a58c67020e21642908349033e1b546ba82690c4a0b0a633c45911fe1edc63385c30de9416e48b8f8d21f231a435e88c70d722474481910911ea0cf4034806700ca407c6658c770246304465d4c9180ca018c631c103029d3046034806300ce30440a58c6319223fc608381091d1f03340e387779baa01ba1cbcf8d21f2245c481839718d21af446386b9123a23d434d849b155a16ec1668459102a1ddc1764aad8d72247435e901f118d0e5e7c690f918d21af446386b9123a245c48188f508b2442434d886d00ce0e5c3e184a1155a3fc46694aad922e3e3487c8903221221b463486bd118e23d422c869b0d7224741cb87c30942048c24f87e9059a15dc2bc80d51d1e1edc82d8aad00ce31948dac14b068d416e19e806700c6041c08481c70e9621e4383820300de304a747c0d508b20cf4033806308fe23fc08381c70e9621e438382030b2338146094397859a1164421833d00d2019c032806300b21ee447f81070212041443c8203199a304c63d8c95072e048c40a80cd038e16447474c69922e3e3487c890311ea11644369109124a37848064bff851615dc2bc842b01aa069c05988030e9a1c0c0e3817b020e04745ff8e0518d1403603480631fee20d441c87b90fda11fc8dc85769fef1a6c034806700ca1b6c31785dd21a21b126afc86d1abe14ec29a88f898f331e443d4fed80d2019c29d849b0926248443d82031995178608b85e09f1b13ac03480631f193d161c590009bc3249429d8902998f22fc29d88c8922f245c35d80bb09b2) (ReplayFast.packedGroup 6 0x351c47d85770942127c23181a501aa109c6e786f70e0e292c2c841d783b2009401181050212075c43682eb06b2131481786c700ce14ec380862f03fa0cf418982d31e39125e1c5862b1f310bae0ec80250046041408481d7098a02ec2b4886d0296125c29d8c6905d5125e0eb835991920c2c59742eb80ce0194031853b0e020d6463d8c9518260bac632435980d201942e38605193a320463582eb819a208c019908685a31c2403741d9804a008c0828109098a21b4817881d1a221a8405d856900d2019416681d90a7637748d387010c5e07f416882e50b8e3202168c06900ce01946668c7b0b86126437a41fd8a761a84262886b00d2019c27588f10b2e178a0ecc2e1004a008c082810903ae1314363814b09d60c4c436902f103e1ee447b88ff020e216c350833d1fc202ec2b4886d1abe07620ebc4c510da40bc40e8d11103e1ee405d856903ae07f42758c6283af13140eb886d017615a403382d123762322168c06900ce019429d870119ce330c31785c105fe177446241d7817615a40eb88bb10da40bc40e8d11165e07f6033853b05a237720ebc06700ca1712091c59f1de1042645082eb004a008c08288a1107e241443684c5017615a403180590042006c19e812309d6042447588f91af21c04418881f104e1ee43f68ded06de2ffa091c905017615a46af81098d3a131427588eb0a7201a4033806508ae1a4c34b85df02120c2c182410991fa22fc36489b5103e163c3dc890108fe187488d4105820a125c4814105804602ec2b4802510da019c03281050296042436781230b8a231a091c14b020613142f08925094623cc0fe82e511ad0426011886d09e63782082c023017615a44368f7709e61314034806700ca018c02c89251bc2210c45984eb11ea0414084832111c504260fe884300d2019c0318059067a0c2c4638879024604241728c131fe23192084c121059a116483a88f30212075a0fec4590d4e01a4033806500c612845328c0118f632043e184350b8e03343dc8ecf1a8d075e0918e8f1842304c09186a705ca07fc0fe8ddd1fca20d406a8427102a0d646d941059806317c64a8c9d18de00cc08281d68bc313ac47a45c585a60c12251c5790fd21ee464888fe892f13cc01141d789321a9c29d85790fd21f9c3dc8d1103ae351c6ee834f1ce63aea011c0231f4510f663e849b19b9008e01188b70b8a008c482810310da008400d8d4911ee047447f87bf104e241405d8569205e24943678d5f1e2e05760b790a28047040c05d856910da019c03280210036008c0ae811d02f610f429d8feb0d9e44246698c851942033424b8907050e205c7058cdf195a07e412682651056316224bc53b106223cc47a443d8042006c0ae811d02f621b408180bb0ad2009445088eb087a125c25186cb1bc1128e266869d0d92207c29c87b92299125e43680bb0ad2019403186cf207a0c844688851117e0c2c0ab443d90da02ec2b4806900ca018c6af88f90d9e116c81e890319f61204190869d1ae61edc3dc842d1a221fa436f8fd3201505760ae849711410b465568cc282bb0b446af80bb0ad210f40ae86cf0bc1057621e83290d4e21b4265806719a60194642806919f6126452580bb0042045c0bc8c8d035603b46dc87310e7a057221ec6a70d9e21b403388b31146132c2308cd31496226421e8117109110f605d802102f605e47e342d190da02ec2b4806900ce0194233843d0d9e0b4435384a31166132c67d8cd3190a126452588991ada212419b91331135128e3678467004a21b425183291ada2162251c6a700d2019c03284cb19f6334c642849914960ca4033846700ca35b47ea884a85a3119c168443d88ce02ec2b4886d0a760b4629c88a0804b009435a86b10d9e357c3478cf31e2e0b44262806500c6054401286b10d6a1b3c6af82d1098a008400d8c7502390096012884d10da0b4421e84cd004a1a3c36284a31ade233a362c4c51ada4172251c86d05a210f42668321238a227a21ec025072e10f41928858887b0b44348868f01761b1421e84a31dee159a21ec4c508791b1616884c50d1e1aec481843d9ada4422168c02505a20e5c21e86cf0c830c84459453d8d223bda21ec02505a20e5c436806900ce14c421e84a30d621adc35986b5198e23f4482832f09e633c42e08cc88947240c27082ee887b10f4168886d091e378435e80250d7224743478313118e21b4299890b0a6201a42518f172032325a251c06700ca126c80f8c72887b21b429d86b10d6e1acc46484f30a76248403380651fda31e21cbc86d11c61b3c35886b511ca14ec46842d1804a0e5c16885310d1e10f4298886d00d201944698533212e23421cbc32105a214c443680250d1e0e5c45b86bb114214cc451843d9e2e21321cbc53110da01a4032853b212e2282168c86d004a1a6c34680bb00b21b2440f881d104e1f4c68887ed072e123c25182e10d821af42b482d1107a236c472918521fe20c438088df11c218bc14586410c3618441e58d0911a60f7c46685770af210f40d38ed285a30c8434d86c9104e1fb48ba86910d1e212478b831905a2228a231c0e908c61282251c86d0d361b2441387ed0a7a45d41cb881f0f72009434786c51092128c48c889e89471b1c25146c5864214f61cb886d004a1a6c347853d119e13ac6b6884c8a7b1b1c364881f0f72))))) (q (q (q (ReplayFast.packedGroup 6 0xbd4617435f86be3d0286cc0d70f5e434633688b6a16706940a18c26a117316c613508782863102748c42b188909b60f181db04da037c1478e90a0eb06e418e507183b6079c838507383ce07bc838c3b10b65417e74583bb18714176068806ca0b7035c3368442a0930a543068edd07ca0f9c0158507204e092a81ec2f5186940b684f8c2ca0570d9461d50299b7230a280fc07f2051370e1068dc31b6e000c8164331866230da80ccc41201b053461a500b87fe450a802c50d07cd3ff62868d3e8e3316fc75787189f6330e476b83b517f53abe001800f1d5d3c6e03a8bfa9d8704ec7d880f90b95387e70f8c269c2f3dd461847ef845630b2156c27f0cd6035c2138061185630dc0d382ad1e420d3400883570e46385c61e878307da3b0c2f983e4855b1fbc7fe8f1b1856089c6178c37034e19ac06b827f055a093421380610f2e37343f18dcf1d8601fc2f98d5318613ff66158e01867e30da3f7c27f084e1db43b587711b9a1fbc3da8f211d8638041a683570be60fb41f28c3c9fef30ac7f8c1a7186d316e0a08c3494bf09941b044b394be316a256c4ad096636127f6c1e5062d21c66bf887082d314840b44feb88c213e2636cfeb18da0fcc61f4feb87ea0fbc61e4fe598de198a706c0d11c1a22da7eac6470aba0eaa7e9c34f1e413f0e27083aa9f5743c42ea802b07553dde0d2849502513c7e0a383049e3b109c8394811818a2042770c04b02393b4e1f788b70bee1eb43ce83d89d3f014c08e48b787de22da38cc28904521c6273cd0f10ced39ce06884431c2201ba651cde9088130366e2841d181300541cc4223981a08a41118c08981b32941178c0e980f088c1148c0a980b30346518c05181a328c6034c0d845a08bc1118c0c980b089c6024e718c36437432586789ccf31ac2b44501880e14047df4e2d875a16ba451c6930d1e228a715c43b0af5382622c84c9090137de2728f1e9bc30e2c84d48818a46139479d44f987a2220427c47f78d221a542ec45f1806217c453387f70e19328e1148231045e328a6edc17f039131e635c859f18f136ce6d98241241136ce016817723dd364e014824505b63adc18e817707c535ee122906304e6036c04e4d73862a1a626afc25d0df1352611e83169a1310247714cfb819a01ba679c78f0f9133c68c0834899bf38b43024cdd9c5a01ca669c78f0f0933362078ee2999712d44694cc9819618141f88ee0998f06c47d34cad81a23812481d05d12053286228867c993b0a5c0604c979c46176a64ac64f0cf1128e01f84a291ef035c47b4c8d8d820c22645c59f0c25321e45e90950cf1321618a8d0f1aad320607890b698fb023413a4c7b86d214241f54c798ca6176263bc62b0b6131d6733802c98df1aec2b086e698d706e418c4c698d72194c2ed4c6788da3e2a632c5730395318e02d80cf04f202ca489c90b0456244a62fc4650d8604d425f4c578a6a402a624c0e9034a475a623c51b0a4e05e2435c52b10d530961a883d91f860dda610c043227d304e0268d8a89ab34c429184d500a61212608c4611efd2eb6310824506360c5c34a80fd216e185a530c59f21b1297e5d68a5f14c1300e31485b6980303c407a851297ff14ac2454bad83122982597c28704192ab63478bac94df10d48594a6b806e0d441f98ffd14cf03140364a65834e035439145298a5208b41118cb08a5332a41138ca4891b14a42464a61989205f46234a5f8306321a529c047235d242e01a890a94a308c403a4a4b806a01ba512c21b042e0bdc6c249b380620212492c0ed024d24762cc861d12392486076815e923b437470949178a1a3efa48ac1a51d1d244e70482a8921b09f46d7490b845601b2483c5c10dd9241624a84ce92030d5c216839a91fb00c403747778eee0732243cd310a46139c0ac858502a2121c18581bb11f303ec09d438380aa0e0c01648f784fe364c78d4307986e309c6178307186123d60d28e2b024923ce3c6871691e3011c0fc88eb8c5616ba1b6c36d062d237e06a8e7891af078c149821491a70d8c1d548cd9dd20e6c464c011002e3662463c87b0a2e450c2d948c5886e10ac2bb41fd8c3a07f2460c05d00be0bb229fc6390a7e1b6a45ec29704351bf66a386fd205d22ee40e902e914719342ec489b9146298444d8a6d136617a42f58a6714d646641b7838b1b0e297c4218a6e9147228c4d948b7884a1102451c89b14da17a42f58a6714d60e9c35f8597233228f41c78ddb0bbd226e512889b0622464a44fc21103f1226e27986d09133132c528487b8d263eac28b47dd8a92057c39e87dc90d711ac242485b87c2144242cc471097d214602a906e9087132448944f789ee322241fc27b211520f668f861f0c5a357241dc247047a006240ac05b1b751f9e01980eb02fa03340af912500dd1f0e1f790688e6306cc2498fa68e4f10cc74546df884e125474546c586c634fc7a6859f0755181621683570731178e07581a302bd17861f98e9e8b8b15c40d490ba8b8703dc85b459180661c9a29cc1b31ce1128e1a7835988fa0dd2175c0dd080a027400f83e283fb166430941d98c9219e20ebc6490c25042628e9070820b033c036405991762262011c86d017615a401181050212075c45b84c5205e20746888ddd0a761c04145883b104e1fb43e0881f0f721a84033806300b213ac44f845911fe) (ReplayFast.packedGroup 6 0xed46228c41187e30dc142842b0cce03542ba8e9b14c9372605f82151c9230ac46b8c3100fe076c61681a1187637241168c351866053462084951e9630fc06a84271e8230327a5c0bf042a053462084950436174c46b8c3100fe076c61681cf0b7201741dd867318723c141a78041210a1e4413986ef0c423d1c32f81b90dcd372661d80bf042a392461588d7186201fc0ed821b0342311421a8285186a05346e48c4084db09b410882e1023e30ac73c8c33045a30d4616814d0b2e310447883b1077630ec61f866d23ad09b605b80bf1ed2085c10d8c2d045a30d4619830b04da0afa724cbfb017e08bc6168c35213e0bd40f34e0f9c92383a0f3cc2703ce30aa724c0bf042a04c46138c2b201a079a707c0bf042e43c461d821505c216e40d08c410262309c24a81290e7234dc3cc8709073a42141cf80091872109c0398c3f07762fea6e4c495181a03546c2cc3f1a2b0eec541491380fa1bda37fc01118620e84379c5b91ee9079e5fd80cd186e068405f80bb03ce311448986ff045e30b461a81db213e3dbc8ef82f705e20b842dc85cd18761a643798c43037230a47a38db91ee61ce469b8c390f321c241af806f08ea0024409839b187e10b47a546ff9226079c6228bfb019a30dc0d080bf00b63454170880f185a00d445e821511ae01b42dc85d30baa073c61887030e0e361461d828322361d8437f8433187a310c63d85f3047534560f38c4517f603340d08d15185a00d4707806d18521c0c38281b90e5e1e1c6218129024a123c24d8493002a30ec62085d5075e234c1d98c39187a1f0c61f4d1583ce31145fd80cd186e477c61d86f300ea310c38181b90e5e40a2489c1e7188a2fec0668c37034202fc619823110fa0b846e487811db121f65fd8231186e0cfc13e80cd213e30b401a8913049a093c61881e31a2a342c1258c3b0b72183437f8c3c83cf2fec0668c37034202fc8f081e7185206e462186d910fa30cc3348231067220bc170876d213e1c1c4858c2c90fb2fec06681e7185206e4621843723c230dc0d080bf0176016c43e822f185a30d40ed909f0de63dbc17082f705e230ec2e7869901fe0d7c61c8e051ee640c4381487d988610dc43e82e1101e30b46decdbd1b53235c03f8c3090fb30dc62186d9086e18bc06681a11b921e043f18da90b721ba47b7887d1b7a30b219cc0cd067e08c47248338a3bf02fc2ea8f688de703340d080b7017e126c21987931d9a0a2c13e8283187e31146198c310ce6186612d82c283cf47840d08bfb00fa079c61d85bd086a1bcc8fa822f03b630b20f3c11f02b606f403e91e10c5e2fec8ef802b03ce076c0f184ad185a0eac11785d71b7a361421886191879477e07691e1017e2fec8fa842b187e47ec8ef51ff8cd20aba8fdc1a1017e2fec84f82e11ee647e61d68c38a3eb03b403e81a1017e1c728f0c28b186d477e6168035045e383c8eec2e104291866284861918f5476e8068bfa84430a14622827918661d4411050cf84fa30cc0718e22a0cb235c6184e79984e30ac7f8828f05c2085c2dc8e7902a6433c1df83b7187230fc61d834f084e0e6c3ca8d371b7204a4614849b188606e489f4e7981be0a3c61582e1061605341639065188239e41dd83b50ce630e461d8c45069e3ddc69c8f209cf319946158c3f23ae39e461d51d781aa3ddc78e87b50e71474e1728d970ebe1e6424a9084a3a30ed461f51cb86a21f0a8ddc5b9052630c403f828f18660a5c622805d04ee3dac40187e30e8e46ec3348644a37702fc36b86d9188615a42b68c2b23730cfc0e650e9852630c403f828f18660a5c622805d04ee02fc06b842b0cd61c8c38d87830e7a190c32285f70dae1b6461e8c430ad613d42868c291e8e058a859c1b100ba0b9473b8dcf1ba61d64009820e9cef00340078e769d8709dc1478c2f186e07541728dd1841e36ac7db47718cd643a23a8c07f0baa30ec03080c3016e02e43a88bfb01c244fc61f8c2b1866109c3368279049e08b46e882ab0ee21ed48598f1d18811d460e980c3006a08bc03687030e0a3b0c3a88c33049e07ca761c0e3187e3b0c213842b187617546224ec39856030c03f8ec31e830a0c61b4ec380b63fc44014da581be2fec01a80e3187e030c05b80b1084a109c214842b187a30ec6218c45096a234c76185d505c23d0461782091b4a01b2110c0df17f630ac0718c3f018602e41108c2f237646e410b51bb8186037c5fd8c2b034a016c5258707223630da8dcc425084e10a461e8c3b188612b44694221834a08848d7d015186d469e25a8c429a4f10a46935193818630fc070914d94a22fea826c7af0f56371c826513f80c6037c06051339da2170a892c1a704fa200a88dc07f0506373a597cec5165e43fe0a28c349d8b050c7628c3f21fe30da762c141026a01942138425085630ec61e8c4506c6234c36085d500ee3b12597cbfb02b20bd4617822917f604d417080a902b20be41798c3721fe30fc2138c3b00ea0d9438185b9165d43fe61581350262019462090ff0172038c0708c3317f6056419f82f506160c3c617822513da278c2658d1313c943fe09a813100ca0b840548c5b17f6056417a82f905e630bc87f8c3b06ca16e41d68c391c0a08a43818b2f9b6e2cba87fc0a9016210d462280c1052a0a446188c3303aa089410490e19b4a01d27a0c221186a)) (q (ReplayFast.packedGroup 6 0x397c39f87410e0e371c0598743185e397414b8c45085630fc1d68fb09cbb3f9461380290042009c05580c10ece1754622842b23251d9e10e83ab05c2123c7db47438e861e043b3873f0eb2075417290b904120a8472e5075985e41c60558227045230cc835d13f17f5417e1f583e50a3e144a818c021015640a606180c09fcb03dc07c83188baf173c2eb86989fab30fc07180e1229a30ca7b2c027042d397e72f91e11889397e13b80211cbe00a400e802723ce3d9410b8fa18b9a448a7b2c029004200748f38f6181fe0c622a3cbfb0ade3d8461987c30a8e292c03a8c2d04523dbc617454788521f0c381870d0fb61ed4221843f0cca199c1f68c451a82130427a86d70a8d3d865fd856f08521f0c5288e1120b5349e0d48d269e971b0410885da9ba30a2424d85c71ba1204e2158435187e206c61d43398dae30ac0d282e1186602ac03580e5186e433c19c41e383621c1c02e87c3223630c4381878f023e003400a8803050e09f46178c3303c62fec7ba85b90baa204c61d41e383c639e446b4e17836201743e18edd1e961c0c383878f0e5e04a4092848f001a005474d8c451f5630ec2138813223616e470b4f4b8f8601ba76ec1b100ba1f0c0018009000a00d40928c2d0e72371c7b787990b72204c61d85d5188a3a6e215828b1b9d04161128104921b1e6461c85750f863a6c61d8061084e3c741a786650cd60e6c62285b91dba30c461b807f034e0cfc4864e9b8aea1f0c336905b088a10ac1f68c452276180c74b4d158f8610e461e8c6d084a10fa67cc0ab12270a4489f47a9850a3e82140c41d0731079e055827704fe44fc61941a19b3e3eca055c7a9187e1f0c0f38c2f015610a462181a117f608a474d41a1922630ec68a81e7185e1ea461f80ab0852310c61b81bb184e0b9461581b91e8e244c61d8425187a0d8c2158c450f8615d475d88f50e723d843da8665088a0fb489d8fd51a8102ae61b87a9187e1f0c1408cf917f602ac61581e7185e017c0d0828701661d347a58c270376310c2b98d270cca07347b0c0b7017e0cf419f82c718653d2e0f38c2f00be1ea461f87c3015606841438dcf0eb20b9410780130ded02ae3d48c3f0f86244c61d81e7185e01f40558c29036e06e46138c37188642cc2498d15876e310267cc7a9187e34543e1c0d518550a062dc891318761ea461f81e7185e02fc68a8bfb18560ec41db8c39188216fc2ba8c4519f2244c61d87a9187e079c617805f03420a04469848f1e9602cc40187e10f5610fc1f68d4109ea15742a48c4285031ea461f81e7185e017c0d080bf187a31b41a8843f0f5e1eb43d587890f3a200c3e183d9050209ec61685f3186230cc0ee825b0495345668a8f4b83ce397e7b08c2e9a2b079c61782291e96000c68a4cf980fe02046188c3d11a618347f2491383ce30bc61b82870f5230fc61580d512262fec2138cf904521bb267cc1e70b8230ba489c7a9187e109c4898c27036e30a403e81a103ce30bc02f8c2b01aa30dc14380b30fc2373c6e681bb188602fc69386651cbe31042488cf9073e3d9436b85b90cc23112489c7a9187e109c0f38c2f034230ac06a90290936310c0dc8c3718523d1c14382e51225397e1de8e5f187140a63d48c3f1856109c06a8ecd17f6406461587a9187e068406a857520d63dce6e3874b11be0c940e647a98f522fec615903118823dcc39c905f184e40a4835c1e7185e383c7bb505f8f52316c5fd50318f52476a7b9c7990f522fec0f38c2f077e0ed41dd8c41187630e42e09085092212547b98c42a0530ed461d4f738376309a3d4c7a91d2b033461547a98f52079c617822903423a5461d85c1119a3d861438c369d2b3a5461e80810f523d2e0f38c2f04523a6c62180750e0e3d8461b4e9583ce30bc1148e9b0f5206841d68c39006e1c646228d15050230c43068e949a2b079c617805f034236ec03e8c29036e345238cc22905121c6274ad13b1a7e10040ba90a48f53079c61782291d2a31140548e9b188610cc61d87a91e831c0c03a4e9b83ce30bc0d081bb235e309a74ac0a90162079c61781a1086e310c0dd8d159c3e30da3d4cdb70e7602c40f38c2f0f5216e46df820b041a30c40098d151c93309c707c2e5186d34560d081b7037630a4621842f187a0d8c3068e9507d51ea63b080a903ce30bc0d08c370f52310c0dd9015184d1ea605480b103ce30bc0d08531085e30f41b188d31c3e06dc3d4906b0be630c40ea823a84db034c615421b84fe47fa0f3c1e704da2fec81e821a84db34540f38c2b019a016c0dd8c43186e09b40d080b7017e01b4381870b0e0e1d843b78e0f042a235c0e781db186230b4729911b217230cc21b8429049a0b0c6228673187d383e81e81e69a2b079c05f80bb006a00dc6168c3903b6085c10a86c105f604dc1af41e783ce403468a4dc98852205268ac21b185609b40a9830b186e34548388e0f188a39e46198669067e27ac1da867a9a2b3104613821b05c230ac1368c3b092a3ddc39c87991a2a310c25d84330ae2417c2c48a009a2b086c18fc1b91f8d086e05f821511ae079483a826d11ae02fc10a81e520e230ec18f8c270436427c61a814d188212546158c43212e15c45008d150b110c7e0db831e84db09b46138c5b1c9109b66e4826d1c91372646b8c3100fe02fc10d805d1c9230ac6e485d5076e) (ReplayFast.packedGroup 6 0x3f9461383d3186e3f94613848f043a30bc72f80e705ca0f6c62283a10ded0f6e1ed8fe5184e397c07386f7024a30ec10e8c2f0b8e18bc29c8c4302c630a40148021015601fc0408583186230f428683eb01823dec307912687b7087461785391886058c6148125187600a405583db00fe02046188c3d052a14341f58c450ad6183c2e391270b050f6e7f28545184d0876615821d0a72310c1498c31052e311403f8e5f051e30cc1368fe5184e017461b81b10e461e8416888030e8e039c055833f1b8a06c4247871f0ac90b460b18c29024a30ec27a850d07b630f210ec21d024a30ec7f28c2701ce009c7b285b9073e1e5469b821505c23ebc61b421d85a240c40b18c2901fe03f47f28c271cbe039c01385cf17f630ac0d286c5188a3e841d0821d05c21bda362c12518763f9401382151cf20ab461945cf9fca309c24782d12062397c07380270b9e0f4c38e45cf8a72310c0b18c29005202ac0408003187a01bc28683e30e1a15941f687b50ada10fa168c539188640c40b18c29024a30ec7f28c271cbe039c0108027015630fc61580c1034a03845fd82d1091e125462085810aca143461e80810e3914e661b81251876039c7f28c270b9e14e439c87991b8e1b1461781b30936017472f87211ba6446c37f472184da30cc14790308b9f1b1461785cf186609b41708fe5184e06cc092853102c630a407f80270432085481a91ba8d8b3f946138e0f0e4230cc0928c3b0e8631142e386c51fca309c0d9849b1cbe039c8188e771ba51b160928c3b1fca309c073828d186230dc17286c50a711d0e3908c331fca309c0d981251876126c72f80e7052240c46e283a182c630a401483a08e4330ac0928c3b1fca309c0738c3705ca14e47278ed8874301fc0408c31187a18340bb83ea860f3ba446483a082c730dc3908c33060e30bc7f28c2705ca058a390c77d188a0c1c6178fe5184e06ac03e81251876397c073802101560a4481880c101c630fc2138e0f0ded058e0b1826d060e30bc390812518763f9461380210156109c0608c3f01c22fec40b8c2a82c709b43be8c45060e30bc7f2815b228e309c0d581251876397c073802901560a5461b8c3105ca1d0c3908163086610b421384f5188630f461f83eb0cae15ac2b384711bb11df61838c2f1fca309c3be8c3304da1e023bec90d024a30ec1838c2f0b8e3f9461381ab01ce02ac1468c31186e075476182e51ba2123c24a882d0efa310c62087570f861cf461f905302c5243601080ab20523f946138307185e1e06707877d824a1df461d4307804e0c1c3c0826d20c230ca3c0c15b060e1e040138d430e411f8e2c085648f03049461d8fe5184e008401380ab086a10cc2138c45188630fc14b8e13043a030416b80e102022fec23a847106723dea3bec4350e433f94613807d035615160738e5f0ded0c1e61b815b024a30ec7f28c27004202ac18382972062151421380c1187e3f5407180e118561c0c619872f1b720b8443e45459fca04940ad8307052e40c42e68c27035601f461d805d1cbe039c014801d0042009c055872101661e0469b85450a723edc621848f06761b5c2b584751dea0852183d1470fee17643498100824b04947f28c27060e383c6174307824a0b840138de711ae30cc618826d060e30da3b3ce23185d1d967f28c270156038c61b8e2305ca30ba1e9c1b1186d0b467f28c271cbe039c09382d11b8904960928d370e121df45fd8765185e0f4c61985d784da29421e9c02701560f4c14785d68ecb1df45fd81251a6e1c2439b8d9f1cbe1d9c3b28c3301520f4a3bec1250e721ed41da83b1076e30ac61f8c39188215d468a890d18660f4c67c8e908ecb397c114876500d91d9e11281050ecb001c1044125986e3f9461380e7036204923aec2291b850f4e7f28c2701ce0f4c148828f051a31146178c37186216fc7d98d9f0e6e3aea362cdab1f650f4e7f28c271cbe039c01080ab018244fc0618bfb1856069409286f705a334dc00182d0860f01fc7f28c271cbe039c01380ab03620c1c61983d3185e0a3c2e786f70baf204c62285d5042d173e1478545804e47721e9cfe5184e0b940ea8307186606c403f805d1cbe039c01483d30eca1df46e7823b067618fc622829119f22fec838875c860f3f9461381b101ce00a41838c2f05ca0f4c3be86c4860f0c1c61480fd01fe175c2a28c3d00fe00a401383ab1df2123c21885cf188a0b847aa4545860e30a407f80fd0052009c2a28c2f0bae0eac2478d430b9f3f9461380e71f5e1cdc3c086c48a8b0c1c6148fe5184e06c403f805d1cbe039c01481d505ca0f4c3b2877d1b9e08ec11a8335067617cc1508ffd1b2e310c3ad85451a6e3eba1e9cdc70eb204ac7318fb2860f3f9461381b10466039c72e816309ea173c61783d3187a34fc2f98227060d0f4e0738fe5184e06c472e81631cbe01fc27a85cf185e0b940ea80290ece0eac2478dd31f6e0f4c6f147678b723ecc3ad877f0d8b3b6461545cf80fe397c7f28c2703620174119815b0d8a02cc69b8f6b0fc600a40138767188a3be42dc85cf1e9a30f433485f70c853be67f28c270362397c0738029004e0eac2478dd31a870b8410c4767852e17543b346c59fca00a401386c51eaa175416b8ef907551b1662284370862310c61e86c51e9a1a546a14e5d9fca309c0d8807f00ba))) (q (q (ReplayFast.packedGroup 6 0x16e402f8c3b03a2311403180a50172037c0708c33187e109c1428c2f0ba6099c1168c2d186a011c84f81db05e200b47d0835f069a0da461c839b187a373486c426781be30cc0708c3f0cda017c61d842718560aac613872120b6099c3d942ab843a038461f80df1866030c2dc805f187630ac15582af84fa30da155c1a5084e0184155878f100600441cd42ab8cda1dac1a082ae850b017c61d80e1187e109c06f8c33018602e410e85b9185641c413d82ab0e85087602f8c3b1856087461785c1050a02e406180df01c241c46198c3f0e8609ec21382ab8e4240444664285843a0744622806301560a141448d3318650a26617806301560304113805f187617040e88c4518560a546188c371b7e34f4417428580be30ec10e8c2f0b8207446228c2b00c602ac11a8c330cda089c61f83bb018230e414a8c31186e403419f8c4113ce474c19a8342846b07446228063015634ca10ec1d1188a30ac03180ab052e3dd47b48ff1186230b4060807f00be30ec03080c301be03846198c3f04f2093c116842714d1083e8d38c2683cf00b41ad8363187222dc61e405f80f207446228cf9186630ac03180ab018209dc14b8295185e30c461b822703aa017c2dc820b0eb21db4417866d23a1017e61581d1188a30dc0d38295186201fc67c8c33052e30bc113805f04ee09b41da8c3f0cda20bc3b6876b0eb2200c6cb842508520b9461e8c431996309a0e8c063014a07442dc85bf0b7a30bc61d8f7518620ed461f87c30856199c0f38c2d008e076c016834d06b60d8c61c8ed31879079e0e885bd187616fc61785b903ce02e4839821683cf07442dc85bd18760ed461f866708561f0c2df8c2f1eea30c41428c2b01560edc620857508861ecc3b78e23186608b412782aa83a3079c61f81d1187610d41dd8c39069e0e6c3cb8d9f041e30bc144821d18b6392210ec0e100c602ac1068fb3044e30c47148c32841f083c2c181d1187610d40f38c3f077630e41a7839b0f3203840308c2b01563dd461882851fe21c8c1368e231865083e0e88c3b086a079c61f83bb18720d3c1cd8dcd00c218bc6158063014a02ac2ee820f008e076c01685a10bb20bf43608c27101e235c0d28c33186230dc136911a841f36140f3d019041e160c0e88c3b0cce1f0c21a806118563c743d787b51b9a0e6c1cf8357091e125461e8c270e6e079c391420f83a230ec1568c3301be18bc0558e230bb9074603180a503a2083c6198227045a30bc616804703b600b41ad836711e1083e0f38c2b00c602ac06f8e291c4630c4617807f03aa316c61b805f184e069c1da82e5187e083c3e187591d35074605581d1185e087461980df1c4508766158c37034e0cfc1da8c3f085619a414c862f187e19ec43b887311ed07466158ff103ce30ac11a8c3304da19a410e805f00c602943b6876b0eb23b9c10581d1187a073c6168363008e00b211ac1e700c602ac06f8e29186230dc11a82e521150cd60a08c26846b36fc3ad877f066a0cec19e8dbf0eae1d8c0ea8235047609342f9863f0bee0b0480f8c3d0f8644ec2248c3e8ecb3b1409d474384f6109c2e0905b0f5e37343ac8e848e3b109c0d284950e3a00446064737985602ac0d481a3188630a4899850d0ac91c866158575210d1c760d284950501175e2138e44895b02ac38e8c330e420eac24784b5095a309c2eb87030e5e086417083d302511c863e1802b069a0d6c1b18c39187a10947ba8ba5186231143358ed28e3f02ac38ece230dff42540718c3f0def30d4362c2e105ea309c70b8c368c1302e47b48c2d0e161dbc61b86c5184e0bd430446c58e0630dc05c8f69185a1c2c3b7872f0362182417082f705e204a42478495205518266858c311ca630aa2e7c03519f630aa2a2c22504da385229ccc270362387a1edc5990b690e8674a8bfa867306a47b14307875a30e401b80690156030440d80c3186601b461586690e16099e3b7821d905e30da0d0c571237104ae0928c43086630ec1d98d6a824b30ac5fd8125025630cc3398c3700d230ec2168c3d015202c40338c2f017a02d41728e0b185a0b0c13386d51a4a100422a4125815604940b1c2911c2504ae033812a824b30ac5fd8c3302c602a405780ab018204946178c37067e08741708339034215b447a81cd000a0b463a5870719f506861708c2b17f6058c05780ab0ad2159c0d0848f09ea3d1c6148dff025108765fd816310f90686055856920ce30f42168c3b0baa12b410b4163852e04ae6178125902e30da052c029024a30ec0b18c2901fa03fc0528435086610b42138c45188630f461f850d07d60f8c30486990dc2111c83340a5985602940958c45074240c41688fe5184e397c0738eee825714e462180a520620b440b18c29024a30ec7f28c27004202ac0958c331c8630fc6158ecd20d504ae0928c3b043a30bc2e380a520620b447f28c271cbe089c1e98306814b0b4410e8c2f024a30ec7f28c271cbe02942a283db18890296168821d185e049461d8fe5184e039c05287c304da30fc619876505220a340958c4518621cdc2e381a08a8b0b4410e8c2f1fca309c72f80e7052a30dc61881b105ca38ba1edc5c7216630da168c21d185e14e4621812518763f9461380ab091e125462083db0f8609b48188c3f186616043b28291051a15946228c310b8e3ecc80b82d087b7) (ReplayFast.packedGroup 6 0xbc05c8214801f01c46138c370362017c5fd805b005e030c6dd80a5186e01c4613802f017201fc001800f186207fc61681dd0416081c3818db70412427c617420985ca0822105c02f0172017c5fd8225042a30ba103c02f0186017c0368bfa83ff02940388c27186e017c5fd822b03fe30bc172886283ff36a4052cc3703aa30bc052800d00060b840388c27036200bc061805f17f63dc403740a585c201c461381b1005e030c02f8bfb00b6200c381820703fe02941468c32840f00bc061805f17f6016c61f80e318563b5461940a580e2309c0d8805f17f600bc06180b5014a07fc6198c3505e20bdc1008c2d006a08ac40a420183b60d7a0ffc05f0dee2fea0eac071184e30dc0d8802f0186017c5fd81a184524052038c071026a06820e8c5730a9906860d08071005e017c5fd81d1185e1bfc35f81d483a300bc0d08c2b00e2082c61d84b5188606a40718c3f085212ac620857500be2fec83d81d10186016c10083a7141e2d142c181ff1005080601781a11856038c61f8071041630ec2558c410aea12d483d8c4303a2123c061805f17f6016c2dc8547187a0ce4100820713b1082e0e8878f005e06840718c3f00e2123c21385c1073d07560e8878f005e0684038848f0172017c5fd86ff101e16e46168fb91bce12c40e78c3b1b4a0e7a0e8c071005e017c5fd81a103a230bc37f86bf0e06030c05a80a50b9e38146168c39101e076c17d835e83a31c0c02f8bfb045200bc06181d08343017c5fd8c33034230bc2a2874b00e2075461d84b5188612ac6208c33005e030c61581a90ae238040e641d598660684617827b00be2fec1128071091e0754381878f1b6e170410580170739075602f8bfb186609b40d0c071005e02e409a81a1187612c425b8fb8834301c409a8c33005e030c05c805f17f60684381890b2059068603881351866123c01780c30172017c5fd878f186a051484f80e50c0a31046168c3d0456242c30485b9073e421421a8c39188a402c3a8860d186101c661b807118760294055813b165e0b840d08c2f0b8200bc061805f17f60a1c61581a70eb9068605280ab207a04ea038d0ff014a02ac09d8b2f05c200bc061805f17f601c461f80e31856056461982f505f20bcc6178c3706ca089413d81a70b72370a038c0a5015604ec59782e1005e030c02f8bfb00e230cc61581590d8a0be41798c2f186e0d9414381a70b721d72082c4cb099a2d6a038c05f087200bc14c80e4805f093c01783d3184d00be10781a1187e04140388c3b00d207540178c2f04f6017c5fd8225014a02ac09d82e1050a1c0c6db8d970412083461880070b72234c73280c1187a30e414a821d18890a1602f8bfb03aa00bc136cc2f044a09b403a420f986e093c0388c3b036206d4107424f850a30c40828071187601a40ea802f185e09ec02f8bfb044a09b402d80ab049e373c0608295188a0a4c2dc8eae852700bc61785bf0b050a1608281d5005e30bc13d805f17f609b402d807f1b9e093e02f8bfb03aa00bc2a28c2e843700dc82e41a1820a01c461d806903aa00bc617827b00be2fec136805b015606840608295186201fc7fb8dcf0e0e3b5c8fc41a1988a04140ea802f185e09ec02f8bfb044a09b42a287190eda201433485bf04360cc4322410583aa00bc617827b00be2fec112826d020a14e461b4105815e01c461d805f17f607540178c2f04da02940558b2f027612ac25a8c411886151461b874b034230aa038c0a50156093c0578071020a123c597813a849f00bc61785c100be2fec0ea822504f609b4376410580e2019405580c103aa00bc617827b00be2fec112826d14de311414a85c1186236fc3af8db70f321c0c1ce8009020901c61278c3f03aa00bc617827b00be2fec112826d184e01c42dc8285188a1bb42198124850b017c5fd81d5005e30bc13d822504da29ba038c1d5005e30bc13d805f17f60894136805b050a31142e384350b0601c2142cc27049e30fc0ea802f185e017c5fd82250b82160c41f8df3024b0494621424f83aa00bc617827b00be2fec112826d084e241a0f3c50302f100be1428297188a07541558c3f0cd610ac1498c3100fe30dc13b806704da017c5fd80a50156093c61681db05fa0ab461d802f188612b42dc83a7042604ec61381b121d100be02f8bfb00b602940da8dc9100600bc3d581e685fb017c5fd823103a90aae14281d500be2fec1188297188a19a41498c31186e09b402f8bfb05563d0403f826d00be2fec02d912518550aae14b8c45186e017c5fd843518760eb461c8ed70e161dbc4178c2a849f00d4115824f03a6386c036428d9dae30e2144c3ed07b10a1603380ab018107560ea8c3284cf00dc7064235851a186210ec43918da38341a8905d0c621c0c3cd83d883ab017c5fd821d0b72075410e80ab0b7e17046228c3b044f0a4443f421d843a017c5fd8067185e08a40328e95186e0a1c29c421d80be2fec055821d04521d9a10ec05f17f602ac10e8c2f1c5230c41d090e11b7d08760558e2283ab1c7c61741d19e36017e133805f046a30ca02fc267043a16e402f8c3b03a231146158063014a02ac1368285187e0eec0608c3904ee0a5c14a834f185e30c461b900d044e01fc0ea8dbf034e31046cc875f23a61e64613839d091e1d92142c26703a2311403180ab0cda32741444267843a)) (q (ReplayFast.packedGroup 6 0x190e26284fb1626131c577849f159a360c3478d6d0d89127e87c8b25093e1c7a04bc62d062a025c8f34639842e3dbc2ce85b0857b0af4250c6231941127e27d8efd0ce1118e29d853515fa0816584833d1eb225fa0e2c6b3217e3f2480e8297213d07065778afd08b21a8427d8b13099a22ac4578acd0d9223ec40f881d104e070c0e281c10f721dd43e087ed1c12351c250849f08c615dc01f834f0216109c392878f0e5e1bac40185d7104608141678fd08a2b01e404680e4870b14c4593869d03c508761e48e65078d078e27d821d091e158c5898b27115622bc0f18b23070a2c942658899205e1c0440e88270c7218d431d87c10fda190c2758aef08b2210c47d85150aed190e27d8b13099640bc41387ed0aee13ec58984cb205e20743e087010c7618d431c8899115622bc21d8adf1e7a2bbc22c884311f6145624f8a650f32175a1c2c38521f22b321c2c1e3164613ec10e848f0ac62c4c19e8515106a20e43dc87ed0c8610ec1c28ade8a2b2c9c27d8b130a2a377458d9115061e3e221c2c33d09f62c4c1c28aef098e23fc8ba810312ca247c3f5464389f6123c2b18b13070a2bbc2638576870b0e144bf41e389f60874247856316262c9c45588af03c643b459284cb113240bc3808643103e2074413828b12ca1ee43e087ed070a2bbc22c884311f638242bb88c50942069c074803f01aa1ccc059438588ce24620f1c4fb043a123c2b18b270d1e1a44346838515de1bcc592848f09f643e4566832503c51bce3dd884283c7078c4b2464389f62c4c8178701104e18bc3f686f71ad215da1c2c4fb091e158c28e868f09d63ce41c2837d07ca145c0dc8568843b2bf410e8d63164a190c27d8b13099a2bbc6b18b2513a246cc2f48b1a8c871cdc10e866515fa2b3427d8b13164e22ac4578d790e0220c4413828b222a1fb42bc8577118a0b4c532903f0f060c5c37986428e6f087427d8b13164e19c448782af0c5e10e47f147239eea0c5a390c2d3062e3dd481f421d95fa358c5928373043919362cb8fc9214e176227dc4fb164a19345438b1a8c9b193459185e713a113ee326871e85bb116c6b384fb02060b7238cc71916491c7e59187198bd6274237fcd79164d1936277844d0c9a162237bc627229d1bb629191768c9b113431186770dda2c94298862f0dee162c26286ff0dda193459246f78c5e1bb459285230a4e2bbc37b8afd09921c64326c64d23191c6659285310dff1c0459346f78c4622b42ab867d1ab225fa376c4ed0dda3fbc59346ed9cb6188c36b8d251bf91b1619289648ce328c4195801912c919a63348bef0c7a2fd2334c6330c6a2fb2325cbf317f218c45fb46478b3219161c390008c7f0a54330461981723e8433046099dca42022fec8d7062d17de1e88a710bf117563e987e9031615e22e9c61f1a3d0f6e30e83da852704d46c682931afe43d22e7c55b0dcd168660b877b1749164621384408b0700f41ba88f3010d153609683088a8f358c1894545884e3b3229cc1a5039113f633886d485ab1a5416b82d51f22400225bcc6f1e3112c61c38c028847108c28f83eb083502a626787c90f9a1e3c3a58399015e02a40e444ad886615c4248839919e6133a20fc6b90dcd0b4616885c487bf237c6d18e6c87b303ac2c843d38336012c0cc43a180a201340ce436981e205e21b3c04b01390d7e2708e3c86831924760433b8a6a224a19cc6171f8209ca19ac03d018e05fc7a9815e8663215c2d943078c42091413942fd988e1b5217dc61b1e26015474b42f5980e30541178ca685e7192437242f185a60c0a162c64702450abe3138f0e855b192c06042ab8b2e17f2149c051008e0552146c3a71f910a16291858a84f72aac54e843b14d909b620283e6849f2f9429a8bf084570ae41a2422187a23c0427e421d96361794591420180ce0802107c62b0b690836346868f1a99082e394810c84134234463419782d60c741308196840f18741248f911d2d07fe0768e6883c7399c78b41d58c42091430b41a187be3a62095c62d083d049634a868d060102c60128f06815710a40da8802814b036c026809f1a3e372a038c2910ce60b12036c0d51d49017e14781db1ede0b0c2fa9198805f013c837400f80be0b840ea8c2f00e2309c007802f00da203c616822120c901b60528c3280bf003c0928c37005e038c61f81d5185e02ac0388c2700be2fec00780b1015a030c1458edd188a01b438181e3201d02ae01780b920ea003c02f8bfb015630dc13e90cf186630fc37b81fe824b0abc61940a5855e003e00781a11866017c5fd8225014a30ba007c00f00be068401780e5024a30ec0388c2701722fec183812b188902960d08c33001e017c5fd80a50fdd068600780af00e2309c01780c30172017c5fd80e3187e06846178c3720e240520d0c1251876017c5fd84290856310c62285d5095904960388c2700be109c21a8433187e049462240a583b600bc05c805f17f6085c05282311865029601780b90156038c4098c3f188a109c2ea8c3a801f01c4613802f0186017c5fd8c370362003c0d08c2e801f01c4613805f17f6003c6198c2b014a203c6168dbd03ff017c5fd880f045e30b2007c0a500be2fec007822b044a082c61681db185d003e01780c300be2fec0388c27186e06c40079015185d003e052805f17f6003c01a8c2d03b6) (q (ReplayFast.packedGroup 6 0x1902271c6b509c617a445346b580b21b047e5405980b20e5c7c68ff480b3016443283971fe60a9c7ed443d8c563cca114c02500d2019401184e11fd2425a02cc8651fba1ad402c84dd017a02d4034806700ca0b1c18984f3087a2a1c1148fcd040631c424a8cb28453019c0318c19045232d221ec06900ca21b436784c708791ad6677884d00d2019484b85310d6a456c36748af9b4e0fe2432c4dd00d2018c18984f321da0f1c22680248dfb132437e484d86261376426839709ba3fd2426c06500c613ac0ab44dd89ba138c459884d10da13bc34e484d909a138c450806500c613840ab484d88b21334817881f0f723244240477f8352072234ec06500c6055a271c321072d137669684e32006008a1cbc3970d3a238426e88e51fbe231c5c043978efe238c1cb90ec8eff1a7447084dd11ca3f7c5a6469d8d3a238c26e830d11c91a762f288db09ba239435c8fca89db13246a344dd8efe137427688c509c22342276c6d700461b5c034806505de406c7f488af072d13763bf84ed11a2136c26e44ed89de21343bf84ed11c61a74364881f0f7201a403183c506de0e2c6a388ce89db199436b80bd00d2019c54384ed11b6198431a8cfd0b823352426c77f098a13744688865109913760348065203622bc26e88e2915f40dc2f288da90cb1314032806310ca239c47184c9119e045c0a84865891e1b5c05d856b115e238c3bf8a8711b6179c43248af89923e3c467477f91c21b5c45788d10efe1384058477f80c6113426d877e915f22bc47048c7889a018c276877e918b1b5c2478022915f1b5c45748bf8a4637da457c48f004622b622684ef1ff122ae4a88329146519fe35086a3117d177e34a86910d2e177c33f87f691330e1c8ea48938d961a342d944e98d1a1a3c2748d4c90ff16740ed85b0896f12dc76047c1a4021f04582487d8a36148c23b428186522512008cc0d00220a0243bc5091f15203e36184bf20361a5c43b45cd8b9a203a150c2a1054e2aaa3aec6a10eb9022621283f1087e37a4044446b88d6122a43bc7d918e91d6e23e84ac89131d6c244437988fa00fc1bc487382f642da431c69908e711d4239484f86be11bc88f447388e600b241fc4cd13f517362e681db1073165c47845cd8b9a203e0ed8f75008e203c0fc4831867e3702411caff10862caa40bcb6506422bc22e6c04703b6018c41183b120f2173440b80631046011c1bf8d7f063120b626484cd1401208e0ed8215052e235c1d887f7062d0a9650d89bf054a27b240dc35d070e07f41f2481786fe3e4407f8ef4902703d479f480f808e018c90480290b3618ac37847f981ea420220ac4151dc50b6649f8245062e0b6416d880f03aa188442687f910a216ba407d1bd127d20162f589288ff3418c18383db01b63422143c95906420a1a121c6210b4e090c30947ef848a39323f3c17708ea040206bc0d721a11f0e24983f88f832c642a18af88ee310ac3b846699a720fe203fc07f04f2373a325c6690c951eee745803719b91e06315878120423e423d9c6910d2a176a3d0c3870af1083e2cb820e8f330c4c0a947818f0216ba3cbc9c715e2179c57647838052007c08e478190ae07dc2db46f1a0421bc23bdc77b0e951dfe03483c68efb35047c584be8ef7371c1fc476d88ca1fe23b5c69505ae1bc2143c32912e90a0e1438283195d1d9e0128fe68ecb0ee41d6901a8ebf34046818c5918460fc4408475d8d461a745a0475b8222046401644638346118a1afc6bf06bd1d660d187e68eaf00dc168471d81aa1c723a8c0d51e391d0e35391608e6f01fc6314733819e2942393c42d200d1c7e2138e8a8e3309748f9407181c601c2379c59f18d11b1606288fc8ce300c4533464389b2317a2fdc4910e4d178e0be85e283af186c0eb44bd8d8e12f22bcc61d1d2d135623284d48ab7037466644fb80c6463a25ec69d15a912e628691d8893f01446bb4463818e376a1fcc1ab1249029613280a487d709444d941e7837203c40c881e6870b14341f541e3852a183478541c38d1e42220e0c3f9164607040f18b251b0e46320e0c1e3164a13ec589849f159a2c9c1c2846303c62c9424f8acd09f62c4c0e084cb099a2bf45778d6f0d89070659381c109f62c4c2bc81e31a9e2c920e0c49f159a13ec58981c312ca07048e28aee840b13ac79d41c1840a2bf41fc8b23093e2b3427d8b13038625940f18b2508f2070429985fb161108161fc8b23040a19c425c8b1b0c86209c3f684fb1626127c56681c312ca35bc57786f30f72188c27092270a6215842ad8577161210e46f68f091bf20dbc89f83c8840b19c425c8b1b0c86207468884fb1626127c56681c312ca35bc57786f30f720fe459181e3164a2c9c1c284e10dfe12f455c91151ae2081237fc4570d261eec23f44b989f62c4c24f8acd038625946b78aef0de61ee433883f91646078c5928d8723321afc1c2836f074e138423f845709711bce33883f91646078c592881f0c862c6c6c386fe8ce3127c56684fb1626070c4b281e3164a132c2668a5c8c87078c592869f0d910fe638c81e3861a1bcc44b8b1b164e1a9432184fb162614ec0f183f91646196c31a84f31a0d0fe627d8b13093e25fc33886430c4e3f5c1fc8eb316121ee43e98aef1a8e37bc1b7815b22be400237bc521109d0ba63bc82e88c87190c379cd6315f9) (ReplayFast.packedGroup 6 0x44d44c5422b8c463e641c78a3d05aa0c2c15e822b11de07e4098887f1919084e8d9884f147a188c7cc838f0b2e1b0416a84c5075e0ee47e490790422084c31785d510c607e40968563055e3cfc22b80ff0e0206f428a470186de1c04487832115ea1bf458147019af21c0440f88411745243e4c2832915a5243604d8dcb21bd242e1c3857908924474484c6231bf90536322868d070e112425882d5029a0f242e688e0829b19142cd84b1223a1384484869d029a0eac86b490989c219142ce859b089244741c3812d028600b486b804d11a6106a483c9cf12070ca449b48ff817223ee8a58270829f17340a748f58c461a5447a4489a26216bc349859d09111a7634a869c91ef16dc2d8839310a9077e34a81de91eb16741848ba51ede19e234ec68d0605077e0ef85b086fb0df434e48f38c4e144433e48f1899a27e2321c643075a426a2d0c30b0b41139e273828491df0bf464a80c091cf02dc2b448e58b9a0f0a471c4510181222e44588348a2b0304288851491c338e418048db8d823cbc1e383a50d820c242e5812d08ed228e4fa84cb13ed213e1d3813509c222b4894835f203611c423688a32222159c108884f00ee326c1e281151d3d23461d285cb01f621f2467cfab191923364eb832113dd2326369857f0ced231e36986788917127c24548b39fc22f62448d17f112122c616991191f8d203e09c880e915b04d41af83a70d2644a48888557042603041768079230d2246277889105da162a32ac2d722a1044e29384ef152e2244176401b8226006a2d1c6c10cbe176a237c46f0b45026604c852d0335062e296818a8683195406042f385e61b9c7ec81b91dfa1502032c6490c360d041798e4b0d221a34032831891430d040ec48918ab2161243cc6490ced173e35d85ce90eb197437248718da609d2437c3492156066c436c167108921ae435886d07e20fbc627486d99c20fd4628486b98a633ac1f98ce290cb156443248699a1e05e416d8d568aa322a454b8559066d008e2a8802288d7006449f401b803611aa433c01b215d203e00d880e90c7006c4314473803611ca244c01b0911213e00d884e893f006c24f478180361e02378c01b0de11dae00d876a8527006c14940978036025a103c01b040d0cc600d833085ab006c16a45a38036168a432c01b1ab50ab600d82ac896f006c25b402f803600ba428c01b10a1058e00d816290c3006c699485f803621c242ec01b19e1216e00d8db290af006c77a48558036215a429c01b21e5213600d891c8707006c1c1484b803621aa424c01b24110db600d836c908b006c8c047d180363c623dbc01b23d51d9e00d8a628ddb006c83746e380363e7a34ec01b19fd19fe00d8d7e8c4b006c89546158036479a308c01b23dd175600d8f908af7006c71445118036389a26cc01b1dd90d2e00d8e42866f006c70942fd80363562177c01b1a69030600d80c085db006c689402d803600b2114c01b178d079e122805883b3192477882450d2a1a3430a831d09721b8a0ebc4f11fdd06760348ef0831702645df819d079646b20c2c533030a359c48487b703021f420c2c1850baa3d6a02cc61500b2075a0aec61b0c92184434682f2817b1ae481140bb848a467c0ea40b582ba2a52058c01b08e6216c01640698036395a033c6530245019625c861080c7195c37240598b4a0f8a012c61b03b1008e373868f083e1ba489b91e502ee05d428d851105fa432c31290488037016400d8311112100861a783748037006c43c80250042006c02c806900c61a7418583c71f1a10e4426802310da22b42938f2520950096012801b00b201a403183c309de13ac270836f066e19fc033881f0f72219c4328868804b016421c84c509de1384114886d004a0cdc33f80b48043006c02c8065087221e401084c501620c2c43084ef04521a8c4368025016b23746a8402188720084376857f10be0c9c792885c8043016443683370042008e034806310c2219c1e286a3099a0dbc3648d51103e14c43dc82ef1a8e21a2010c023004a0084450885f022e02d2058c34b00b1019600d885f00ca006c02c806900c602c41e383c3055e13ac43a8867098a02ec3df88270d92179434d8fcb10dd02c6193885c804702c401140bb898a0dbc6a384e110d102d6194884480cf01a403191650d91019600d8878804313643b3401b804202f4032851d045223bc458889100b20c2c29090130cfe1b2440f87b910a6147c369886d00360dbc43290c4803719fc42986c9104e1fb403390c50d92207c3dc845911fe006c23f406780d2018c8db857a803700fc364881d0eea006c05a809d00b20cf4033806301760ca442582cd064e3e6442a8203241e0bb40d389151d0e2ff205dc18b1091019605e80210452009405d8fd900d2019403184e1212e054425f81e72145228605d8d891fb1214e4298329114122c68848902817b016405e80b50daa188c1a4862b058522461a3805885bb14d416e488d8c42184a010c8ad00411bb645486ed109900867c684ef1f46006c010811d0a4e223445983271e4a2242446cfa30036008408e85270bd622c41938f25111923162819136914f14bc36a4865a212351a426c021003604747d146cf8a363cc235ac4270731190627a83e289c713d40af44dd8c563aca1cbc631038101661cb8fdb00b2138c1cb84dd061e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x308402b814706160ff2420c5e917e120fe2db862b0b661a3484688b8905b00ac34e47238b6616dc3498d4a85270a4c17885e511e2283a178c83f14210a4e2f585e917ca13345dc414b8e4627aa02bc13505e2015c0a582928c8718ac378414b871613ac24483c90da618ac32182051b1a052a149c057026a0bc41c584eb0dfe0a4c6c68f9c8ed70e2c2d985b70d261b4c27584848ecb02fc05b82c28e4717944f347018bd617a45f88bb910862f2a178c2f10af20e1c02b87011b263b92380c57906fe0e3c33f8207062d1bfe31581f709790bc602b82f1071e0dfc1c385ad0caa408442d87b7114d19566fd892285e3015c178805f026a0bdc2d791d50c56363416983170e423c2c0a78eb08af7268c1948b1c8957006437f405780ae0c2c09a908d05e20e441c7837f0cfe11ac315902118ee0534346854c872316cc17bc6950d1a166c81f8f2f1f39015e02b838f045631dc8468019068e24fa02bc2f1026a12c484685b30b6e1a54346859b0c560c0c64c86551f3a215409f80570032028475842f1826a3dd42bd81db05e20bdc84983910b56175434c80ff22b90e462bd81db07220f241e181350d3a3f0a178c13505e20dfc1c7867f0e450bc62bd81db07220f241e181350d3a0eac36184ab05e11a76014801f1b1a18ac0a6467b8bd617a45f58b9d17722fc45f2921b17b115ee33d85b30d2a15ea1c8c69d07211bfe30c85e5120d1a7609a90930e450e461c8867b871e0dfc33f857b826a1c8a1c8c13500be15ec7b781db042e02e422a91d50af208ac0fb83431caa0e4449f461993a6168e19489388af712c42d9859d042e053e05c8454826b04d40a7838b074a13ac1e4414f8af60e3c1bf867f0b2e1b040a783b11f9208442d1802c8bb72ea42f58505905a228a0a7c57b071e0dfc33f805f026a44742cb86190cf616b40a785051b261bc2282c5970d8218642ed814f0af6017c09a838f06fe19fc33d85ad1f92172c88e8e1907c6141436a414f80be04d42bd838f06fe19fc30c867b0d823f242cb85db0b96053c46d830108e60c2c0fa846a8cf71b047e485970bb6172c0a7908d218607b443188da8c3308442bd838f06fe00b42cb867f0b473d8442b457b8af60e962cb85b30d8201dc2e68fc9074a19fc470457b826a1b041e4857b05a63cba2bdc5970b5e18ac2bc8d531245053e2cb86c1074e3f24108848b0baa053c326448b91ca16ca09ac5970d82017c09a862b204216bc1dd911d0de238b43b583b908aa41e47e4861901ea377a09ac59700be447409a86d30c3a115405c916d01ba168c83c83ad0b660afc6fa83fd833e24fa15fcf67069104d62cb86c1203a16bc716838f113e3f2202fc3fd026a017c3c082bf0c4600a41d58e31089a13bc1e086231bfa162c2c4908d0a02096c75b43fd8c4604d402f844d0f02454c16a8f990d8228f43af88f3026e113413984ef119e0f1a15fc44d0c46053c6fe427389b60ff202fc623026a454c2268df91c620b5402f82bf01be122c5e985990c8a09cc277821c891711343118f990d8228f41c7837f1dca07e443f8fc91e7e0e9c1d7887d0b15017e09a844d057a242c02f86231bf203046fe908d1c32363455983e280bf0af431191531c620b543608a3d00be3f2464683a711a21b521c9c01d072623dc89885af0d261a3424544bd845616ba0a7c5991a3905362ea88550b5d04d60a78135029a188c25e8579071e2a7c70c81f91a8a05bc7df44bd829e04d400c82bb8f020a3e81081f700521eda13ac9e506422732139c6c30b323474378869918ce38620a7c1350c46053c2d8869305aa38fa138c30b0455084e10b8ba52349053e31185b720fa175209ac623026a05161c584eb091104d61098145026a053c37f84cb0e01053e26684c9178a17a450041358426053416a8623029e04d413a903e826b0b5409a8f36829f188c42785b6824b167410b8124828b05347d2821305aa188c0a28781025a09c41b78273029e09d43b28d93051e1a3c184428f825a04040b8828f062e144471d867a851f0eec1dc8dde84eb3da47ba8f6f11fd053e16a8213028a1e040a7812d0c4616c4349868d061228947ba828f04dd09ce09686230d8613842388c5d097e0eb468e85990b5612f413a827318d60aec2bd44bd9dc6036c86f414f84e20dbc0a28781025a00747d2821305aa3cdc11584bd1cfa1a74081814f05fd1d9608184bd0d3b1b2440f87b9090625da138c1450f0204b400e8213029a0b5431185af246a1a4c346869d0612289413880b9013909c67ba8f6f04e1052e0a581471f3905167d2893e826b051416a86c3026a1d947728201207d051616a86230b5e48d4349868d0b363b9430484fb10823e740a287230611213e09a87658c4616c484687651bf9210609a84e102a11c065d985e913ed1bfe5d385e913e90c165d189fe84571a7409688548427165c3118f990d8228f43af821304560c142ea86f103d6298400c4305821e377a115c22b2366213c37f8105060a1c023afc3b10b9a3f22380d1b312ed0c162668325055d04160828b6d09922d7a0aac12d0d820c142e6881302a91bfe3118f99029a0b543608597071e210481088631f7e46cc4278563049a08ac1098a3d06fe215c22b87010c5e41e41d683b10dfe19ec487826506421f043af46ff9af2207c3dc86ff12ed2106115893e855f) (ReplayFast.packedGroup 6 0xff41408057204218ac0a585d98d72165c71682298bb2177c7e482291f41177644a847e89af19545b944d5962a133457844a18d421a8c59e44658bd22d220a5c48b0502052a208d121065245121fec28101f60ff412783fd0502015c25084d708ca1afc1d385df082234c426a876d02221d9a208c14f0cbe22121fec057050210441d385dd08960ff222ec3a72042165c22e828c8bbb10441d380570502177422783fc8bbb10441d3828100ae053c32f85fd0bb91046363805706260a0425084470bb6112c1f6824d07fa0ed41d98c1f1a5620442088c5489430a0432c844f00ae12841da83fd8bbe19ec8b583fc8cf7352406044a1850213bc36380570626055c8418f0d017e45ac2fe84a08cb30a0402b814f0cbe085681085970c56085471685dc8cab0c8457f464d871648d22fec8d71fda0852140c2810bfa02dc22888f28c73096c18b45fd85021e040b8c029003a2124308823d02e203022e6c1b9063516860b8861089431ecc18c43fd8fee17f42ee4281850222fc00c8281117e0ff2140c62309423ccc49f82810b421286250893f0c46462c1408623057a16b42a086d50a5e05d428187d10dd116b6311844909620e1c3228e211b96166c21145a1889a219475f42718d3e09c22a6c5d5200112f622d8f7e895744ec80583c485030a04250ca8f00310a0614083fd089a2a343698dfc89130ca4193892688ef0b6c3f343fd87fa17a422bc457124e0c9c494445786520e021fec28100bd0e464948381865626ba17bc04d12190a061408a8f00320a02155c05100590a562758f38850346cc6c39199147a0dbc1c781f903b60a3414a8281146e289c4218a2885030a0419489551086251a14ac327065625744b5884312b50a3635f828c84e31a843518b3a826b23ec137405f80be04d2127c62d1cc108ae35c854100461b9c3728201837221a20f6cded1615070e45581c30656259a096c329125904961c5857880af015c1c584eb091218ac7d291bf127d044e1c091d481f7052c24540a3849e17a45dc405780ae049424581251f4a052a02bc59701f608ac02b86bd025a01541bf875f10ae028c448917f022613bc43e87f91bbd028e07d812d00aa165c1bf88570cfe16b40518f610de1028e092805701f604b402a859706fe3e9433f86bd0ebe447477282c103f208047a586f31f920c2432c83ad026203040728019014504b62cb80fb00ae15e42d7862b22fe3c2c49140ff809a01440cf40fb824a03fc84680570d7a04b41c7837f0cfe09c42d488750dca115c34c8295052e03ec0f685d484e3049407f8057025a0e3c24585b104e2052a096d08d0d7a16cc34a845710ea1b940968297072103fe2cb82ab00ae2a0c1bf885704561af437382f708ee03fc7e342f78a163f1a092c05704560ff409286bd0b560b5434c820d1b0e1b9c17b80fb0376080447188e11e5e087217bcf69061104961fe8057041a361c35e862320021674109812511ea050417b43fd80ae361c31186bd246a39f42ce82130baa1a542a642bf805a21543ec422b87fa08ac15f848ba3e2228a22bc6bd10ea115c3724469925217ac4b34457852e0c221fec2bf0456015c1fe814b8642052c2f585e917150ff62d08ec0857f08ac02b820d18de030425086230c720b5481f422b80ae1af42cb8d87223a0e9c7518d1d1f9231e410885d51f32122c31582bf08d508363288fbc83870c9c4554135945e0cac00c896280bf0c9c19480191299015e02b805f026a070c440838b09ca3e0c391820d0d2e11a47ce85cd027a3c7a09ac5231bc1017e02f822b026a17a42f58b1d1f4a223a09ac22b0bd6017c09a862b07fa28cc7d291f687fb04d4315822b1f4a017c2f58888826b0ff42cb822b0bd6017c2d7836f026a208c5784135a03a08ac2f5805f07fa2a6409a830b08ae12ac185912e8957017c264832116e5115e2cb85af203a01541bf85eb10ae115c89786c9103e1ee477d43fd915a015a1d2c6c9103e1ee43b9868905bd08ae02f81c311461954115424f93f217944fd422b80be070c45183470955070e0e1824f0c56363411581c3049e18ac02b911d09de16b41d28051097a0c2c1e48c130da60ff225ec1c300a2093c2d683a500ae13bc0ac424f9f320dfc0e180550cfe165c02b824f0de213bc360875f1026377a127c1c31f320dfc02a822b8cfe05566fd8316826b015c2778f9906fe015433f8597026a055437841359f320dfc02a867f026a07e20e1c6c100ae017c27781c2840b2b044e941c3a03a1b4c541908d0b160eb432641358d8208441804057826a015c0e1838b09d6051c24486d30409070e02b822b026a1734023838b09d612f437f820d0da6294c102813d038508ae3b5813580be04d41498057045619ec2f585e917e22c745dc82d31af20ca44d1824f17b2051c7f0424f849e295a33dc05f026a228c1158655861612ae190814a8457015c1158047095616b42d585cd1f8e195417f80f70de112ae02b822b008e1bfc32a422b80be04d402b883f07620ef41bf838f06de12c4846822b0e0219ec371915510a908ae115883f06de017c09a88a306420c2c39089e113de210c4f1422b80be04d441f838f06de4234115889f18ee1c0425548a3939e17944e9489f907e0dfc1c7867f1e6d213e2f48aa0907f213c41f412d80ee04b4198484f8b6e1b4c31584b100ae)) (q (ReplayFast.packedGroup 6 0x1eda391c61d1e6507b60f68af08e031a448bc46ff8c564072195ca2b0656257a379c96106560ca45164339848a0ce2378c5590181061e0c3804f060d1bb60dc80c08dbb1afc42946ab9a823ca234fd1e3062d0c26846801a854b1af418442a185420a9234ec6231c610c2609b83088d1302dc2b242a38972432a150c2a1172a0a84151467b8afa054232bc65701810b2602682c88913189c24442a38546296a32ccb390cb22cfa330c661167e1aac5a546618d5a1abc5e6465f8c3a21fc10c4659898e2d1a282c5051426281426389fc8a9b21542a646559342263c26389968c2715e400d45fd979a2eec2638be68bc3157c0b445df855a184a2dfc61f1a3116362c68a5b0b1a16fa080c173020117766f290d28bb302e433042e98d521b7417488368b7f0c944a945bd8c3e34ba28cd05f0a311636195898287bb0f7474c43a98752177a237d0e308de00b22a2c5450b7e17046744545997616f4662453f8cc2184a034c4c100d2184a28ac0c71b5d094e6528c4b04a632ba0fdc25b03f5003e0198031001d13b606681cc899727cc1e88a0a89430a4432e445f88ce117c1ae8516892f14840b7887a8317359c6f681030315122e47185148913144463e80c0890f18ac7eb44838cf62b9c2658aea88bf119c22f447b864e2b12232cac5064e293a1fec32522910fee1908aea816b288405a8ab087d70c944944393a0121bb4095439196a20f445ae43818ac203021b9cac5065225e2114c0c504510c1606283ea83a310a40e8414b81aa052a0a2c0d502890b7e0668544855f00a453b41138b36044a149c05b11850a3e02e904c850309fc3b84275817e29ca114c03d0bc106be0d787dc832f0b6c0cb421581a64492036c1a900d907460d481d0830f18846bd414b884e3a320a2c1a918c903ee30e8e18816b0c9c51c40a3855e1334265898880370a0405a90210c5603ec0a5848b00360514232818701461a8c1668f3305261b24114881f0bd21dcc3dc8215090637b408188b2845328542c784650d461b244da881d08b2116c688838114123d6490b8531230a121a0a2c48b00ae17942f589db13f205147998292828b0b3435186c9103e1dcc3dc8145042b0dbc2d785b70b1a07bc4da847b05bd05162418ded02063f84503401b871614ac8988393003600b207dc0b50c56165c80e86f1051e052a05ac0fb0502015c0a580b509160c9c10a40b5a23a006429384ef06e60e4471b88a9068e051c1fe8a8b095602d42b540fb8502015c36384ed204218ac0a2814b01f6165c88e845d1f321bc41b7837f14ee043c13a85db0452205c250849684eb13bc29383fa845303ec88e85eb09123e641b786c700ae0c4c13a85db087608a43ae86c91aa2207c18287c10f72351c19089e284533e642cb86b90bb233b41d78228842b08542f285eb137513b614088870bd613964d891fc892f36042ee4489938a0c844ef446989ca11a48df418b86de062a1eac39518fd0dc614683d506e10dce2938f7906e5121e4208a1c88d3045c54b83bb090d0fee3cc8f0d03310e46277852720ae3b440cc8f0d02a23c9461042c984ca0b2210ac84f1379061e1408a170bd22faa0a5c2810722122c1c881c1042a052c1408057223a11a4273832b091217ac4e389c5135e117431589c91f321b54264836f0a3613b44e587bd07a21e9c877818707f50e46140832907221a242f285eb126d0e4610a814b09ce16e4193832900ae165c24485eb124e117463b90210c5607dc34e83910d3d12262cb828100ae070c22e8c77204218ac0fb869d0cbe0e4630a86b9083e0c64687869887032f2c2f48a02842b0a0410a85eb0702122424584970721122610a85eb0bca240c1c082150bd6015c88e849723421b4c6f08329064e251c44d894112961abc265843b0caa1bca1c0c2810af644741c082150bd624a42448381038208542f58057065627344e089c5135e1a8c21d845d0caa27242fe89d689130e0410a85eb139a13344e34381850215ec88e82810af608542f5828100ae0e04244845d0bb50e0602b82150bd60ca4193892b059a1a8c19086c9103e209440e88270f721bec68887750fda23041c0862b1f3224bc22e836f1a8e24c21c0c8471136253c4a5843b215238ac29881a9083e255429f87a30c66196210ac281042a0e040e1849709150e0610a828103860ca424b8688842b0a041c08af100ae070c2bd862b1f3211741b7821487030a0402b81c3065226344cf8971099a1a8c364881f0f7215ec3158f9908ba0dbc6a38994842b1bf457f414b829608542f584890bd60e0440246f386520c9c4a3894f126a17f44aa467b899a132457c42158502070c0a5c14b042a18ac33d83fd1a4a1a868bd83488cf708543158801089e015c33d85e50bd61a8434f845d12051a862f585e50c56273c2cb81710de11a7e194892f126224f449b9113108519ee10a862b10020a0402b865f08ba19ea344c9390bd2268a232c05708ca277232fc2810cbe2bfc578848b22261bf232fc281065226344ca89ab1272210c2f4836f1f32268a10ac62b2042015c10a85d905021a2210ac281042a44742bdc48b0d3e15ea10ac28100ae053c32f82150d13122c344869f8bca17ac4814689850219ee245857b8af617a42d146598666365433746559aa21ae446e45fd8c66470a1fec6b90dce15648bf82ec8297) (ReplayFast.packedGroup 6 0x2044064824d04a232940f18cae84730e4c1b187030ec206fc66280e101ba312c0718cb1089612ac47685f3195e09e4128823887bb038460780dd1896038c65e83dd19760eb455f8a6b19710f7638180e1181e016c06e8c4b00f6323c0718cb1085a0f721c9cc8f054e0ecc65d87090e9a1c0c39780e1181e016c64780dd1896038c65880c3072610b43618cbd086e123c2548c7307f2049c64480e7216e05ec23bce33196d10de2c084b9196e322419f8ea687271c0c03d83dc85531b1460741bf81c632c413f80e1181e016c06e8c4b006201ec64780c319f61c0c0df8cc3086e06a440141bf8186038c07080dd1896323c1c98cb9181e00c467d81bf0e0a1c4465880b9055232240bf8229060a021465e8caf049a3c2c30786070b5d0aa638180e319620384607805b01ba312c03d8c8f07ba10d42188cbb197a112c7da41bf8e161dbc38287110e0e32c413f8c0f00b6087c65290430192391c12b8c6107e605ec0bf82a9197a32240df80f11f7642dc21b8cc287bb085465b4393875a32ec21a80e3196209fc0708c0f01ba312c018807b01860e4c11888148727323c153c1a7196d033e3d58747019e15d40e682a721790bb62e9801885cb0bd42508c0484d30ca449d4241834e200a09ad0dd026902ee32387670af1025641284771dfa2c7c04a89a4812f3c4412291c1175a0f74348831b0dce130404b40998c4209148e080bb175a432c2ec84c10269025623b809505620d2204acbef08ee14fc289865b012a02dc0b3826917ce02645cf845508760b9204ac4770a7e144c5f680950a4e0bb471b4095812a1a5c29f8bf317de2f9c27c83cb0965025623b8317063209040b580950b8e2e7a04ac62d0c4a02541c945c79dee2f6c18c815b0a7e2fcc5f783d104421dc427c453f88ee21740b38a8106361a44122887485cb11dc0b3831b048a3e94685826917ce0c6434b8b4b17e6192c6688cf505ca320c0dd8f171a0a14d45ed45138c423c4412286950a7d13e65f98bef08ee2f9c3408bdb0a4205bc56c80c0896711dc54a8bdb239a2e7c312812a88ef11dc58f4269963e09a423bc327154509a61a48527033609a436a4461819a39ba228c329133907c64f98ae303e229b2220c01b21f50ea629d8e070e850e7e28683e28673118427c430b8cce110217fce8b073e33942e38cb885f317d473e40ff81fe07e20fec30b05fd07863b28348837b467483f41a1875211ba0c3c62b0b322a7c12283db067206840c3417390ea04de54f8798826307dc42d41018c46439c08083e2801f003c037410190f6188c09885b102620402051c0a30ca904c631190e710ad040631190e710fe4002058c62310de15e47df86cf0c4621bc2bc908d1f7e21a42cc81e1026202c4428810101de03c473881bd11c50406347859905aa188c08088e321ba05ca080c137020105ce347845102e6451c2898137055a231a0b9c4510b3215e484680550c4605cc47182ad0bbe3e5c6fd40b183c2188c43785791f7e42344348451016204c4347805506ba16643718f4507720eec21c884d004e076c0ee81fd0bbe18bc33981691d3e054435b82f9036e12cc55f8476826315e484680550b320b5422886230d32218c0ed81dd208e04c42ef41e18c4621bc2bc83b9075a3efc434887d12ae188c437857906ba07847868579211a21fe02a861088ef24ec49e8935238624c20f0c62310de15e443e908d10d23efc228888103c211dc42841e1a11a1664311887f03c1220602a835d0b32188c5e7802d093e21fe0ee850f037a177a058c0551eda452c0fa80b090fb188c43785791f7e43ac43dc507233521be1f2900b21c921b6066807490d315e4280919a909b188c4348e4b0c9215e433b86791f7e157c426486987ca0d741b5900090bf40042cd88578b320f92429c061010210b46e7484f97b62d0c1018a0a8beb188c799801903ba17d42bc47758eea1e62425c32912e5211e26d88a8903b1664122903307ba2122135cc1304d634922ebc3f51a52175a12fc81f103a1f4c688825e908310941f78dd6901f12d478644338e5e1e3c24d843318124112201c03700de32b40668c928803100420146c3997610cc661467f871e0dfc40785d48607166c361867f060600b2407c13910bd16d6315859d03ea16d227cc53309f10e9e6d6856a84230a3410883a7148a44e440785d4871b163c27c437d8b3214fa17fc2ff0d8222c208dc37d02360e345ff483f91161d0a413cb87162d20965c68321163d208e87e8b6690272e541908b28900b2c5c8608af28ff31af484e47f7a1ee0702331c0bf0cc50df61be884a8713149c71b40958a5a02541c440b18a422b5c05847ef950221723bac7750fdd15461a482b10aa11fb63db824910911f9e12483168f471e6c70e425f98ae097c7ca432b86560ca44a4832a8abb00a40bc451d8a863faa22fc7a3003504ce099855c85af147422f42a585ae0a921eec5a507b913a62748d828fbb1b4c43747d981aa349a3dec01903850cd60d183348f672a5c8da8ed08f470094324861b056a19dc3728e4b0d220d2c18c4799848a2eb489b4775848a21b418d47738c4220023b8c2ed151115762ae90968edb113c03c80e48ed719fc64c430382720c0a044c0cb0111097e317825e8ecf166430e8fbf0c2d0bfe4918fc71eea445c17f475f8d1a31da3aec38f06fe))) (q (q (ReplayFast.packedGroup 6 0x32146574049800632e406c8c4b007a037465f83f5091e1c7c3c8879d0e220952001c48f01ba32fc00180af084e109465d8cbd075e12d46608c7301ce0d6c00480490c29039e0738c8e83c735cc65740e7981e037465f8575010a1c0c384872f0e9a20641fc90bb01ce21cc6444085981e1b144368c4b01b62afa001cc8f196e123c06181a7010a303c06f8cb1068609f40018cc1094e12a465d801118e5000e0428c0f01be32c419f827d034e000c62580dd197e15d403d85150eda2352042c1a70006312c03d800901ba32fc061805b0062078c660857519f61c0c38488030e9a0a0c23183151911000e06e8cbf0186036406d8c0f1962323c19f81a703c633047018267000602120f1c4a703c632ea133c5750eed033e65b808580b6069c10a80ce8013002460780851896323c06e8cbf01b632c455f866d0e661c2c3b7821a8123109465e4085991e002460780310122330404280dd197e15d467d87050e121c34388874d0f6a118c644836919720f741f683f104cd0f7606e8cbf018602dc8208087087e318421283dc86d300246078091198200c467d870d0f6a1c1438880dd197e15d404280b707ea18044209041086d06362558c6080130244660808501ba32fc06180b701b2312c6478575001232e41fa818d02f606240bf8c61191212ac1b484c1997a13d421287a320d9063606c8c4b01ba32fc0048cb907ea02446608c8f0aea030c30087150e2e1d343da843f015e237a004c00901670ec465d400981b2312c03d8c8f01be32c40488cc1010a037465f80c3031a32e400483ed07e232f41ae8fbf073e13d4644817f034602cc2f1815f18c20d96076830a8167109c03085750e8a1d0439d87b501661d1c3a8829f0395002606e8cbf084e323c06c8c4b01223304042814b0f5e1eb46e6879d0e224104630825500120e6424a830b827a31ca12ac0d91896323c8208c61018602dc043825502f60aae0bf84f5037f0da4644418d991e036462580dd197e0fd40a587af1b9a1e2436f84a318e604f4630409181ba32fc0488cbb00c2109c0908c4b031a0aac65c83f5196e323c06f8cb100f6085438781be85570ef40c6c085012232ec0908c8f02c3312c607803101ba32fc21380c304fe078c389873f0e961e7c3d7818d1972058421f846307da0fc413ccc8904cf245c65e416181ba32fc2b6868909ea09541f88cbd0a1a32240bf81a302c1095606180b72082021c3938436831b0634750412181b2036c6078cb10e66036464780db19621c2c3b78121157e086e4178cb683c7123c25482df18e5048606d8cb101ba19b465f40ad81b20dbc06e83c28123021406e8cbf075e129c65c80911896036406d8c0f157e32c476b866d0e16099c3fa8cbd11a616e42f74091810a0ebc65c84a701ba32fc06183f5012232c406f8c8f181e13e40728cc5015a234c1b28cbd0dc222dc33284c081cb10ac18540ad9972037465f83f50106021406180b70b9617440568cbd0836109421f856d11ce1a24801865309ea142c00d830119122e6c47c8b35066a048463940ad8a1221dc63d85bd0d11024606e808305320edc072408581ba32fc66180850ae6323a042ccc3012232ec0f18c4b191e01ec03080dd197e10a406181a9010a1f646e7827f181e037c3368cb0810b021460780df0159021610d80dd197e10a4061803104fe1c4c3d7843f07da0fc41fa8cbd19720d744768caf04aa0634042421b81ba32fc21480c3198a086c65880df181e09e465e83f109f210fa13cccc5043632c406f8c0f191e018406e8cbf04f20aac41984f984fe1eba155c21b1962323c0d480df181e037465f8429018618dc31d85d7197209fc3d787df087e152c1f682a989ea3efa13fc7070d8909e66078c8f00f6037465f806d0e061b1210dc07b00c2037465f827f0cd61f6464741e39986036c65880dd197e10a482d8c8f01b2303c06e8cbf0186144c06d80ad8c0e32c2048c0dd197e330c214853f0b8e32f41b180ad1896036406d8c0f196209fc13c84f9198a32bc3d788ed0e0e024420481e31972087c10d40ad9986037465f8429015a1c4c38b87070f6a13e465880df055102b6661853f0b8e32f41b180ad181e037c6588c8f04fe09e46628caf11da18341f68d3f0192410428f8ca518c230040ee82aa815b171c65e80ad01ba32fc21480c3191e1b1438187090e1a1f6c3a687b5087e110c1f683f51a8232e427a85490a96123c31d88d3075e33142e58cc10a1e17140bf8c888b8f037465f84290b8e1ebc38386071962036c06f82a91895181e13e8cb68bbf0ec460745c781ba32fc061843f07e2312c06d905b196114fe06e8cbf198610a42598c4b01b2036c658905b181e323c06e8cbf0186144e02d87af0f561c1c036800300dd13e606e905b197d12ce647807b01ba32fc661842909f212cc03644f981ba32fc06187030f5610fc1fa8cb9076223f460744b380b601e4607443798c20f762558cbc872706246d891948287050c63941bfa082052463040dd81c603740708cb11896303c0df82310ce106fe64782a7037d0c1619f8cb68473396464441bf87261c1438881bf198a038460780dd1896323c0718cb101860f7411c843707da0c12255c17b02fe3224078904e860b1c143888707181e016c1e284ab1a461834657807f060a1b0c0bf850d1911112e85b8c88886f) (ReplayFast.packedGroup 6 0x1c443da86df087e111465d842b0cca33143368cb1122606e43b28c89049a0fe475c848f18963ad4770421b834a32fc01a8cc102f6237c3a4873d0e221804625818f1e9e3222104c11f006a02960358156806b32fc26284e1029204fc6478c0f18e600d465d83af197232b4381870b0f361dbc1048cc3022a32240528cb1157e19b410d4209995a1c343da87090e9a03542b984290a72375c0f1c17b0369045625c81b9197a00ee01d8564814b32b438287870e061cbc01b8cbb034a016c06a807d01da0fe46dc86af014a01b4401842b084a331465e8eb506c632dc17181e30dde073c0168051022a32940da906883c70d4c1aa87c6814b32b4381872f1b7200dc65b8001065a0a0c48a817b02fe312c12e8d8e806b323c09f8c73034a0524607805b197e0354270842705be126c66181e304aa322403e818d1b9e181c6588035189600c40bf882b06463a3a01ac149181e323c09f8c73034a32fc06a84e105be126c66181e304aa322403e818d0e7e03b41b78499093a13cc26280e70002029443687030f1e1cbc6dc8257194a00d413f8cbd081214047df8509041109fe1ab8901052616ec1678f870dea22ec4fe42579b9605ec7a8418d981e0004383818c84ab303c25c81b9197a095438386c500ea312c55f8223031e372a12ac00110a607a613b80c083c705241ca83c2839719a438f41bf81aa15cc21987470a7106d600083ed07ea06c61b38c4a831b1b1403a8c4b02c32afc052c223082e02920a2c277053e0b1c65841218e0e381208cd0c71911045e20783ff189602b465e41118e6a1812084c13d181d03ce2ba8c8e81cf13ac3688117022204641c588550af2190c00d81bc81bb106c72886f881b30ed460740c387f23222056ccdf0d8902ae33a8cb0811f094412b8caf0bea3292044c0cb1946021a004c3f50b05000e1f8843e800300040908c4a800300046618c8f0352037465f85730852030c004843f0f621d340e4808918c2323c00180b702f605fc0df400981ba32fc1fa80091971022606e8cbf0002330c64785730852030c01c8189005e32e40048a41010d002600180dd197e0fb41f880079f7e32f2001c4f50006001c6448009189601fe0bf8c8e8013000400484f5000e0424644800302f6323c0be8c6101e63b82003c0dd197e00046618429001232dc18a81b5195e001c62580d901b6303c6588c8f0e6e15cc19f874d09d9001e0048cb7062a32bc0008cc3036a037465f84290186001c65880df181e016c13f911a800f32dc0008cc3036a037465f80c3191e15cc00391b88007323c0018cb6805f0fd452086008007000466181a901ba32fc2b980031896030c0e480078002330c0d480dd197e15cc03d842901861d1c3a787db0f6a152c419843f0dae1b6433283f1198a45b465e860d050612cc40180611975000e06e8cbf0002330c06180d901b6303c6588c8f00b615cc65b8343067e09f40a2874701563afc46c400181ba32fc64782a7000232e403c8c0f080600dc3828711000618040174003800232e406e8079181e100c384874d0006323c15380c300fe312c06d8cb1000e1a242b683050399001e03f8c4b191e0224644817d18c200240798001000e0a547704089800232e406e8079181e100c381879b000e002465f80b701fa05e485b80e680ff000465c80dd00f2303c20187030f36001c6478009197e02dc0bf8161191232f407e8179007713d48364007800232e464782a701ba32fc061817b000e322401d80df01b232c46258edf007a0fd43008d7d0e2a1d3465b8343067e09f446581cb0eaa15d42138cc100930edc65d403b82f6000465c8c8f054e037465f8c0f006e3a84017ce8f1896036c1828cb0800f05ec0008cb90012323c15386950d221a5c06e8cbf0186001c607805b08063a843838c4b01b602b40478cb11ae63ed46578cbd084a01fa003c17b000232e464782a701ba32fc06180df01b232c462586010e2a1d3423b4001805e303c00083bd198100060178c0f01b2312c06f8cb10012323c15380dd197e030c05b8575007605fc0b08c89197a01242128089062a00040038a3b195d00ee0178c0f01b2312c64782a701ba32fc46f874f0f6a063401d835b06ba32ec65e83f10295063606e8cbf191e0a9c46f87490e2215d40178c0f01b2312c06f8cb101863af404381b101f30fc41ae8cbc8077036462580090d221a5c01d8039194a318407984fa805f01ac07c802f02ad05860c4818c810b1d64644402f991e03e463981a500d6016c00480dd197e030c1d78cbb084e058406d8cb1010a1c1c03f8caf03d2078c040807d197a322407e802e83c7078c65b408580d602120f1c06b191e0ebc65d816101b632c406e8cbf084e016c10a8703010903e60048003016e03e4169813a8363002412b8ca500aa1852073c4f504a9012600486950d221a5c12881e28007002406e8cbf091e000c65c8049181e32b438187090e1a1e3c397874d0f6a1c7c65d84a7096a330463983f9196e32240d880fd01ce323a12ad06d1979039e2ba90bb108205ec85b8cbc8093000c65c848f01ba32fc06180df01b201246588c4b191e32ec03d83f5094e12d46608c730aea01740d2839305023184662804501ce1c4c38a8dc70f9a1d341fc84cf0a72322423c817b218d039e004869101ba32fc3008eb902f605fc12682511912)) (q (ReplayFast.packedGroup 6 0x18040438cbb197e0fb41f98cbd1a8213d40478c89035607fa047c17b1f6a330c647875701b101ae0bd80030ada00463a68539191d00161a7803d0ada1b7c1ce83990c0a32fc2dc80af086a32f46628c8f0a723af43a58749049a371c388807107f2021c6588c8907da09448248cae8007000c0028401002100d636280c51d3900466478003000a000422a80c3189601ac0bd80351972046465d834f002233040a48c0f0d8a20ac381824d0f1e3c846628673011e32c2008c0351972000c002806b000211540618119197605ec26283c50da204f463984950022319c25d84bf0d76419c7a18c888023039c09e8c73034a32ec24a8045006a32e41a780610186312c063803d00f601ac00280030a0a043c0938e7501da322425c8191002202aa093c1cf0a9904660bd83b3076a35046608c0f0a421d5c6618fb50335032624188048187030c001406b800a000c000806b080a0d9a035c06b181e00040738003076a32ec0a48cc1027a31cc24a80350192115408c81270bb61b445e885e7223a17f2093c6d10a09046680d91d48023069465d849519861b0c219857100221d1c14d81cc8193000c0738005006a15e4224878307c901ae625800300d6032401a800302320012035c06b0006001401a822302330464224885e8233000c073800108aa0fb4408824d0c11032662586c50e0a1c440008ca502320fb42248811019209341298a9b1961046622a83090cca17c208bc13f1981001600180051896030e0258413032a1b52058c0ef1dc10016002813d006a303c65c8cbd06a203141f98ffe800b31cc65e8035197202c46608005009601140288c4b181e088c53540b1806a32e400181490766303c65d842d016202b430287bb18961e5455f82231a6e030c6e540b180060ecc65d842d0292303c02e8081006a32e424d8cc3016205ec647811180ba000406681a51c0a1c0c39d880304ee03040dc8f51191102c600183b3197610b401a8cb90292303c01b83510102000403987030f1e1e6c48085b90a8a32dc647821519623b1c33985f305121152002cc7300061314002849519760ed40ab400598e632f401a8cb9000602c41da8cbb0c0a1e443ca87111a6e0fe4644800502f6063c6478c4b007a031c81c400580060ed465d86050f2a34dc01a8cb9191e0694093800502220fb41f98ec91895044630287910f0e00d465c835106ed02c66398cbd006a32e40738c0f006e02c403987030e5e0fe408c4073981e01cc3628abf0446372c62540b1806a32e401b817b0452312c0c78c8f191222bc67d403580060ee41dd83ad1982303c65d803518e612540588cbd015a181462587950ab634dc061c18f018502c66078cbb198231cc24a8117000202c201ac003000200d41ff80b18162115201ac0010006323c1d68cbb0776303c1dc8cc1197a04440db812902f6063c01a8c4b19861b140568703091e03042b285690f363c3410684f50e4e0fb422a4129836e156c62580ad091e12447868cc30ff215a2088ccbd01ce000c64783ad19760eec60783b919823224088855b189602b40bf848f0922028c66186cd0bb904460008003191e32240d183ad197632f421683bb181e03341dc8cc102f600d466181bb018209dc3c9848f0bba15942908aad0a2d00d624881110b89000e65f8035198203cc001402f87e2312a001c02f197200d46608cbf191e035400183b1027a32ec6398495084e1c740d28277019e1d1c3d590250ea2416c19e866520ee32c2067c78f0e5e0e6400a8126800732fc64780d50252330c0178cb9006a33046078145019e312c36281b302ae1c340dd87b5095632f42128002819f0354000836707da102465e8081084a10fc3d7870700ea292c6528dcb019e32c20a2cc0f197e323c0948cc3005e32e401a817b0366312c0a281568367035401886c50e0a1c24388874d010e3d5c23183ed04f105160bd8c0f0252330c01a8cc1197e063c64481a311be1d2c3a487070e7a33ec002815f09ea34ec1e34129806a330465f856f085204a40bd814518e604f460780d1191e06a42e28e7f0e961d3c38387b50d8a292c21f8c4b194a0fb41648abe828b04a40bd8cbf006a33040d98493037e303c0a2872f024e323c00282d0837f04a40bd8cbf005e32e41d88cbb037e323a094c129191d051624980d1085215bc38187ab0f9201d422185eb09a104a665f8035005e32e40948cc118e6124c2b7853102ae0ec465d84bb086628043e484d10f5617ac4194129835232fc06a8429006a33042b7802f1972000409e8c0f00b604a4419843f0cca0fb47718c4b00f600c436282670e060cf40a2806c825306a406a87af0f62144c383874d0d8a01d452584ed18960a6c6528dcb196100be01a8cc1197e0824661856f0852323c0178c73027a303c65687570e1a05ec3da81b51bad00be0d480d5085215bc24981e303a200bc64480ed0f8637ac39c817b0f6a06d421f402f805e06d421f87af051e32dc6e38333025100be0bd818f005e312a0f1c0d50fc21f943d8874f087e078c29c4209991e0dbc01a820918e604f41e44209997e00d4660857501aa086c0da8209191203c40dc90b7098205e2104c21b04aa32fc01a8cc10aea118c625815b01aa40941048c0f196e0cfc6588d5f0635095665f821b036a08246078035198215d406a80e70e961d243a78dcd1b8e) (q (ReplayFast.packedGroup 6 0x30c2c24031800e32e400280030ada000401880f1191201046078037008a32fc03987090e9a111c1b38c8f08c6312a022c041181e00c40788c89002232ec0038cb9009632b42158703198a1cbc75a848f07f1010601880f11912030c0038029004e004465d8cb9198200146478045197e06d406a80531d6a0eac66285b91072199c0728ca50f5e01046e387890fe60dec1fc84c90bd9014e01880450006030c6478cbf01aa03c464481ab198215b42478f7307f10116008803d876a32ea018c11f002232ec00280030062303c022811d076a139a018c0c3014900be7708c4a804300dc67d4011800e030c6608005000615b400884790a46121407a802118e6125448287c90f1e1cbc219860507f2330c2258cbc8043000c008800701863ce423c8cb9000a15b40009117191e322409e8c0f006e033403787050e121e1c3a6802108c60fb40d84011800a0044625802f016231ca017c02f000200140088c4b1b1e18b40018525018633040038cb9092a111c65f84190396322407890b71d7d004601780030022111c65f402f818633040038cb9000a00041b38c4b005e32f41f9803118e604f460782290d8a02b438184910f36330c3938c8f03760aaa018c02f197a10b4000800506ce312c0038cb907e600f41a780c31982125474587910f0e0dda017c001000a0d9c625839501863304001856d006231cc24a802f0d86323c0298c811911014e3bd84628063030c66080071972001409e8c0f0d8a1c0c3c785fb1986170c055402f800a030c66080071972000c2b684951d161e5469b87cf07f21344644830901e24202008c0c31982001c65c8005000615b421381b50196012c21f8c0f0f5e04f46e686df18e5001e00180310a4a146c0088cbb000e00140008031082a312c00180c3198215b42168357005e303c09e8c73092a323c1cc81a5018e1e5420e8d370e9a3ddc812832d196d00be2168005000200c420a8c4b0186330400186c5015a1c3424887b5198600bc2bf8cbe8063030c66080050002004465d8061006232fc2ad8c4b00f6014c65e842d011e303c36280c5015a1c0c2488495198631cc0dd8c8f018209dc1208cb6811f00c403ac3bb197d014e0618031197e0eec60780050ab6312c0088cbb00a6330436287030e121cbc3a687cf00ea11e408e80ef01e231cc644849507f101d60618cc1000a000c2b68905099e31cc24880ef011e330a018c0c30872162c001402f800615b406880cf005e10fa008c5df00220eb465f401180ea312c018801106b6000c2b686c50e1a1ed407683ed07e232f46a0913b021e39cc08b86671989045e21c856d0002416c658829115660302087c001085210ac6618cc50a9e154c1a083aa81db1b1438687b50e121d340628005000615b421f8429084a330c65e808fa16e023c6444075800a156c65f83b1181e034406787af0e0e292c03a8ca51b962afa008c005000615b4000801118960d9c2ad807f197d033e002855b197e00041b380030ada0344048407f80020ec460780d101221ebc383816100e900460778c7301e232241d883ad181e32fc03f8010818713bc001404b800a000c2b681b5195a38446eb4005800615b40bd80051896063c6478c890346033c65c804b197e03540e4874b0e0e32b460780c302923302061c0030096149c262858a8097033c65c80051896323c0c78c890346000c0bd856d0096303c06680c30391012e1da80031976111c0678cb9069e05246608061000a312c647818f1912068c03e804b02f6000c000809f01da38d41328f5d1a4a32946578cc30082074c2fd879106ca1bba076c24d0ada32c406981c90e9637343a985fb198609ac6928ca504c60104657852903a607ca067c0051896323c0c78c89034605ec00180cf075a03b4084c3bb181d03b62b680cd03921d2c3a6870701da292c65240ed86c2103c52f826104d632c465786c30e6d033e0028c4b191e063c64481a300fa05ec001856d197e03540e4874b0e9e1c1c3da80ed197601842138e6f019e303c4368a4b0122110c14e8ca5059232c2067ccbf01da32ec2138c8f000615b40bd80d50292033c66040ed8bbe00146258c8f031e32240d180030ada05ec65f80d503921d2c38380011496329420b8f3281230fb42048091087d01ae06286c503661c24661874d0efd00166478005181e01ac00140e787723302035c0c502f615b4362806b0e1100460d58031006a1b141f683f10e0632f439d82a91241001664780e7197e000c0028cb900220524660817b0ada0ec465d8427019f0c2c0d28539092a033c3a340e7800a03661dd8cb8800b0014008c0c7191d0016001800519820044639814902f615b46078c8f0a72030e090874a8023045c002c00518e6004408480ab9912000c2b686c50e121d34047c463191d00460028c7306de05ec001856d000206dc64780111976023c1f683f507e632fc65e80c1027a303c3ab86c519861c0c3848d250a1a1e3c3a683e70392091c30180af12460bfc2478e88811f00f401a81088023323c01e817b000615b400883ed011d0046647803d02f6000c2b68011011f021c38a806b8e9a0a9c0e4401187ea0fcc65f808f1979001600284951976000c01e817b0ada01ac04380110e2901ae01e817b07ea32fc1da8c0f191e20ac1918914800b000c1a3803d02f601ac3ca8715000a) (ReplayFast.packedGroup 6 0x1ca43a3800318c20004736800b001a07a4036406b8082312c0bd800f1d92102c69586f880b301046258001080a01ac283805902f6021a02cc06b0a1e00040208c4b00b2330c2028cc1010a05a4764855b191e303c3ab8cb8810b01ac28380010082312c20280c1010a021e04e80a1003e3bfc1f2408580d600040208c4b00b2330c2028cc115ae323c0d4807b07ca003c041c5f304ee010c610802d049a08fc0e78243195e08dc552804a80f715c40018c61069a0d741b18cb9197611f424880a880d700040208c4b00b2330c2028cc1000631847e08d4107c632e465d834d0eb6323a02cc4050a1a06e41cf826d003e169404f86211de2349432b8566808333040018c610002020c01c8c8f018e0624035800919860104644850d0372348c0608cb908fa016463980e918923a042b683ed20ce12e435d877c80b314342e1807b07ce091c768906700b2053a020cc8f000631840c48009198203ac0d180530e5239b40208cb90e92348c39e84e280d7003c0018c611982031c0d481890ae200240e483bb0e9632e46e685fb007900560018c61036e0214647400f80060562004c015181e00240018c61001e03ac6448cbf007200d41f683f1197a0d741cf806a802b000c630800f01d231cc0758c89036e32fc00a86670cda33144898cb0802b32fc004800318c20ec465d8427077a33046478039016203e4044400f801e021c1e3800318c200e40048015010e303c415824d006a0fb4052913b011e01542d580ab196209446fd8cae815718740009158811f09340418001015a2a6c129408780120ec404383ed197e32ec004800f198200541ae8001011e124424a8cc318e60f940dd861d0b32030486e8cb10cda030a047ccbf001e0054004808707da023c00180830156199c3368cc519623efc489813315663f144c840ab997e32ec21380cb0006318401c84430f5e39ec3d6408f81e63302043ccbf1976003c66080cb0006318401c80870e2e1ed40a58c8e802b003c65f80cb0006318401c8cbd07e2021c3898729021a00240018c61007232fc6608cbd07e200d460780cb010e1c5c3da8425087e131c66480b2801f00546078cbf0196000c63080390106003c047882a802b0ef4004ccbf19723a84607800318c200e40048cc100921804389878907ea0d3c1bb40098c021c4c39480cb08fa39b400a8008814b32fc065800318c200e40558cc1014a32e423e860100121c4c00a820a814b199465f800318c200e40528cbd07e2109404440a5818a02ac6608665197e000c6308039014a330c2b784291ce6177a052c0c506b6177c0018c6100721b1401a83ed1a820e7c05240c5815633043328cbf0006318401c8cbb084e02241f88cbd06ba030e64780b1884e000c630803901120fc465e83ed019615d43a887b10e9a072423181a919120e7c66140ab815601243328cbf0006318401c8427016232e41fa808881630ef4055c665197e032c0018c610072303c7508cb90d8a00d438683ed07e21ed465e80ab075e32ec21384430ada02c466184b91f7e029664484f5014902c64198c8e815b303c6528cb1043e2a4a055c48f075e0ef41dc8cbb181e32fc0558c73095201ae6618c8f000631840c4857300d502ae7128d37000631846638cb6814b000c630818301d61c0c39d815f035a32da047c7051b423aa203dd059222d01ce1f683cb07fe10140398cb918961c4c38a871100f6031c6e3874d014a32241da808e814b000c63084c5087203ac2318335238e0fe40a1408f8006318404781b90a1a1f8c24784a9232a31ca047ccbb00c2000c630800119861b0c0d4802f0e363e9c13b8c73036e0302022c045077e303a022c08f1976000c6308001019a029438187090f1e1d34022817b0312312c04e82eb0ab6028400f850d19720f9466186c3069e10cc1cc8c73091e2eac786404580020ee465c80ab08aa3f4c6628673054e0112055c56d0b0207240d48cc2814b03340018ef318c1023e1df8c0f019a000c6308033191201bc38380528083000c630817d01d633040208e6d01b2303a039c00318c20fb420290411895014e0018c610e7e3962025c291008b32c401b8cb68083000c63081a311be32fc06683d91972348c27a8758806f034c71940318bf61f54736402f8922126c0a18cc0800b00141d88005197e303c068800318c200cc2b68001075e01bc36887090e1a1d343da802f006210ac73280c1198a0d04327801b052232c455f866d143500c6000844320b6199c6588227198900be2b685890023000c63081bb037231cc6478c8902fa14e2002c4ef0009001e6568e11108100160018c61197232fc0008cc1000a31cc0748c8f0b1206941ef818902fa312c64481b91d96162a002ca970b12323c65c8cc10006318423e8159000a1b44309898e800b06ec0018c61000206240be8c4b1912010c04e8ecb0b860372001c003000a030c0038cb9006231cc0778011197e06d4142813d181e03b40174011802232ec0038cb9000a01041da8c0f006e01ca020c7050f0e004465d8007197200140018001076a111c6078367006e312c020834d06c632f41f98376808300c463980ef000e010434b86910d2a127c2d94041802232ec00080050006111c1b38c4b0e121d340188c730ada323c2318c89008212d440783ab0d820c02020c03118e6000c07781b7188e))))) (q (q (q (ReplayFast.packedGroup 6 0x303c01980cd19f60104382870904fa0a0c388874d1962219c01b80110372312c2ba8c8904ba32fc0be83d906c232e2005c013198a32dc0068cc30006000401d800b002e0a0c01c8866801700346608005197a000c630805d001601846398cbb007a32fc1d88cb908fa0fbc010403d80c200f201dccc3001a000c06a80d3197e32c40b180398376054a00bccc30026331465b81a7001a33040028cbd0102000c63080011b9e1c6c40187890e221d1c01b8c4b0086005c0bd817d013a32241f681b901820a44658833f039a15d465f83b5077632ec2518cb8802f069c0028cbd0102200c3a38dcf0f12237c65f83bb002e32e201bc1a7000631840c480091db600dc0e3824d19620cf40384013996e069c0028cbd0102000c630828b002632e401d8c4b0072031c00481090083016c020403b996e0a2c0d38005197a02040018c610076303c02d8033019a01066c88cfa8077004c65c8cb70516003466083b11976018403a81a7000a32f4040800101aa15d45328e6f0f6a00d60bd80911dc5004e65b828b034e00346608005197a02040018c6108fa003c607801300ba002c0308c73197600841f78031876a32fa010c005197a0d440018c61007e0dd43c2878b0f361cac1eb810d09ea05ec0be91171911004e0028cbd010200346608cb7034e0a2c0078c0f0026035465f80170f0a1e3c7e9803c802f001465e835100060de46304013800a32f404081a70516003c60783510006318423e803f1b9e1c6c77387290f121d8c3a3837507da0fcc62580431d9230840bd824d006e39b465880131eba1ea4657400f80b603346c88020801b00346614009800631840c48008801b003465d8005197a000c630801709de003c24784a90c0a01046394017800a32f40068cbb06ae10b4030800318c200041dc83bd197e303c06a803300de0634381873f0f1e0e6c2a28cb7034e446c6578867037208e2007c005197a003465d842d00c202040018c61000232e400783bf181e03347028703054e200c13b80c1037206ec6448c7302fa0442007c00d1972001465e8cbf07de035465d800f191206e400b85910f5a1e7401d4017800219b43338cb110c23312007c005197a32fc1f780d50006318401f8357085a018404080eb02fa0024625801701ae03940078cb1198a329414891cb196e1e146128db50dd617cc65781cf04ba092a00bc17d034603ac01f87af0f621ca43a6810b0642366a007c005197a0fbc000859101ae03943328cb1198a0a4413282c2801b001465e800318c20ebc2538cb9076632fc1db8c0f000e32b42b687030e761e6c08a8238800b000c6308005191e003c625818900120ecc0078c4b191e000c63081890012003465c803f000a01141f68073006a303a007c06b001e32fc647800d197200140018c61002e00c424784a7095232ec63984271d16010669c91948063005c6478005000631840188cbb1a823ed427a83b719121d646074031802e00140018031181e3b2461080410afa066477f9004808300c46078c21049a3b240bd8043001e32fc2138061002e323c06a800318c212e4644819900fa03ac0d1852107ce32dc6da8caf0c1a3d746628cb1051619ac4184031801e32fc0068cb9002e323c0018c61195a1c0c39d80310ada12e411c4031801e32fc0068cb9195a1c243a6842700c2005c64780d5000631840008011018209dc0188c890a1a0e7c2b583e7003e0dac32b8ef1013d00c603e81a302fa118200bcc8f001e32fc06a800318c2330c0d485731c82003465c80050e961c1c6568c0f0092003465c874b0e0e32b46078dcd198600bc38f400f991e00141d98044801b000c630800d1896003c0048189191d003e1dc8004801b013c0008409013a3f0429080010812005c7b64005801e00c400283b11971001602980310082312c007804300b2330c0068c891982000c6308001013a1014204848d197e32e42b7847d00f6133c269848f0d8e001403680a280f7000c63080eb0f963684736806d82fa323a018c0411896003c0218059198633040018c61000232ec2488031013a0fb42028409197e32e438f8cd3094500c602c8cc3198232ec24886c3001e000c630800d191203ac0208c4b02f600c465c8409077632fc2b782a9035d016602c8041189601ae206840b0da901660018c61001a32240208c4b00b2007c02183e3181e13d43ac8c8e80b3016465c80411896000404e805382f6323c0018c611982003464480eb1cda1ca402940598082312c0008f6d0a02005e77f9142801b01046258001001a330c00b817b216e007401480fd01363c441c2401780b232fc660804118960034661850d1f8232e40018c6108fa00fc0dc8001018201ac63980e91cda1c9439687610f1e1e3436f8cbb1a823ff41f68375002e17cc13b8247047632ba035c00d1986010462585c31e060104625800d1986170c647850d1f8232e402c8cbf1982010c03583ed00da1fb41c2406d8006318423e803f069a0d8c1ba8cbb0f121ebc0a5406b8082312c0218cc100b232fc0068cc3191e15d428680f71f8232e40018c6108fa06e40008c2107c63ed41f3834d197606740548657091e15aa006c059197e01046258cc1000631842b7800f00d6323c0d4807b01aa07243a58dc70e6231cc0db80f7001a32e420480010182020c1f2400d81aa15bc0d481c90e96) (ReplayFast.packedGroup 6 0x1f62f489cc80eb08343c082a5002901ce4e68075162a01cc03dc5e7162101ce45a807b00e63e2458b407b80e60c4458b4079862600d203bc5e5162101ce0398b1100ea179458a40758de601bc03a407380ea01dc039861d1f3101de05e807480e701cc03ac0190de501ce18480550b320dbc58c838b002e27340fc81db10862be429b80718bd22c42037c61b0b320be47eb80ba80db3ea4608406b8086061a030c6450d1a43b202ec203000242541a24053961a014c580405b872e2ca2029c05315c501663e8855f0dcd014e60881c08007188c7918002809b42c42d84003a2c6014c0018623009a15ac28886790cfa114c3e8404d80a6013431181b90ab2016c02c8dfd22e628f202dc6231a4a19f2029c0030c46014c02e805b1b0e396c1d385810cf9016e0298623009a000c02e805b074e15ac331867880bb014c02e91a280a7014c0018865009a188c2b581b90cc628f4025831a80bb466c293893f0c46466c2bf867d0612013402585cd05f9000e2aa804d000624243118d248007155c31185970d7e017426c864f000619e202ec5570c460bbc33e80df04e5016e7f7857d0da9014e311805280b315fc33a405391921b52028c31706360b6c623404d8b7e0132027cd8d1bf6423a026c69d0b32013480086cf1f7d013684686230b32185c12d80fa8097077412591e32199012628f8e92808b0d0409140419576080c4e94039808a01240e085990072075440e8fbf0c2500e602481c10c3a00f457880451616116c51981c300823ccc26a8039103e1da43dc87d303da0dbc1ed81ef23562b8444384ff07960fcc75b823306920a6412c4041838601240e0861d16563ccc2cc861d008a2c2c01e8af1162a13540208d78809317cc00d4045803639541848043008a3adc0ee804908e62a540e1404980920c22022ce550612010c022804980a201347e281c2808b0f8430a87e71caa0c240fc80438b3207540fa81f71b260f84016404188b6097a01fc52b1d663c9430e87bc807b0e2c309403b8e46006a01ccd0d00ae2aea01ac203000100c62cb80370b5d00be22d818a802f2bac4528031166e00d482a8a2314ea005c01783110002408410c4037875e071201ac017220200ba019c1f7057d00c67fd802f976e288c53a89f7003617ac2f48bb5058a2eca010c75d1f31005e1fd8b5e802b238c4794013895e23e2008ceab0585003e19389d4801b441c2fb400b803206f2003c007046208b46054007983608bc6554005800e12c41848d63000a00341d883bd0282051c80d85b118ee1b4c610800a801b001c25883091ac63f3c00685b70da630840028147033e43ea006c0071f9e16cc2ce8695211a1a7c1a4400b833e06f2002c00709c201dc00285b70b620ec4006400580ee1384007800709620c248468d630c563084008828d012a002c2d983310d1a166c097885907ca0ed4002400b9ac6001c008828d0c5601dc007908d07620dfc3b583470015004600384b10c56308403b84e1001e0c248468d631e0a00441dd83b106fe16a400986bf227a084414b8fb908da0fa41a280148027001c03b80110776003c3158f05211a354c2588c211ac6004c0f28f370c560c2445e8345103600561508ca919b2313466d83f103e1004e33f8218802316cc541859d06060862007c007246a39f41d8838f077a003680d812f10a9002e160801b0626025415080010b82335a003c007008e21543218d8d008e00266fd8848800f01e40b88ee4800b21ac4f985e71741000e05c8291192d0006647800b001a32fc2b980d5000a32f4217800318c2004c65d8001197200fc1a883ef000e10fc60787af076e1e241ac8cc08003004c65d800d0012312c0058cbf0ae606a40018c6100020ec4607801100fe003a009c00d0012312c0058cbf0ae603540d48005197a00041ab80151972004c66084910d6a1e546e6874d0f5e00d446f4015800a32f41ab800b001a32fc2b980d5085e0fbc003843f181e1ebc0108dcd0d69004e00680091896002c65f857301aa06a400083bd031a1d2c3d780350391003e0bd8ee2801b002c0d48005197a000c630800d197200fc009800f077e0ecc6078cbb019a01bc3838852801f33040028cbd0102003465c800b085e06a4009800f181e000c630847d06a20ed42568cba8027002c00b8013002a303a010c02f001500561da83bf197612446604013814e09dc0018c61001a32e401f8005197a002c217801300de1c0c0108cbb1d9e10cc6398607002a32c40b185448043000c6308001076633043988c73018200560028cbd036e13dc00a4017814e005c607800318c2003465c803f000a32f4005842f00de1c0c384878f0f9e3a2c65d83b3198215c47a44017800a32f40068cb906a2002c0018c61076a0efc65d875b1981004e69b8709014e00347028cb8801b039c006800b0352000c6308571021200460198cfb1baa42ea006c00318c205ec0c4855b1895002e0028cbd001610b42128cbb197e00341d68cb8801b330c0068005197a002c2128cbf08623314660800318c20044607803319f61c243a687050f0e1c0c3b080af000211f41a8837507da0fcc1e783cd18961d6464481b910ce03040b18caf009632c40bd8f3522963292008c005197a002c2168cbb084a00c2005c013198a32dc0d3800d1982330c0028cbd0102000c63080010016)) (q (ReplayFast.packedGroup 6 0xe9408181970f01016681380030a5d012e02c8b6713c213cc0258b651cb6179c5b0405980b2006a025c07b061a012a03dc07b00972d9c0258b610bd2278203dcb690006005c03d853b1ac62d6a03dc05916c6000c5b4804b16c225dc6ce86f7113a0e4202cc421153e25da025cac300962d8c1628a4c809717cc44b801b16cd0016001806508d6012c31182bd000a0ee46fc80c100ca01ec0ba8540800b01640328d87000a08742a08349056a0d2c350405980ca000c050404b8c4616dc032804b03be0c5a002c623000a16bc34680ba800b188c0ef8065000a1a3407685b0800b0eec78486230cee037c00281df0006016405c40bb8b6e16bc3498a5280e31ae435880950d7a1aec18990910a8a00043708071017503b6025831681d737ec846406580060192073d1131a8d028635d92270a82173c00c82750ac205e48b380a081a31a5463b40afa122026a042cc8b012901d61b7808480cf06e4864403d807a019c057807517c22c2c190859516fd01d601e8067015e034403a80dd02b901d603a800308d501d66c3862300ea321c186809514160c4c01a8b4280eb4084311821300e9034677e807b8c460af400180650daa01ec2d684b70a5e0bcc3468f44815f034405780e71dfa0222073c0d1015e3bf419540d9889a136c2aa858881a3034405740d7887a0362068cb0b064e027454840af81a202bc40e801a81a302bc443889d0f4216b2057c7ff0036079c8968b0a80cf00f406880d700ce02bc4bd80e5953e006a057c665013b010c00d406781ae00f4068830d01ca019c5ef80af08a202740738b43059a03ac34786910d361aec35c8317012a08cc2c792050ffa201c4a184eb023503ae057806708a2027433286e5069212843ee802081d3203433782990691039e16987ee815f1144277855080cf1994021c0af00ce010a072c03d061a292206ec5990af222647df40d7807a035c19380d081af00f406b919101a1035e01e80d1061a460c06b83090656036639183490a4e07ec90880fe81af460c19591ab00320c2406ac61d0b32034e026804e81a30c34067c5931619033604e87b6807b2c3c01e8be3019a00f42798be2807b2c3c8be801b0c42015c1848613007a1664416836f070e2ec4506809f0dfa17a446b8bc30a6e2f72066d1c91705017e02f8178819717ac063c6b90d62179c04a40c58d624432061c6b10379017e35c80c300be0314021805f01861ae41a482b1056e1974060855f0dd1031634783490bc2211202fc0c300be1a4477b81c280bf031406180c700461ae42f2805e818f1ae430e8fd70af50316358853d0379030e77e834901861ba427e85210d62117c0de40c38abe0bf2038c095109e01c42998b3f006a281205dc5c119cd02e63738c6b1fb102ce05f8167069206640cd883d1ebe0c6a050c179003a0282058c9a9134e18cc4d640af8eea02b612291372382023418d81b90cad02ae30e801a8153040407d4069848a20740484045811a024c0b3816b048a418c0228068814f31ac06040a58a463c92051d2270ac22172050c8490aba0c6a04fc3e30c2d02768108018800f0bd484a80068137235c84a826e8083010458e40998642041204bc2b30ca219e2048c599111a0df42ec8134811f1b4c0c940898c4601bc8c54085898e20fa03dc065003100fe4e985a3040a43e450d803f13a60c9c19089bd13d60c241a48f25056e08d40c8831a807f01ec042803f0c3102164e98ac1010a286c044805713b902264fd807b010a286c178808914060b844e9808f143a1aec19389bd069211741588172811f274c0428a1b00f628444fd83291272023c4f88327137a3f8454f8a092436285a047c085143601ec17886a30d92207c3e987b913a628444fd8329127214b416e819902de2822044c6a30d92207c3dc8d47010f0dbc3094085a1f20812041c61b10f10206138866080ff00e459440138376004a03ec0b710b901ee4e985a30a4e0c9c79289bc80ef165c3159021009a1b7423782d3034101ce12d914080e32b945a340498b1e3e0201bc061162e01cc0248037162a0ae40388f85003501c64e6806100e22c5a01bc061162e00dc03b4043812e026201bc037038216640398621030e075440e80431f7e3e62030d0f9009100de01b85f300923fec03e4037939a00dc2f58b16806f01cc31589cd00f61acc7cc80370d950126564808100fe0ff40248b1100e6165c00d8b171ac6190c1578081038201fc56d8b0507a2020c58c8061162a2be43e08f011821020e186807d01032b241fe8a9f00e500be3dc87d3005d01fe024911d162101f600d8b1680c30124588807320421e040308af906e204e4238835e80c3012458880730c4e468400b919906de28f46c38b1910862c5c72d803107720b5431c8f0880932b2403985b90092015c58b86b7139a179c58a86271ac61e0416a902115f2084c030807f00fa01d458c407f80c21e0400e90210d963c4c2cc857910c60ee43b3825b1e1101f60e0858f0c7a070456d851d160a0abc1fe4049809201f458b4049861a01fc298807d162e01cc4e685e7162a358c3c090ed0f8200a4347804902ee364c28c407f80fa2c5c0398ac9156e2c6419786ad216a20d441b87b90ef21fc44e685e704062c1c58a82e70d0e358c274878121da2be400b868d200219141b78d931a8e070424a863d0b91) (q (ReplayFast.packedGroup 6 0x70c00e80a90035007649f801d00ae070c00fc5eb003d015e44e8056813318cc1e88d170d0a17e2044c01b00771664035803a803f007c044806b0035022600f801b0b3200ee06e81d4803f00ec2b6801f05da115a00fc3091dca00ec2b684570032021c103801e810f14840b783a11cd500ee044803720ae021c01d845681130ca4193808908ae00ec4dc408981ca24d482b80878102006a042cfd7006101ee29380b310b901be7f0803080d3361c37386e5012a14c4317838c80cb02b418340619aca00c202dc321009f013c04b846500b62a7c1b9405b86e62dc45b9846500b62d4c027806116da019401891cd061a2dda032c2af092e190a030c43d08c9016e56283270652293c6908978809f11ec5278ac516ea0ca40728978807b05bc018c04f1ac6013c87c804f09d200f402d8b6b00961a9c0188b790a76131c0308743107e0ea441b836f087213cc3e283d507810186027809700b62dfc01e862f0c6a18cc5bd8b7d223a1aac85f403180b600c421e882080b7013c6b1832115ee019455a803d065e013c2748ae9061a13cc02d80610ac61f042638cf680b70c84027809716162a1c02d40658d9a013a02fc6330381013e02f804f0bd601a44e5405f80d200c4032805f00de2c2a034c327009e019401889b7011217ac5484065809e006c54f803080bf006c027ca0b147e00c454f805917c22f7c01e86330c563ccc5eb85e7012a01dc8d08f99178201d45d7401f8b32187475b809f06ba007c02783da80bb18bc31a808480af188c25884490c8a44741c381130b320bdc211403180ae0ca41928ac706563bf458580cf1dfa2c2c7fd803100b744144e5405792be25ec02e899d0622257c4bd805700ba267402d8f891331016e4b789330622016a018c62b0062472202ec32b00e6266c2f5893280af257c4bd8ffb00ae267202dc5b900b900fe54f80688073036c3d9403585ae42b2006c00d006a18747998039003a00343488f11127d00e601a800d0c3a1a447998f110185003600d800d0d6200d4001807f239e1ac4001807f087a0312006c00d20ae00d2006c00d006a1ac401c81c1154e10f488540398d6200d4011800d0d76250c35c80950d7a1a6c01f858f00460274523843d1095003601a80230d621aec4a186b9012a000c3488327161a016c0e0858f20ae00345714035806a007401c804b064200d4358803900361ae457680650bca01fa01cc0350d361ae402f80390d92207c3dc86bb010e11642f2807a807300d400e801b0d7600e404c845900ca135a01cc01b00ca00e204cc05f006a026419086bd003a1aec47487b90902041c00e801b00ca2dfc29e898081331a6c22d86c9103e1ee4043c08708fd00d63588035013201e403f40998d621ae404a8035007f179c4ea40358d6200d401f80c7142500fe01a86b100be026401f832922ae1ac429e91830cca1ac435d891b0d220c640ad832704f63caa01fc0350d6200fc04c80350d621ae404a86bd0d761a6c3488f110a7a250c04d85e71431026e318858f0136027616688070ffa3e4c2f384ca81372cfc5a18339166902663588099103a0ca48d5915681331ac404c83290032455a04cc0350d62348401fc0c704d100d63588035177a01943588059232d00d635886b9012a017c35e86bb0d361a4403c8b4f17a20b3422c803517ea163c403868b0ffa1efc240832721aa2aac18b853d1a4208cc5f08f7d174100d635886bd169e00fc35c80950cbe00d41898043239d01e600286bb03b2016202fc6b10d76032402f807912360c9c54e84c714f901e63af807922de428203cc6b10d761af402f86590d72025404c809b03ea086403c85048137026431586b10d761af402f86590d7202542828313013600d204cc6b12346017e35d86b10192026400ec01d1dfa027200ec05f2356007405086e70dca080418c862903bd017e184805f017600642cc861d0142034a05dc30900be007437286e70142080418c85411a8a0b6c30e86d50a5e0e0c2bc405f803a1b943738fa50142035c751855904020c642a08d450d2e0b6c30e880b14a604ec33d86d4803b1a4405d80030612037c18c815503c2007402f40df8612035c05dc01b00ca1aec3488319054603ea05cd17f083e01f437840ab8abe05d48f240a1815602e42cc804d014202ec75b83e1109102ee2cc804d01d501ae6b2806a817302e4050cf25061245bc18b80a1063502e605586d50a82140c89b86e903d6355204bd0f900e6000c235807305f6188c84681df02a901ce81380730b320162039c8eb00b2020420381d4805300a43c0407185b61e0202cc05911d60dfc31585b1026201c402c80031e8a1914297902680e3016431585b111d60dfc02686150f0205ac18e8261047a05942454059802a18ac34a8597062e01cc038869506321e040bb864d09620162038c695062e08f418c859b20421edc0b381f70911005603886950d1a1b9c315809718d60052038c62b012e01c4637801480e3006c05c88eb0c5616c404b8efd0006361c05d86e71cca01c205dc62b009a23ac00186890dda0dfc30840b9890e3bf4186844081430c5446240818b32364c321407b80f62dbc1908afa80f743e457d8327150a01ec5e2862b06523ccc4c9407b80f62bec1938a850c560ca4759899280f72bec04a8ba7099a0c9c542805701020ca44c9830903de) (ReplayFast.packedGroup 6 0x19bc08885e7001d01ae00280aa8047116c011405b80023ccc05e801880a30004086402180023e940864001953e348403980150002008402d805109ba049c00a805f00d60254089801700f901ae00a807d00be04741e880770106047c78084bc80a3016c000807300422a7c02f8d21002a01f404e832101a6026c8d8805d009d008602d84dd00422a7c03980010b72044c03d805f1a4202b400b80cf0bce037a00bc3d10092005c6ce40218c56025402881f50041014637f8094800318ac36a8eb300a6003437380730c560004028836f0a623ccc00a8a9f00be348426e807d07a2047c08e8ead0fae046c3d3880880a32a7c1a488450fde00ce04880d0800301cc3158a9f00023acc1a48131108a1284048820e80032a7c02f80891a4201ac315801500e60004049808d1e663e6404a8051017e20ec828836d07462122000c089153e3484035862b1e66005402f807300660002044cd21002a01f619080fa80030f4400040338b6a18ac799831300fa0b4c7e3831f041e05ac019905080fb0c4c18f872120a100062da862b10d6053c7b384551f32085c66c80e100023074112812280b7014c79240518a620e04028863106420402028c58f1fd6016a01ac03503ee07d4315814d05b645bc18b4035806a113c315905700f63c942db838f06fe3b8c81088710baa1684422403580fa18ac01a86d5014e31dc34a8c6b1d7d00d601a8e371d7e139c298804300f6415c028862b012a45c401f80af00be01ac08980ad071a0f4422d8ccf0112080c07240ad81f2179c056409183720d240fd831a806b18ac7928801001a00d475f40518c56196c31f8090806b156409b8051006902ae06d832700fd029e0608051a3da0142040cd1b01ea3c9403b8043011602048d8805e80f301ec1a482c30e32137c0dc803d062e1c0403c409f9dfa046204ec07f023e0ca403d80f08107042c0628533018d01e627a856a80d713d41f340318a2e00c2033c55f0061016623a803080a7148401840438a3600c201fc61d007d00d60028874805f00140214025817202f41154015802a35940188025003600bc0518106805f348400a4025804a03ac00a8d1b006e04140648533030a027c01787e90aee10e4095891f0796040c6b04025849e00560128095002a18bc84c801a802b006c01280950c56005401b8f330172036200ac01b004a025435c80fd002a001403f843b006a1b9c8bf83490a620adc42280e9070202ac3e98052806b006c002807f01fa10ec2b68025012a165c315801500be043c337880d0f4a1ee4083803500620fdc1b788ea806b485c01a810500ce03aa012c09d003600142f3807e8037030c02c807300fe006c00a801d002a017c2cb807f01fa18ac03b8105004a3c8c8d88030804b0414315804d204200dc012843b075200c426280c908e6353200dc01b013901262c786a500920f4422d87fd2206220a033c0c901cd016682b805880bb179c03b809480b3016403f80c3006e009472a803080b3207402c402580ba017c54f802480bb473407e8d21004b027c01280ef002a017c33286d7003a13d402e81fd01d9017602e80eb0a6a15b417086a90bfe20d43e98df10302027419d85e70192117404a405da39a46a407e4025864a027a00ac245002a01fc77e810723820c6c0b38511055a02344144015813a005400dc5e70129005631082450cca2a7c0838043018601747d280ed0d5201ac018859f03aa0f2c00a88350db614c429a8543006e041418d8d1b0d7e319c88b8d410985005633280150186010c54f8106802b1f4c0358031048a005401b91691e4d00563e9806b006209143b980eb22d23baa002c0050036020c00a401b803600944508058804b01e405b80bf004a19cc37286e90d22029a012c079017e009406e80671ab9037600d802500320d2408b40d9813e0c9407740798036238c03c8a7e8047048406e401ba076075c00d80fd00460c9c07f402383ae04a200dc12f03ae008c018805f117e003406c8115003504be324812f02630034372412f8c362002094c6271e663bf408341278642034a034c16d006100d6233816f0069006e00d8068801f006c007405d80360172091c01b193d048600d89108017006c00540b1803602c2029c01b00a5025600d8094823f006c409411d8036208a08dc01b104d046600d81bc822f006c2c641158036250a089c01b0c95044600d827a821f006c554410d8036468a085c01b1791042600d910e820f006c87d410580362c02080c01b172903fe00d8a6c81fb006c57140fb80362d6207cc01b174103de00d893a81eb006c4c340f380362682078c01b135103be00d8ad081db006c55e40eb80362bca072c01b1671037e00d8a1e81bb006c53e40db80362aaa06bc01b14b5035600d8aae81a7006c5cc40cf80362fe2063c01b17a9031600d8be88187006c59640bb803626b2056c01b13e502a600d8a348143006c4df409f803625a204ec01b13a9026e00d89ec8117006c4cb4089803627f2043c01b131d017e00d81c100be442a038c08b1ae9017e02f843d00362a9c53d801b00be070403d918880bf006c0e0801906422e4c03887ee80af006c5558aa70c662aba00ec01b165a017c03f401b803600742e9805700360c2400e8a9f01a9015e00d8309003a2a7c043401f91ae3fb410c40178a6a005a00ec089003e)))) (q (q (ReplayFast.packedGroup 5 0x1acc0004075801a25b2039c00d170901c6006897c80db00345c4404f801a013a025c00d009501ae00689de80cf00345aa4065801a2d5a031c00d159501860068ace80bf00344e1405d801a2e4202dc00d13d101660068b8a80af00345984051801a2cca022c00d13c900ee0068a548073003452c4035801a2e5a019c00d171d00c644b8000805f13cc000402d861e0002015c30d0001009e0068321025900966b1800080471fb40664021948600f200ec6cd0001006e00684e4802b00344664013801a24fa008c287001b43e4000400b8c42019412283072382418c18d808f09fa0112002c6d10001000e2748001800a000c00080030016029400981188017000c092800b1dfa006c008832900ad002e001838b001500068d4800080070034009800302310036001800123560462001c015005600740018329001a00ec02b400d800a00ac00e8001001a00bc05180610dce41440198c6a803b00ac00e80050056000c332803500b60ca404080ba803b346c00040038006001404f801c80070084001801d800a004603f8329064e008c078400f8c56016402690e700610016028810680030004086811906920014013801d004211a4031800f1d8e04c2007c00503c21ae48bf802500220cdc01c4001801e017c00a802d06520004051834905620adc00280f101ea022c07b80cb0dce1b94298862f018206e4033831b046601b202cc69300b2190a007c621001e0054017810880af0004079802d1dfa02c405d8057011618ac07b85e7012a46847cc8075010d015e000805d01ed01361f28030805b0004083402b80b60462005c5790015007630e802680270004013861d0032015c36980131dbe0f4c6c583888027009c31180010c3a006402f80570026056c01e802b064e01fc00e80c30d0608840828531108d009e8d5802680570c9c07e4027805616640008085211a013401381f8805700048c54027804e00ac2d3802c80b70c9c009402d805a0924320861680af000430f8a7880270004009802380ae0254011800101b6179c050405780421c8c02b805a80c70d241a38a970b0e149c3d98f1500e201e202dc3890041015e21c8001004229e407f805f0046036c29380b31e660d2414c816301c642647cd80d500ae056c01e866f101a1f4c3fd809880472a3c010c001003200842cc85af009a0dfc3f640218002187400c401381ae0c84054400f810a003c1e58eb3001a00840008f330032043437286e700c61b541a48e830c16008c18c8a810d320644828913f002612940a840238002077a007c0011d66008c02d80951e660034002810d0dca13fc68f862f0fae0d2437d829900d6) (ReplayFast.packedGroup 4 0x3484001800500f6022400580150026070457086ff18ee10f458e87f70d26166c00340138006001403d80890016005419086ff18ee10f402e806500b21a4c2cd8039000f005c029804c800b00cc003802f000e00540098321003207043198033003a1bfc690843d003e0b9401b80050bce01bc8e68adc8033003400580068027001c012801309620042009c007004a00cc37f8d210bce019a003c033002a00740158013211a006403f80790712020431980870776196c003402580660094017c6ff0bce01f2012c033004a179c21e86ff00e5009621d80150006012c7e7836f005e0092019c015004e006c01a8321211a348421e805b00d600cc0224035a11a348421e81c1138a00dc019d1cd00a600f40074015806600ac00a8b2b0bce00c45904033805600540188321006a179c019404f9f5a014201cc0390c7a18d431781c1238200040444025804a013a01cc3270c7a18d419085b90dae000402e803f007100160a38004805f131c048402d800a01e401680851f3900160178004809b00f402640919e5a351a013c02707d6017a006c00d05b1000604b8000811f003405a408d801a11aa045c00d102d02260068886810f224c0004085801a151a041d15b00010206543800080ff00343f5407d801a104203dc00d21b501e6278800080ef)) (q (ReplayFast.packedGroup 3 0x20c03b800700fa179c01340099e4a001404180771b1a00240238055005900360018015000e004c01b808300ee1e5c00681c10fee01dc00b832320ae0044315801b0bce28ba008c6d51e66010c008804900f9003600980370c3a3ccc006401780be179c0314013800e004c01385e7006201f2009c56d000a004c6c6808d0af20154011401385760012005c15b0041001e044801d009e001c03d8005002a0074315902103ee00c40058061163a0104197803905d20b2c8f4814c8017000c002862b006207dc810801506422a7c032805900ba00e40a6800b0092022a005c05300d2003a003cd2100f50016002808900f6) (q (ReplayFast.packedGroup 2 0xac0098011064e0c842f3804b007601cc01f806d065201c40058d2100ce4734029800e8023004400c4013803a005c00f808f003a0024006800503ee0ca40098074803f0c840064019801a00741908056802f00240068015000a0cbc1938011007607dc1948071002700a401140118bce001a004c0090a4e) (ReplayFast.packedGroup 0 0x2001400180270576006c001c031000600240068015000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32053 : (runProg 6 (evenMask 217) (s32053,get4 s32053 0) p32053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h69 h76 h80 h84 h90 h93 h95 h100 h103 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3808,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R Z5158 u84 84),Z924,Z924⟩,⟨Z1952,Z6761,Z1952,Z1952⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4211,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5277,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7275,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z2940 57)⟩,⟨⟨Z436,Z4606,Z436,Z436⟩,⟨(R Z1389 u95 95),(R Z5388 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2323,Z7837,Z2323,Z2323⟩,Z3341⟩,⟨⟨(R u30 Z655 30),Z4988,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u114 Z1744 114),Z5630,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2485,Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5193 u90 90),Z973,Z973⟩,⟨Z1975,Z6866,Z1975,Z1975⟩,(R u126 Z2807 126)⟩,⟨⟨(R Z297 u69 69),(R Z4278 u90 90),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1193,Z5304,Z1193,Z1193⟩,⟨Z2212,(R Z7483 u80 80),Z2212,Z2212⟩,(R u57 Z3021 57)⟩,⟨⟨Z509,Z4706,Z509,Z509⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5411 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u126 Z2384 126),Z3388⟩,⟨⟨Z705,Z5040,Z705,Z705⟩,⟨Z1791,Z5750,Z1791,Z1791⟩,(R u121 Z2547 121),Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1054 93),Z5215,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2053 u36 36),Z6897,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2842⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4338,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R Z1230 u84 84),(R Z5341 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2240,(R Z7593 u28 28),Z2240,Z2240⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z580 76),Z4922,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u30 Z1620 30),Z5480,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2411,Z3446⟩,⟨⟨Z768,(R (R Z5073 u84 84) u90 90),Z768,Z768⟩,⟨(R (R u100 Z1865 100) u116 116),Z5794,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u52 Z2623 52),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5259,Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z7097 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2876 u103 103)⟩,⟨⟨(R u71 Z367 71),Z4458,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5370 u90 90),Z1341,Z1341⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z7742 u28 28),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3254⟩,⟨⟨(R Z623 u29 29),(R Z4945 u90 90),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1695 65),Z5612,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2446,Z3517⟩,⟨⟨(R u65 Z847 65),(R Z5117 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,Z5835,Z1914,Z1914⟩,(R Z2664 u116 116),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R Z5169 u84 84),Z938,Z938⟩,⟨Z1957,(R Z6796 u28 28),Z1957,Z1957⟩,Z2757⟩,⟨⟨Z270,Z4223,Z270,Z270⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u122 122),(R Z7322 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2947 57)⟩,⟨⟨Z460,Z4631,Z460,Z460⟩,⟨(R Z1393 u95 95),(R Z5393 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2332,Z3355⟩,⟨⟨Z663,Z5012,Z663,Z663⟩,⟨(R u100 Z1751 100),Z5643,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2505 u80 80) u128 128),Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z980 52),(R Z5199 u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨(R u7 Z306 7),(R Z4295 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1203,Z5309,Z1203,Z1203⟩,⟨Z2222,(R Z7512 u28 28),Z2222,Z2222⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z518 u12 12),(R (R Z4905 u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u126 Z2391 126),Z3415⟩,⟨⟨(R u7 Z714 7),Z5054,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1805,Z5758,Z1805,Z1805⟩,(R u114 Z2592 114),Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4058 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1067 93),Z5221,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u100 Z2068 100),(R (R Z6936 u28 28) u80 80),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2853⟩,⟨⟨(R u7 Z337 7),Z4366,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1234 u84 84),(R Z5345 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2245,(R Z7601 u95 95),Z2245,Z2245⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z587 76),Z4929,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z5500,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩,Z2423,Z3470⟩,⟨⟨(R Z780 u12 12),(R (R Z5079 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5800,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2639,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,Z5264,Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z7149,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u52 Z2885 52)⟩,⟨⟨(R u1 Z389 1),Z4546,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5374 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2282 100),(R Z7753 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨Z629,(R Z4950 u90 90),Z629,Z629⟩,⟨(R u65 Z1703 65),Z5616,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2452 u103 103),Z3528⟩,⟨⟨(R u65 Z854 65),(R Z5123 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1922 u69 69),Z5852,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u52 Z2675 52),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R Z5175 u84 84),Z958,Z958⟩,⟨Z1965,Z6811,Z1965,Z1965⟩,(R Z2766 u125 125)⟩,⟨⟨Z289,Z4246,Z289,Z289⟩,⟨(R u71 Z1165 71),Z5289,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R Z7416 u80 80),Z2194,Z2194⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z470 76),Z4655,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),(R Z5398 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2342 u125 125),Z3373⟩,⟨⟨Z685,Z5022,Z685,Z685⟩,⟨(R u114 Z1757 114),Z5647,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u57 Z2522 57),Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z989 52),(R Z5204 u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1993 7),Z6889,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2826⟩,⟨⟨(R u7 Z316 7),(R Z4302 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5314 u90 90),Z1210,Z1210⟩,⟨Z2230,(R Z7578 u28 28),Z2230,Z2230⟩,(R u121 Z3045 121)⟩,⟨⟨(R u76 Z525 76),(R Z4912 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1563,Z5438,Z1563,Z1563⟩,Z2401,Z3424⟩,⟨⟨(R u7 Z722 7),(R Z5060 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1848 100),Z5767,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R u114 Z2608 114) u116 116) u122 122),Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨(R u100 Z2075 100),(R Z6995 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2860⟩,⟨⟨(R u7 Z341 7),Z4434,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1251 57),(R Z5350 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2267 u12 12) u36 36),Z7626,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4934,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1666 1),Z5598,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2430,Z3489⟩,⟨⟨(R u1 Z814 1),(R (R Z5084 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5814,Z1879,Z1879⟩,Z2656,Z3733⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4171 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1126 u94 94),Z5268,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),Z7216,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2908⟩,⟨⟨(R u65 Z418 65),Z4570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5379 u90 90),Z1369,Z1369⟩,⟨(R u76 Z2287 76),(R Z7778 u95 95),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3321⟩,⟨⟨(R u93 Z637 93),Z4963,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1717,Z5621,Z1717,Z1717⟩,Z2461,Z3551⟩,⟨⟨Z875,(R Z5145 u84 84),Z875,Z875⟩,⟨Z1928,Z5867,Z1928,Z1928⟩,(R u52 (R (R Z2692 u36 36) u50 50) 52),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5188 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1971,Z6835,Z1971,Z1971⟩,(R Z2771 u125 125)⟩,⟨⟨Z293,(R Z4254 u90 90),Z293,Z293⟩,⟨Z1182,Z5294,Z1182,Z1182⟩,⟨Z2204,(R Z7464 u80 80),Z2204,Z2204⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u76 Z481 76),Z4695,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R Z5402 u90 90),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,(R Z2347 u125 125),Z3382⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5031,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1787 u36 36),Z5652,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 (R u114 Z2538 114) 121),Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1047 u29 29),Z5209,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2030,Z6893,Z2030,Z2030⟩,Z2833⟩,⟨⟨(R u71 Z321 71),(R Z4311 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,(R Z5323 u90 90),Z1223,Z1223⟩,⟨Z2236,(R Z7589 u28 28),Z2236,Z2236⟩,(R u121 Z3055 121)⟩,⟨⟨Z535,(R Z4918 u84 84),Z535,Z535⟩,⟨Z1578,Z5471,Z1578,Z1578⟩,Z2406,Z3430⟩,⟨⟨(R u71 Z746 71),(R Z5066 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1855 100),Z5780,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2613,Z3708⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,⟨(R Z1099 u54 54),Z5244,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2086 57),Z7031,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2869⟩,⟨⟨(R u71 Z361 71),Z4443,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5365 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u76 Z2272 76),(R Z7691 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3231⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4941 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1675 1),Z5606,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2437,Z3501⟩,⟨⟨(R u1 Z827 1),(R Z5095 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1894,Z5829,Z1894,Z1894⟩,(R Z2660 u116 116),Z3739⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4182 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u7 Z1132 7),Z5273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z7223,Z2136,Z2136⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u65 Z427 65),Z4590,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,(R Z5383 u90 90),Z1377,Z1377⟩,⟨(R (R Z2316 u46 46) u61 61),Z7812,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3326⟩,⟨⟨(R Z647 u69 69),Z4982,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1736 u36 36) u50 50),Z5625,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R (R Z2477 u46 46) u64 64),Z3575⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5152 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5872,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2740 u54 54) u61 61),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3818,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,(R Z5162 u84 84),Z926,Z926⟩,⟨Z1953,(R Z6790 u80 80),Z1953,Z1953⟩,Z2748⟩,⟨⟨Z247,Z4214,Z247,Z247⟩,⟨(R u7 Z1143 7),Z5278,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7286,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z2941 57)⟩,⟨⟨Z440,Z4614,Z440,Z440⟩,⟨(R Z1390 u95 95),(R Z5389 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2325,Z7843,Z2325,Z2325⟩,Z3351⟩,⟨⟨Z657,Z4989,Z657,Z657⟩,⟨(R u114 Z1746 114),Z5631,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z2501 u128 128),Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z974 52),(R Z5195 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1976,Z6878,Z1976,Z1976⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨(R Z298 u69 69),(R Z4282 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1195,Z5305,Z1195,Z1195⟩,⟨Z2213,Z7490,Z2213,Z2213⟩,(R u57 Z3022 57)⟩,⟨⟨Z512,Z4707,Z512,Z512⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5412 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u126 Z2386 126),Z3390⟩,⟨⟨(R u7 Z707 7),Z5048,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1793 100),Z5753,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2548 121),Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3967,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1056,Z5218,Z1056,Z1056⟩,⟨(R Z2055 u36 36),Z6898,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2848⟩,⟨⟨Z334,Z4342,Z334,Z334⟩,⟨(R Z1231 u84 84),(R Z5342 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2241,(R Z7594 u28 28),Z2241,Z2241⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z581 76),Z4924,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),Z5486,(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,Z2413,Z3447⟩,⟨⟨Z774,(R (R Z5075 u84 84) u90 90),Z774,Z774⟩,⟨(R (R u100 Z1867 100) u116 116),Z5795,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2625,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,Z5260,Z1112,Z1112⟩,⟨(R u57 Z2099 57),Z7100,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z2877 u103 103)⟩,⟨⟨(R u71 Z370 71),Z4462,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1353,(R Z5371 u90 90),Z1353,Z1353⟩,⟨(R u76 Z2278 76),(R Z7743 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z625 u29 29),(R Z4947 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1698 65),Z5613,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2448 u103 103),Z3519⟩,⟨⟨(R u65 Z849 65),(R Z5118 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5837,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z2665,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R Z5170 u84 84),Z940,Z940⟩,⟨Z1959,Z6805,Z1959,Z1959⟩,Z2758⟩,⟨⟨Z284,Z4235,Z284,Z284⟩,⟨(R u7 Z1149 7),Z5285,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u122 122),Z7329,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z461 u12 12),Z4642,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5394 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2334,Z3357⟩,⟨⟨(R u30 Z664 30),Z5014,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z5644,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,(R (R Z2506 u80 80) u128 128),Z3637⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R Z5200 u90 90),Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z6886 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨(R u7 Z309 7),(R Z4297 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1205,Z5310,Z1205,Z1205⟩,⟨Z2224,Z7521,Z2224,Z2224⟩,(R u57 Z3032 57)⟩,⟨⟨Z519,(R Z4906 u84 84),Z519,Z519⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5416 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u126 Z2393 126),Z3417⟩,⟨⟨(R u7 Z716 7),Z5055,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u103 103),Z5759,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u114 Z2596 114),Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4062,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u69 69),Z5236,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u100 Z2069 100),(R Z6961 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2855⟩,⟨⟨(R u7 Z338 7),Z4425,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5347 u90 90),Z1235,Z1235⟩,⟨Z2248,Z7614,Z2248,Z2248⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u76 Z588 76),Z4930,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5501,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z2425,Z3471⟩,⟨⟨Z782,(R (R Z5080 u84 84) u90 90),Z782,Z782⟩,⟨Z1871,Z5808,Z1871,Z1871⟩,Z2651,Z3726⟩⟩,⟨⟨⟨Z141,(R Z4158 u84 84),Z141,Z141⟩,⟨Z1121,Z5265,Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z7155,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2888⟩,⟨⟨(R u1 Z392 1),Z4554,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5375 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7754 u28 28),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3317⟩,⟨⟨(R u93 Z631 93),(R Z4951 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1704 65),Z5617,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2453 u103 103),Z3545⟩,⟨⟨(R u65 Z856 65),(R Z5124 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5863,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u52 Z2684 52),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R Z5176 u84 84),Z961,Z961⟩,⟨Z1966,Z6815,Z1966,Z1966⟩,(R Z2767 u125 125)⟩,⟨⟨Z290,Z4247,Z290,Z290⟩,⟨(R u71 Z1167 71),Z5290,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z7418 u80 80),Z2196,Z2196⟩,(R u121 Z2961 121)⟩,⟨⟨Z473,Z4662,Z473,Z473⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5399 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2344 u125 125),Z3375⟩,⟨⟨Z687,Z5024,Z687,Z687⟩,⟨(R u114 Z1758 114),Z5648,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u57 Z2524 57),Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5205 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2827⟩,⟨⟨(R u7 Z317 7),(R Z4306 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,(R Z5316 u90 90),Z1212,Z1212⟩,⟨Z2232,Z7581,Z2232,Z2232⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z526 76),(R Z4913 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1571,Z5440,Z1571,Z1571⟩,Z2402,Z3425⟩,⟨⟨(R u7 Z723 7),(R Z5062 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1849 100),Z5769,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R (R u114 Z2610 114) u116 116) u122 122),Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨Z2076,(R Z6996 u28 28),Z2076,Z2076⟩,Z2862⟩,⟨⟨(R u7 Z342 7),Z4438,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5351 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2268 u12 12) u36 36),Z7627,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4935,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1668 1),Z5599,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2431,Z3491⟩,⟨⟨(R u1 Z817 1),(R (R Z5085 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5815,Z1885,Z1885⟩,Z2657,Z3735⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4177 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1127 u94 94),Z5269,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),(R Z7217 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2914⟩,⟨⟨(R u65 Z421 65),Z4571,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R Z5380 u90 90),Z1370,Z1370⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7779 u95 95),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3322⟩,⟨⟨Z638,Z4964,Z638,Z638⟩,⟨Z1730,Z5622,Z1730,Z1730⟩,Z2463,Z3564⟩,⟨⟨(R Z887 u50 50),(R Z5146 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1931,Z5868,Z1931,Z1931⟩,Z2719,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5190 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1972,Z6838,Z1972,Z1972⟩,(R u126 Z2800 126)⟩,⟨⟨(R Z294 u69 69),(R Z4262 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1187,Z5295,Z1187,Z1187⟩,⟨Z2207,(R Z7465 u80 80),Z2207,Z2207⟩,Z3018⟩,⟨⟨Z484,Z4699,Z484,Z484⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z5408 u90 90),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,(R u126 Z2377 126),Z3384⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5033,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1788 u36 36),Z5723,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 (R u114 Z2541 114) 121),Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3911 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u29 29),Z5211,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2044,Z6894,Z2044,Z2044⟩,Z2834⟩,⟨⟨(R u71 Z327 71),Z4318,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R Z5324 u90 90),Z1224,Z1224⟩,⟨Z2237,(R Z7590 u28 28),Z2237,Z2237⟩,(R u121 Z3056 121)⟩,⟨⟨Z545,(R Z4919 u84 84),Z545,Z545⟩,⟨(R Z1579 u29 29),Z5476,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2407,Z3441⟩,⟨⟨(R u71 Z749 71),(R Z5068 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1857 100),Z5781,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u52 Z2616 52),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4118,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5245,Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z7058 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2872 u103 103)⟩,⟨⟨(R u71 Z363 71),Z4450,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5366 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u100 Z2273 100),(R Z7692 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z599,(R Z4942 u90 90),Z599,Z599⟩,⟨(R u65 Z1689 65),Z5608,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2439,Z3503⟩,⟨⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z5830,Z1897,Z1897⟩,(R Z2661 u116 116),Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4186 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5274,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z7224,Z2145,Z2145⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4594,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5385 u90 90),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),Z7827,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3335⟩,⟨⟨Z652,Z4983,Z652,Z652⟩,⟨(R (R Z1738 u36 36) u50 50),Z5627,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,(R (R Z2480 u46 46) u64 64),Z3579⟩,⟨⟨Z917,(R Z5154 u84 84),Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),Z6713,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2741 u54 54) u61 61),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R Z5163 u84 84),Z932,Z932⟩,⟨Z1954,Z6793,Z1954,Z1954⟩,Z2749⟩,⟨⟨Z268,Z4221,Z268,Z268⟩,⟨(R u7 Z1145 7),Z5280,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u122 122),Z7287,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z2945 57)⟩,⟨⟨Z450,Z4618,Z450,Z450⟩,⟨Z1391,(R Z5390 u90 90),Z1391,Z1391⟩,⟨Z2326,Z7847,Z2326,Z2326⟩,Z3352⟩,⟨⟨(R u30 Z658 30),Z4990,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1749 100),Z5633,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2503 u80 80) u128 128),Z3632⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5197 u90 90),Z976,Z976⟩,⟨(R u7 Z1981 7),Z6882,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z304 7),(R Z4286 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,Z5307,Z1197,Z1197⟩,⟨Z2216,(R Z7491 u28 28),Z2216,Z2216⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z514 u12 12),Z4730,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5413 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u126 Z2388 126),Z3412⟩,⟨⟨(R u7 Z710 7),Z5049,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1794 100),Z5754,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2550 121),Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4050 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1058 93),Z5219,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2056 u36 36),Z6900,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2850⟩,⟨⟨(R u7 Z335 7),Z4350,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,(R Z5343 u90 90),Z1232,Z1232⟩,⟨Z2242,(R Z7596 u28 28),Z2242,Z2242⟩,Z3069⟩,⟨⟨(R u76 Z582 76),Z4927,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5489,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,Z2418,Z3449⟩,⟨⟨Z778,(R (R Z5077 u84 84) u90 90),Z778,Z778⟩,⟨(R (R u100 Z1868 100) u116 116),Z5797,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2629,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z7104,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2878⟩,⟨⟨(R Z386 u80 80),Z4466,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1358,(R Z5372 u90 90),Z1358,Z1358⟩,⟨(R u100 Z2279 100),(R Z7747 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨Z626,(R Z4948 u90 90),Z626,Z626⟩,⟨(R u65 Z1700 65),Z5614,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2449 u103 103),Z3521⟩,⟨⟨(R u65 Z851 65),(R Z5120 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5844,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u52 Z2671 52),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,(R Z5171 u84 84),Z942,Z942⟩,⟨Z1960,Z6807,Z1960,Z1960⟩,Z2761⟩,⟨⟨Z287,Z4242,Z287,Z287⟩,⟨(R u71 Z1158 71),Z5287,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u122 122),Z7392,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z462 u12 12),Z4646,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,(R Z5395 u90 90),Z1427,Z1427⟩,Z2336,Z3359⟩,⟨⟨(R u30 Z666 30),Z5018,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1753 100),Z5645,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2507,Z3641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u52 Z983 52),(R Z5201 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1990 7),Z6887,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z314 7),(R Z4298 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1206,Z5311,Z1206,Z1206⟩,⟨Z2226,Z7561,Z2226,Z2226⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z522 76),(R Z4908 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1558,(R Z5417 u90 90),Z1558,Z1558⟩,(R u126 Z2394 126),Z3420⟩,⟨⟨(R u7 Z719 7),Z5056,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1845 100),Z5761,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u114 Z2605 114),Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5237,Z1076,Z1076⟩,⟨(R u100 Z2073 100),(R Z6982 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2856⟩,⟨⟨(R u7 Z339 7),Z4426,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5348 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z7615,Z2254,Z2254⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u76 Z592 76),Z4932,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1659,Z5505,Z1659,Z1659⟩,Z2426,Z3472⟩,⟨⟨(R Z783 u12 12),(R (R Z5081 u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1873,Z5809,Z1873,Z1873⟩,Z2652,Z3727⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4162 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1123 u94 94),Z5266,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),Z7158,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u52 Z2897 52)⟩,⟨⟨(R u1 Z398 1),Z4558,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z5377 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u100 Z2285 100),(R Z7759 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3318⟩,⟨⟨Z632,Z4953,Z632,Z632⟩,⟨Z1706,Z5618,Z1706,Z1706⟩,Z2454,Z3547⟩,⟨⟨Z859,(R Z5125 u84 84),Z859,Z859⟩,⟨Z1924,Z5864,Z1924,Z1924⟩,(R u52 (R (R Z2687 u36 36) u50 50) 52),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R Z5184 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,Z6817,Z1968,Z1968⟩,(R Z2769 u125 125)⟩,⟨⟨Z291,Z4249,Z291,Z291⟩,⟨(R u71 Z1171 71),Z5291,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R Z7420 u80 80),Z2198,Z2198⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z477 76),Z4666,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1490 93),(R Z5400 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2345 u125 125),Z3376⟩,⟨⟨Z696,Z5026,Z696,Z696⟩,⟨Z1765,Z5650,Z1765,Z1765⟩,(R u57 Z2525 57),Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u29 29),(R Z5206 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1996 7),(R Z6891 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2830⟩,⟨⟨(R u71 Z319 71),(R Z4309 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,(R Z5319 u90 90),Z1217,Z1217⟩,⟨Z2233,Z7584,Z2233,Z2233⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z529 76),(R Z4914 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1574 u29 29),Z5462,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2404,Z3427⟩,⟨⟨(R u7 Z725 7),(R Z5063 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1851 100),Z5771,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R u114 Z2611 114) u122 122),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1084 30),Z5242,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2080 u103 103),(R Z6997 u28 28),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z2864⟩,⟨⟨(R u7 Z343 7),Z4441,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R Z5363 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,Z7629,Z2269,Z2269⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z596 76),Z4936,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1669 1),Z5603,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2433,Z3498⟩,⟨⟨(R u1 Z823 1),(R (R Z5086 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z5816,Z1888,Z1888⟩,Z2658,Z3737⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4178 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1128 u94 94),Z5270,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),(R Z7218 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2920⟩,⟨⟨(R u65 Z422 65),Z4582,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R Z5381 u90 90),Z1375,Z1375⟩,⟨Z2295,(R Z7790 u95 95),Z2295,Z2295⟩,Z3323⟩,⟨⟨(R u93 Z641 93),Z4980,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1734 u36 36),Z5623,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2472,Z3572⟩,⟨⟨(R u114 Z897 114),(R Z5148 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1937,Z5869,Z1937,Z1937⟩,Z2731,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5191 u84 84),Z969,Z969⟩,⟨Z1973,(R Z6842 u28 28),Z1973,Z1973⟩,(R u126 (R u114 Z2803 114) 126)⟩,⟨⟨(R Z295 u69 69),(R Z4270 u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1189,Z5296,Z1189,Z1189⟩,⟨Z2209,(R Z7471 u80 80),Z2209,Z2209⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z491 u90 90),Z4702,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5409 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u126 Z2380 126),Z3385⟩,⟨⟨(R Z703 u94 94),Z5034,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1789 u36 36),Z5744,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 (R u114 Z2542 114) 121),Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3923,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1051 93),Z5212,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2045,Z6895,Z2045,Z2045⟩,Z2836⟩,⟨⟨(R u71 Z328 71),Z4330,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R Z5325 u90 90),Z1228,Z1228⟩,⟨Z2238,(R Z7591 u28 28),Z2238,Z2238⟩,(R u121 Z3057 121)⟩,⟨⟨(R u76 Z574 76),(R Z4920 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1606,Z5478,Z1606,Z1606⟩,Z2408,Z3443⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z5070 u84 84),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R u100 Z1859 100),Z5786,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u52 Z2619 52),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4122 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5246,Z1105,Z1105⟩,⟨(R u57 Z2091 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z2874 u103 103)⟩,⟨⟨(R u71 Z364 71),Z4451,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1294 30),(R Z5368 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2274,Z7714,Z2274,Z2274⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z620 u29 29),(R Z4943 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1692 65),Z5609,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2440,Z3505⟩,⟨⟨(R u65 Z843 65),(R Z5099 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,Z5831,Z1903,Z1903⟩,(R Z2662 u116 116),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z7244,Z2151,Z2151⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u65 Z430 65),Z4602,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R Z5386 u90 90),Z1387,Z1387⟩,⟨(R (R Z2319 u46 46) u61 61),Z7829,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3337⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨(R u100 Z1740 100),Z5628,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2481,Z3609⟩,⟨⟨Z919,(R Z5155 u84 84),Z919,Z919⟩,⟨(R (R Z1950 u46 46) u54 54),Z6718,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z2743 u54 54) u61 61),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R Z5167 u84 84),Z935,Z935⟩,⟨Z1955,Z6795,Z1955,Z1955⟩,Z2755⟩,⟨⟨Z269,Z4222,Z269,Z269⟩,⟨(R u7 Z1146 7),Z5281,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u122 122),(R (R Z7297 u28 28) u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z2946 57)⟩,⟨⟨Z459,Z4630,Z459,Z459⟩,⟨(R Z1392 u95 95),(R Z5392 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2330,Z7850,Z2330,Z2330⟩,Z3353⟩,⟨⟨(R u30 Z660 30),Z5010,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z5636,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,(R (R Z2504 u80 80) u128 128),Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z977 52),(R Z5198 u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1984 7),Z6884,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z305 7),(R Z4294 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1200,Z5308,Z1200,Z1200⟩,⟨Z2220,Z7500,Z2220,Z2220⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z515 u12 12),(R Z4904 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5414 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u126 Z2390 126),Z3413⟩,⟨⟨(R u7 Z713 7),Z5052,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1799 100),Z5756,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2551 121),Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),Z5220,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u100 Z2067 100),(R Z6922 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2852⟩,⟨⟨(R u7 Z336 7),Z4362,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1233 u84 84),(R Z5344 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2243,(R Z7598 u95 95),Z2243,Z2243⟩,Z3071⟩,⟨⟨(R u76 Z586 76),Z4928,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z5492,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩,Z2422,Z3469⟩,⟨⟨(R Z779 u12 12),(R (R Z5078 u84 84) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5799,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2632,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,Z5263,Z1115,Z1115⟩,⟨(R u121 Z2115 121),Z7106,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u52 Z2884 52)⟩,⟨⟨Z387,Z4535,Z387,Z387⟩,⟨(R Z1362 u28 28),(R Z5373 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2281 76),(R Z7751 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨(R u93 Z628 93),(R Z4949 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2451 u103 103),Z3524⟩,⟨⟨(R u65 Z853 65),(R Z5122 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5845,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u52 Z2673 52),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5173 u84 84),Z943,Z943⟩,⟨Z1963,(R Z6808 u28 28),Z1963,Z1963⟩,Z2764⟩,⟨⟨Z288,Z4245,Z288,Z288⟩,⟨(R u71 Z1161 71),Z5288,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,(R (R Z7413 u28 28) u80 80),Z2189,Z2189⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z467 76),Z4654,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1430 76),(R Z5396 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2339,Z3372⟩,⟨⟨Z683,Z5019,Z683,Z683⟩,⟨(R u114 (R u100 Z1754 100) 114),Z5646,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,(R u57 Z2518 57),Z3642⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u52 Z986 52),(R Z5203 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1992 7),Z6888,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2825⟩,⟨⟨(R u7 Z315 7),(R Z4299 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1207,Z5312,Z1207,Z1207⟩,⟨Z2228,(R Z7568 u28 28),Z2228,Z2228⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z523 76),(R Z4911 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1560,Z5434,Z1560,Z1560⟩,Z2396,Z3422⟩,⟨⟨(R u7 Z720 7),(R (R Z5057 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1846 100),Z5766,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R u114 Z2607 114) u116 116) u122 122),Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5238,Z1077,Z1077⟩,⟨(R u100 Z2074 100),(R Z6993 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2858⟩,⟨⟨(R u7 Z340 7),Z4430,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),(R Z5349 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2264 u12 12) u36 36),Z7622,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4933,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1663 1),Z5506,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2428,Z3475⟩,⟨⟨Z811,(R (R Z5083 u84 84) u90 90),Z811,Z811⟩,⟨Z1874,Z5810,Z1874,Z1874⟩,Z2655,Z3729⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4170 u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1124 u94 94),Z5267,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),(R Z7199 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4562,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1366 u28 28),(R Z5378 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7763 u28 28),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3319⟩,⟨⟨(R u93 Z635 93),Z4958,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1712,Z5620,Z1712,Z1712⟩,Z2459,Z3550⟩,⟨⟨Z864,(R Z5126 u84 84),Z864,Z864⟩,⟨Z1925,Z5866,Z1925,Z1925⟩,(R u52 (R (R Z2689 u36 36) u50 50) 52),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R Z5187 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,(R Z6829 u28 28),Z1969,Z1969⟩,(R Z2770 u125 125)⟩,⟨⟨Z292,Z4251,Z292,Z292⟩,⟨(R u71 Z1174 71),Z5293,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R (R Z7446 u28 28) u80 80),Z2200,Z2200⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z479 76),Z4670,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z5401 u90 90),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,(R Z2346 u125 125),Z3380⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5027,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1779,Z5651,Z1779,Z1779⟩,(R u121 (R u114 Z2535 114) 121),Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5207 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z6892 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2832⟩,⟨⟨(R u71 Z320 71),(R Z4310 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5320 u90 90),Z1222,Z1222⟩,⟨Z2235,(R (R Z7588 u28 28) u95 95),Z2235,Z2235⟩,(R u121 Z3048 121)⟩,⟨⟨Z531,(R Z4916 u84 84),Z531,Z531⟩,⟨(R Z1577 u29 29),Z5466,(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2405,Z3428⟩,⟨⟨(R u71 Z742 71),(R Z5065 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1853 100),Z5772,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R (R u114 Z2612 114) u116 116) u122 122),Z3707⟩⟩,⟨⟨⟨Z87,Z4103,Z87,Z87⟩,⟨Z1088,Z5243,Z1088,Z1088⟩,⟨Z2083,Z7024,Z2083,Z2083⟩,Z2866⟩,⟨⟨(R u7 Z344 7),Z4442,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5364 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2270 100),(R Z7690 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3211⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4939 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1672 1),Z5605,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2434,Z3500⟩,⟨⟨(R u1 Z825 1),(R (R Z5087 u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,Z5821,Z1893,Z1893⟩,Z2659,Z3738⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4179 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1129,Z5272,Z1129,Z1129⟩,⟨Z2131,Z7220,Z2131,Z2131⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4586,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R Z5382 u90 90),Z1376,Z1376⟩,⟨Z2310,(R Z7791 u95 95),Z2310,Z2310⟩,Z3324⟩,⟨⟨(R u93 Z644 93),Z4981,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1735 u36 36) u50 50),Z5624,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R (R Z2475 u46 46) u64 64),Z3574⟩,⟨⟨(R u114 Z909 114),(R Z5150 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5871,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2735,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R Z5192 u84 84),Z971,Z971⟩,⟨Z1974,(R Z6844 u28 28),Z1974,Z1974⟩,(R u126 Z2806 126)⟩,⟨⟨(R Z296 u69 69),(R Z4274 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1191,Z5297,Z1191,Z1191⟩,⟨Z2210,(R Z7476 u80 80),Z2210,Z2210⟩,(R u57 Z3020 57)⟩,⟨⟨Z493,Z4703,Z493,Z493⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5410 u90 90),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,(R u126 Z2382 126),Z3386⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5039,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1790 u36 36),Z5745,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2544 121),Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3939,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,Z5214,Z1053,Z1053⟩,⟨(R Z2052 u36 36),Z6896,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2839⟩,⟨⟨(R u71 Z330 71),Z4334,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R Z5326 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2239,(R Z7592 u28 28),Z2239,Z2239⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z576 76),(R Z4921 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1614,Z5479,Z1614,Z1614⟩,Z2409,Z3445⟩,⟨⟨Z761,(R Z5071 u84 84),Z761,Z761⟩,⟨(R u100 Z1862 100),Z5793,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u52 Z2620 52),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,Z5258,Z1106,Z1106⟩,⟨(R u57 Z2093 57),(R Z7079 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z2875 u103 103)⟩,⟨⟨(R u71 Z366 71),Z4454,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5369 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2275 76),Z7727,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z621,(R Z4944 u90 90),Z621,Z621⟩,⟨(R u65 Z1694 65),Z5610,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2443,Z3506⟩,⟨⟨(R u65 Z845 65),(R Z5116 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,Z5833,Z1905,Z1905⟩,(R Z2663 u116 116),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4209,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5276,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7254 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z431 65),Z4603,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u95 95),(R Z5387 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7833,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3339⟩,⟨⟨Z654,Z4987,Z654,Z654⟩,⟨(R u114 (R u100 Z1741 100) 114),Z5629,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,Z2482,Z3610⟩,⟨⟨Z922,(R Z5156 u84 84),Z922,Z922⟩,⟨Z1951,Z6745,Z1951,Z1951⟩,(R (R Z2744 u54 54) u61 61),Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32053 ok32053)
