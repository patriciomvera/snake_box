import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s20475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8634085118581622439964) (lf 57349) (lf 57349)) (node (lf 11068532865974057410572) (lf 7231889363602151653384) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 62127843418185) (lf 3449251)) (node (node (lf 1400971) (lf 126455380754476) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 675621313334919188) (lf 12550824099) (lf 12550824099)) (lf 6510321741) (lf 3293511)) (node (node (lf 10537312389) (lf 1080969471202197568) (lf 10537312389) (lf 10537312389)) (node (lf 105015911309471) (lf 101165405175834) (lf 105015911309471) (lf 105015911309471)) (lf 16712081609) (lf 774704900767711243)) (node (node (lf 14966579355) (lf 76974068596748) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 891820490707484740) (lf 40136939708425) (lf 40136939708425)) (lf 16175177905) (lf 1117015861950873696))) (node (node (node (lf 1204359) (lf 105559827677224) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 882780299124572168) (lf 4228243499) (lf 4228243499)) (lf 52232775720983) (lf 3293455)) (node (node (lf 7527046280383705464964) (lf 8265060179407863906358) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841239) (lf 855785094202769428) (lf 105015642841239) (lf 105015642841239)) (lf 53332690018385) (lf 3342673)) (node (node (lf 5972877333) (lf 136352864600136) (lf 5972877333) (lf 5972877333)) (node (lf 106115624272048) (lf 972874282441244704) (lf 106115624272048) (lf 106115624272048)) (lf 1071986469458690218) (lf 837764092583575563)) (node (node (lf 1466531) (lf 666607513789169672) (lf 1466531) (lf 1466531)) (node (lf 14564270217) (lf 999907975236288582) (lf 14564270217) (lf 14564270217)) (lf 958565) (lf 16107044875))) (node (node (node (lf 1122437) (lf 8264961094718503436332) (lf 1122437) (lf 1122437)) (node (lf 62126769446959) (lf 6272586616372495335436) (lf 62126769446959) (lf 62126769446959)) (lf 999917878962077846) (lf 3309863)) (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 891795194289324054) (lf 34638576050203) (lf 34638576050203)) (lf 6778806339) (lf 3457383)) (node (node (lf 10671579283) (lf 128656551526476) (lf 10671579283) (lf 10671579283)) (node (lf 15235375299) (lf 999917870841004064) (lf 15235375299) (lf 15235375299)) (lf 15906726093) (lf 12214255627)) (node (node (lf 88859811120685952352403462) (lf 828744803935240200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 51132727140421) (lf 206716307161204) (lf 774704904525938716))) (node (node (node (lf 1630343) (lf 8265060173910305767468) (lf 1630343) (lf 1630343)) (node (lf 132504104607889) (lf 792710505600253964) (lf 132504104607889) (lf 132504104607889)) (lf 14564384969) (lf 3522875)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 891795194960723990) (lf 4094124061) (lf 4094124061)) (lf 13208400242012121219110) (lf 3424633)) (node (node (lf 10537353356) (lf 15435874404) (lf 10537353356) (lf 10537353356)) (node (lf 98530627489893313900199942) (lf 972878685991010346) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411994831) (lf 1008916276754251848)) (node (node (lf 129204227498147) (lf 882780298318970888) (lf 129204227498147) (lf 129204227498147)) (lf 5302214727) (lf 892989) (lf 7527136358968959959068)))) (node (node (node (node (lf 548871) (lf 126454307012636) (lf 548871) (lf 548871)) (node (lf 130303739125901) (lf 855785093397463048) (lf 130303739125901) (lf 130303739125901)) (lf 101553310987325458780586000) (lf 3383707)) (node (node (lf 80999653353768227677749252) (lf 9150666019036560490540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515669) (lf 747678904554356756) (lf 1515669) (lf 1515669)) (lf 53332690001999) (lf 3244363)) (node (node (lf 3691175955) (lf 9150639008433912496192) (lf 3691175955) (lf 3691175955)) (node (lf 864796144030826654) (lf 8781650062872800903194) (lf 864796144030826654) (lf 864796144030826654)) (lf 136355549855944) (lf 963856091224653852)) (node (node (lf 4362346525) (lf 76974068989964) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852101) (lf 972886383511928902) (lf 48933703852101) (lf 48933703852101)) (lf 958515) (lf 128652189450340))) (node (node (node (lf 1335435) (lf 1008918473160097832) (lf 1335435) (lf 1335435)) (node (lf 11879702699) (lf 891787498379329544) (lf 11879702699) (lf 11879702699)) (lf 65427317907527) (lf 3162395)) (node (node (lf 1187975) (lf 8265105215404137693238) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925158) (lf 999900282278887444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 2214764553) (lf 1008918473428697164) (lf 2214764553) (lf 2214764553)) (node (lf 140750441873584) (lf 111063023042592) (lf 140750441873584) (lf 140750441873584)) (lf 1941613) (lf 1053936877918584843)) (node (node (lf 15235080355) (lf 7010429355525432049672) (lf 15235080355) (lf 15235080355)) (lf 99740291179273090748661770) (lf 8121147447) (lf 16643981323))) (node (node (node (lf 13221601413) (lf 9150422824656682041388) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 792710503452639244) (lf 62126769446957) (lf 62126769446957)) (lf 1777753) (lf 3195179)) (node (node (lf 2214731789) (lf 105565599039546) (lf 2214731789) (lf 2214731789)) (node (lf 94905178115550791936065562) (lf 828753600967917590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15504007363) (lf 3457387)) (node (node (lf 1286173) (lf 1008923970986836054) (lf 1286173) (lf 1286173)) (node (lf 11953832472922519257092) (lf 8781442903887011250214) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15906480301) (lf 900825487650652224)) (node (node (lf 1035927981531652230) (lf 7969669054559328321544) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 100344827939109294114897932) (lf 16712130777) (lf 94568469331996))) (node (node (node (lf 4899282953) (lf 9150503889449974857772) (lf 4899282953) (lf 4899282953)) (node (lf 8855301943827497320592) (lf 972878683977744396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 136903762043081) (lf 3408193)) (node (node (lf 10134659219) (lf 918839883811356736) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 8191327228716233981974) (lf 1564735) (lf 1564735)) (lf 15504007335) (lf 3539321)) (node (node (lf 2214846491) (lf 1117024657037197412) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 891813893100847152) (lf 127007083520195) (lf 127007083520195)) (lf 8855513644349823500462) (lf 1053954472319729740)) (node (node (lf 129205167022243) (lf 972852292208558088) (lf 129205167022243) (lf 129205167022243)) (lf 7449731143) (lf 2097388) (lf 9150449837458353291292)))) (node (node (node (node (lf 548899) (lf 136349911810076) (lf 548899) (lf 548899)) (node (lf 15906218125) (lf 101164197216264) (lf 15906218125) (lf 15906218125)) (lf 14564237461) (lf 3195149)) (node (node (lf 112709673787525) (lf 102266795671606) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638307581975) (lf 891794094777696276) (lf 34638307581975) (lf 34638307581975)) (lf 12913153249393488019486) (lf 3391821)) (node (node (lf 118209782145171) (lf 112163608428616) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702576) (lf 909818389160312864) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 109412288176133265261609002) (lf 102258474024971)) (node (node (lf 6510092321) (lf 101166210834470) (lf 6510092321) (lf 6510092321)) (node (lf 119310502125765) (lf 130854232637520) (lf 119310502125765) (lf 119310502125765)) (lf 1007715) (lf 819211))) (node (node (node (lf 1597603) (lf 1035951066443415592) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 972852292208951304) (lf 11745452199) (lf 11745452199)) (lf 135804653084887) (lf 3391773)) (node (node (lf 1302667) (lf 8486511180285328752694) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 7969885233938512265236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 141302345490649) (lf 3490145)) (node (node (lf 1261056276323024916) (lf 123158993305676) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 5033746499) (lf 130854232637472) (lf 5033746499) (lf 5033746499)) (lf 7315742765) (lf 837769595577647158)) (node (node (lf 1417349) (lf 666607517010395144) (lf 1417349) (lf 1417349)) (lf 129206375243971) (lf 16712130775) (lf 1008892084880736284))) (node (node (node (lf 1105927) (lf 8265006130714777223212) (lf 1105927) (lf 1105927)) (node (lf 62125695639569) (lf 8191102043237306908684) (lf 62125695639569) (lf 62125695639569)) (lf 66526426882121) (lf 3522861)) (node (node (lf 5435957257) (lf 8855355991966666555450) (lf 5435957257) (lf 5435957257)) (node (lf 102816351084699) (lf 882806692101259286) (lf 102816351084699) (lf 102816351084699)) (lf 1053968771877191842) (lf 3342703)) (node (node (lf 18143888187405) (lf 128657222615126) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490495683) (lf 909828290939273254) (lf 13490495683) (lf 13490495683)) (lf 62129856897071) (lf 105562445217856)) (node (node (lf 162730942472200) (lf 7231817306008113594376) (lf 162730942472200) (lf 162730942472200)) (lf 129756131049668) (lf 16711884985) (lf 7896026204447548293148))) (node (node (node (lf 109960357789828) (lf 8634085127377715462188) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959873587) (lf 7969903243938975268876) (lf 3959873587) (lf 3959873587)) (lf 136904298930377) (lf 3522881)) (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 828753601236353050) (lf 34638576148527) (lf 34638576148527)) (lf 16577781927) (lf 3416479)) (node (node (lf 2080595991) (lf 131956831289446) (lf 2080595991) (lf 2080595991)) (node (lf 7896134315035445444742) (lf 972874282441506864) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1974385) (lf 1008923973335646294)) (node (node (lf 8633913990596238000266) (lf 828753600028393480) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 16040714443) (lf 17248952545) (lf 918820092602056732)))) (node (node (node (node (lf 1204357) (lf 102261292744744) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 7969849198544423469064) (lf 3288719399) (lf 3288719399)) (lf 1605780) (lf 3162383)) (node (node (lf 112711552835717) (lf 7896107283534492270646) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 747678907372978196) (lf 105015777091751) (lf 105015777091751)) (lf 14967038159) (lf 3178833)) (node (node (lf 963870386419851398) (lf 13422592072) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1441187618913386528) (lf 93463857414176) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 131407411962027) (lf 123154362794024)) (node (node (lf 3422871587) (lf 828739306377019400) (lf 3422871587) (lf 3422871587)) (node (lf 13490512009) (lf 891820483728162884) (lf 13490512009) (lf 13490512009)) (lf 2023603) (lf 15436177510))) (node (node (node (lf 1409392645) (lf 1117021358502264872) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 666609716033650700) (lf 16040452263) (lf 16040452263)) (lf 135804250415255) (lf 3522845)) (node (node (lf 1433735) (lf 8634112154473037873206) (lf 1433735) (lf 1433735)) (node (lf 16711688377) (lf 8191327227616722354196) (lf 16711688377) (lf 16711688377)) (lf 17181712600) (lf 3424613)) (node (node (lf 10671595675) (lf 8634112166567665778764) (lf 10671595675) (lf 10671595675)) (node (lf 13624713411) (lf 972886377069330464) (lf 13624713411) (lf 13624713411)) (lf 7315693645) (lf 1035927978913873974)) (node (node (lf 56628540137507) (lf 5682272789415183171592) (lf 56628540137507) (lf 56628540137507)) (lf 8634004080183119200394) (lf 16577650871) (lf 10469310492))) (node (node (node (lf 581639) (lf 9150449846254446313516) (lf 581639) (lf 581639)) (node (lf 132503030849709) (lf 7305676342096147333132) (lf 132503030849709) (lf 132503030849709)) (lf 6510288969) (lf 3522871)) (node (node (lf 9731940489) (lf 12483067962) (lf 9731940489) (lf 9731940489)) (node (lf 102816283967642) (lf 999900282413105174) (lf 102816283967642) (lf 102816283967642)) (lf 1603345246266892356) (lf 3359091)) (node (node (lf 85837127663780156267462668) (lf 126458870415456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490495621) (lf 1071957877524906022) (lf 13490495621) (lf 13490495621)) (lf 13503516619794991923246) (lf 12886040640)) (node (node (lf 90068884532267569981440010) (lf 765686706262507528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 5436465227) (lf 1007725) (lf 837755299309240348))) (node (node (node (lf 352267) (lf 1053936877919043628) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 6493929535256949604372) (lf 1466515) (lf 1466515)) (lf 1818778) (lf 3227973)) (node (node (lf 10537312403) (lf 9150593972437638709312) (lf 10537312403) (lf 10537312403)) (node (lf 106115691405487) (lf 8191120065332397817882) (lf 106115691405487) (lf 106115691405487)) (lf 9076870067985174806694) (lf 3539325)) (node (node (lf 6375596055) (lf 136355548954736) (lf 6375596055) (lf 6375596055)) (node (lf 8486466157489704943750) (lf 104465953325118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1657386792527724592) (lf 14362402902)) (node (node (lf 11068316686594672508940) (lf 7969741112153366380552) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1071978770998051014) (lf 3187075) (lf 112160655638556))))) (node (node (node (node (node (lf 90117) (lf 9150593952646429409308) (lf 90117) (lf 90117)) (node (lf 11879686315) (lf 828759097586614280) (lf 11879686315) (lf 11879686315)) (lf 62128917192781) (lf 3482023)) (node (node (lf 1663115) (lf 8855491092258906521644) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 7969669061156398088212) (lf 12550824083) (lf 12550824083)) (lf 6510321693) (lf 3342663)) (node (node (lf 1286293) (lf 1116998268758032448) (lf 1286293) (lf 1286293)) (node (lf 864796144299327662) (lf 972878684917268506) (lf 864796144299327662) (lf 864796144299327662)) (lf 16644964582) (lf 819740903148535836)) (node (node (lf 12819095703) (lf 747674512212148236) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 107764488208452) (lf 48933703852103) (lf 48933703852103)) (lf 17248952497) (lf 1117015862219309152))) (node (node (node (lf 1335431) (lf 1116998268757737512) (lf 1335431) (lf 1335431)) (node (lf 7449468971) (lf 7969876220142187741192) (lf 7449468971) (lf 7449468971)) (lf 48934106488855) (lf 3326223)) (node (node (lf 7527046286980775231620) (lf 918834386253217846) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 891813891221798932) (lf 105015642742935) (lf 105015642742935)) (lf 53332690018337) (lf 3162463)) (node (node (lf 2214780937) (lf 8265105227498765598796) (lf 2214780937) (lf 2214780937)) (node (lf 1153027620231119024) (lf 104465953177632) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1071986469458493610) (lf 1008900880973791243)) (node (node (lf 1859747) (lf 6124985639985762959368) (lf 1859747) (lf 1859747)) (node (lf 972888033719779464) (lf 8191327255104513048646) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023543) (lf 16107266160))) (node (node (node (lf 13221568645) (lf 100067101294636) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605737) (lf 828747003226963980) (lf 35737416605737) (lf 35737416605737)) (lf 1108007568621101206) (lf 3326247)) (node (node (lf 7600842271574581133446) (lf 7379562422871689527354) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 94905178124558541550665770) (lf 82468741054486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6778806307) (lf 3359083)) (node (node (lf 12550660251) (lf 9150666036628746534988) (lf 12550660251) (lf 12550660251)) (node (lf 1017924579749298371) (lf 1071975465952673824) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 15906726061) (lf 12214951990)) (node (node (lf 819750800901554310) (lf 7231799291609604079624) (lf 819750800901554310) (lf 819750800901554310)) (lf 44535388872717) (lf 1693419988264583256) (lf 8633850931400998748188))) (node (node (node (lf 1122313) (lf 918828888695078956) (lf 1122313) (lf 1122313)) (node (lf 864788446912544912) (lf 8191147079233580695564) (lf 864788446912544912) (lf 864788446912544912)) (lf 16711885015) (lf 3309887)) (node (node (lf 1543675923) (lf 900825485301841984) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 7969885235038023893014) (lf 4362575917) (lf 4362575917)) (lf 13208400238163494748198) (lf 3449251)) (node (node (lf 86321998758028) (lf 1080992560946430052) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217785703672605851654) (lf 1071957877793341482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411994799) (lf 13422878792)) (node (node (lf 129205167038635) (lf 891787497707929608) (lf 129205167038635) (lf 129205167038635)) (lf 6375989323) (lf 761917) (lf 864776897073512476)))) (node (node (node (node (lf 548875) (lf 9150638988642703196188) (lf 548875) (lf 548875)) (node (lf 11879686285) (lf 882806691161735176) (lf 11879686285) (lf 11879686285)) (lf 101553901283135817486237712) (lf 3178761)) (node (node (lf 81000833945388945089052676) (lf 131952938975276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12349489300) (lf 792714901499150356) (lf 12349489300) (lf 12349489300)) (lf 53332690001951) (lf 3293515)) (node (node (lf 3691241495) (lf 128655746220096) (lf 3691241495) (lf 3691241495)) (node (lf 860289795624386718) (lf 765703198936973344) (lf 860289795624386718) (lf 860289795624386718)) (lf 16644964552) (lf 1080949681536499740)) (node (node (lf 6509830173) (lf 972854493581082636) (lf 6509830173) (lf 6509830173)) (node (lf 44535120437257) (lf 999907981276201030) (lf 44535120437257) (lf 44535120437257)) (lf 1007735) (lf 131950724382820))) (node (node (node (lf 1597579) (lf 112156897542184) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 7969885227341442498568) (lf 11879702695) (lf 11879702695)) (lf 52232641372183) (lf 3195163)) (node (node (lf 1302673) (lf 963870382527004726) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 7305793440084505690132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600517664) (lf 3342687)) (node (node (lf 5972959253) (lf 8486511192379956658252) (lf 5972959253) (lf 5972959253)) (node (lf 1597507) (lf 12348686368) (lf 1597507) (lf 1597507)) (lf 7584194667) (lf 1080958476085460999)) (node (node (lf 12013887651) (lf 7231790284410349322248) (lf 12013887651) (lf 12013887651)) (lf 13893214411) (lf 7986798647) (lf 16644137080))) (node (node (node (lf 1220741) (lf 102266124582956) (lf 1220741) (lf 1220741)) (node (lf 62125695672337) (lf 101164465258508) (lf 62125695672337) (lf 62125695672337)) (lf 53332287348809) (lf 3326251)) (node (node (lf 5435957261) (lf 109963645616186) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276715) (lf 8191102048734865047574) (lf 105015911276715) (lf 105015911276715)) (lf 15504007331) (lf 3162479)) (node (node (lf 18143888236565) (lf 123159664394326) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 855785095410728998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080994218401956012) (lf 963875882433953856)) (node (node (lf 26940786663433) (lf 8191029983444245594120) (lf 26940786663433) (lf 26940786663433)) (lf 130305886871749) (lf 17249018073) (lf 6863008536317934354460))) (node (node (node (lf 79791760605864921497911300) (lf 112161729380396) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1080969475564880016) (lf 999900281742016524) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15101272265) (lf 3440961)) (node (node (lf 10403094675) (lf 8855355995265201438784) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 765696601867157530) (lf 35738356244535) (lf 35738356244535)) (lf 16577847527) (lf 3187075)) (node (node (lf 2214846487) (lf 16107044964) (lf 2214846487) (lf 2214846487)) (node (lf 127008023060679) (lf 972878686393663536) (lf 127008023060679) (lf 127008023060679)) (lf 1080995317913600174) (lf 13690830855)) (node (node (lf 6862972516324592599178) (lf 999873890375434248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7449862223) (lf 17249018097) (lf 105563585773596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 972878683709308936) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1769668) (lf 3244301)) (node (node (lf 95118293082253) (lf 7379562420672666271798) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633159703) (lf 81369229426708) (lf 65424633159703) (lf 65424633159703)) (lf 15101321431) (lf 3457357)) (node (node (lf 819742003734659206) (lf 117661166649416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702560) (lf 1071947978161569824) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 109412288167125515646877738) (lf 109960223064104)) (node (node (lf 87046201075363972919820304) (lf 108859906195526) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490512069) (lf 1071975470918910040) (lf 13490512069) (lf 13490512069)) (lf 811059) (lf 1138788))) (node (node (node (lf 7158066364012550996100) (lf 1117015860944044072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 8191327221019652587528) (lf 12819226795) (lf 12819226795)) (lf 122610110881943) (lf 3440925)) (node (node (lf 1433739) (lf 123157516910646) (lf 1433739) (lf 1433739)) (node (lf 12953526455) (lf 909808493958610964) (lf 12953526455) (lf 12953526455)) (lf 140752589668568) (lf 3514795)) (node (node (lf 1261056276323008520) (lf 1080976068271964236) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 5570617411) (lf 891820483057057824) (lf 5570617411) (lf 5570617411)) (lf 7584194661) (lf 900819990092513334)) (node (node (lf 11544051844) (lf 7969660047360073564168) (lf 11544051844) (lf 11544051844)) (lf 15772262603) (lf 16712130743) (lf 85768618180636))) (node (node (node (lf 73735) (lf 864785693166534700) (lf 73735) (lf 73735)) (node (lf 91882494582086001678942224) (lf 6494019602851450667020) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5973401673) (lf 3178801)) (node (node (lf 3288604689) (lf 112162668904506) (lf 3288604689) (lf 3288604689)) (node (lf 104466155454634) (lf 891813891356016662) (lf 104466155454634) (lf 104466155454634)) (lf 13134604257418382426180) (lf 3408241)) (node (node (lf 51129505521677) (lf 131955757547606) (lf 51129505521677) (lf 51129505521677)) (node (lf 13758931139) (lf 101166210482214) (lf 13758931139) (lf 13758931139)) (lf 13503521126143666995246) (lf 1080969471201902603)) (node (node (lf 1400875) (lf 7305604282303086018568) (lf 1400875) (lf 1400875)) (lf 129756131049612) (lf 1153058410315055288) (lf 819740900799725596))) (node (node (node (lf 1138699) (lf 8855446056262632734764) (lf 1138699) (lf 1138699)) (node (lf 1499315) (lf 999876089399083020) (lf 1499315) (lf 1499315)) (lf 1117015867454570696) (lf 3547567)) (node (node (lf 12013756563) (lf 1008911876358930496) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 828755800259641370) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15503777959) (lf 3441021)) (node (node (lf 4228112411) (lf 136354877866086) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 8191327243009885143088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856716849) (lf 1035945571099918422)) (node (node (lf 8633913991695749628042) (lf 7231871349203642138632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14966972615) (lf 17248952513) (lf 8486421093999130017820)))) (node (node (node (node (lf 1335429) (lf 1053944574500093992) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 8191210127429340741640) (lf 4228259887) (lf 4228259887)) (lf 14497120404) (lf 3211535)) (node (node (lf 112711552966797) (lf 8265042165009354391606) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091735) (lf 828759098391920660) (lf 105015777091735) (lf 105015777091735)) (lf 1008928926440472734) (lf 3211601)) (node (node (lf 7896026205551422750854) (lf 126457259802696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691389105) (lf 999892582073188384) (lf 106115691389105) (lf 106115691389105)) (lf 131407411765419) (lf 131950455947304)) (node (node (lf 6644097059) (lf 7453115184498247565320) (lf 6644097059) (lf 6644097059)) (node (lf 14564270277) (lf 7969885260326791331908) (lf 14564270277) (lf 14564270277)) (lf 1859763) (lf 1080992562758418538))) (node (node (node (lf 4630618117) (lf 1117024657037197352) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 6272568601973985820684) (lf 16040583343) (lf 16040583343)) (lf 122609976533143) (lf 3178785)) (node (node (lf 1695879) (lf 126456051843126) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 747680004065984534) (lf 136352328261814) (lf 136352328261814)) (lf 1859683) (lf 3457381)) (node (node (lf 102814874558611) (lf 126457528238156) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 111056043720736) (lf 15235326147) (lf 15235326147)) (lf 7315693613) (lf 1080963975187660854)) (node (node (lf 88858040197222780681601030) (lf 675614713043927048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1679437) (lf 1117028512710705334) (lf 7084324429206577840156))) (node (node (node (lf 1122439) (lf 105564659515436) (lf 1122439) (lf 1122439)) (node (lf 132504104607919) (lf 7453250294686092181516) (lf 132504104607919) (lf 132504104607919)) (lf 8120967257) (lf 3359035)) (node (node (lf 11879456909) (lf 126456320278586) (lf 11879456909) (lf 11879456909)) (node (lf 855786745484361882) (lf 1071957876451164182) (lf 855786745484361882) (lf 855786745484361882)) (lf 1892455) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 9150639026026098540640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758931077) (lf 8191327237512327004198) (lf 13758931077) (lf 13758931077)) (lf 132507192090855) (lf 963880277192015879)) (node (node (lf 102816082665643) (lf 792708304429383688) (lf 102816082665643) (lf 102816082665643)) (lf 5436465223) (lf 1007709) (lf 8633913981795782049820))) (node (node (node (lf 614411) (lf 1080958476085919788) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 828744804740546580) (lf 12550856883) (lf 12550856883)) (lf 14899822746) (lf 3162439)) (node (node (lf 10537312403) (lf 123158187999296) (lf 10537312403) (lf 10537312403)) (node (lf 106115691405471) (lf 8191147086930162090010) (lf 106115691405471) (lf 106115691405471)) (lf 16712081639) (lf 3383707)) (node (node (lf 6375858207) (lf 666607519493423112) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 972881985465417790) (lf 1646665) (lf 1646665)) (lf 16175194349) (lf 14362001419)) (node (node (lf 11068532865974057410602) (lf 8191102041038283653128) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 53331750412365) (lf 3195139) (lf 117658213859356))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (node (lf 11611234445) (lf 7010555456314998652936) (lf 11611234445) (lf 11611234445)) (lf 62128917192777) (lf 3514795)) (node (node (lf 1155085) (lf 9150638997438796218412) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 8191029990041315360788) (lf 1515699) (lf 1515699)) (lf 6241755165) (lf 3162443)) (node (node (lf 1220741) (lf 12885721152) (lf 1220741) (lf 1220741)) (node (lf 864796144299327646) (lf 972862187813601306) (lf 864796144299327646) (lf 864796144299327646)) (lf 16108011720) (lf 900805696441352220)) (node (node (lf 14966579351) (lf 792710508485935116) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 1071964475802632260) (lf 44535120453641) (lf 44535120453641)) (lf 1153054011731837104) (lf 15033491552))) (node (node (node (lf 1597575) (lf 12885426216) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 8191237149027105013768) (lf 4228243495) (lf 4228243495)) (lf 52232641470535) (lf 3227927)) (node (node (lf 81605370723245044590002182) (lf 8486421108292781178934) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322663) (lf 101165002522644) (lf 135802505322663) (lf 135802505322663)) (lf 53332689952801) (lf 3244383)) (node (node (lf 5972959255) (lf 8855401037858544992332) (lf 5972959255) (lf 5972959255)) (node (lf 140750441922744) (lf 107764488110112) (lf 140750441922744) (lf 140750441922744)) (lf 1062978719843958954) (lf 1008900883859898412)) (node (node (lf 11476983971) (lf 6493920521460625080328) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 999917870841004112) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 16643981319))) (node (node (node (lf 10000375941) (lf 837764095402262572) (lf 10000375941) (lf 10000375941)) (node (lf 26941055115281) (lf 693631313797922828) (lf 26941055115281) (lf 26941055115281)) (lf 1108004270018969750) (lf 3457321)) (node (node (lf 1187857) (lf 864793389747929146) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 972859988789952534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7181492323) (lf 3391851)) (node (node (lf 12550627475) (lf 131955086458956) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 828755801064947750) (lf 1613893) (lf 1613893)) (lf 16175177933) (lf 1080966172666970123)) (node (node (lf 1035923583015338118) (lf 7305586267904576503816) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 100344827939109294114947084) (lf 206716307144792) (lf 8855211860285916020764))) (node (node (node (lf 2751537157) (lf 8486421102795223040044) (lf 2751537157) (lf 2751537157)) (node (lf 1080969475564880044) (lf 855785093665898508) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 123709622509769) (lf 3350935)) (node (node (lf 1812111379) (lf 109964048269376) (lf 1812111379) (lf 1812111379)) (node (lf 4362575901) (lf 972859988790345750) (lf 4362575901) (lf 4362575901)) (lf 16040911075) (lf 3473785)) (node (node (lf 10537304204) (lf 1117021358502264932) (lf 10537304204) (lf 10537304204)) (node (lf 98531217821735768226848774) (lf 855785096081817648) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1080995317913796814) (lf 13422911560)) (node (node (lf 102816082649251) (lf 909801896485847048) (lf 102816082649251) (lf 102816082649251)) (lf 7449731147) (lf 14020074998952721350716) (lf 8486367050803601473564)))) (node (node (node (node (lf 286739) (lf 128653330300956) (lf 286739) (lf 286739)) (node (lf 15906250925) (lf 891813890416492552) (lf 15906250925) (lf 15906250925)) (lf 101553901350691461298487312) (lf 3227913)) (node (node (lf 81000834017446539126980612) (lf 136350985551916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 101165002129428) (lf 1499191) (lf 1499191)) (lf 12913153249393488019486) (lf 3342667)) (node (node (lf 5838921751) (lf 9150666030031676768320) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 101166210138144) (lf 1581121) (lf 1581121)) (lf 1925227) (lf 10469212167)) (node (node (lf 53330676293661) (lf 82471627128854) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 118759604551760) (lf 48933166948361) (lf 48933166948361)) (lf 974947) (lf 136348502524004))) (node (node (node (lf 1335443) (lf 13690830888) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 8191246156226359771144) (lf 12819243183) (lf 12819243183)) (lf 65426780905495) (lf 3277083)) (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 882786896194338836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12986944728738600452128) (lf 3408225)) (node (node (lf 5972860937) (lf 8634085144969901506636) (lf 5972860937) (lf 5972860937)) (node (lf 4765294659) (lf 118759604551712) (lf 4765294659) (lf 4765294659)) (lf 7315742821) (lf 1080958476085461003)) (node (node (lf 15235113123) (lf 7305577260705321746440) (lf 15235113123) (lf 15235113123)) (lf 129206509478091) (lf 7986667575) (lf 774704900767809564))) (node (node (node (lf 13221666949) (lf 7379562415175108132908) (lf 13221666949) (lf 13221666949)) (node (lf 35737416572945) (lf 909804095509102604) (lf 35737416572945) (lf 35737416572945)) (lf 66526963769431) (lf 3391789)) (node (node (lf 2214731785) (lf 7896125300132025040954) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276699) (lf 828759098526138390) (lf 105015911276699) (lf 105015911276699)) (lf 15772442819) (lf 3285391)) (node (node (lf 18143888236557) (lf 14362116182) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940559313576148996) (lf 882806693175001126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999) (lf 105559827677191)) (node (node (lf 162730942472230) (lf 8781325793804024987656) (lf 162730942472230) (lf 162730942472230)) (lf 112713566560397) (lf 17249018041) (lf 7084369465202851627036))) (node (node (node (lf 79174032212100) (lf 117659287601196) (lf 79174032212100) (lf 79174032212100)) (node (lf 1080969475564863632) (lf 7453340366678639755276) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 16711950553) (lf 3473729)) (node (node (lf 12013707411) (lf 112163071557696) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244511) (lf 101165404782618) (lf 35738356244511) (lf 35738356244511)) (lf 16040911047) (lf 3219847)) (node (node (lf 4228128799) (lf 16643981412) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 1071957878195994672) (lf 127008023044291) (lf 127008023044291)) (lf 1080995317645164718) (lf 13690830859)) (node (node (lf 8633859947400709554314) (lf 1071931485487104008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 13893198023) (lf 17249018081) (lf 8486403079600620503068)))) (node (node (node (node (lf 1106053) (lf 1116987273641295912) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 999900281473581064) (lf 1433647) (lf 1433647)) (lf 1769620) (lf 3260685)) (node (node (lf 112711552868493) (lf 8855301946572114755638) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 972858889278324756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101321423) (lf 3490125)) (node (node (lf 963857191810515078) (lf 9150593976835685220424) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11806208975238779502624) (lf 101166478606368) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 131407546245347) (lf 112159246352424)) (node (node (lf 1335331) (lf 122054045843536) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 1071978769453793374) (lf 110514274869385) (lf 110514274869385)) (lf 111830139851395718072385586) (lf 15436144742))) (node (node (node (lf 872488965) (lf 819240) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 8781650052977196253192) (lf 16040452267) (lf 16040452267)) (lf 135804250415303) (lf 3473693)) (node (node (lf 1695883) (lf 1080963973644058678) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 972858889278717972) (lf 16711622839) (lf 16711622839)) (lf 15101313240) (lf 3375461)) (node (node (lf 1269787) (lf 1117004865827799116) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 107757508788256) (lf 6644359235) (lf 6644359235)) (lf 7584194637) (lf 963870384875814966)) (node (node (lf 30239724216359) (lf 8191020976244990836744) (lf 30239724216359) (lf 30239724216359)) (lf 15772278987) (lf 16577781975) (lf 1053928081825529884))) (node (node (node (lf 188423) (lf 8633941012189639344172) (lf 188423) (lf 188423)) (node (lf 91882494649641645491191824) (lf 828755799320117260) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8120901719) (lf 3244337)) (node (node (lf 5436088337) (lf 117660227125306) (lf 5436088337) (lf 5436088337)) (node (lf 104466155454618) (lf 101165136740374) (lf 104466155454618) (lf 104466155454618)) (lf 1603345246266892386) (lf 3457393)) (node (node (lf 85837127663781805736280084) (lf 136353804124246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758963909) (lf 972878685722574886) (lf 13758963909) (lf 13758963909)) (lf 110620845065368920025317422) (lf 12886007872)) (node (node (lf 58827831877675) (lf 7969687068957837836296) (lf 58827831877675) (lf 58827831877675)) (lf 1062962225558880396) (lf 1007723) (lf 100066027552796))) (node (node (node (lf 106507) (lf 9150593961442522431532) (lf 106507) (lf 106507)) (node (lf 1532083) (lf 8781650055176219508748) (lf 1532083) (lf 1532083)) (lf 14966939803) (lf 3178821)) (node (node (lf 801725406134829203) (lf 8486511185782886891584) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11732412989545260630046) (lf 7010528444612839030810) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407143526567) (lf 3473789)) (node (node (lf 6375596059) (lf 131957099724906) (lf 6375596059) (lf 6375596059)) (node (lf 8486466154191170060422) (lf 882809992917844030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1657386792662171728) (lf 1080981567373705302)) (node (node (lf 1417261) (lf 7305658325498614562824) (lf 1417261) (lf 1417261)) (lf 16040714439) (lf 17248821441) (lf 8633995046589074866204)))) (node (node (node (node (lf 1597573) (lf 12482723880) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 7305793433487435923464) (lf 7449485359) (lf 7449485359)) (lf 1761367) (lf 3244303)) (node (node (lf 6346382602072256233604) (lf 109963377180726) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802505339063) (lf 7010555462912068419604) (lf 135802505339063) (lf 135802505339063)) (lf 1843297) (lf 3244369)) (node (node (lf 2214780949) (lf 128656283091016) (lf 2214780949) (lf 2214780949)) (node (lf 141300197744825) (lf 101166881308704) (lf 141300197744825) (lf 141300197744825)) (lf 129207851638955) (lf 1105960)) (node (node (lf 1368227) (lf 5534689829625983565832) (lf 1368227) (lf 1368227)) (node (lf 119310502109321) (lf 972885277557784644) (lf 119310502109321) (lf 119310502109321)) (lf 16510632114) (lf 15704342539))) (node (node (node (lf 9463472261) (lf 16107044904) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 7453160222693544607756) (lf 1450033) (lf 1450033)) (lf 135804653068439) (lf 3162407)) (node (node (lf 1433759) (lf 128655075131446) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 792716001010778134) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 3506533)) (node (node (lf 10537361555) (lf 8855491109851092566092) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 118753162035232) (lf 13624729795) (lf 13624729795)) (lf 7315497005) (lf 1116992772206690358)) (node (node (lf 88859811084653856798556166) (lf 6124994647185017716744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 44535388921925) (lf 2039929) (lf 7527046286976412385308))) (node (node (node (lf 1237127) (lf 8265042159511796252716) (lf 1237127) (lf 1237127)) (node (lf 132504104607917) (lf 8191120057635816423436) (lf 132504104607917) (lf 132504104607917)) (lf 8120901705) (lf 3391803)) (node (node (lf 11879456905) (lf 128655343566906) (lf 11879456905) (lf 11879456905)) (node (lf 4362575931) (lf 7305793441184017317910) (lf 4362575931) (lf 4362575931)) (lf 61029808136231) (lf 3375481)) (node (node (lf 86322065875085) (lf 128657893703776) (lf 86322065875085) (lf 86322065875085)) (node (lf 918844288368394372) (lf 828759099868315690) (lf 918844288368394372) (lf 918844288368394372)) (lf 132507192090831) (lf 963880280480464968)) (node (node (lf 129204361732267) (lf 101164196823048) (lf 129204361732267) (lf 129204361732267)) (lf 6376005711) (lf 1007677) (lf 9150422815860589019164))) (node (node (node (lf 1155211) (lf 1116987273641754668) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 7231799298206673846292) (lf 12282388643) (lf 12282388643)) (lf 1654938) (lf 3211591)) (node (node (lf 1220755) (lf 1035933474257403968) (lf 1220755) (lf 1220755)) (node (lf 106115691372703) (lf 855785094605422618) (lf 106115691372703) (lf 106115691372703)) (lf 16175128777) (lf 9060024331)) (node (node (lf 10671579287) (lf 666607519896076296) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 999903583229689918) (lf 44535120453701) (lf 44535120453701)) (lf 17248952559) (lf 123154631262304)) (node (node (lf 90673421238059478307651596) (lf 8781397851398063046664) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53331750412361) (lf 3318163) (lf 1008892085149630492))))) (node (node (node (node (node (lf 548869) (lf 10469802012) (lf 548869) (lf 548869)) (node (lf 15906218155) (lf 7231916385199915925512) (lf 15906218155) (lf 15906218155)) (lf 53331750363153) (lf 3547567)) (node (node (lf 42334217805837) (lf 128654404042796) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466517) (lf 828747003763834900) (lf 1466517) (lf 1466517)) (lf 1826911) (lf 3195211)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (node (lf 864796144299262110) (lf 999883785980477466) (lf 864796144299262110) (lf 864796144299262110)) (lf 16644882632) (lf 918820094950866972)) (node (node (lf 14966841503) (lf 891789700288266252) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 108863999836230) (lf 48933166964745) (lf 48933166964745)) (lf 958563) (lf 15033171979))) (node (node (node (lf 1204363) (lf 13422362664) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 8781532959386884407304) (lf 7449468967) (lf 7449468967)) (lf 47834326425623) (lf 3490073)) (node (node (lf 1187979) (lf 112162400469046) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 972878684514615316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332287299617) (lf 3277151)) (node (node (lf 5972877321) (lf 117661435084876) (lf 5972877321) (lf 5972877321)) (node (lf 140750441922736) (lf 108863999754272) (lf 140750441922736) (lf 140750441922736)) (lf 1071985919098699946) (lf 1053936877918584839)) (node (node (lf 12013854883) (lf 828743704423596040) (lf 12013854883) (lf 12013854883)) (node (lf 12175202411205714526218) (lf 1071975465952673872) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8121147479) (lf 16644104312))) (node (node (node (lf 1155205) (lf 8633913990591875072044) (lf 1155205) (lf 1155205)) (node (lf 62125695672361) (lf 8191048000041778364428) (lf 62125695672361) (lf 62125695672361)) (lf 1108007568553853078) (lf 3522857)) (node (node (lf 1140957193) (lf 9150449853951027707962) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550600218) (lf 999881586956828694) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15772475619) (lf 3441003)) (node (node (lf 6862900449933387776138) (lf 136353133035596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 828759099599880230) (lf 55530505183301) (lf 55530505183301)) (lf 16175177901) (lf 12482723851)) (node (node (lf 1035927981061849222) (lf 675614716265152520) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 100344827939107644646129676) (lf 17249018103) (lf 9150359765465805717532))) (node (node (node (lf 4899020805) (lf 8855355984270085161004) (lf 4899020805) (lf 4899020805)) (node (lf 1080961229026328720) (lf 909828289194442764) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 136904298930391) (lf 3375425)) (node (node (lf 1812127763) (lf 7896125303430559924288) (lf 1812127763) (lf 1812127763)) (node (lf 4094009373) (lf 999881586957221910) (lf 4094009373) (lf 4094009373)) (lf 15504007367) (lf 3506553)) (node (node (lf 1302559) (lf 15704342628) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 882806693846089776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1080995317913796782) (lf 1053954470104891403)) (node (node (lf 129205167055019) (lf 74772159660040) (lf 129205167055019) (lf 129205167055019)) (lf 6375989319) (lf 2105581) (lf 8633941003393546321948)))) (node (node (node (node (lf 548883) (lf 131951865233436) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 909828288926007304) (lf 130304007577741) (lf 130304007577741)) (lf 101553901350691461298454544) (lf 3178765)) (node (node (lf 81000834017453136398098442) (lf 7084387493895012302902) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 30239992635415) (lf 882786895388737556) (lf 30239992635415) (lf 30239992635415)) (lf 1576312652513787934) (lf 3375437)) (node (node (lf 84023517546408279781031942) (lf 136352327729216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 891803990382395424) (lf 35738356162593) (lf 35738356162593)) (lf 61030076604459) (lf 10469212171)) (node (node (lf 6509830161) (lf 8255045664) (lf 6509830161) (lf 6509830161)) (node (lf 48933703852041) (lf 122058139484240) (lf 48933703852041) (lf 48933703852041)) (lf 974899) (lf 819207))) (node (node (node (lf 1597587) (lf 14362001448) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 8781541966586139164680) (lf 16040468655) (lf 16040468655)) (lf 122610110881991) (lf 3326235)) (node (node (lf 1695889) (lf 1008906378800791606) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 891794095449096212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12986944727638820388896) (lf 3440993)) (node (node (lf 5972959241) (lf 8855446073854818779212) (lf 5972959241) (lf 5972959241)) (node (lf 5033730115) (lf 122058139484192) (lf 5033730115) (lf 5033730115)) (lf 7315742797) (lf 11543085067)) (node (node (lf 1417379) (lf 7453151213295266594824) (lf 1417379) (lf 1417379)) (lf 13758980291) (lf 16712130791) (lf 864776894657396764))) (node (node (node (lf 1613957) (lf 7527136367765052981292) (lf 1613957) (lf 1613957)) (node (lf 62126769446953) (lf 828753600296828940) (lf 62126769446953) (lf 62126769446953)) (lf 6510288983) (lf 3457325)) (node (node (lf 3288473609) (lf 8486421110491804434490) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 855785094336987158) (lf 105015911211163) (lf 105015911211163)) (lf 15772442787) (lf 3309935)) (node (node (lf 15944730714125) (lf 126458199326806) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 891813892429758502) (lf 112713432342723) (lf 112713432342723)) (lf 62129856929895) (lf 105559827677195)) (node (node (lf 162730472685576) (lf 693629111553441800) (lf 162730472685576) (lf 162730472685576)) (lf 130305886822541) (lf 141303956054201) (lf 7379517370382741323804))) (node (node (node (lf 900799099506311300) (lf 8486511174787770613804) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 8191246158425383026700) (lf 1466419) (lf 1466419)) (lf 16711885001) (lf 3506497)) (node (node (lf 10403111059) (lf 963875880085143616) (lf 10403111059) (lf 10403111059)) (node (lf 35738356211759) (lf 84667764310042) (lf 35738356211759) (lf 35738356211759)) (lf 16577781959) (lf 3391869)) (node (node (lf 6375612447) (lf 128658296356966) (lf 6375612447) (lf 6375612447)) (node (lf 127008023109831) (lf 7969849220534656024624) (lf 127008023109831) (lf 127008023109831)) (lf 1076488969238724782) (lf 13691347020)) (node (node (lf 8633913991695816810634) (lf 6494001586253917896712) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14966972619) (lf 17249018049) (lf 109961632350236)))) (node (node (node (node (lf 1138821) (lf 12214255656) (lf 1138821) (lf 1138821)) (node (lf 3288719403) (lf 1071957875511640072) (lf 3288719403) (lf 3288719403)) (lf 14497120404) (lf 3326221)) (node (node (lf 95118293049477) (lf 105565330604086) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 828753600833699860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101321375) (lf 3539277)) (node (node (lf 963870385950048390) (lf 123158724870216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047604256) (lf 855777391849848864) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 130307900137643) (lf 117656804573224)) (node (node (lf 2886000675) (lf 630578716770140168) (lf 2886000675) (lf 2886000675)) (node (lf 14564270279) (lf 8191327250706466537534) (lf 14564270279) (lf 14564270279)) (lf 2023651) (lf 15435874315))) (node (node (node (lf 4630585349) (lf 15435874344) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 828743704692031500) (lf 12819226791) (lf 12819226791)) (lf 119311441649815) (lf 3490077)) (node (node (lf 1302663) (lf 12214632502) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 1071938082557263892) (lf 136902151184567) (lf 136902151184567)) (lf 17181712606) (lf 3391845)) (node (node (lf 10404098780955983101962) (lf 13691027532) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13356277955) (lf 108857020432416) (lf 13356277955) (lf 13356277955)) (lf 7584194605) (lf 1008906381149601846)) (node (node (lf 56628540153895) (lf 8781316786604770230280) (lf 56628540153895) (lf 56628540153895)) (lf 15772246211) (lf 16577781943) (lf 1116978477548240924))) (node (node (node (lf 319495) (lf 8855301941074556616748) (lf 319495) (lf 319495)) (node (lf 91882494649641645491159056) (lf 7010528436916257636364) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 66526963769417) (lf 3359031)) (node (node (lf 5436219409) (lf 123157785346106) (lf 5436219409) (lf 5436219409)) (node (lf 104466155389082) (lf 972878684648833046) (lf 104466155389082) (lf 104466155389082)) (lf 1603345245797105732) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 15033204832) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 999900283486847014) (lf 112713432342661) (lf 112713432342661)) (lf 13503521126143666798638) (lf 12885426187)) (node (node (lf 90068884478223274941366282) (lf 747672307484590088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 129756131000460) (lf 1007675) (lf 7379535384781250838556))) (node (node (node (lf 221195) (lf 123156845821996) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 675621310113693716) (lf 1466531) (lf 1466531)) (lf 1818826) (lf 3195205)) (node (node (lf 1220629) (lf 8634085138372831739968) (lf 1220629) (lf 1220629)) (node (lf 106115691405495) (lf 765696604417376282) (lf 106115691405495) (lf 106115691405495)) (lf 135805726941351) (lf 3506557)) (node (node (lf 4228112407) (lf 136355146301546) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489772093574) (lf 891817192172601406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1657386792662171696) (lf 1117010364392734806)) (node (node (lf 26941055131661) (lf 7453232278088559411208) (lf 26941055131661) (lf 26941055131661)) (lf 16040845519) (lf 1157561459784024256) (lf 8855355975473992138780)))) (node (node (node (node (lf 1138823) (lf 1008911876090232872) (lf 1138823) (lf 1138823)) (node (lf 3154468903) (lf 7453367386077380771848) (lf 3154468903) (lf 3154468903)) (lf 52232775721031) (lf 3260687)) (node (node (lf 7526974222789667537028) (lf 7896125297933001785398) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015642841255) (lf 792714903646765076) (lf 105015642841255) (lf 105015642841255)) (lf 53332690051105) (lf 3260753)) (node (node (lf 1543675913) (lf 131954818023496) (lf 1543675913) (lf 1543675913)) (node (lf 141300197695665) (lf 96762392346656) (lf 141300197695665) (lf 141300197695665)) (lf 1071986469458690250) (lf 327691)) (node (node (lf 1400995) (lf 5682263782215928414216) (lf 1400995) (lf 1400995)) (node (lf 13490495625) (lf 972886377069412422) (lf 13490495625) (lf 13490495625)) (lf 991349) (lf 16107233392))) (node (node (node (lf 10000343173) (lf 16643981352) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688745) (lf 693631310576697356) (lf 62125695688745) (lf 62125695688745)) (lf 1108007568621101254) (lf 3211559)) (node (node (lf 1695903) (lf 131953610063926) (lf 1695903) (lf 1695903)) (node (lf 34638576115739) (lf 101165136347158) (lf 34638576115739) (lf 34638576115739)) (lf 7181475939) (lf 3539301)) (node (node (lf 12550643867) (lf 9150639015030982262860) (lf 12550643867) (lf 12550643867)) (node (lf 15235342531) (lf 130849266335776) (lf 15235342531) (lf 15235342531)) (lf 16175177963) (lf 12214919222)) (node (node (lf 88859811120682653817520134) (lf 6493929528659879837704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 44535388921869) (lf 1693419988264583256) (lf 8264916049926136627228))) (node (node (node (lf 1368199) (lf 109962706092076) (lf 1368199) (lf 1368199)) (node (lf 132503030833297) (lf 7453277316283856453644) (lf 132503030833297) (lf 132503030833297)) (lf 15101272279) (lf 3473723)) (node (node (lf 96766755176584) (lf 131953878499386) (lf 96766755176584) (lf 96766755176584)) (node (lf 4094124077) (lf 882787995705966614) (lf 4094124077) (lf 4094124077)) (lf 13208400242012121219142) (lf 3408249)) (node (node (lf 10537353364) (lf 136354475212896) (lf 10537353364) (lf 10537353364)) (node (lf 56630687899719) (lf 891813892698193962) (lf 56630687899719) (lf 56630687899719)) (lf 132507192090799) (lf 1008916274136809479)) (node (node (lf 102815948431523) (lf 855758700152094728) (lf 102815948431523) (lf 102815948431523)) (lf 7449747535) (lf 893021) (lf 102265050841116))) (node (node (node (lf 1269899) (lf 11543543852) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 7305586274501646270484) (lf 12282388627) (lf 12282388627)) (lf 14899822746) (lf 3227975)) (node (node (lf 10537312389) (lf 1053947873035321408) (lf 10537312389) (lf 10537312389)) (node (lf 105015911309487) (lf 909828290133966874) (lf 105015911309487) (lf 105015911309487)) (lf 16711999689) (lf 123154362793995)) (node (node (lf 12819095707) (lf 675616918174089228) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 1071961177267748926) (lf 48933166964805) (lf 48933166964805)) (lf 16175194289) (lf 1035951068658057312)) (node (node (lf 11068532865973856059404) (lf 6494019600652427411464) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 53331750395977) (lf 3350935) (lf 8486511165991677591580))))))
set_option maxRecDepth 524288 in
private def p20475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c42f246fb84760c1a37cc69908111bde5e584d28de31794338831286770cec2ce46ef82ea1862376c23b06111bae01f8bc2855f04542dc82a8854f0a9c2cc82ae8c7b01d431e405780ae302a371c06117a117f61f085fc84af086412b45f980b217e236bc0d1188d17ee1ee85fa8da3089462246cf87b6310a366c21f183901ae029806a8a27175428945118baa144226bc5a109ad06ee02b81ba811b01d404641d780f2075a09bc077026d0d8e02c8362811301d404443a980f60ea21b0c05906c10d9e02c836686cb01641b241bf80ae06fa0e0c057038106f602b81bc821f015408743a780f60e9a045c0750115023e03a808e8b83167c2e042c98bae0b22163c5d7058d0b162eb82c48b8b167c2e244d98b421362269c5a109a513562d084d48d97017461046b98dc61ae2359c6f10ddd1a4637886908c9b1bc432646318de218c230cc6eb0c311a1637586ca8ce71bac34246718ce619c2330c6730cc1194633986508c8f19cc32346398ce618e2358c6b30d611a5635986948c6f1acc31b46c98dae1b22360c6d70d811a4e36b86928d771b5c35d45958df61652361c6fb0d85199633286d08d57199435546a18cca1a82354c6a90d9d1a9e36686a68cef1bb433b45e58df2179237ac6f70bc91bbe37785e48de71bd42f246d98de617922cac6d90b29301602b8c04835316c40d44be381022f8a051c07d0145028603e80a08387017c0e143b981060ee20e3c05f038d071602f81c48393017c0e441f3810207ca0f5c08103d507b604081ec83df02040f74bb781022eda0f8c08103e10dce030837282270174089411980ba046208dc05d0235027e03e809e813b01f404e411780ba045a08ac05d022901be02d806e828f01fc0a3437580c20dd21bbc06106ed0dc60308370978f0cf45e34c1380ba304a629c4cd0065193e36b864e98a317d42f44c4f8bea2eba17ac66305e90de60308378989b150c10946638d52198a346c6650d1918a63758628988306740d9464986d611120ecc64903b12ee60408bb8987708d42b7461f80b6010403740a58c3e0292036c03d00b601b25edc04117b518f631e808c8cf708bc61d440b8ae6102a305c67b0c1517f6029807b0bfa310212bc05304ad301610f8c04989719f4343c6ed0d0d312612f80c2988f0e2c2044c4582e601dc0738291183d2f4e057826a84af072c12b8bd3180931061ec805306623102621c05318830e141b14c3f8d32102a60bc63d0111188e31180a4977f12945df46198c320292605cc0b0379195608184188c1b183432a45fb894a103a009c013014a305c2fd4c3d81d20a2a36dc05d030a10cc08a46798db619e2341c6650d050c6e18d8c3b8afe09aa31ec63d0149186e30d80a4977f02942078bbf0c3130e606d8262986f05fc61ac22d060d30ce32286e498630b8c12183188cbb1bc432e4c2f846e0c1a616c6a10cca185a611c07d01b6082c6114c2b8dc219aa614c5c10bca1b7c37886ee8c8b1b5c3224667849e0c4232dc65b0df6199a370c6e30dc1188631080a48c130c44304865a8bff03642ff4c01815602c46004649814a305c3244bd980822f62306c6db0c1901b606c806c983f01540528c1f021d309e37d865a8c231bb43084c0f89aa165460786b49847011c04e4c1d80f2015c0cb8c2303ae18fe31f86418dda192231ec6190dd6183a2ffc07d007a02722fec683014a17fc31145f98c7a19042fc85fd0c161a0460e461d8c3a029260ecc1d00d5309605283630c3a19fe36d867e9847065c0de4c21807e01b2312c6db0c49307e31286db0c39307600383628c5b1b343164c11982218f260dc04b17b518ae376862a8cf71bac33d4c19826e02943158c178dda186a60ac0ab04c5304e074811298231bac3054c0f8df61b62606c5fd0c811b1637886c49817190405285fd0c41302600c802d0365301e1ce8070980b065c0dd4c03814a194c37586189803011404e4bff815602b418546d580be08dc0ce81c280e3016c038460380be08dc0ce81c4860b180c36a4303860a02f41814bfd817e0c1a32cc3550825181e30386588353118c2e941a7834e06a42ce4bfb8906062c25546678cce0c4a5f4cbe90cb52fae139828a8d5b061c5f58306895b179425686ad0ddd2fe62d982b50ba52fde2d985ef056e174a5facbc900651826304866697e7067c02381b297e3118c5f7c10308292fb633386578df6195a5f5c0c109351ab637886ac8c4f043414b46058c0a189a5f4c6fb0db92f9e2bd85e897cb00b401784d08c03179437986010d7213525f1c23103d92f862a083b307a112a62df84a917bf1b8437186ae834306840cf82d897bb0b5416c8081033e08cc0f64bdb80b603740364bd980b60e840384bd78bda17c42854bd5800a000410c81bd04a62f4e31e86eb0ca52f461b984ef89ce13bc2ce4bcf816a02ec0194bcd8b4213645e5c5e50d721b8c3794bc98342068c2ce4bc780c20fb41b84bc587ee030a5e1c05b00d9103620684910d321a8e37586a29783142c28285af0b392efe3758698977b08bc2b64bbb8bca0c4437786f10cd12ee611a81ee976f06940f54bb58b3e170426a8bb38dbe1ade37886b69763179432786d70de92ebe2a485e88b87167c2d384550b852eb62cf85a90b852eae29b82490af10b0e2eb827105d60b741614ba9836e07322dfc59f0b7d) (ReplayFast.packedGroup 6 0x16c3a587191ade110438b844b0e260e8c28083550e36100c38a474b8e960ae46b3474b95761dcc0e5812f024e1d2a4e5c5b3056a356a3a5c0a9017201745638abd0e9609ac28089ca8ee72aec15b806100ba016c5ad82b515ce27144dd8383094e1d2427f877296b7016c6b78a1495cf016c6b38121024a0a244d04abb80be017402d8abb137a04944eb4abb80be0174093812f157527ae12783188c1b183412949cb939627aa15bc2b70e963594565c0bb016e018402e8445093527ae4f5877108b21d724f5c44f08a61d824e5c06100ba11123b9c737036e1dfa3a5c0bb016e16c424d42b79aca2e9402e8ae700c20adc2118ba0856f359402d82b71466017402d89cb024a27aa15bcd651ae62b2c02e806108821d2c15b87170e6a01a40db875d09fe1dca3a5c05d1aca018422087710e962d6c02e8191158d2d6e02e8d6500c211043a587710322049c5a04acb80ba017c02d8b5b13f6049c5654d739aca35bc5c74d718ee61cd40db87169adf02ec05b806100ba126c2d884449acf01746b38d6f024e04bc55f4d6f9ace017456b81231659359e6b3805d00b635b65098125138135a653d8d69134e017402d8d6b823a27026b4c05d14f6359e02d89dc94f7359c091812914f5359e546811f157d35962e88d589ac7016c5084b9582462cba50dc05d00b6272c1488a1a97172e2c26e8b949ac304fc0af47498ec206443a44d5f824604a45404d5d80c2017402d8ad3141a048c5934d5b80be017413982ac9ab3017402d8ad51422048c59545f983962da20dec5f903792fb65f683129a5b09ec16a4c0782fa10dc08a46cd865a0dfc1b04245807a0912345c043180d192e1fa83728aab0ea42aa86a90d150d061a0859c8c83087c0e0449982ba3372125c3ab0931091606c806e80af016426e807b0a1e065c1228057037a1b34321824b0cca1552122c24503ae192c32086650c3609442aa4245848e091469685549aaf06446aacc2b0b89354e02f81c50052030a6a8c6df0d6e134a6a7c5b90b39353601f80709a9711bc32c4d4585ce35126a4c3b307a9351e34a86bc9a8b14f404386f30d260f226a1c53b05c6090c1004d418092028a637c083010231ba69fc9f1169a0e045a74d3d959a2d1c1488b649a7711a4690447b810601fc23d4d3999e612aa69bc4671a412a1e041807d0a820f4a51bca8d150e053451b4d3588d6104a699c4bf0b522ed23cdc07d010209743cd4d3180fa01fc0b046498b6a1922697c45f082934b635486209a5712146144d29802e00a40d94d27810601f41e94c298b3e30a2313c5ad0c4d1396272859c8f37151c10947598eb21d0a3c5c4bf09a915ae2b585228f131e24299852d0f351e263c4852b0f1534962d48d248eb30bac3ac4d25852e16fc303c6070dd1348e041807f08f934862d885d29a3f167c2df86df1a3b1adc359859109a9346e11881a5038934661158d149a2f0fcc37141ab835606b42ce4d15833a0712689c3e5066213741b34d1180f60f8c30c4d0f8542044a686c17f059e051a685c3cb0bd10dde1fa83769a0f08a46834d0983ea06ca683c2031a0b067c0f54d038a66337a680c4d919ff2ecc2e04cfd85c60c4a67dc45f17dd33e625f84d299ef15dc67ac3050dc933ce35886f499e3020411980c299df15042904ced809e00ca675c4c919d316dc2ce4ce7812a084a08dc17d01de046a66ac3f306ed2a161f68cd48c6b2a0c542842f14fd09b624282e7010e0f2431a8158841f083c06d80a084cb09b4056826499cb0bdc13d82d299c7026c0b24ce1845a0c2a66fc4bd09a9303e25e8c0e99bb03ac0a34cdb84660c2266cc46d0829335e29f85e899ab0cf41b946c78d721b1a669c5eb0bd1334637983050af1333e2f685e8999b0ecc6454c9b8a5a326a665c5b9088d33262dc82aa998f17c425c4cc58de61b242894cc383c60b62660c3b308ed32fe31b86f4997b0d142094cbb827e11e265cc233060d32de33b869a996b17cc2f44cb3832212ba1e2c4030a6a0f12658c101083132862418ca0989309646244c2b98560c4a657c24903f91a5e34b865103fd32b60f185209957078c1694ca983c6329e13a82d2994b067c0f64ca380f601d46514c9b80f601e464d4ca388060f12650c07700ea327e1728c9d831a055a64dc4bf0a2518d6349863487230cdc1c883709933012404f4c978c2219f264ac3630c1601aa331c4c70a3d0bce10d830f0c42198c1794c93807a027a24cc49908ed32462a483d4991f03cc13a8146991b05f40894c8b892611da644c1b304ee0a2a630c33708763182643c0cb00760f0c0464c8580820e840374c83830e126a629c4cf18a51346268859c867f0cfc2ce41d980f2088416081d8863f0c7c2f44c8184ce17cc1924c7f87ba186263ec05d0306030a63dc5830bd131e60c2811298ef15042924c75860e0c24639c27b05b10bee17d80c298e315142f44bc5830e2f122b5c56d0ad631be263852498db118432c4c6b894e1022634c32d06c1319e2ae80c298cb03a408d4c4587ee31125e2c23b1789318e29f852498c30fcc1b84c5f8ae2141262ec3c30115316e1cf807098b3174415d4c57815a02ac1834211842217a262ac03106b9311e5e481b2987f186461f4c45847615b2621c33706f1304613a82d8980b30446024c21866e0dca60ec0411785302e196836297a3)) (q (ReplayFast.packedGroup 6 0x12c454f81bb063e017c54c80b9015201440b582630afe07d455b82270c7912c6063803500be2a64028801500460864684863c885b016c4d843338666188a206c19b070a0cd402d80570ba2003c02e899d08560eec1f3837b085a12c402d805d133a05e44d080d5081910b60cd805b070a003c25289a0833710b40cd44b18ae2142a216c289066b015c030805b0822269c551838515490cce355849080af015c144806106660cd4558838f155d0cd61c3838515690cce030805b0e2626b202bc0610666015c1c383851719015e5c4838f170d003e19a842d001e015c1c3838505122e32216c00f00ae0cd4030842d071e0a245c3442d80c20a245c4433580ae003c144833380c2016c5068a1307062842129c5470bd1015e199800f00b6015c1448a1482d702e4054826a80af003c1298333066a0dec258842d06fa016c0b580570822282a0b5c05f00b610444f9405780ba016c2f48411138627840b585d107b6016c2ca8a01043e142c2bd87610b02289c50f8057140d165605c8023086207b429f850a8863151c285442d8666016c00782891421109e09f8d2c866b0ccc007805b00c20a24506433380c20174199838b07022b840918b368667003c030833308221c5c5c143338512003a18dcb2b070a2c9a149cb33070a2cd2129c2530f090a3e1bd850a801f003c0cdc05b00c226b402e8a7f02462a420ccc37b0213009400a835c801f003c1c2805d1abe2a4a007c05b0332003c08484670e25003e0cc805b136a094c02d870b083a016c4d984311a5e016c1bd878113620f6c0cd828f001e136c283400f8dfe003c3bf428f80b603544d0419b80ba016c4ce816b1341003e02d89a7052625f402f89a300ba26744bd8051051e003c4db826f09c9066602d89b500b6017c4d1805d133a269c02889a1024a26c41ed837d01aa1de41af8427085a0664149819b00f601dc4d78475133d0a4e02d805f134602e40548227044a08644db89a9063626920cdc16b0c423034149419980b626cc4d385d112fa017c4d1897b0336066435a86dd09ae16fc3c64293821a07020ccc19b03321652007c61d0cfe0d9c00783350666307c1498714851f1374113861d0cfe0d9c00783350666307c149828f0e2b16fc2ca86dc8e2726cc385c3831361094e02d849d07fa094c4d8849d05120ff41298d628e0f12fc29684d4837716042854013843201443108c0d002606ea368c4bd09a5094e12982890da11bf60308aae84a70ff40308aaf07fa0dec084805f00ba0144012801500460e045408a99155a0d740d9850b03ea15242b885e90b0615f454f8ab71526033c0e5821904a60fa40b586fd18051b461fe8aa507fa1b441fe8b8d00c20ff41c38b868da3018420886348d132b440918b248c6b2e1c223c38117050ff622383fd071e0dec08480bb016e11cc24d8714888f0ff41c5838f088e018402e86350e26104456e8123166518d61fe838f088e017430d8129024618d230dc06100ba2b0408f8a90880f0ecc28f43fd88b20184223805b13c6016c223806100ba27140848a2b06f611cc20e83fd07fe101c344861b023a26b230dc06100b628ac208861b0316040c383461b80b6018402e89c500be27d4516854507a217a42f9857d145e11d4113861b13a51a26030844700b601744e28405023a062c4d681030e1518ae2a4809b07ad111e202879f070a0e0c1bd8109017602dc02d8447093611cc5194447880e0ffc1fe83850d1217cc2be85830c56111c02f805d00b601444fd89bd13fa27bc23a821d13ee01ec19883a70d1a188c0b589d6888f111c23a86d0888f02e405b806100ba016c51a844709ba16e42da830914361ce2368c41d00b61b444f689e50662344c62583a68da306443aa462b880e0ff41c1838506fa1a242f9857d017602dc02f805d00b611e424d841d0da218ac4f989c3144e2744113861a8da302dc05d849b083a02e402f805d00b627244fc8acb13aa16e43688309143118ae20e805d00b60144208874b0ee2089c31589bb133a26e4072814b00ee05a460c462b8e96016c30d89cf023a267a30dc0b9016e016c028807701ce05c4368861b183e18ac14681370612062c4ef477180ba016c4e689b7023a27b23a5c05f00ba016c4de89a3023a275a344c37d070a0e0c1fe83ff06f6016c3a58a2300b628940848473083a1a2423e85e90ec302ec01287368d13016c02f89f308ea287c19883a70d1219fc6898be7144d1d7619883a68e970dec2f4873b804a00542a2835c8e6f151429f83b88e671c5c5064011836e2b22002c011000a325238cc25d065104264e581088e0b0184382838507162aaa382c06100b611064d6837d13550ade02e805b1ad1042622085d1056e042438283850716018402e8ad31702047c2088aa28e0b0424220846f08c61744399875d021a1c1408187188e0b1d8402e87050e37062c55f471980ba29ea084c4410ba2017c02d89f1088211bc23181090e661c643ae41098882118c2e882b700c2016c08484050e361c6439d84fb0e720d7c5064719821a1c6238dc77509f635c238cc4410ba2017402d89c082131cdc3b8805d00b604344e04013821604240094717870a0e2c5c044419ade1c5c220805d15d2048c5a047178882016c6b78a328e2b018402d8a33070a2e8a389c06100ba0e1457181231671110615b806100ba) (q (ReplayFast.packedGroup 6 0x13142d5854f036e1382646c10302c90a5e0868657052d321609f847c93bf16844ef4c19827e306263dc3050cd931761748ca698b3090c5d4484d849e2132366c403048e1b32625c1350ad1307e15a8bea983309d45ee4c07832234e214cc29905a5300e16c8cdb05a92f9e124857697c70924123881e97bf17544bb4bd787de0ee20f6c19f03d92ede0c88318974b090c1884ba387560f425d0c3ef0935007e03f801f17012e362d485a511752e0e239841297030b5416b808116712dc603f808105ad2d6e2528b7096730a04141803283db08a40f649638b4e16a4454488388c6104a382cce505ee1c123fac48309021fd243cc8830a6e14cc43c488392c614ec4414939890624e259ac5b709961672599c06902652ba616c82d5046607b2573c54519692b962cd82d295c70d145514ad1976616fa565c413082a2aee19c8ab9809a0d7255bc5a9001d2ad60438c9c956723e424187e89563169449d4aaf8b6a167226fc52d09bd24a613d82ff05a51fc6494848109061fc2494c929090a1ff2556caad126212144024aad8902120c3fc4aab92ae120449b4aa5809e012c20c42db84f60b6a551c52d19fe33e254fc53b0d652a6635c866a9503074c16c4a398b720d0226fc53110a511461af84510b7e1b9436084de946b12f42d28bb4946709ec517c5b705591c161fe8704945b16d41b5843e944f062461843c7878e351c2694a258b4a1702051c047014528662968a18943f021c1e34a1b84f60bdc16a4a198a6214bc4314a07976207fa500c047013d27fe0c686f0862b18e4338818d05ca0b64169813505d2327418a8085047a084a4fec52f0a5a24a24fdc52f0a5a24d24fcc5a711e127de1f8858493eb051423c49f38a7200924f7c33d07da0ee24f0c52d0d65277e2ea84bf0a5a18024ebc23b0b0927562da84f893a7062c3f149d1817e0c224e7c4ab17be16fa4e6c35b1961271e175899e937b00343b149b9846626de0bf8306936b14cc4d7446788ce16c421f49af8d661b7c2e2415b831a056a4d6c111199526ae2f884b693532f7c2e249a3809e0f5a4cfcc2b1759265e2ea8cc492fb14cc2f2497b8dbe16fa2aac5a10aa924e60c681548aab175429685548f1b2a5455a84a51571155625f8cc487cb0f942aa4781890a35120ecc45b1aad05ce0b981d884db14f413645fd81a217f212bc0cf04ad1dfe0658c5c8ef314d465145fb81aa17ea258c3d90961032601c80c88e3317cc38c47758a5a33e23b9c0ef180d1dc60c386ec8ec303bc646474b8bda34da39dc231176d1ce61fb823501851c5623584b28e271b842e0470b833a070a382c27b05511bfe23084128dfb14ec66f422b845607220e3c19d038d1b362bc8cf50b89001606780048ad309d416a41bd87e208d428d8568800b00140de4641832e190231ac5b90b6e0dd230dc5331a06135425f89388b9f0b641018bdc8b2b246c1a3893a8aff0364649457b833e06ca2b3c18119b91596265803289630cbc1de83a6881b13b432543fd834a2f8a1e7c541099a0ec428f43cb8be2094a18fc18306110a3e2b280c10acd06ee1c483c300760f6c19681bb0d9a19f433b834883770e241e1803b0196113c1a48cb7081106e606e8c8482d7187c03880af003a0dc2084c53909a500962d284bd1aa21702007c5391769003602e81bb001e00340128387070a2b92012c05d00b627241c189c6801b017402d800f037600344dd838500ba2b0a006c00d0252016c007805d004a271c18f8784804b003c1fe81bb06f604242e8802506f62f5c2f4410980ba06e41c0838515bd003e0dd8061001e05ac1c08109052505ae007800d023a05aa007c00d023a0034007805b023e279a084c11d001900862998574801f003408e81bb07b60e141bd840d07fa017c02d8015004600844eb89970ba2003c4ed821902120eec1e683cf13ca0cc40d985070a1617a410284db0ae215f44ec89ed0a1e1552012c73b0a15008620683fd004200920ccc5d10a1500962e88199010a0dec1e9873b051d0086206800d03760ff41bd80e301ee12c401280cb010a01d41ed838506f6017c02e805b0042005401185e90b9e11cc20e89d702ca003c4ed8219051e17cc62c81b3051a16e41398213183e0ac40b88d0d139d0096012801507960d72258c02506f600541ae837b17ae342a216ccf3095d1036006811f081a0484006440d80b6003408e89e887fb003407b82b686cf11b4285433584920b8c18c41bb801a06ec19a80f70c350cd6006812903750c7e24e831e81131844044431f894a0ff2064c1510192022a0ddc05b00c2003402e89c5023a278a0c7c18f0c3905ae030805b002727844f3837d13c50036009800d00c2016c0b58a0d14160df450840578432015a0dcc05d00b6270c0cdc37d138d05ae00680130512016c38289b080af087c4ff401382d60e2c009805705121bf202bc16b0716015a0b5c013001a01845c082891555019e37285c480af0034030863480270e141c0800d155a0e141c0800d05122e0a006c37b004a00541ae833505120032007c1bb02d50036206819b001e0174006842b15010036206800f03360f9c19a805700be01742168a81153205e42588a39079a0f3c559833102d62a7c03d82190396033c028861d00ce19fc0098367001a06e460f416b863e31ec0b544b186f617441dd8035018e) (ReplayFast.packedGroup 6 0xbac46c4ac790b6210c175884a95872b0c2508ac69c572cb44ee8127157d38a625e84e294ef049c096812f14ed389e2dc84428d131a24505481f87b6129c1c1840e8f630b640bf82d28f5f1ec40c8818b0f5d1ec640f81890f6123c669180c281e703cc0a348d591aa22b417588f08faf239417282dd0fad350e2eb88ca82a7054c6a14be9880612ba5d6cbad17d20b0a712c46b198d388e23584148eb301f40408c4c8e631d643984c6f8a8631ba710c0870791387e5918123159d387608f8aa0852f16b414b4e1b816602c470d4c73810201fc6394e1b98220c1a70cc6831ad93046040807f1821385e2a38cd29c2b175429784850d65384e01789bf88fa26fc23b4e1195a21dd2707c033028a2e02648c353075e3242706c3ab092a11da705ca8300963602704c5330aed324e29d82011926134a5edcbdb06512ece5d984d68967124c2594e078a66340250dc13f143512b624384ac979714b45e54e058b5230aa701c5b7056127564ea836b0a1536060f181e903652eee2eb82dd177531566c0843e8acf11f42b3847683f70b7c0fd41c38b3a13e40d381c2853f077c16c401b803631520e1c237053e070a6dac1811b69374e0db8dd29c03014c7004b498446087c10b8b489c03015402c89c49bff12940c94b1f81a2033458f40a1807a02826fecd2f08be37ee02684129b6f16a42e04a438a86078c16b82d30b3611d42924151898e36da0a7c151029e290a6fcc0eb08f137de2ad866282a305445214df5875e0d0a063c0c700d535b60b680d50c4507ce11a81f29487292c0a58a42829f053c5764cf599ea15e256bcd6d025e048c56b4df380560d720d5c1ab03d537c62de850a94f313a42ce47ff80321ffa162c271058926fe0c08146934b29e44df89a4948301e403b8a408fff00bc1ae47e58a86333a118c7ff03221f920d2c1a50462070a6f7c70b00822d6e0568bc287db03bc5ad437987da0cf41bc4ded988237ae13982b300960a2a5decbbd11f6062c3f54bbd83220624402422f845e2f4c5de4c6b870631aa5ebc33917ad0fae1f585589bd30ecc23e4de781d2045a08cc18302311836067860d00d51c562f887149bcb14cc68fc5a11a3e16342c586009bc7040c5f54c9d84e632724fbc9f70aba147a6f0c3b708ed377e1598bea9bbb0b843594ddb84ba17cc193493f809e2722216c2e10859001610c80048817259429c893e83df035c20541ad83de07ac0d6851e94f304a40918a789bb3131c6564c0d981a07025cac4810d652b6656c8b951429375e5bf84dd16ed375628d83b89ba709c414a4cf599ea17026e8c59b0b2e0ab26e7c9f109ba28326e6c39b0831372e13d8caa9b9316dc6ad4cad8a8632b249cc2e5127136de29f8db68a2314b42884d498a8235223bcc4810ef10bce0b682f29a3b01045fa4a9f8b422a7a037c5a11a3900fe01f806e9b8f1adc26c4dc58cca15626e1c279051530ae61585c08957063424184aa9b8301f404183d49b4311146d084429b7f04441564c75853a16721f2c33107c9007e03f8081016202cc63a801e8143036405049bf825204744df44f789ee16726cfcd9f121d36f61398cea9b77157c114858483f707540fd4d6b94f627746b589a69b730d7c4aa4db78ab614824e4c083139136d60c382d49b6704ec07c81629b63362c6a74daf827a11e2131c0c104c508a6114822f0a4136b6021807096b705f408a4b2196b62c8260ac0bd18292b1616e884a84c702bc131477f80761dfa54ac19f03e12a0e13a828a93930ce401949b393922a544d98123150527264f489c902522b124f4c11d023e27a2119c23303e536ae15682a9030604526c9c2e31b252e961718ba49b53284c5b581cb16a9369e11b81c49b4b2e8423e4da3827a057a2b7c23b0add36861f983729b2336444464d9f91c20bac46049af8b3e26ba5cbc2731a9d2dce1d783d0855f0abc1534b4196822e5c1878b7286370c6c4ee4d9d97ae11f26cdc13908f1366616f82e31191365e2db8d8b0b39143e29e820087cb143c1f24d95866e3632412c817103a0bac4124d93848607e26c8c97703aa23826c7c0f90065363613b82790065362e13e8d8a887310e42ce4d8b84fe00ca11cc239038936265bc84a71645361e17582dd133d361604d83d29b070b7416440ed81da16726c0c0f1088935fe04981609afb170417dc5a70b4a253a17cc2f905f535ee2a18c509af3112463cc5f509712b7e25f8bb495bb329465349c395be270c1c28adc887f111463c843e9aef02b405583089aeb0cdc1ba4cb1820632c26b9c5a9196d35be0868ad6936b16844da4d69868a00926b3cc93040135962f885e89ac70ae41924d5f8d0e1a6a6abc5ed08e212e26a8c5b50b3a159626485649a8f15141aa83d09a8b2cd40194d39827e0b5269bc5a91a1134b61a984189a27105420c84611a17013c1ae80310365342625f852d1769019e03384d4996f14b465b4cff88c2105267cc04f188d33ce2a283d699b7193433448858a7614b44424ccb985a1022662c6730c1d019e35d8066996f16fc36f878b8d6e1e2a658c2bb05152ea635f86471751327615a8c9c8d5f1ae43574ca388c61052574c28315d13276081828a90f3012c620452b90f214ac298852d10f532562a28cd28a2312fc2884bcb8baa2f2c67c4c938ca21afa63dc249175616ae63d83108a9f)))) (q (q (ReplayFast.packedGroup 6 0x17402d8ad7056e3574230846b02061e140c88abf0e121ddc215849b15b11c2602e878503222afc02d8ad70892357402f8e7b01763aac39a82a71ab60ba42d185bf19061ba456c867108560c4c17287088e6b37bc2df86e70d621cd4381842b17f53aae08682910e120b944cf468980ba016c34440b9939602e44de4d3d8b5e174a05cc0b90a0202a41358755016e017c02e83090f3e1cfc38e824f1a793aa66c08ca68f1714b43c54e0380be017415d82731c053a9e0f482d885a3078c66182d70b3609ec0c386ed195906ae2ce82d1035537be2d385a90e69374e16f82e10f8d19460278c888c0f030418542cd85d6374c3038a2483f719440fd41c5894a0b32020cdef00822f0c0568d150b6e071427482870b3913c61f48364838b067427881c49d4b090c1278888915b169c4564c2d87b20efc2048c2d01193a8e03c807500f6296a3d6c24f04921eb220dc46b083530961968c2489e33a8c27884e9050a1672751c28b04e637ba612c05907d23092750c41f15a520ee2a483d6838b01040e248159076205412488228113022433e4b5b87be15cc20741c596b6071210fc5d711c1075e0cb821f03ad37562a184cf03c2148264bce1d141131360f18c4c8e730fc46ea46f997e6325c64346ef81021ce227bc0770ddd0b361ec80d509ee1be2079c17f059a03ca5eac219019e2f543064005870a00126fbcdf70fbd149e26683b70a4d3a7e1818b39180531d66c58c749d3b0ed423e4c81817a02ac0c18c8118293a6e5418beb06052dce1a78b72997f01e410b861c94b301e403a8a58927324e42418cbe9acf0b8c29d82431acd21a643489350a7a21f2434c53b0a7221a2442c88510fa14c44b24bcb8b422f2a32dc2eb0cb6384a599c459166537ce6c58033099e353a00bc0171be518f6065863c9d3329dc095899d824a26724ebc307045a275a74bc5350a6624da74ac1dd0a453a4e08880f48cc7158c3314df79bee1faa31ec3bf07b218f2259c45f096527fe24189fe9c6f03d42b24e3589063772714c979107e093c4874e1385d60b126fbc2eb0fa936ee2cd8e7c97d32de45b2857316fd08965508b23023a2b3a110c22504422d1247bcbe911ee06244004749801a1d22456c5a911592f9e29b8be69abf0f9c71a481f81aa207a68ec3af1c2507ee29881fa993f169471441ef87be07ba4fbc53f13ed31ee23586588ebb120c64f43e187c21d72197c3bd065d2fd62f9825297e70f6c71b4b9b840a2fca58fc0cf163d031e01a80c6803f00ac00f4b998a7e37da520c07514812ad602d8d1c8e6f1cdc6694a2b85c631ea366c53d0d9928a61718ab488a3169c22843c78a720f1a179c0d305e527a609089e8803f005c00f4a238a7e36ea1e2c481078928862508b78943b012c5fa43e387c60ef425284b11abe1b5a1c6c04906720f341ae4387846a146c652437f871a288c1c3838306fe28821c6ca2b143a0e341c48a28943b2e641c78a1c945728ac5cd47338e662e1a11bc23703912fa60c581910fcd26a622d89a917f516b62408be889c716b41af84bd036e138a748c10d0b5515d629a85749d1f09c43134e8d88da0454074841499ef33dc2e04d6f85ce14dc36c4b9f88aa35ba515ca2b173d3a2e5528c469c3f387c5044e8996622b6c0918a169d0f0abc0894bb18a5a14ec42a420185ce021c2428bb104013a16292851f046a15b2741c45f1d03124c25a4d899b122dea73fc44501d210fa73ec2ab055a08dc0d34e7b961a2b2409189f09cf3069465382d9046e39de0bf83089ceb17bc15c8d3a9ce730c440c4c6398a6318a738c2730b3939be2f98cd69cdb0ecc2b384189ac717bc6b1484985ce0b844244d9580c236526eec5d71bb939ae17588e482c7012c023816298771644269456f987615bc1694d4584e636f46a24e698bd606a2733c5390a5e259a732c045013d398e13c81169b3717c466b4ad1892e366a203c541080d0f3e56884d883e300c40f581f1046a0f3a038c04100e1359e6b384d48aeb100c2ba4e618a8a359272fc2eb031238126ecc55b1bb1319e2af8c669cbb0d6c20c4e5b8b222ed2323c1891aa916ae2e281310c0a1b9a0e8c53b0486135403386bf0ce2191c618812f03a115de2d585769cb302f40e24a2b94460e2c5154e2b885e0fcc6414ad795ae38aa503c2e70a7a021c2428a069caf09ec5d0ccbb1742321272ac545076637da729c1031ca310641a284d8974336d45d04e4f86aa11ca726c54303c61492725cd4906a639260198e47899e07a4722c3b318ed36162a48d849c87166c2cb82a88d1b0f740bd86188c2b0f7406583bf026e18bc316868d0c2a0e9c003808a98ff035463f4e41851e15b41f885249c7f0eb471ec5410cc5124625284909a230cdc1b8406b806e0e2c0354c5b850a33b2342c023002a06ca0d3c1a70389194e34286529817010c62d4bbf87b60df4605440d866e103227bc16f1a2107ce28d81f289eb13d427b4b3582de2efa13ec27d166938ee1f484dd06c538e6204869b0d0e12c271bc37d18d106160c284789c6b10ac1b2432f87b20cbc1d44e3381e216725dfc3dd177d05b60b6821b0c3133b619d8cec9c63061408a4b9d815a02bc2b6406b81a201aa206c3930819288e7188a23070a2e72718c37d070228c251bc53b0a7221aa0a7c14f146d38be48388db05d622ea716c8b7120a) (ReplayFast.packedGroup 6 0x63429c852d0cb6244448e89c7826a37a2381c7030892331a381c7ef1ab62392193c9c70a160c9c38185f319ae246444e891d0b52040c20c83451c210c9e4e3850b113a366c4658919123a0c9c1748d7917250c9e1938ddb047a07ec42f4b89876e147a4e3c8c3113a232c4728b89122e116c16e8191138d2e264658b9308aa2e225c9c2711a4a04345c4ccfb12252e062fb85e8864f17d41934b39868a381a572c8cb05c21fba2b1c5610ac6030a461ca6b112629ac73588c294d7232c175889c8def168437b4a43867e1b8a50ec48318511ad617481d88a231ad43618510939f06c44e5c1af006527260818a828d5f1abc2d649bd85d606445f68e8e932b0fb40af4993801a0ac24c7c5a718511bbe37e82431751000e00186ee931b000c71b498b800637ca4c4c0031439261e0018c74927f000c74f48f18006318a2b2c0030ac91e7e0018d508f2b000c6a247858006319a3b8c00319d91d960018c5a8ec7000c49f47498006365a39fc0031c1d1cf600188f08e6b000c4e4471d800636c217cc00305f11c6e0018d8c8d13000c6c5463380062ce22edc00319e116460018c488a4f000c5e240c38006030a019c0030065125e172818906310b2e05b8cac84db0aec54142699732141a0fdc1fb0e0d083e2d48c2883f707ec35f41e983221bc20d5c08702b104262ea891d0eca350c0848be106a6042e1ad810a8213350c1348ca7000604242ea891d076e350c10781450eca07a455280328213350c107813f0baa247413484771486217c0d584870fde04d4488853f196a239448c85db0b1616446b28cd3122e24840c68a290c66273c35c8449197a0422134c1ab0baa247429f8cb511ca17741748d6519a6245c0ec8920841f350c2b485d5123a11e46a181ab0a7e32d410782d90b3609ec3b88520841f11e40c3847d076a14fc65a81e7059614741078d4f0611083e6cd8c828123000c6f4814519820ecc29f82cf18c6148c5e2809107a506d60f18ae51c9906ae13685d5123a1d946a18919036a0ecc6608de9190a04d40a28a430fde09a4042820f035602dc0228e5c84d3000c725835b1a9106d648f8911036a245c2018269092e244413685d5123a350c52187ef10be021c0518988892f09b415b8d4284d306d4488891f122e100c6a189f508ee11e44ca8acb02861c6c28541b58006244413685d5123a1d946a181b5092e124c489826914861fbc42f80870a4e11b466c8e8d1596104c23e801b1a8201340a2898b12fe00cc2118337130d149e4888d430baa247413681b504d21fbc521885f010e2464625820f923e176c2ec85910bba083c2248415082603dc1a281590e92134a0dac26d0baa24743b28d4313ea329c55281b4835737a41d98c77080e079c0d583f70b5e15b2134c003027e32141db8163170108a611480db04d109b62ea891d1a861c7413683498e6a0b3c6f4426d8e3a061c29389170692247c2ea891d0eca350c48884030e7a2b2c20a8413190a11f407b804d068a1fbc09a8145016e09b4344473d922e175448e8d4308c6126c1da8c850fde062c4c747358a820ecc7228523098e311238ec527122e0d2448f85d5123a350c66089110806265423c847713ea050c565871b88c6244c5e38115132610ac4c646899c9a217a293c3490baa24743b28d430d1211b466c8413009a042c19c8c8508fa03cc167833b0a4e16bc6224689869217b425b434992420d24381868906922484249845512251c0e22d89168d130d2422485d5123a11dc6608aca8d0b16d4239420f841e24822bbc1031ac10d26490891f1232083e2ed85dd1bc906d60f4818f80063784019410b80060d746f481451c9102ee19c835c8173167405bc00318a502a6127857680bf1134254405d88561be202dc00301fe363a008c0e9022900367198114800702e400182b9001a1d8c00189cb002202e400185ef1a7613fc02f805d00b635c473d4011937a004400189cb0e7d0046086800309fe1e5438e805f00ba004204fc20f02c901862418de480a30cb41a4402388aa3a42001c0030e3900565c48b5509ba2e4a001c9bd0f3e1e1469c8e030caa1bfc03084490d0a01746ae80030e7a1c0c39a871a80071e7c69c8e030caa1a246ae832d0f0a1bfc6ac83db00ba017c02d8e7b06f601440db81b5177e19f433f86110cee00541dd8349000601944e089dd0216063a00ac0a9002a027c3c280bb016e005401181b303ea321c24d8a4b094a29aa701cd3900ba016c1cd8ad69b93371c36f46859b921a14281406180c2016c1d14d399d320a241cd84148d0b02e42f98684942b277450a84a5142131e6085817b1a490c762a1852085e30c742f4429584e206d417882948d0b094c34247a78bea0ca23cfc46b18f202e23aac381166d1d2635c8632817302e469c85d10f4e02e469c85d11d56380c1748449001a1d542e286e90ce21d2418b87630eaa1c741278eab09fa1e7a3a4c015004606cc3aa81910f0a34e43a4846b1d593abe1278e089d5b02e40cc8d388e933aac27e87489d5734e405c85d10a0e0e6c74cc28908311d261e587489c2719c45d24d398172017402d8d39051226ca69cc0b900ba016c1448e991a7137be1ed83609ab706244cf4d3980ba016c53b89bb0242268261dc5430bd11dde2998c3b0bc91c2616e8e12856f09d469c40b9937a02e43aa80bb016e)) (q (ReplayFast.packedGroup 6 0xa562f08adf1bc909be2978ade84330194035c44917dd019603288bd0b5216fc374867100ca09bc03587e709be0a5417482eb062e08643ed8a27108d0c5e2de82bb1506329c025857a852b191c18887b504861f0a035c26f09be01ac0328e4919b9086640d8c7f0f6901ae2de82bb00ca09bc26f8a8301ee06bc3a68c110b5216fc3738605043201ac148ce331be101ae2d485bf0dd219c437386050b7a23dc03585ab02662c340e58291062d086607b81f50a8e359447b813304322cb2137c5bd057626bc14a806509be0f2c137895d032207646c382e9056e2372137c5e10b5216fc36f86b71ca609ba26fc90b00cb01942e286df0d6e1c1c45b40d183162142032cd7309be0194068854f0b5216fc374867112d620d41278497100d153e2d485bf0dca1b0430589011042153c47e42958b7a0a52305c5bd0576182c4778db11be1182e6b8850a80cb16f415d80d109be01ac6b987fd165a142c28183a1072e0e6c1bd84db13ba2cac5938b2500ca2efc196867d0cee0d32035c7af165a142c28183a107360e5c26d89dd16562c94593806b0c162efa26fc5bd01a20a5615d8d790a15075604d81b11b6618ac6c281af0e6906ae1228d4d02c903462d485bd057635cc2df86e90ce2370c14a80d10356241426f87d903aa1f0226fcc7f031239cc42241ab99f616a42df86e90ce21b7c31885d504ea2a0c7308bdd009603dc50c81350af6329c17481ab041e24b45d287b2835733ec3f188531ab206ac47440d19ae6370c14a8cfb0b5216fc37486710dbe167c3fe80d109be361c18c88450486206226fc7e309be23cc71a88c481a31ff467d85bd05762a0c068804b133e15ec62e429587960a52323c2e50c8d0a566b98dc3052a16a42de85bf0dd219c415d87fd165a1d3c6f08e2d06251d3e2a381f515062f644ee874d04332c342b884110bd22c942c18b2b006e2c741c581cb04311d3636a81a5194d0a561e580d18e9a1d3c3a888210fc616a42de85bf0dce1ac430286dd0cae1b7c2b882bb0b3e1ff447989a9090612bc1ee88e31bc2231470a8271052a23a463c80d101ee200414540d182662ccc0688c3e91c7208454180f71666238c27e88fd038e06dc5864dc39ae609ba692c1cb16c932c631587351b0909be2de82bb020632c432a8a83082a3a6c137868b1c5a282470e8d24935f040c328c6510ca9117e24189ae880b1014430436d8b6a117c1b64aa78236379c0af49d39bce2a9a3e5c2e505ba1f2a3fec7fd0312274c47942cb98220b2a4dec2dd13792d6e06b8b5a859b1694166416d8b1605b2248c3dd092131ae06a8c6a95bb035456e4d799a6235e218ac483062931fe16e8e5e82db176472d40d381a605b230ac16f18fd12460b7849082eb05d430a473f96e21cfa635c3db18d52b760b78dfe9453120c51447fd8fc606443fe488f9bce370c08b47cd911e0b843e640238316008a3f0cadd0fc20b9c4274add85c60b943de485b95ba1fac173885a8fcf392c42a82e70fcd392e17182e50f85392617282dd0fb538de40382e51209337640688bd1216397c46e4cd98ace0ee405f8cdd19b138ce6fa8d349c47229c24287d49c231fac24288ec9c1f304413a8a8301fa1e7a701cd230f3d37ee1448e509a5b36543cf492d8c8e1f02400cd2d04ef09dc5e28e5d0e351fd63fa8801090a24b26fac351178a388a6f9c8ad185136c62358db1173d37866f087d905ca23126f2c7fd05ca23ca6f0c2dd05c21f8a516c4c906d20d3c6fa446588ca28b26edc46b17dd36c66f38414823304641924d99928a12144074a2d892628b2415c13502ad1ece3d98485105522ae22a88aa9b2f169c2d488aa9b1f2b3c0938a088c1b118420b42198432183202ecb2f1656292c5928b2700ba2afa376c17f0dd91ec665387b1061136362de82ba9aa3040c67f4cfb99f635443f14ae9828a2ba26c5c2e7109503ce079817f19ba0a2a6bcc1030caa0a2c1ac83510e3535c62da836b08c239fc67f4bb180b61c6c1454ac59b322b1442d4add85ca2b72136c0eb04d92b7617187c891ff2b7473b8bdc89bf2ec426f88fe9abb012c0194d5b8a62259a400c7f51001356647484850fc5318e3f7848512210db66978c6306da39fa6a8c2e710a505060a0847c83ab07545d64d4581d238c26a1c09507a53506023804b02c9099e05e80ab04cd34ee0c482309a7328041094aa794262a9c0948b2c97472e8c24d4cfb85c60b943e04b958a722e52678c53b0db133b6018801d0365336623c83ef0acd06b60d6852299a709cc1598ded055132f661e82ac995b0b9470a42ff85fe32b20a1c27b02860c0416a4cad8602030a43cc879051530f6139829b187a04525e2c105178931d624d818108f9319e02d816498c737f46294c5b9bf61052629c35d0825312e22e89129893115422d894a988b0acc6f14bed898e353a100c53d04012f1607e8032975309ec16a83ed05612e4e09e80f48d1b086c3464ae58baa259a4bdc0e905591f5e1db8e4c859709d40d88cc302760b2a381c13f04ea0adc65d818718050c9e19389208cb706c401944b388be104a193c89d0b52142c32d8327021224643f78ae50966245c2418c290be614b466b891c89671c0c2f984550966244a381c9190b5225ec35b8d9b0e0e247232dc3270a16230c44e87d70b3e042446589190fde2394381891713fe) (q (ReplayFast.packedGroup 6 0x348c3a44953819630b24a4c11f1581250e22a8c4a897303045fe43fd88d612e216ac27b05ee33941fe82d4926b120466849338766101c74283f708ed24b646a88c306be38ba486cb7716f20e1450447138b161c4a485c485143d2406116826a8533346c14c489990da1fec6b7895285bf0b7c6c587de90b32264614436d9ae20db216fc2df05c21f2240ac859102923f619d84d091f7029c059826b0eb118fe242860083af18fc0eb44f589ea08e2325ca850c96148a479c2e513fd2166752890d1d4a2162288c5110e0d13465e484d091e334c4081841906b20d444e548ef9bb6027a205c9fb08152166123885891d3151c12c858491c7062c37386b10b5921166918413108a1052463c59b131921d60d881af0e35202e082879e8fd3202c241895a8fbb1f743f482e1118d1f1e3e3848310e923766dc8920918b13341ae84189163106420a839b08e51f7617282dd0fb91e9e4d28a8b13b6047c55e42d58f4e0b523f1ca370fc522be01983b711e122ae3d98081016e2e2401948a981fa0414019833b0825159e2b38bc490af064442b489b9a4602e244cc58d0c0108d625d8234862f0c5c1e84889938e1c2242bc1890f7d214e42985370a762402429c8570a66214a401c1910312200a427c8c905c21faa417c5390a76218240dc909101620bc49c895a8fc724dc29e887e8eab14e429d884e85271f8c42c87e31035004e009829307161d5243ec54510f70d541eb4271919209c444b483b8b821b7c41d8c2890c71d84601818305a920ee54f853311150d3e04d834f107521260968a04908f16d4230836b18aa03ca422c351178920be48482e5101504364aa810d118119de33b88890a6621f2147c4cf051d198e26386631a0a14923e2c5330a761f12147c0b7051e02043d9481985be0b8c46347db827e0edc23e47d18182274228cc7db103225a228ac8d711f60bac459428f851e02dc28c851501661f42410c4bd09ad206e17287c6903314cc29c8942841f083c45b42358a8231dc11a851e8fe3363c5bd47e385ce0b8c3f447db8a6a14cc49a46858b5e1a12300c5a10c0106b61b9864b150a03040d646078c0e27723ecc02f076e26fa2b3c3b70acd1f4e68e8d2300651f4626687b3179e15b23e6c3b118ed0fbe1f785228f97369423c47c18f8214dc29a853310c51f063e0887b0a7a24ca3e0c5390a76219a33bc5370a7625a2287cb8d0b8109760d781b11761096e64b8ace838709e408941a99ba621243ee41758a92349a04fc1750386027c2f781a882eb142c0e1809f0be606a404f817504ba096c6f584478b72311a12dc175013e17cc0e1825b017e0c946708a830096383c2834261809e365212dc1c30be60c940ba825b04c2348c061817f0ced05d62f981c306510396072817488830b9c043850e83870ae42858ae7088d066e0cd81c3002604742204447813e0ae428385b5050a348c74c87ff00361dc21c0c4c70b39070e08f81c30701110622089b087032a3c1c08a90838704a40918a7d070229fa079c4c7155d027e07987c1088e0ae404f8d310386195204fc0f3088e17bc08185e90caa013c04f874e89cb0acc6f684e4888f142c22380f30f821f2c15c8d310386385c68547cb88e62b9c1e58d0a8f832fbc07944478caa03ce2238bf5088e03cc2f98c711a1503ce74c80f28f6b043441747af809e020c19c871a8f4f0fb415346478af60542265c7950a0d0d9e3da89f081e70d9c07985f506521604628419b9386132c0cd43678f4e0d9c0278c8903660a1c0d18bc086cf0d9c20945098c063464191436786ce03ca0cdc19b138903ce07985f318e21e9c6768509009e0d72284cb8301e617cc3d385090ba616646768c950516041462945098f4e191a079c0f30a121f3407984728f4f1e9c38c85048e371c6c3d747a78e321f043d387c10f961f3628585ef1a791f2e3a784728f830974223412796aa049c56447b5969e0e145a945219c82148211ac23503d51ece2908523010602da3a7c2b90bde0ca2399c20505b1182e0258c468c0f1d3c595420385ce20320f6c20303d9139613985b705520bf413985b71979132e1c5838115c1111e079850a84ef1ccc30384471421070e208835304ed03ce079846d0c1503ce6b182b90a0a16bc2658e8b01e6377c6f5827305fa33ac61e82ad035e03f42728bcf06e213a40e144cb982209d4264859c830f06bc6918bc481e70ae4079818708f113262cd84c909961ebe5e2828a8ea3043445d471792be062c40846078e2e0df45054187830e181c641474f87162c923a6c10d0b5519de0c384788c8f1724745460b857217bc2e985af0a0916ae56d8ad50ae62b322a7c455129914be10c833908f9137e67585650e91117620a8e4f083107ee12181fa87471f2c3e6431786f20e8a14ac41b035e37d213bc277051508666ce847880cb0a54032845b08ba08644ae891d09660d146368d71128225bc4f98966852b019422a895104330864032845b08ba115414a889709be0c5c44e84b3068a167c6368d71171a170455186df0fa632b445144df88ba115422487d11132137c2428659113d137e17288ab0a5a17546f94317915e22a444d852d1ae21bfc6b488b0852b019422482951d02019422a8d3712990a56032845b08ba115410c89170b52175414a831718da27f410787f115c61bfa18bcd091291) (ReplayFast.packedGroup 6 0x1c366e6841487cf2d3c1f38b568e0b32e461a82128dbb16cc2ca46b38b2e36ea32bcd1b1b4e0b4a2c5c5b90b1509fe13f8e9284730d1437b419d833a08e2313c6270cae277c41c46a9899a1f5a32bc82305ca1eda329c0fd101513862db84e08a1317cc27e85088c8f16845ca46279066120c3db46038bae212a2cac2730c062fac0d785948c0709cc6048dab0c06345415580bd022912be5de84ae8b2b16546d385d992f636aa2cac2ab0552396400842d58e0a16e416a458b84fe36fa0c2c3ed030a1f2a2bac1111315159e5f08bde8ac723744b9455792be12044a3454b8b42303a270ca2f01d236aa244c56319dd0ec60d783b10e351176040807d042508e611c8d190b090f562a388c519ae15f428f80bb08310ec63e68353076208141ea44078046101c11a80650b7a36141d8808305760972203c23500ca2a1c0118c091a8202dc2bd8e4487d704ec16c42718b7a2e0211ac02300d608d42f9809f004635e40818cd719fe22b42df86df0d6e2b9c38389410a7237ea11ac235013e008c6bc8103083233fc1a288ad1c0e170436f86b71bf614e44a242699b5e063a07fc09b19c6058407c80ff00fe0a2412e8031196108d601188ef004616f404f810318da1172101c39709f1033e1d98c8480cf14ec30040238046019c06782030b7a019426384a91c89080e13485bd0046019c13885f7175e080c11a42718046019406784c704d2019c2038e45199a15340e988ad0b821b7c372865d060a12241388889103a3abc46f42718cba0fac4648271138e0b22244c8bf112e3abc40b4235804609a42e086df0d6e019c03283eb091208d2067c067004609a45c685c10dbe1adc0328541019e24ca254c2bb1c1509a6011806500ce0a44011806500ce0ecc2de826885231964235829088a30ecc6918541049611f4660818107a6025439e87851d290ff625e84508283078c3d8410b82162f82030c4c70a8202441ab83b31a3a38f472281e1006605046a185628047019c04f802318da22b2011c5c10dbe1adc383806100ce027c1aa8c6d083203dc1fe895d101a22f4011895087fb019c148809e80c3019c62783e90406342403042038b1a162c2d4884311661f54389853b09061802030c3e9013e019c6368c4907fa0184101829100cd0186148880d12ba01844ba44898bb2177c41d43fd95ce019a1f4c09f0bea0ff21e0c45708bd02466918090846b0ecc73689bf068a00b411a84d286af02641ab8d48852f153471e4091876602440da429187661504636835508ee37a40c08ba2819f12ec5f0834509ad019e14b81b100ce0a4406780651262229c3fc88ed031a0b9470282e905d63aa446940cf80ce033c2f083c1114e34cc4a043c1819e178451a8297036206bc033876f0ff224ec17084c711a6078c13a8e4d04ab0b640e7c3b7028a00ca067c291078214cc296809f061a0a5c0fa8067105a229c4cf85a909fa170449d86e5036e12f432286c109c207340e78c9f043a033c1f485570ca609521d1c34510410a5e0338291052e1f841d1429780ce0a5c1b686b30f820a441e0429780ce0a4414b83a3946e0f0214bc5e1146a1eb2033c5bd0522019c03282970a860e8c5c043eb8fbe213a1d1c5bd00ce0a4429c8a35052e0fac24580650746170436f86b709b20d1c27e84888917241c172880889130c9c6ec859487d714e41e0caad10b10a5e14880670a722ab4137c85b10b10946173860080cf027c148826f0782094414b80670b1a12fc2e0897507d6203214bc8b313622572128c539155a21640d881af146a0944170848904ea32ac66182e9052e019c25d8e4d028a11d40c740678a72116c03342978a7228d445989590b52211c6db800f12961b742c982968913235c44888df1b6e0fae22d88e284a31434402880f0faa1c3440487b90e1e100c6db85a9108e116c67a84a90dca1fec11f82510912122c18286210aea1aa41f5441b8ace1062101c203110d0f0629c829104de05b404f8aad10b21c4c2d4800f0b82164c36f86b709b20d1438985a90b821b7432b86e105be167c55286ff0af6226465382e90c4d09be737826f06db13f404f426f8a7228d45c6826f12dd0a461b6806507820a441e583c18782106c3e088a70b52170436f86b709b20d1469a8df088370db41e08065146e28d449d8aa50c8d0db62a5836d0782229c2d48bb5097e35ec4a0436d87821d0c04f87c1181228d423588a7128a24ec2d48d091c0e0db44a08345124e045c20d8289173d1eb643282e70fe51d0e712809e8d671fe4173886a8a9714a462843c18a9601941e086b3052323ec0d782908783152c359853910b621642428d991c4638442d487ad07810e8e03285a9171a37641d146b38a96366c032454b8a72152c2d485c10dbe1adc26c83451a6a027a2a5c8b90d66027c2a581af0e8638ca2a5c54b18a122e629c8e2310b235ec389c7d505ce210a359c09f09fa2e346cd8539001e28d425f88b88837106c6cd8df08cd7167c334866b0e261aca1e0c53919ea0f0470349db898e1d224e8c48510b11f7e17282dd0fbd00160e580048f9b13343e647778d7e1dda49cc2e51271035606a8b34938b0c3469d418f88f6063a048c09106930d24660400587b600124e1c1cb17a926c625f8ab6934b091c100499f8a7214cc4a2498d9b6a126a42cc16d10b125a670c836092b7))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c2528b0c80032d5c0008b4f0012293c586807500b22d4c1ee830b018a05bc00586150c3a1a64024840913e20eec1df83c316a22d34021839f0175002e0058b5307ba03544f880dd168e086c10b8b4b168a06f434d86870c22023c5a88331077e0e9a047cb53018a02b428d81c5033e32940f981f5059e0d2c04741c587760f0c39c8339169906f61858b53018a102420783bb077e15c40de8b5081ab05bc5a983dd038a0126031830b16a602ac053867f1cf604a44448a9701d2004420e85b91bde0cac4c4400b96b2002c5a380dd13e22c3402c830b16a602ac02480d50bf61a6435184911cf604a420e889081ab002c5a38b0d02de03744f88b5307ba154406a81c58d4a123a06ac30b015619fc2788d5f083a2b240948890809327c4586816f00ea2d4c1ee830b018a02ac30e867f025e04a45aa8a9708220d92005c07500b22d4c185821d0ae60354586400980022d3c02c8b5706162d4c06d8b47161a00245a8807b00162d6410e857301a9002e5a88331161a036c5a380d913e201645a98b5706161534024800b1699012601b86d7077a1a7434d81c50cf21a1c10b832e80172d4403d8b0d02de036c5a380d913e201645a9830b00922d1410b85fd00160352024c049040a15ea005c4db0ae22e72004cb0d02de036c5a3805916a60f7418580c5001210242078b5b077615c45ac81bd168a32fc19e867f001506f639c81bd09d60d0219ecb0d01b227c4196812f169a2d54024839b0175002e1858b5301b62d1c5ad8b5907ba0314207857101b227c436784db1739002658680d900b22d4c1ee830b018a1a7434c867f0012185427b800b1cf62bc41b081f7883a0fb2004c0db168e03644f88b53015e087410b8b59168a146c00483b900620cac0f986cf09b615ba004c0db168e085c5a2821d070e2d62000cb57000200245a8833d03ee293c06d8b47043a085c5ac8b450e720e1e04a838683ef2d5c5a983dd0962185c35083a9168e037458681f713e112c65ab800100122d4419e80a7096227c406e8b47161a087410b8b59168a1ce41dd80c9152e37e40cf8d5c89632c340fbc1f702522a5a206c6a3091d0d2e0a68af083ef2c3403180ab069500265a983dd015607dc34d86870c2200245a380db01ba293c58689f1077e032454b834b825e39ec5aa8437002100265a9821d16b212c4004432f865e14441a541f786162d4c0628409077e0ef45278b4d01b62d1c10e81f680032d4c5ab83dd0002293c06c80db168e0ea44f88053161a2d4c1ee80c50d3213dc0978e7b15e21dcc5aa43a986162d4c062840f16b615c45ac84ed173900065a98b5707ba0c2c06280af00ea0004564805502f2186431186990d5610241e18b4d091a1074210839116a900060008b0c83ef10345ac4009881a2d32000c07516a62d5c1ee830b015a12d420e875b0ce618540298001001227c406e8b470ebe2d441df8953075207d40fb850d194a2d123afc05313e20e645e3475b86162d4c06280af0d3210241e183bf169a2d441c88bc716aa0e5409789f0896b2d5c0b7807516a60f7406283330616014c4f883990eb61d7c21b84b486172d4c057837b11662d541c48383169a2d3c19b88bd06161b8a45ecb5311662d541c18b4f07122d341bd8b0d18c222e60928ac88643229c5a8430b96a622cc5aa8389169a0e3c4f8804307062d3c19b80a70d1218cc58684a701ba12d418583210a2a2d2a459c8b3015e22e45a68391086e2f6473d430b815602b405386330d120c2a45ccb5307162f644f848b386f62d4c1b38b4f06fa36b45a648af881a2d3a453c14d08ea2bc244cc0111591225e73d81290866351454b436593e22c3473d8129152e004420e843706ca2d3a448c011152d222658689f11cf604a46098a968c130bac304888890cf2a6437e486585122d92427c5b3056a09cc5f5804b0171212e2de8502908f13fc04f4213827e084a421c13d1bd1033e0678c1885a30ecc6c2421385a232ea09dc27502761ccc6d941db83b6084a41dc145115d07b6159819f03da08cc19042f790420bdc67282b303da0c82165c141195608ec16548398faa05422bac5751c4d20ce15a85b3013e208c27f8594904739d404f441f96fa2ddc20f8b7a8f6309d43d8471384ea1c4a07ac59b01e90d966348365170a13745a6482199ca0acc705481d9ab621fa407c09f00c9203664e87431391202e15a8742853309ec14c8ba88e3b045438e81128ff71fec5ec8c0b082d1fee1448bd900da2dec0958aa11a9a0e646058b7b14ca2de45ba81bb16ed08c611889c5031623d23efc437022d0f561ea87f30b6e040c1ea87f304e610641a284150892167425d87de8fe708d403247df976617121eac3d5098e1f5e2db8e7087ab08d42de840709fa0aec08189af03620f52128c4bd0a7609423eacd410af51f2e60c8a948f83150449947839986166c726425b8606096a265cc5b082a31b448a878310663534034809f17de03f447c880313ba132c15d436b86d616d473f47b7802e1ffc00d87648f5b011c10881b286ef13b41bb46d787b20ef436b426b817a09aa3b7c9b314ee1dbc4f4812b13751dbe53b899d134109ae055826a841b08341324743813e0aec2e8828908291cf60608bd28e3717b45d7471385a608b43d845cf8156323a202c5cf1869100620283ff080221ca202c40510cd) (ReplayFast.packedGroup 6 0x3861228dad07ad032617380c881bf071c06240dd897e1bda06dcc450469036623780d5857635e2069c8210469033609489488193121429e86d8811f098c4fb402d9a4a282200cc0c9003231c42f880cf1a4617cc2f585450ae210642098be1005a035455281430f2a0f441d583af178a033467980c30af6033461c85ff010a09ec146844905a60ba406981a30b3a261c2d1808f01ba036c4b984c501b1036e65b8cfb0ffa036a06ec7e711ee25dc06dc9dd163a2c546aa825681b32234487883f1ace25b206acc710be203245f085eb0be601945ef841901ee0064067888504ea2f7409a80d512ca168440d40d580ca033c149896d01aa2acc4ef40d580ca0a4c13a8aa50af6189c4ef870705a61f1c35f82e91c25032600c8c710be2033c69185f30bd60d141a9835b06aa042c01680d50f2a01942bd829317be221465382e9019203644b6829317961dd431387c71c261afa06cc7e9179a259206acc7106aa17ac28340cd83ca24a2016c02d15d10326484890315662f2a020c5b50b62141a00ccbaf0be2006469180cd0192010404c847d18ea051464a854504ea272c7018b730a0d034e15281a6812b200c48740418032151406080411a46033404c847d0be632540a289cb0f622dcc6de85068083006410280cc803300641d780c908ea020c0d0865a80330ecc06483af075611d4041802d00320a0c39f8db505b2176c2c88095175e17cc2f8893f190616e4088827f01be134414480411465032623d80c908ed03362a283d2819327d41d789ce818f06bc71940c5836e000205dc667106902961748ca91c59022e71d84dd181a1a02044ca1703962db202ccdcf142d014e0e3800080a314e43004049980a031a021cd9f164500ee058818101ea00ca01bc2cf046500d666283a6801b146c5dc400980320a0c661809c800f39842854001961a000400389f100122b2408e86eb152d002600389f100022f645aa812b0d962a5a003c063025204bc73d8a9716aa03a40048b57000e003421b87df022a138405f8c4306f22d345a883e316a50036031812f16aa00245ab8129152e39ec5a783e7006a00340818411169a34fc01b818316962bc403b816f01d2033402985690076308c6408d07149e07d4110814d182d00ee196803700ee05bc066805313222d1c10d80d30c3a19d433f8051069a0d841b18539083a109421481170a960a3415f82f2801b00d4031812f16aa00241f3800716ae05bc0948a971cf603a40668053111204542dc841d0076293c022807d169e2f245cd8c4704161dc45a28b47169a34fc0068cbe807703a408a8af1029a378c031841108c234fc3f7403580c604bc5aa800907ce001c5ab816f02522a5c73d80e9019a014c000807f02fa1d841f68e87083a00ec5278075006a05240c581471a1a0bfc5a28333091a088c3538b590d3e0fc45a9836716a20efc204403b80fe12640ae82ff0496399201ac3ed0ec203a40318035083a16e403f8b4f1792012c3b88c47169a34fc0fa808918d1003633f8c68800f04a402c4001800200345788007161a052c02c400d8002001c0a485ce800f2c3401d8a4f16a6001c5ab83dd00020c2c06280ab094a01245a580431592022c5a6811d152e39ec092800d16a9022e1e18ccb0efd01260038b5716a6129400080ab00922b741878b4701ba27c473d812f01e204545aa843701aa2d3a024c00716ae05bc5a984a507ba103431d403b96a6001c5ab83dd0002031405580d901b627c45a38b0d00a612940b7803b00862d2c187821b15ba18ec35184f7091a07dc578404381e2343a01dc0d91cf500361ce8d4c800f00ec4f8800717b22d52003cb0d000e00042cd8599015604940068ac88077018c00380010b361664055800d1cf5001e0218b0d000e2d3c217843b11722d52003c007169a0364527803b16a60f0c20e8bf30cfa1a1c308808a8087001c5a68b5313e2010c5a78e7b08662d540dd80bb149d010e217843b024d001e5a9800707be0f6c4578b58800f001c5aa868b13e201245864007800e029422480010b32029c02180c9088a0cdc319868917fd03260008599054203c421d843e800f001c5864059850e2a5a003cb4b000e27c402180590d162d5202cc00713e203745a3821b0176293c03a841d00020c2c5a980ab014e04ac0928a97159210ec6098b4f0d1201641958968817703644f88b0d000f012400340a593e204bc5864001961a00044f880bb000f04bc5aa400181762d54000830b16a6031406c8a4f161a129c0528b4d0786001c4538b5107b238e2003c0d9149e2d4c0528b4d0786001c5a780bb16aa2c3406e8b4700020c2c3bf86170d4207bc5ac812507320ddc21d8ac8814b001c5a780af066e0e54371400781b2293c03a8b0d01ba2d1c05d8b5500022d4c06280a7037a2d34021800707760efc5a88bd708ea2bc40a68169014a04dc07080e701722b2421e8e30814b0f6c02c84a70c5e18b431486a1014a18ec40f82410325001e5a983db161a036452780bb16aa000418580ab18d61a7434d867f0d0e18440648a970116001c1b0841d08462262045c0d9149e022c58641bd961a0364527830b16a60f0c01d8c6b0d3a19e402840bb97b20024000408b818a022c1f08320811f000406c8008809310cc0918ac880132c3444b89f080030024000400b872e10d4521400996a6)) (q (ReplayFast.packedGroup 6 0xbec1a28455079d044600c82730a820ecc3e08597099e050410b82991c8503ce17b8906816b1e6c02a40259012116c17084830bae117c4da852d120e25c4737896e803716f411a80230fe6101c06a80f30a72009401f8b83068a1ffc00d8111064e02d4240845707fe044c2e240b581aa16f411a8025080e00fc5c180f30a720d144b18d00804b03cc29c80d9046a008c06a8407016a2144420885d0b520d1c2e080250dca21bc18283d510e610042bc824f037502d607980d9046a008c3f980d50b7a34c408f80b51159047e011885f090214e41a383ff0b82044e36f86910792021464640f381b2101c43580d5080e1fcc11a85bd007e2e0c3ff801b022203cc19341118ec6043e0f18543036a1e0c376852281e7101c11a85bd007e0354079847318b503ce01185bd01aa08d4203803f0fe634c45c1810f08ae006c3ff85430e6a02dc28f85250a9a074c08883fd11da03cc4678bad114903ce01187f3187608d42de80f28223239c4668bad113d043e11a84070b7a00fc4b185c10dca1b0449188a1021e138c414410f846a008c3f984070b7a30ec49580f387aa17da06ac023046a16f406a40e584ea39e2071c2750595036606c80e3080e02c429d81f504e61ee451a88090b6e03943f5859d09760742072c273013e30241598ded18da36aa071c53b03ea03640118aad10b2216c0a582de81b314ec32a83451b9201ae03585c4819b0aec4d740cb8206036420a40b59aa226bc32a82bb1a160d4c1ad8c09131502ce3ed813f1742058c31940b18292008c173853b03ea216424182730162027c6ef82b31bda02d40598bb4816b008c51a858d0b821b7c35b84d9068a1bfc270895881630b9c29d802310b228d467680b10b8202ce2d18e8a8163120c29d86df0dd21adc33884d5097602cc05a80b111e902d60a98c30816720c4058caa512b502ae0558539016202cc17389d0816702ac4028539090209ba058c0ab0f9214e4242826e815721fc41a8957120a201c0c682431862023666d844080ff2a6c566811f140501560408083016602d42b5403f800a0aec0588057007e015455d8c8b014e001403f4055807e029c00284b300fd00fe05880ab014e015c002803f1232008c490403f80ae292c00281f5083a2cac01f8b2707061be45968411164900fe59580cb00ea02345928607190e0e243078b2d007e10dc21781b91aee2afc5978b1d16460154346408d866e2ae201ac0cb077e00d404640b1883a001402b80a71a5e105415d807f151a02ac52580b1164e03345948331007207d459580cb077e0234309867f1bde01c418d40cd800a015c15d841900361eba058c057000a10740fa8437085e02c404189ef150a03cc130841881632ca455f8b2f02f22a340718055149600e40588b2b019618f41df8215011a184c312810f019a39dc11240cd85de23b2058c14f151a2cac5978a4b15da039459440ab814e15fc02b8005016239940558d77019a304c08884b300fe181c1938275040a0b4a088c41115ad033600282ba8163001415d8d2f014e015c002857f016201fc3038a83064d02c62bf87ff193202ac0898d6a814f040c0af810300ae027c002805719460aec3b08165048a35aa03fc09500461ff2021c3030085015e23081af108900ee0198633053d00de6bb8d38800b00ec13980050dfe16e45e4846111fa19240888d230ee1001600280a70a0d00160d8814d01620014144858a800b09cc6a785b9179201fc5d780b1029a044415885490b160bc40fb8071004e029c01d8d2f0832231c01b817f028a092c37d85f7004e15241dd84db0ae216445de8705060e0e3410a84ef0442033402b8005167e2c6459d83e5166d015e4f689e513c6276402b83e4800b00143d340cd96162c445878b1316920f92002c005019908865448a91151626840028a9283ef03ec67140b180fe15241398d270f3d01fe0a6827319d616e4053803b06ba106407e843113120a2403f80b108ba027c20282a8829b09cc2748d4e806f16e4088827f006e0ac2053c2731946118c2dc8d23029900ee2a185b904e606c45cb80f3099e13340538ddf03ee226c088827f007611d410b82b10442148c6c08cb8844308ec0a289b6842f346c27a8522814f2e5c26684cf04e603cc0d8854301fa2f1408e8bcf014e02c4059879b1c36354c1448e87199107de5cb84cd04e603cc0d885430b72377c0fb8027022226b42ba846106e6192c05f8d811a3632e415841f79bbe09cc0d885430b7202e404080a70eb219ec3d941f3887233220f7c4bd00cd060615c818103de06bc422809e83df1d3c2f78d210ba616641458bf704ce31945ed8ad683cb22dc062883483b708dc1158322809b250c2a7844908260d4420a81db0a5e03ac1a2804d1a4607943f987750d12137c35d86e51af9079622a895083b7112432c89428397209c48f824710990716113808a837b0b945e8849683772f8c40940d190ae03443dd415385c614ec326815300dd069e4338ba483430ecc63a8cc0832711b45f741818a02027a0a5c2b3029505be15a86dc82d30fdc63a414d979222a20a5c82105a9049e2428126824b0b8c09241438a7a242a0a0c019069104de2b08e3e825716843bb41278a7a3882092c537195d0476263828e822b100c49a410b8be205042af88e881eb0bfc6e540f18baa2782073c25903b5) (q (ReplayFast.packedGroup 6 0xa03dc2e300c703140fc403b8f3a00ec3c840499b6e1d0201ec791007a1d5c001823504e600ec3ce85c1144a169c3cb8bed0ef500f63ab80030dbe1adc36280630f422b9c3c8823519360acc0248d9b01b21c6401e4049800608d43b385390091018e3ab8063000608d43c840638dbe1adc3c88533009309cc66f84d50f2e12ec674403d800601dc03a80790e52034c6f582b31bbe15ec52a8af309320574600403b8e0e1b1c64d400380921d5c001803b0e5d000e38f800305ca01dc03a80790486018c01e81fd0bbe055c31b866f1861018e0c48002807b193c3368c308007000c387403b807a00ec3c3403d80061c3c024875705ca1ea403d80790bda1c6c61d876d0f221e74242855480771c7c024875700061c3c17287a91942063431b866f13d6385c3d040318b4225f2006c273027e06c409d803b190a28e472b40038f52012404e8003001a306403980970e05003601882b50062003403b807b00ea299c0508afe80631d1c001875700ee01d403c82dd0e5e1d0417582c50cbe193c36481250f4217ac66b879119361e72006c0030faa003423a807700f21d5c3a3803106061d041758af4806301dc03c82b515e500363c38079001a00c458d81910ead00c6006800300621e5c01e807700f601d403c8787158a1d5c39787470bae0b1c32f86610cba193c3648669024a1e840a8879d0a62144c1898587093e179201ec00d00c6026c047803c8137057404d40a182ba307a018c00d00c60284018408f80ea01e404740a1800601d403c872f014203bc52b808f007903be3ab807500f230dc52980c584861c7a050c15d1945023e15a8a548063136c006806300ea01e41bc87870ef6023c0188a58811f1d5c0ae809b011e01e40c88b168137307c01e408f983e0c0a018c42b07da28ea006c00d006100f63ab874705d61d02018c003152900360318003007a1e1c04785170bd2003428e8031045226e42e585cd0eae2d0459784a7171d023e001800d0a2e147401e803100ea29d453987a10ae6099453140318e7601d42f584fb144603e43cb81eb0a02031401881ac807b1474001803d0bd6288c0f58031011e1cda01ec03d0136000c13280030f0e01d405084a50f4215cc52440a180ea29843d0875704921cba01ec09b0a3a145c001800d00c6057407c85e90f0e08a4088815d007a172c083403d80e61284549812d0242279c561803d014203bc0be81f10e39041e59e81071641044625184a50b961e34094806d1461026e00187870a2e00342f4809b094a128c2e58ba681372cfc25085cb1685018e001809b001a000c04d87cb0136000c03b80750a2e14740318a4716122c1c07c822915f6041e2b987a080c701dc031878715de01dc2518b050ba22c0207cc5eb0b0a288c61c40638136147428b800301f21e1c03b8075094a018c3d08585144630e451f40f98bd61e1c3d08063894a1cbc3ab807500f2018a04dc07700f22be403b807915ee1e1c2528aea8007000c04d813f02c1026e0018073013632440b089cd027a272a04dce1700061e1c04d87a10eda01dc03a84031489026e03d87870136000c03a813900f2296c65c8a6d149a1e1c70b8757061e000c04d810701f2044a04dce1708ea026c088410782ca01ec03a847714be306c4cd807b00ea293403d8075024628f4219812f14e1026e001807308ee0edc04d816481f3150c09e800300e605946a0809b035e063c45583b702d1026e144825c8007385c00187870f42026c07c84030ed903e603b807915ee08242f485cd1601025e60f80f9109d000e10885e70bd6047c3c38139027a000c09f809b0eda041c3a981310e89000e0498097023a147c29281e1000609a2098c09b00ee01e42eb82dd0f421db424087790a6a1a3c3498c270de61624164411f842217ac04d811f0f0e04463b6813f0221047e1088475012e09a42e38bc882271db4088c7a1020f1e7403d8075078a1a3c3618c270a6a01dc03c85130e8e1d5c2c98d82813b17b404e82110bda1f945d7807500f2041c5208ea313de296423a846714ba0fb451d842b0ef5041e1038cce818b294453a84dd14dd02766ab810310161942031c12519b60cd2024c7a90bde0ae4423883303b61e5c3a080c50e3d0096058850717d6012c13980271bc61654058897305f601ac0248e25004a1704373860500c63104088887d013a300462b82ae80c738946f1837b01ee15c4035879703ea094c2098449046204c40998b25020e018c2be8583072e3a2458f8b1d164e08744e18c250002059c0b88177054a051c57e40259c4a378c058897300d60c3446d8961004a2562024c37b17d6378c058897300d60a34208835106aa044c2f98509196a39bc5ed8253000207b402680a314262d8453485811b520122089ccc702221e6443a4111815624ea013c027005e21d460440f393ae067415440b19cd205ba035c06b12e602c4002816e816301ac4b98c1f009616cc623406b81e602c403586e90ce2044c139883711022e9417487d505a502c64b0811301e6167c41b88091102090c058816d040224ec74182fb022234244b74113823e24ec089811f12c20bdc0b681410a72122c695880882831634558848b101214e431f411f8226202417b848b106e03cc0c4811f0dd219c44f5801912e1047e2e18005129d044e0ea8961127614e40538655129e) (ReplayFast.packedGroup 6 0xc6011890480070a34011890500060a340118e37100e00c4042887f016220d2042c937090a0a3404284db051a01942d480a5106a071c61582cd036e00040c688d9050a042c4ab408580ca25ac74b866b013900c614680231c6e01942d48031010a25ac2e086e90ce2027605280ba810b00c41468023100e38dc2d48065014a02146154031851a008c40380650b5221fc0188db70dd219c441a8c31010b06347308956806315044b582490a6e170467b86df0a9a19341d9852307a6074c0428124800716a414680230b821ba433886e5060a019428680310f1e38dc403831106320bbc052818d10fe255c6cd896b17ce2eac1ef8dc5000500c62d4828d0046170436f865d00ca20d44b0824f048625ac43f81511bb2074c16188d8805313fc013400f8052003c66780d08053009c04f88e500520c3406880e5101a29aa014c917013a1fbc48c818d0052120c4138109006203cc48f403193d619c401840f389f60342072c0d117e2203408181ab10162a9c12d409d813a246a014c2e50051027626d8027104e22740db802701a2202c029400f81a203e448f8c95001e0394488400f820e246c07980f9123e034404e8919013e0424089800f112503ce07c891f0a8e217a072c82701ca0344242811101e606dc40580008227209c48c86ef005103ce08380f301a220343f6411181f2247c068809d01e620343e740e581a203e448f80f3013e0274072410781a203e427d891e81f303cc068827518be16bc08380f90b39041e40580d081f3304426440f3904e03e40688e17123e027c079824f11c903ce07c809f004e230c0688e17123e24642d085490a5200a446582dd177603cc0c98c6281f303e404f81cb04ca034401388c306062d9443285d100e22a744248b6e81f3027c472885f0a7e2474413891903f6232a079c1091222045448b40d1804e248440789211be2248429f802701a103be10d80d700e5034648c8d6500350316040808318ed02e61408ea6816331646198a248087025402140af8026143a050c1d70c8100ae06b83dd0055027628080268137009c6cd87f280271714009804d0b8216942d3894f098e168c73840138b82169404d809d0f3212cc6fe8d2f0b46004c13980fd020601ac63683510172336204ec09d18da004a04ec09b0b8a112464584651595026e002809708b6171204bc957011f036443b407b8e4a03643be4003800635b2039c003187d00ae0018620804f009c0058919002600ac026807b1225009e03982b5004d004e0058919005601cc15a8827013e24840028012805709cc01580798b6e0e02039c0730a0e01e413985b714f101ee2d38cb7123901e6139828b013e09cc03c85b90552386c03986530a0d01e65f5807304e61384283407580321f4a039c073000a09cc2d9828b0bb201cc03a81af04e616cc53c865680eb09cc2d980750bd629e4282407584e616cc03a80bd14f2345203ac5b304e6027c03a8c2f055501d62d985d300e609cc14582a3002207cc27485050a8e0672039c5b3013e01cc13285eb09f6027c1328581182a09cc68c80f3055a01d454140739a5216cc0398a83181201de676898880eb012c223801080e7002c413809f00ea01cc12188e480e7027c0398c570c3e16cc1398a0300ee0ab4620804b14f501de0058ced1812027c0398c57097234a42d982730546060c63e8001197208ec5ae819700ee1b8c5b6828d16d209f40e28771065a2d9a03bc0b10a0901d6005885e80e716cc1398879055100a604f88e4804f002c49040178a66168412781bc8027217c48e84bf03a22392005c027051200a40138199002635940058017002601c42f38027056a142c2a38c09005212dc36d819a8027004c014c017001601c41bf4013804e0ad400b800b08e6001404f865500e200a40094027802e002c0388276802f00ac00b82b50a160a2402785b70f6e398413e81b300e6105200bc04f0b6e09cc19d802704fa005c0194073800a11ca015c5050a0e0ad40584029812a007606880d90ff9005e0278029002e05d40d9400b80160074017802b04e60cfc26f85b30a0d002e03c827300e602bc005407380f201d4039809f1c360ad403d82ff07e6142c03b89ab08e501ee03c809f00e612e4139800b80160dc203cc07500e60a6c31a827300f2345c221407980ea01cc14d816b05121dba039c63504e601cc1b88375017e13cc273899280e701d415a807300ef0dbc283407380e60dca03ac27300ea13bc283863504e617ac27d8bf906ea10dc73e40758a0a01ce13984ee80c71f4464140498bde2f6a01ec2070af500ee0f1883b1985003e17181ee800700ec001800f0dbe00f42e0858d00ea1e446b3871e80771cbc001800f0dbe00ec2e085a7000a1dea01dc003001e1b7c024400f8076018c007864d0c6200f403a80790aee01ec01e872319421c0201dc0630c9a00ec01e807500f2366c03981250e5d01ce01e807500f21cb46c9883c80c7003c0d78063150609d401d8ca90d6e01cc3c8859d0976025a039c29d011d018e01d80730d522f12007c0630e8e197400187910076150c35b803d00e601dc03c82dd0592164c2c781b109ae003c1a2876d08320a241d84097836200ec03984d701720d1407e841880c7193401e807500f2018c3908d930e21018e326803d00ea01e416e80630e5d023e01e830d1b1a)))) (q (q (ReplayFast.packedGroup 6 0xd140118543016a106a011c0130dbe1adc383861b0ed21e5200dc05b0a66045400d802300261b7c35b84d5097601943eb861a803704542de800b007e016c015809b003622b459c8d348057002c02d8571022a16f4015801f128217dc61d4065822a16f4005803f00b6249c2d380651c0e0d1469a80ec80cb002c2a1857104e1016e08a805b11da002c032811500b601ac01180130dbe1adc3838bf511d6034c49e406b80ca016c08a806b11d6286c11a406b8016016c08a806a80cb016c08a800b00ca01ae5fa88ec80cb019402d811501b623aa032c05b022a002c0118013000a1b7c0b686b70e0e01944758925127a23443fb8d7b05c224bc226802f08bd0196011811500261b7c35b800b00b623b400282b306da00bc66f802480b7016c08a800b128a234c2a38d6500ca0b943fc80bb01d9019608a85bd00160c3401f89271262113400d827b0b4e170436f86b70dd22e843fc8aad062a347c0f1808480b70b742eb830d022a16f4005803f00d6019400986df0d6e01ec4a089270a5a1dd44c783450caa016a03dc11501da38944a2406b822a01ac6cd894480d70c3408a85bd001600fc00d80130dce1ac4035848701da249c498844d09561fe408180739b4623c2035c1af00261ba433886e70d620b7418680ed105a1dac493893106f606c422681d9176e086c176824d04d21fe455684af00e626a2010c54918e637640f180f501c61f3432583ad0aba0fe200ec34f03c2210c019400b804201ac005801d1cde221a035c00b046a00ae009878b0dbd0086005823500261b7c35b870700d614cc015800b046a004c36f86b7051a16f46ef8deb056637b40d9857b1a06136400081950346028428185b7020e334c17e807b0c861a0c010854d13aa0042010c0130dca0c140108b63177e13b45af407b80261b7c35b8d030dca0c14322828d037e070411f810b1c1101ae445802b80d600ac29d800b046a004c36f86b7051a16f40768deb056609cc1bd8ded0366340c38384d50002065426082270116070432186650ab20f7c5c384ef0a0501ae015800b046a004c36f86e50c8a1adc1468deb107a0acc6f681b30e0e1bf40858001032a070432186650aa500ae005823500261b7c35b802b0f4637ac67687070dfa25d44ed89708057002c06c85f5046a004c37283051c1208f415983288017002c00ec0d9093a0072005c00b013a03b4301802b093a006c00986df0c8e010c435402b90ee007600e801f9bb603b200ec08f004603b4021846b146e0474009400b803e006c06c801d001600ac03587bf090a0454430406b803e006c06c801d001600ac03d827b00d500ae13d84810906348c015806b9ac202cc07d81010b72226a015c1150f79002e00f801b00261ba433886e70d62036404e802b0a7214cc03580b9019e1f14429872b176e116c5fd8cb303b20f740bd800b01dd033e00f80d9005614e400c886a8173007c04b406b8056007c00d809d019e109c41786b50ea900ae04e8858803b007c00d80130dd219c437386b10dbe0a3406c809d0b3e01ac0788c19003a0af43e188550e4e21c4189831908b626a4659821b02f60bd4015406b803e306408a805b8036004c36f86b70e0e1fd200fc06b1832007c09f87db0172016c0af4115808603b2035c0231d1616dc00986df0d6e03b403583a31a6902762f080ed0086045400d80130dbe1adc729809c822b045407685e108d6170408ec4130dbe0d146e3411581da169c42d8d5113f20b8c436400d827e0adc3818cbb001a12546bf82fe822704fc0f1821305ae35fc74e82f880170dec005409190222ebc04881150bee11444aa895f11c2243c4de8112822b0244470890f05ca15246b28e290c12044e4608043004d042e10e8227039903b6013809a80db00a40b7404581d21fc2021cd4b008613f4022865908d60a44036896d06aa03b42b3852b0216257c08984831021044e2d086d90d720446383897682172044173888c808b0a44076852b0cb211ac0368449008a035457281110bc6042c403411195ca14ac04b845f100d042e107810985ce21fa076c043145a0d540c3841880eb348c43a406d86aa1952021c2910cb211ac1aa8419008a140c00c810315ce019415d8042808b01142a4887b00da0d5463680ed062e11bc04c862b083203f428181af00e903b6022854910f602641aa8dc1083203f43ca4045808a0d546a584191a462a9413980fd09be140a022cc7b1a8e0eac1aa841910fa011400c8c6d15ce040c1448185188203b4153410784e637ac1598c41145d03b635680ed08f237e40a340e38a8631cc6e581e301ea149c1f7409b8b7a033400d809b0a15033604f8107019a038c07c8103014e22b42e086df0cba22dc0af81350e122362071c06501c603e2066c09f01f2027c2de80cc820f027c48240f9800622da079c3cb0a1503b6641817f08f103a63fd8b2281cb09dc00740d188b2003a05dc13b11e102c61a38e25001d0296013874280e70f74039402f814a00bc3cd8788805f37ac017879505661c64058402f814a20cc1598ddf1bd600bc074871901761d2428140bb97ca13a46e840a58566377c6f58529016a029426380b701d21aca052c2b31066377c05280ed0b6e1c6428140a585661c6405280b19066140a052c529016a06bc6f58dbd0065027605587e0810b399c49b87071281) (q (ReplayFast.packedGroup 6 0x34600b81e30e2502fe05d8d77002e240462640bb9952005e06d801900060184012801700bd029e01282e500c1005e03c801700c9015e0e188628083038c001403f803e01e406e400581c202fc7418041014e015c00282bb007e025405d8bd913ba039c0698099164e2c9421b80d48083015c0208e8a8177015c05f80bb01a22cb2078ca0900d20192077cb231412387c0948c131541039e15d80951655038604f805780ae00146b84057817e015c0018461018a2fbc07085dd01c5038607080e709261c52073c46117de02fc00180c5097a010c02b808b01ce03bc1a286fe81df134c35f867100ca007403080951861039e05f80e101ce11845f780190006031425e804300ae022c11c86fe81cf17cc66b807881c30384230800506d6039a076c9df003d039e05f850281c7006400e825100490386230841700ae02fc28185b519f102fe2d88ca3020a02fc02b8c46817f038423180050b62328c73f8883066e02fc61040e19106118c00285b1194639fc07e81051a4634b205fc0bf18263682002c5b9000a182c2dc8005004e33e43064093810e09940498985040102de05b8ce90a41036e09f816104ea1cca06cc05f080600aa06ac2bb15ae10446b5400f86fa003a069c385001d02661c5800e80d301a40074083871e003a040c453001d01f61af800e80b7112c007403587b200d201bc48305ca056a00dc09f11de006a010c0270109006601b80430032347403e80211c1a0dc4007805b0a8a027c013874301c20c0c042890c80fb3a0c0104019808600642854037804a121402640218056120c012400d9952002600c8009000602041e582e917ea02d400680270042035447840218b42034a006c08117ea151c608800d006d00260408547001231cc1808021189a097c2c88785076a148a010c081001209ec16c8547008e17a40a2857d0f650026040800917ea35dc010807d02262802010cbf50102151c041400997ea151c02187cd01b2008408781d50012020e07387b08013391c0418099079a00cc20c80eb001103662a3825f19cd035614183ea81a701e406740378e2600da040c1e3003e175404083cb05d22fd400185a10a5a0034067c02b00c223cc01240cd8892301a001c00312d9024600180908193000c08840c780061c5a04ac0030129031600189728187000c2b140bb8006132a05cc0030aad02d6001840a8167000c3ee40af80060a4a055c0030a3102a600186768143000c086409d8006206204dc0030351025e001821e8127000c40a408f800638a2045c00310d102160018d9e80f7000c6c8407980062f7a03ac0030f5501ae00187a480cb000c41f40618006243a02fc00312f1013600189468077000c470403180062552015c00312bd00960018810803f000c4bb401d80062232009c27b0b39000e00f80030b7a00ac29f80ed1aca006a001c02b00260f2c00981af000609cc0d8801f003a31cc01d401d8026000c00e82890b7a0014458401d8026007c3ec80748027004c08a806b1cde007a009cd9b003d002e121889480070074076801f0016004c2a188b7100e000c6288957015e116c0c586e70d62010c49b85ad0049004e0768043006200745c68013001601ec0e380a3012e24dc43f87e300ca201c4b08a1d010e06dc4c14031803e366c015c84b003b00ac005804d019a376c00e402b809a00741f48030803b002c02680cd1ae2017c00e804d003e004c0058061012e2534226802a80c3002c1b68839000602ac451405f803e017c2a0801d0766198a02fc01f00be04dc2a08c5104ea01844c68cc080c3131c13a8aae80bf007c02f804d0b7a12a43d8405f898e031405680bd03ce122200ec01f003a078c2638e4d18de09d40d881af04a90076005801f009a033400e8c6f05a2018200ec00b003e0134066801d09fa150c62880791b2e017c2e086df035e150c628800b12d6121c2cf88d915563a5c0d88ddd04d2201a02fc00b009a365c005896b126e25344ab8aab0806017a03cc00b009a015c0664031801603e200ec01f18de002c02680cd098e00c47228357003a0182018c04d001638b400f80310a9a156c009800b12d623644828e9705ba02a2018c04d003e31bc2a184c70026375418e851f03ba0edc1da80790b4600c203dc00b116d00c60058e2d019a16f427e85c10dd219c401885e90bee2b44061809318cd01e600f84c7009a0c740d2800b019a13e41018393082500c600580030062378433388b4809b09cc026402b8056002c49b887f0d9a25aa035c00b015624da02dc0430a15013603c801f8016007c403806b00b6002c572804d103a0214021807b0782003a042c00b0f26344c7458aa505120a1c32985b9188207944b0407b9d06255a026c0ed00162b94026805b0086167c74585a30b7e1b8443f80c9126d01ae02d801f00160196084880680b7007c02d800b0f26031c076405b8016259c0058957100e062c22d85c50dbe1b9c358800b12ae201c2cf80ed008624dc70a85ad1c6e00965fa896a803f007c012402b8016255a012c0ed0b7a006e0818d511161004e41a800b8016035404d400b803614e400585bd0026001436f86b704e6135466f84bb005633a401285028057006c29c80130dbe1adc6fd40239bf6378a00dc01b046a311400d823500160bdc6ef80fd022a06bc6f5805b0a66004c36f86b709b2) (ReplayFast.packedGroup 6 0x6c05380190006001c026853900aa1684011801d0012025c0078419082603dc06680131271003e00d8023003a002400f80250042006400185a1014e001c0268539012e1bd431b8095001e00bc0aa80f70e1900be02a8007009a000c29c801f0042006400d80a70b42008c00e8009012e0d14007835106b2025437880850de61aec03a81350432276c0234023803e006c0108095004a001c02681f5010e01040fa801f0036008404a802b004a029c00c8003000e013429c806b00aa168437a86f10c6e1a540328a29024e0fec01f4021801e389400f8007002f005c02f801c802f007c0fa8016803f003c00f8ddb0055007e02a857700760b7404b8003000e013429c85a10036120437986bb003e008c042401f8aee025c02a800300760b74003804d0a72120402a80030b4207a2007c00f0036002400f8007000a009c6858e8b08261a142dd401f803e003e007801b000a009c0108303014a2ddc0b580f0803f142c003801b000a002401382751b36342c67688ff083203046a6828906e2039200bc017000f006c01880190006001c00480af182233b46048aa50066391c076400780061684018801b012e001c017801f0a5a010c01080ce805f010c003802f0a0d001e02180068063010c698810310020294145400f8062003c01a8037001e040c039800f0206105400280f308e500d600785770076000c06284bd001e040c6988577012e006c0028061003a030c16e80ff052a02e4028804c8063001403380c5006a00c2033c00f03ea00de4d780a50036032c60485b7014100d60078103000614ec00d8577013a025c25e807d0086376c20c834501721bda007c00f009a00dc03383cb0036000c2d08037001202cc00c8097006a1bcc35d8075019e02140378cdf018901be2db82731b7a167413e84bb178a02ea033c037001e017e02a801b0012009400d80b30156000c2d08019012e1794338801b0312023c18c40558036018201bc00f006e007400bc01b000616840128017009900fe2d086f30d761e0450382010dee1dd406b84c302e500de01b800f0116006c0578019000601840268025003a021c032803f00aa031425e83c709a6324c1d286bd061e017a032c025003a0134043801b00c2000c2d080b1012a0104100824300c901060518980806f003c045801b015e0064001804100c20134012801d010e019c1a280b10056025467e8669083218c407b803680cf006c0308003007e015406281a700c9017e31b882b08f901560438b9902a20e940e9869702850106007801b015e0184026802500be0074124808d0621003e00c801b008202bc02a8067003a006c021800300c2017c1248a2b0622003c338812a80cf010400e804100de007c03b8003097e006c057801900cd01be0018079003a395437e80c480ab0104037805480f31ae403b801b015e006400185a119e2007202ac04300aa003c00d8041015e006400180051796007c03c86b70da60184061805f003a0ecc14b8be680f302a426c800280ef010c00280791caa030a02ac055008201be021806f0043006c010406f85d21514653857b1736268a02ac05f00820074054801b015e00640018061175601bc36940418082010c285801b0012025c00185a100aa14b4048801e80ab006c1e580ce8083006c004804300410046554801115b100be09b80050341006e002809f0086000c00d82b305ee378c04b802f09ca022c06284bd01360064300402f80360bdc04b82b31bc6027c00185a100862fd401780411af6024a020cbf5003601046de85028083006c1598de305ee377c04f804319b1006e00d80550082001400d85bb00f6348c03b8a8317921d9420c4041813e001400d85bb00f6028404b8041018902864788e8a80f7006c604805597ea140a00dc01b098e0154637807b04ea393466181b1035e073a03dc07b06da0fa404f8043000616840558097012501ee05b809e80ab027c05b8025013e010c051807b000a302408b836d0006168403280a1009a007402f897f1349006e04f801b0aee01540218003003e12fc03c80b5017e031c00e801904ea168417386f30dea02ec327863701ee056409a8a8103fd031e2bb8024817f015400d857700f7009404f8043003a021c026401b80aa027c00d809b0032000c00f84bf00f2010c05a80bb013e010c00f80550036006400185a1016a026c6918c09097e041466c856506a20da41a183a500f6265a05dc239083102de081870c80ab027c02180b507d2000c2d0800517ea015405b88f11af2040c5538285172502de03c809380320014018804d004a031c015803b01b2113c2164055835e010c0018c1101b606c402a83510826112402680c70056017c35780c880ab00cc0a28218808f1b4406240358a72000a00bc0a30125004e09a848708f100365bd8b61001a2b5c59683ed16060b0446b81911191003656b83ed05b6274a004c0130796000c006801f097e14b403c800916e2168406d801903ea009403080a7005602542f28639194e15a40d881d303be04d40a28033132e24e43ae832b074a00e401a84ad08ed00360068013802e011c13d8cc3002603ac02580548027005c0238dcb016e0a7400984c70a0502de5f5804680ab09ec0f189290a86015405b4047817e02ec6bb80db002e078c2a1805501a234e40238e470f9a18cc019826d1985))) (q (ReplayFast.packedGroup 5 0x11fa00bc011002a003426d8009002e2dec567842116f9005e001800b06f20604184817f08fd003600181810016136c0e480010012003c6eb831f00c6003200ac46f0005004600184db002211bc001800b0012003c0c085010ada252c3e883f7002d0046447800b09b607240008009001e0054010802316fe2b6c71580108047000426e839715a600461d0805902460042010c0030012003c0c080631b12252a00ac015072e0e6456b401796fa28845bd40158016136c0e48001001e2e2c4a58011094a2e1c26e8b9080232c9c26e8b30801b000400a8b8b08423a82005c003002e001c11d822d004217bc4118119001a000c4118501107a16ac3da800a801b000c00b822d004200340c080070daa000411d8089072e004400180170042208c4238007045a17bc11d85010232253c45d874d12e100860018017000e02f4056830300ae30742378ad6800f027c0038302803f2ddc0698b78803b034c5bb4017817a002407480ee801b0124001400980060ba400485ef0649002e40b883300050026001800900520024001800502dd00260018017104a003c28a800b00e2002471784fb000a235402d80691426172c00681030caa26bc69881af132a269c14587af009e36540fa85e90f5a08344e0801f141e38044cc8a1102ee086c01c863c801b002c00b882500d201c400785151bee062c4ee4009800a136c0058071002e20940078515001201a466a8a148017005c005800511a9002e20e8017001e1454227800b000610746f380f709fe14040e38017104a014c0078515089e38bc174804b00420034117846f1b5100360068da901120e5c008c4dd0bf2373a006c0030a02003c683826b0e7a0994006820b1d12126c0fa839b072e1374008805d094a2e1a005c003002e007427f8e2f0a02071c145859904f2045c00581b11ad60086001850109fe2f641cc8bc3173a005200fcb6b17b201fa005c0170e6220941328ced158e2ad4005807e803b000c00b84ff1c5e037c41240178006001c237800318222a0c174856901d6329c0cf8275002e171c3b88412802f0ba46538a83009600f42f4400f8006355c001800f07d2005c3a5800700e22354412808100d211b4509400b848e002a007c3e9002e003c18180031aae001a00dcb75003302645bc400f801e005e00185ed17f211c4013400f80061d2c00780138516398c112400f80061d2c6f3804508e201c470f400980e2009c04f8825125a01a45064007800609d400385d115061044038800909de0392004c003000e1744541804b0b92172c2828253188d001e13a809f004e218c052807115ad000e003801f002e0084015801f004a) (q (ReplayFast.packedGroup 3 0x3c0048013000e379c5674007800e00340078751129d003e0038001001a003c4ac800308d200246c44007800613fc000c00b0e16000c002801109f6001c00480711412027c000801516ea005c016873d16f2344400e4017800613ec41e800900e2282404f8b790106034c5bd8b7706ee0e4439e8be8802b001c004807100322822008c0090021003600484db001a00460388007141200140088d75003500460048071003e2822006c0050006136c0058009002200540c08501001a15b43e883f707ea107a006c003002a06040088009001e003400b806316f62c8c09783991411005e26d8011002a00341bc80170236) (ReplayFast.packedGroup 1 0xa00042e88002800b1054144800180060004002806c8003000c000846f0006002c0038181063e35dc60e8ad6800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20475 : (runProg 6 (evenMask 217) (s20475,get4 s20475 0) p20475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h106 h109 h114 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u110 := (R u126 (R u109 (R u106 Z2380 106) 109) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s20475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5038,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1102 u18 18),Z6821,(R Z1102 u18 18),(R Z1102 u18 18)⟩,Z2042,Z3333⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5306 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R Z7048 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2362 62),Z3649⟩,⟨⟨(R u106 Z484 106),(R Z5640 u114 114),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1591,(R (R Z7357 u28 28) u104 104),Z1591,Z1591⟩,(R u116 Z2709 116),Z4055⟩,⟨⟨(R u71 Z746 71),(R Z6043 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z7741 u28 28),Z1822,Z1822⟩,(R u116 Z2917 116),Z4666⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5121 u84 84) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1143 7),(R Z6858 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2196,Z3388⟩,⟨⟨Z296,Z5457,Z296,Z296⟩,⟨Z1379,(R Z7128 u28 28),Z1379,Z1379⟩,Z2459,Z3696⟩,⟨⟨(R u12 Z550 12),(R (R Z5707 u63 63) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7440 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R Z2767 u125 125),Z4199⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z6733 u80 80),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u116 Z1864 116),(R Z7824 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5215,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1191,Z6920,Z1191,Z1191⟩,(R Z2237 u105 105),Z3505⟩,⟨⟨(R u71 Z332 71),(R (R Z5508 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R Z7195 u80 80),Z1461,Z1461⟩,(R u57 Z2515 57),Z3789⟩,⟨⟨(R u109 Z638 109),(R (R Z5749 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1704 65),(R Z7483 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2806 126),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z943,(R Z6754 u28 28),Z943,Z943⟩,Z1935,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5261,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1228,(R Z6987 u104 104),Z1228,Z1228⟩,(R u106 Z2270 106),Z3596⟩,⟨⟨Z387,(R (R Z5586 u63 63) u127 127),Z387,Z387⟩,⟨(R u62 Z1510 62),(R Z7273 u104 104),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2635 u52 52),Z3860⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z5856 u63 63) u114 114) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1787,(R Z7648 u28 28),Z1787,Z1787⟩,Z2863,Z4486⟩,⟨⟨Z1056,(R Z6785 u80 80),Z1056,Z1056⟩,(R u7 Z1990 7),(R u62 Z3192 62),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5050 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1112,(R Z6839 u28 28),Z1112,Z1112⟩,Z2052,Z3341⟩,⟨⟨Z268,Z5310,Z268,Z268⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z7069 u80 80),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,Z2406,Z3665⟩,⟨⟨(R u12 Z496 12),Z5648,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1604 u127 127),Z7396,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 (R Z2717 u84 84) 116),Z4086⟩,⟨⟨(R u12 Z770 12),(R Z6083 u104 104),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1829,(R Z7750 u28 28),Z1829,Z1829⟩,(R u57 Z2937 57),(R Z4680 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5141 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),(R Z6864 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2206,Z3441⟩,⟨⟨(R u71 Z319 71),Z5474,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1389,(R Z7134 u28 28),Z1389,Z1389⟩,(R Z2475 u64 64),Z3756⟩,⟨⟨(R u12 Z557 12),(R Z5732 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z7447 u28 28) u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2772,Z4239⟩,⟨⟨(R u65 Z853 65),Z6739,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1894,(R u57 Z3022 57),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5233,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,(R Z6935 u80 80),Z1197,Z1197⟩,Z2242,Z3519⟩,⟨⟨(R u7 Z336 7),(R (R Z5520 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1472,(R Z7217 u28 28),Z1472,Z1472⟩,(R u121 Z2547 121),Z3806⟩,⟨⟨Z652,(R Z5796 u114 114),Z652,Z652⟩,⟨(R Z1734 u42 42),Z7587,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u126 Z2818 126),Z4422⟩,⟨⟨(R Z968 u84 84),Z6760,(R Z968 u84 84),(R Z968 u84 84)⟩,Z1950,(R u116 Z3105 116),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5266,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1232,(R Z6997 u28 28),Z1232,Z1232⟩,Z2276,Z3615⟩,⟨⟨(R u65 Z415 65),(R Z5602 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z7287,Z1553,Z1553⟩,(R u116 Z2643 116),Z3864⟩,⟨⟨(R u7 Z707 7),(R Z5860 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,(R Z7690 u28 28),Z1794,Z1794⟩,Z2874,Z4540⟩,⟨⟨Z1067,(R Z6789 u80 80),Z1067,Z1067⟩,(R u7 Z1996 7),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5056 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1121 82),(R (R Z6843 u28 28) u104 104),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u106 Z2177 106),Z3373⟩,⟨⟨Z286,(R (R Z5430 u63 63) u127 127),Z286,Z286⟩,⟨Z1358,(R Z7075 u80 80),Z1358,Z1358⟩,(R Z2426 u63 63),Z3672⟩,⟨⟨Z535,(R (R Z5662 u63 63) u127 127),Z535,Z535⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7417 u80 80),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2741,(R Z4135 u84 84)⟩,⟨⟨(R u12 Z777 12),(R Z6411 u28 28),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1846,(R (R Z7762 u28 28) u104 104),Z1846,Z1846⟩,(R u57 Z2942 57),(R (R (R Z4691 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5173 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),(R Z6874 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2221,Z3452⟩,⟨⟨(R u71 Z324 71),Z5489,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,Z7154,Z1393,Z1393⟩,Z2486,Z3762⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5737 u63 63) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u1 Z1672 1),(R (R Z7452 u28 28) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2781 62),Z4316⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z6743 u104 104),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,Z1903,(R u121 Z3047 121),(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z88,Z5240,Z88,Z88⟩,⟨Z1201,Z6968,Z1201,Z1201⟩,Z2250,Z3534⟩,⟨⟨(R u7 Z341 7),Z5539,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1490,(R Z7249 u28 28),Z1490,Z1490⟩,(R Z2556 u114 114),Z3825⟩,⟨⟨Z663,(R (R Z5813 u63 63) u127 127),Z663,Z663⟩,⟨(R u106 Z1740 106),(R Z7591 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2832,(R Z4448 u114 114)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z6771,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,(R (R Z1971 u104 104) u110 110),(R u116 Z3117 116),Z4957⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5294,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),Z7023,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2285,Z3619⟩,⟨⟨(R u65 Z427 65),(R (R Z5624 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,(R Z7322 u28 28),Z1564,Z1564⟩,(R u116 Z2648 116),Z3875⟩,⟨⟨(R u7 Z716 7),(R (R Z5867 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1813,(R Z7723 u104 104),Z1813,Z1813⟩,Z2878,Z4594⟩,⟨⟨Z1074,(R Z6808 u28 28),Z1074,Z1074⟩,(R u71 Z2019 71),(R u126 Z3304 126),(R Z5006 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5109 u84 84) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),Z6852,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3382⟩,⟨⟨Z292,Z5445,Z292,Z292⟩,⟨Z1372,(R Z7102 u104 104),Z1372,Z1372⟩,(R u109 Z2438 109),Z3689⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5697 u63 63) u114 114) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z7429 u80 80) u104 104),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2758,(R Z4162 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z6721 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1854 116),(R Z7798 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2957 121),(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5188 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),(R Z6896 u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2225,Z3458⟩,⟨⟨(R u71 Z328 71),Z5499,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1433 90),Z7167,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R (R (R Z2506 u80 80) u104 104) u110 110),Z3778⟩,⟨⟨(R u109 Z629 109),Z5743,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1692 65),(R Z7470 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2789 62),Z4350⟩,⟨⟨Z932,Z6748,Z932,Z932⟩,Z1920,(R u121 Z3060 121),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5245,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1212,Z6975,Z1212,Z1212⟩,(R u12 Z2260 12),Z3579⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7254 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2586 u18 18) u52 52),Z3833⟩,⟨⟨Z677,(R (R Z5846 u63 63) u127 127),Z677,Z677⟩,⟨(R u106 Z1753 106),(R Z7596 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2851 u63 63),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z1049,(R Z6781 u80 80),Z1049,Z1049⟩,(R u7 Z1981 7),(R u62 Z3181 62),(R Z4973 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5299 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7042,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3635⟩,⟨⟨(R u90 Z472 90),Z5636,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1581,Z7340,Z1581,Z1581⟩,Z2665,Z3879⟩,⟨⟨(R u7 Z723 7),(R (R Z5872 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1817,(R (R Z7736 u28 28) u104 104),Z1817,Z1817⟩,(R (R Z2904 u52 52) u64 64),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R Z1097 u18 18),Z6814,(R Z1097 u18 18),(R Z1097 u18 18)⟩,(R Z2024 u104 104),Z3318,(R (R Z5011 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5040,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1103 82),(R Z6829 u28 28),(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z2044,Z3335⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5307,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),Z7049,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2364 62),Z3651⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R Z5641 u114 114),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R Z1601 u127 127),(R Z7358 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u116 (R (R Z2714 u84 84) u114 114) 116),Z4062⟩,⟨⟨(R u71 Z748 71),Z6051,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,(R (R Z7743 u28 28) u104 104),Z1823,Z1823⟩,(R u116 Z2922 116),Z4668⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5125 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1145 7),Z6859,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2198,Z3390⟩,⟨⟨Z298,(R Z5458 u114 114),Z298,Z298⟩,⟨Z1384,(R Z7130 u28 28),Z1384,Z1384⟩,Z2461,Z3750⟩,⟨⟨(R u12 Z551 12),Z5718,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1654 u94 94),(R (R Z7444 u28 28) u80 80),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2769 u125 125),Z4227⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z6735,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1866 u104 104),Z7827,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3018,(R (R Z4728 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5221 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,(R Z6922 u28 28),Z1193,Z1193⟩,(R Z2238 u105 105),Z3506⟩,⟨⟨(R u71 Z333 71),Z5509,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1469,(R (R Z7197 u80 80) u104 104),Z1469,Z1469⟩,(R u57 Z2516 57),Z3801⟩,⟨⟨(R u109 Z641 109),Z5750,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1706 u105 105),(R Z7485 u80 80),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u126 Z2807 126),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R Z964 u84 84),Z6756,(R Z964 u84 84),(R Z964 u84 84)⟩,Z1937,(R (R Z3094 u28 28) u64 64),Z4933⟩⟩,⟨⟨⟨Z141,(R Z5262 u114 114),Z141,Z141⟩,⟨(R Z1229 u84 84),Z6989,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u106 Z2271 106),Z3611⟩,⟨⟨(R u1 Z389 1),(R Z5592 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1515 62),Z7274,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2637 u52 52),Z3861⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5857 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1788,(R Z7651 u28 28),Z1788,Z1788⟩,Z2864,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z1058,(R Z6786 u80 80),Z1058,Z1058⟩,(R u7 Z1992 7),(R u62 Z3193 62),(R Z4985 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5052,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z1114 82),(R Z6840 u28 28),(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2053,Z3351⟩,⟨⟨Z269,(R (R Z5311 u63 63) u127 127),Z269,Z269⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z7071 u80 80),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2408,Z3668⟩,⟨⟨(R u12 Z499 12),(R (R Z5649 u63 63) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1605 u127 127),(R Z7411 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u116 (R (R Z2718 u84 84) u114 114) 116),Z4110⟩,⟨⟨(R u12 Z771 12),Z6087,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1831,(R Z7751 u28 28),Z1831,Z1831⟩,(R u57 Z2938 57),(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5142 u84 84) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),Z6865,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2207,Z3443⟩,⟨⟨(R u71 Z320 71),(R Z5475 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,Z7145,Z1390,Z1390⟩,(R Z2477 u64 64),Z3757⟩,⟨⟨(R u12 Z559 12),Z5733,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1659,(R (R (R Z7448 u28 28) u80 80) u104 104),Z1659,Z1659⟩,(R u62 Z2774 62),Z4241⟩,⟨⟨(R u65 Z854 65),Z6740,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u109 Z1899 109),(R u57 Z3033 57),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5234 u63 63) u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1198,(R (R Z6936 u28 28) u80 80),Z1198,Z1198⟩,Z2247,Z3525⟩,⟨⟨(R u7 Z338 7),(R (R Z5531 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1484,Z7224,Z1484,Z1484⟩,(R u121 Z2548 121),Z3818⟩,⟨⟨Z653,(R (R Z5801 u63 63) u127 127),Z653,Z653⟩,⟨Z1735,(R Z7588 u28 28),Z1735,Z1735⟩,(R Z2821 u114 114),Z4434⟩,⟨⟨Z976,Z6761,Z976,Z976⟩,Z1956,(R u116 Z3114 116),Z4952⟩⟩,⟨⟨⟨Z164,(R (R Z5267 u63 63) u127 127),Z164,Z164⟩,⟨(R Z1233 u84 84),(R Z6998 u28 28),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u106 Z2279 106),Z3616⟩,⟨⟨(R u65 Z418 65),Z5605,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z7295 u80 80),Z1554,Z1554⟩,(R u116 Z2644 116),Z3866⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1799,(R Z7693 u28 28),Z1799,Z1799⟩,(R Z2875 u127 127),(R (R Z4549 u63 63) u127 127)⟩,⟨⟨Z1070,(R Z6790 u80 80),Z1070,Z1070⟩,(R u7 Z1997 7),(R u126 Z3301 126),(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5066 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),(R Z6844 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z3375⟩,⟨⟨Z287,Z5431,Z287,Z287⟩,⟨Z1361,(R (R Z7077 u80 80) u104 104),Z1361,Z1361⟩,(R u109 Z2428 109),Z3675⟩,⟨⟨(R Z540 u76 76),(R (R Z5679 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7422 u80 80),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2744,(R Z4142 u84 84)⟩,⟨⟨Z782,(R Z6635 u104 104),Z782,Z782⟩,⟨(R u116 Z1847 116),(R Z7765 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2946 57),(R (R (R Z4692 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5176 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),Z6878,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2222,Z3454⟩,⟨⟨(R u71 Z325 71),(R (R Z5493 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1421 90),(R Z7158 u104 104),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R (R Z2501 u104 104) u110 110),Z3763⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5740 u114 114),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u1 Z1674 1),(R Z7461 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 Z2783 62),Z4322⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u114 114),Z6744,(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,(R u109 Z1905 109),(R u121 Z3048 121),(R (R Z4915 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5241 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1205,Z6971,Z1205,Z1205⟩,(R u12 Z2251 12),Z3545⟩,⟨⟨(R u7 Z342 7),(R (R Z5541 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7250 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2581 u52 52),Z3827⟩,⟨⟨Z667,(R (R Z5815 u63 63) u127 127),Z667,Z667⟩,⟨(R u106 Z1743 106),(R (R Z7592 u28 28) u104 104),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z2847 u63 63),Z4459⟩,⟨⟨Z1023,Z6772,Z1023,Z1023⟩,(R (R Z1974 u104 104) u110 110),(R Z3120 u122 122),(R Z4960 u114 114)⟩⟩,⟨⟨⟨Z194,Z5295,Z194,Z194⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z7028 u104 104),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2293 u76 76),Z3620⟩,⟨⟨(R u65 Z430 65),(R Z5632 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,(R Z7333 u28 28),Z1574,Z1574⟩,(R u116 Z2649 116),Z3876⟩,⟨⟨(R u7 Z719 7),(R (R Z5868 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,Z7727,Z1814,Z1814⟩,Z2888,Z4602⟩,⟨⟨Z1075,Z6810,Z1075,Z1075⟩,(R u71 Z2021 71),(R u126 Z3305 126),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5111 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),Z6853,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3384⟩,⟨⟨Z293,Z5447,Z293,Z293⟩,⟨Z1373,(R Z7118 u28 28),Z1373,Z1373⟩,(R Z2452 u127 127),Z3690⟩,⟨⟨Z545,(R (R Z5701 u63 63) u127 127),Z545,Z545⟩,⟨Z1637,(R Z7431 u80 80),Z1637,Z1637⟩,Z2761,(R Z4178 u84 84)⟩,⟨⟨(R u1 Z827 1),Z6725,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1858 116),Z7799,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2962 121),Z4712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5190 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),Z6905,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2233,Z3469⟩,⟨⟨(R u71 Z329 71),(R (R Z5502 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7189 u80 80),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2507,Z3780⟩,⟨⟨Z631,(R (R Z5746 u63 63) u127 127),Z631,Z631⟩,⟨(R u65 Z1695 65),(R (R Z7474 u80 80) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2790 62),Z4358⟩,⟨⟨Z938,(R Z6749 u80 80),Z938,Z938⟩,Z1924,(R Z3069 u127 127),Z4924⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5246 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1217,Z6976,Z1217,Z1217⟩,(R u12 Z2261 12),Z3589⟩,⟨⟨(R u71 Z363 71),(R (R Z5580 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1499 u125 125),(R Z7256 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2613,Z3854⟩,⟨⟨Z678,Z5848,Z678,Z678⟩,⟨(R u106 Z1756 106),Z7627,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2852,Z4477⟩,⟨⟨Z1051,(R Z6782 u80 80),Z1051,Z1051⟩,(R u7 Z1984 7),(R u62 Z3182 62),Z4975⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5300 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R Z7043 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3642⟩,⟨⟨(R u106 Z473 106),(R (R Z5637 u63 63) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1582,Z7350,Z1582,Z1582⟩,(R u116 Z2697 116),Z3881⟩,⟨⟨(R u7 Z725 7),Z5957,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R Z7737 u28 28),Z1818,Z1818⟩,(R u116 Z2905 116),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R Z1098 u18 18),Z6815,(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z2032,Z3319,(R (R Z5028 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5041 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1108 82),Z6830,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2047,Z3337⟩,⟨⟨Z247,Z5308,Z247,Z247⟩,⟨(R u90 (R u82 Z1316 82) 90),Z7050,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u62 Z2368 62),Z3661⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R Z1602 u127 127),(R Z7388 u104 104),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u116 (R (R Z2715 u84 84) u114 114) 116),Z4074⟩,⟨⟨(R u71 Z749 71),Z6059,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R Z7747 u28 28),Z1825,Z1825⟩,(R Z2928 u104 104),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),Z6860,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2200,Z3425⟩,⟨⟨(R u7 Z317 7),Z5459,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1385,(R (R Z7132 u28 28) u104 104),Z1385,Z1385⟩,Z2463,Z3753⟩,⟨⟨(R u12 Z553 12),Z5722,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z7445 u28 28) u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R Z2770 u125 125),Z4228⟩,⟨⟨(R u65 Z849 65),Z6737,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z7843 u104 104),Z1871,Z1871⟩,(R u57 Z3020 57),(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5229 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1194,(R Z6927 u104 104),Z1194,Z1194⟩,(R Z2239 u105 105),Z3512⟩,⟨⟨Z334,(R Z5515 u114 114),Z334,Z334⟩,⟨Z1470,(R Z7198 u80 80),Z1470,Z1470⟩,(R u57 Z2518 57),Z3803⟩,⟨⟨(R u109 Z644 109),(R (R Z5751 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1712,(R Z7568 u28 28),Z1712,Z1712⟩,(R u126 Z2812 126),Z4411⟩,⟨⟨(R Z966 u84 84),Z6757,(R Z966 u84 84),(R Z966 u84 84)⟩,Z1948,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4934⟩⟩,⟨⟨⟨(R u12 Z155 12),Z5263,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1230 u84 84),(R Z6992 u28 28),(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2273,Z3613⟩,⟨⟨(R u1 Z392 1),(R (R Z5597 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1516 62),(R Z7283 u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u116 Z2640 116),Z3862⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5858 u114 114),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1790,(R Z7688 u28 28),Z1790,Z1790⟩,(R Z2872 u127 127),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z1060,(R Z6787 u80 80),Z1060,Z1060⟩,(R u7 Z1993 7),(R (R u62 Z3194 62) u64 64),Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5053 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1115 82),(R Z6841 u28 28),(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z2054,Z3353⟩,⟨⟨Z270,(R (R Z5312 u63 63) u127 127),Z270,Z270⟩,⟨Z1341,(R (R Z7072 u28 28) u80 80),Z1341,Z1341⟩,(R Z2423 u45 45),Z3670⟩,⟨⟨(R u12 Z503 12),Z5650,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1606,(R (R Z7413 u28 28) u80 80),Z1606,Z1606⟩,Z2719,(R (R Z4117 u63 63) u127 127)⟩,⟨⟨Z774,(R Z6215 u104 104),Z774,Z774⟩,⟨Z1833,(R (R Z7759 u28 28) u104 104),Z1833,Z1833⟩,(R u57 Z2939 57),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),Z6866,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2209,Z3446⟩,⟨⟨(R u71 Z321 71),(R (R Z5480 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R Z7147 u104 104),Z1391,Z1391⟩,(R Z2478 u64 64),Z3759⟩,⟨⟨(R u12 Z561 12),Z5734,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1663 1),(R (R Z7449 u28 28) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2777 62),Z4243⟩,⟨⟨(R u65 Z856 65),Z6741,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1900,(R u57 Z3034 57),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5235,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1199,(R Z6940 u80 80),Z1199,Z1199⟩,Z2248,Z3528⟩,⟨⟨(R u7 Z339 7),Z5533,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1485,(R Z7238 u28 28),Z1485,Z1485⟩,(R u121 Z2550 121),Z3823⟩,⟨⟨Z654,(R (R (R Z5806 u63 63) u114 114) u127 127),Z654,Z654⟩,⟨(R Z1736 u42 42),(R Z7589 u28 28),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2825,(R Z4445 u114 114)⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z6763,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,Z1957,(R u116 Z3115 116),Z4953⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5284 u63 63) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1234 u84 84),Z7003,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u106 Z2280 106),Z3617⟩,⟨⟨(R u65 Z421 65),(R (R Z5607 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1556,(R (R Z7297 u28 28) u80 80),Z1556,Z1556⟩,(R u116 Z2645 116),Z3868⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,(R Z7696 u28 28),Z1805,Z1805⟩,(R Z2876 u127 127),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z1072,(R Z6792 u80 80),Z1072,Z1072⟩,(R u71 Z2016 71),(R u126 Z3302 126),Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5071 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R Z6845 u28 28),Z1129,Z1129⟩,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z3376⟩,⟨⟨Z289,Z5440,Z289,Z289⟩,⟨(R Z1363 u28 28),(R Z7078 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u109 Z2429 109),Z3677⟩,⟨⟨(R Z541 u76 76),Z5691,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1630 u64 64),(R (R Z7424 u28 28) u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2746,(R Z4146 u84 84)⟩,⟨⟨Z811,(R Z6679 u104 104),Z811,Z811⟩,⟨Z1848,(R Z7767 u28 28),Z1848,Z1848⟩,(R u57 Z2948 57),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z6882,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2223,Z3455⟩,⟨⟨(R u71 Z326 71),(R Z5496 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1424 90),(R Z7163 u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R (R (R Z2502 u80 80) u104 104) u110 110),Z3775⟩,⟨⟨Z599,(R Z5741 u114 114),Z599,Z599⟩,⟨(R u1 Z1675 1),(R (R Z7463 u80 80) u104 104),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 Z2786 62),Z4334⟩,⟨⟨Z922,Z6745,Z922,Z922⟩,(R u109 Z1911 109),(R u121 Z3058 121),(R Z4917 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5243,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1206,(R Z6972 u28 28),Z1206,Z1206⟩,(R u12 Z2252 12),Z3547⟩,⟨⟨(R u7 Z343 7),(R (R Z5558 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7252 u28 28) u104 104),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2582 u18 18) u52 52),Z3829⟩,⟨⟨Z675,(R (R Z5816 u63 63) u127 127),Z675,Z675⟩,⟨(R u106 Z1749 106),(R Z7593 u28 28),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2848,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z1032,Z6775,Z1032,Z1032⟩,(R Z1975 u110 110),(R u62 (R u57 Z3129 57) 62),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5296,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z7035,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u109 Z2336 109),Z3632⟩,⟨⟨(R Z436 u105 105),Z5633,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1579 u63 63),Z7334,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2652,Z3877⟩,⟨⟨(R u7 Z720 7),(R (R Z5870 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1815,(R Z7733 u28 28),Z1815,Z1815⟩,(R (R Z2899 u52 52) u64 64),Z4610⟩,⟨⟨Z1076,Z6811,Z1076,Z1076⟩,(R u71 Z2022 71),(R u126 Z3306 126),Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),Z6856,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2189,Z3385⟩,⟨⟨Z294,(R (R Z5453 u63 63) u127 127),Z294,Z294⟩,⟨Z1374,Z7119,Z1374,Z1374⟩,Z2454,Z3691⟩,⟨⟨(R u12 Z547 12),(R (R Z5704 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1639,(R (R Z7434 u28 28) u80 80),Z1639,Z1639⟩,Z2764,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z6731,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1859,(R Z7808 u104 104),Z1859,Z1859⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z6911,Z1182,Z1182⟩,Z2234,Z3498⟩,⟨⟨(R u71 Z330 71),(R (R Z5505 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1447,(R Z7191 u80 80),Z1447,Z1447⟩,(R u57 Z2509 57),Z3782⟩,⟨⟨(R u109 Z632 109),Z5747,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1698 65),(R (R Z7479 u80 80) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2792 62),Z4362⟩,⟨⟨Z940,Z6751,Z940,Z940⟩,Z1925,Z3071,Z4926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5251,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1223,Z6979,Z1223,Z1223⟩,(R u12 Z2262 12),Z3591⟩,⟨⟨(R u71 Z366 71),(R (R Z5583 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1504 62),Z7265,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2632,Z3858⟩,⟨⟨Z683,(R (R Z5849 u63 63) u127 127),Z683,Z683⟩,⟨(R Z1761 u114 114),(R Z7633 u28 28),(R Z1761 u114 114),(R Z1761 u114 114)⟩,Z2854,Z4478⟩,⟨⟨Z1053,(R (R Z6783 u28 28) u80 80),Z1053,Z1053⟩,(R u7 Z1986 7),(R u62 Z3183 62),Z4977⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5301 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),Z7045,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3644⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z5638 u114 114),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1585,(R Z7353 u28 28),Z1585,Z1585⟩,(R u116 Z2698 116),(R Z3903 u84 84)⟩,⟨⟨(R u71 Z742 71),Z5959,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z7738 u28 28),Z1819,Z1819⟩,(R u116 Z2909 116),(R Z4652 u114 114)⟩,⟨⟨Z1100,Z6817,Z1100,Z1100⟩,Z2035,Z3326,(R Z5036 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1109 82),Z6831,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z2048,Z3339⟩,⟨⟨Z267,(R (R Z5309 u63 63) u127 127),Z267,Z267⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z7058 u28 28),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,Z2401,Z3663⟩,⟨⟨Z493,(R (R Z5646 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1603 u127 127),(R Z7389 u104 104),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u116 (R (R Z2716 u84 84) u114 114) 116),Z4078⟩,⟨⟨(R u71 Z751 71),Z6075,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,(R (R Z7749 u28 28) u104 104),Z1827,Z1827⟩,(R u57 Z2935 57),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),Z6862,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2204,Z3437⟩,⟨⟨(R u71 Z318 71),(R (R Z5463 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,(R Z7133 u28 28),Z1388,Z1388⟩,Z2472,Z3754⟩,⟨⟨(R u12 Z555 12),(R (R Z5724 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z7446 u28 28) u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R Z2771 u125 125),Z4237⟩,⟨⟨(R u65 Z851 65),(R Z6738 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1893 u45 45),(R Z7845 u104 104),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z3021 57),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5231,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1195,Z6929,Z1195,Z1195⟩,(R Z2241 u105 105),Z3515⟩,⟨⟨(R u7 Z335 7),Z5519,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1471,(R Z7199 u80 80),Z1471,Z1471⟩,(R u121 Z2544 121),Z3805⟩,⟨⟨Z646,(R (R Z5752 u63 63) u127 127),Z646,Z646⟩,⟨Z1724,(R Z7578 u28 28),Z1724,Z1724⟩,(R u126 Z2813 126),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R Z967 u84 84),(R Z6759 u104 104),(R Z967 u84 84),(R Z967 u84 84)⟩,Z1949,(R u116 Z3102 116),Z4935⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5265,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1231 u84 84),(R Z6995 u28 28),(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2274,Z3614⟩,⟨⟨(R u1 Z398 1),Z5599,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1520 62),(R Z7284 u104 104),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u116 Z2642 116),Z3863⟩,⟨⟨Z705,(R (R (R Z5859 u63 63) u114 114) u127 127),Z705,Z705⟩,⟨Z1791,(R Z7689 u28 28),Z1791,Z1791⟩,(R Z2873 u127 127),Z4539⟩,⟨⟨Z1064,(R (R Z6788 u80 80) u104 104),Z1064,Z1064⟩,(R u7 Z1995 7),(R u126 Z3201 126),Z4987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5055 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,(R Z6842 u28 28),Z1118,Z1118⟩,Z2055,Z3372⟩,⟨⟨Z271,Z5418,Z271,Z271⟩,⟨Z1355,(R Z7074 u80 80),Z1355,Z1355⟩,(R (R Z2425 u45 45) u63 63),Z3671⟩,⟨⟨Z519,(R (R Z5652 u63 63) u127 127),Z519,Z519⟩,⟨Z1614,(R Z7416 u80 80),Z1614,Z1614⟩,Z2735,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u12 Z776 12),(R (R Z6331 u80 80) u104 104),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1836,(R (R Z7760 u28 28) u104 104),Z1836,Z1836⟩,(R u57 Z2941 57),(R (R (R Z4689 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),Z6868,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2220,Z3449⟩,⟨⟨(R u71 Z322 71),(R Z5488 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R Z7153 u104 104),Z1392,Z1392⟩,(R Z2480 u64 64),Z3760⟩,⟨⟨(R u12 Z564 12),Z5735,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1666 1),(R (R Z7450 u28 28) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2780 62),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z6742,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,(R u109 Z1902 109),(R u121 Z3046 121),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5236,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1200,(R Z6961 u28 28),Z1200,Z1200⟩,(R u12 Z2249 12),Z3531⟩,⟨⟨(R u7 Z340 7),Z5537,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,(R Z7248 u28 28),Z1487,Z1487⟩,(R u121 Z2551 121),Z3824⟩,⟨⟨Z657,(R (R Z5810 u63 63) u127 127),Z657,Z657⟩,⟨Z1739,(R Z7590 u28 28),Z1739,Z1739⟩,Z2826,(R Z4447 u114 114)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z6764 u80 80),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,Z1969,Z3116,Z4954⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5293,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,Z7019,Z1235,Z1235⟩,(R u106 Z2282 106),Z3618⟩,⟨⟨(R u65 Z424 65),(R Z5619 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1558,(R (R Z7302 u80 80) u104 104),Z1558,Z1558⟩,(R u116 Z2647 116),Z3874⟩,⟨⟨(R u7 Z714 7),(R (R Z5865 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1808,Z7701,Z1808,Z1808⟩,(R Z2877 u127 127),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z1073,Z6807,Z1073,Z1073⟩,(R u71 Z2018 71),(R u126 Z3303 126),(R (R Z5001 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1132 7),(R Z6847 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3380⟩,⟨⟨Z290,(R (R Z5442 u63 63) u127 127),Z290,Z290⟩,⟨(R Z1364 u28 28),(R Z7097 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u109 Z2431 109),Z3679⟩,⟨⟨(R Z543 u76 76),(R (R Z5692 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7425 u80 80),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2755,(R Z4154 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6716 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1852 116),Z7791,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z2955 121),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),(R Z6891 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2224,Z3456⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,(R Z7166 u104 104),Z1427,Z1427⟩,(R (R (R Z2504 u80 80) u104 104) u110 110),Z3776⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5742 u63 63) u114 114) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1689 65),(R (R Z7469 u80 80) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2787 62),Z4342⟩,⟨⟨Z926,Z6747,Z926,Z926⟩,(R u109 Z1914 109),(R u121 Z3059 121),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5244,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1207,Z6973,Z1207,Z1207⟩,Z2259,Z3572⟩,⟨⟨(R u7 Z344 7),(R (R Z5571 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7253 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2584 u18 18) u52 52),Z3830⟩,⟨⟨Z676,(R (R (R Z5842 u63 63) u114 114) u127 127),Z676,Z676⟩,⟨Z1751,(R Z7594 u28 28),Z1751,Z1751⟩,(R Z2849 u63 63),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z1046,(R Z6780 u80 80),Z1046,Z1046⟩,(R (R Z1976 u104 104) u110 110),(R u62 (R u57 Z3131 57) 62),Z4967⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5297 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7038 u80 80),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3633⟩,⟨⟨Z440,Z5634,Z440,Z440⟩,⟨Z1580,(R Z7338 u104 104),Z1580,Z1580⟩,Z2657,Z3878⟩,⟨⟨(R u7 Z722 7),(R (R Z5871 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1816,(R Z7734 u28 28),Z1816,Z1816⟩,(R (R Z2900 u52 52) u64 64),Z4614⟩,⟨⟨Z1079,Z6812,Z1079,Z1079⟩,(R u71 Z2023 71),(R Z3315 u127 127),Z5009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5120 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1141 7),Z6857,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2194,Z3386⟩,⟨⟨Z295,Z5455,Z295,Z295⟩,⟨Z1378,(R Z7123 u104 104),Z1378,Z1378⟩,Z2458,Z3692⟩,⟨⟨(R u12 Z548 12),(R (R Z5706 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1650,(R (R Z7439 u80 80) u104 104),Z1650,Z1650⟩,(R Z2766 u125 125),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z6732,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u116 Z1860 116),(R Z7823 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1189,(R Z6917 u80 80),Z1189,Z1189⟩,(R Z2236 u105 105),Z3500⟩,⟨⟨(R u71 Z331 71),(R (R Z5507 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1459,(R (R Z7192 u28 28) u80 80),Z1459,Z1459⟩,(R u57 Z2512 57),Z3783⟩,⟨⟨(R u109 Z635 109),Z5748,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1701 65),(R (R Z7482 u80 80) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2800 126),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z941,Z6753,Z941,Z941⟩,Z1928,(R (R Z3092 u52 52) u64 64),Z4930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5257 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1224,Z6986,Z1224,Z1224⟩,(R u106 Z2269 106),Z3594⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5585 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u62 Z1509 62),(R Z7267 u104 104),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2634 u52 52),Z3859⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5852 u63 63) u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1773,(R Z7645 u28 28),Z1773,Z1773⟩,Z2855,Z4485⟩,⟨⟨Z1054,(R Z6784 u80 80),Z1054,Z1054⟩,(R u7 Z1987 7),(R u62 Z3191 62),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),Z7046,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3645⟩,⟨⟨(R u90 Z483 90),(R Z5639 u114 114),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1590,(R Z7356 u28 28),Z1590,Z1590⟩,(R u116 Z2700 116),Z3947⟩,⟨⟨(R u71 Z745 71),Z6035,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z7740 u28 28),Z1820,Z1820⟩,(R u116 Z2911 116),Z4654⟩,⟨⟨(R Z1101 u18 18),Z6818,(R Z1101 u18 18),(R Z1101 u18 18)⟩,Z2041,Z3328,Z5037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20475 ok20475)
