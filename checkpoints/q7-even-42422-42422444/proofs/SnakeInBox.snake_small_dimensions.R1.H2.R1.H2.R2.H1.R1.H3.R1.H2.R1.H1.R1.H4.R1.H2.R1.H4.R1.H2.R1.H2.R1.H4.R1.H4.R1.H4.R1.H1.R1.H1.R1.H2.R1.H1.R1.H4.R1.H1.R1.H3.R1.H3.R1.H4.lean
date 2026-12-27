import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s33344 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 7379517370382741323804) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 8486484175180238897236) (lf 5973286983) (lf 5973286983)) (node (lf 6913024039) (lf 999900282413105174) (lf 6913024039) (lf 6913024039))) (node (node (lf 352267) (lf 3506559) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 7896071249239915102252) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 828739306377019400) (lf 13893198023) (lf 13893198023)) (node (lf 7584211047) (lf 111063023042592) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570207763) (lf 963870381587218443) (lf 5570207763) (lf 5570207763)) (node (lf 1396180759362289702) (lf 8043744286519220420662) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 119311441748167) (lf 7674728314962298044424) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 7453376411968333201450) (lf 16712130775) (lf 16712130775))) (node (node (lf 118759605043336) (lf 126450682920971) (lf 118759605043336) (lf 118759605043336)) (node (lf 140750441922736) (lf 8486466149786613104704) (lf 140750441922736) (lf 140750441922736)) (node (lf 6241820749) (lf 882806691430170636) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 7674737355146901635140) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8486367050803601473564) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 8855473100950141190230) (lf 119311039013063) (lf 119311039013063)) (node (lf 1071983720075411622) (lf 7453223280784909303834) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 6346382602072256233604) (lf 85771235721244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 1035922479140929580) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595529) (lf 828747002958528520) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210993) (lf 7674593222366639472676) (lf 7584210993) (lf 7584210993))) (node (node (lf 1243039678052057092) (lf 119852807700491) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505322647) (lf 963875879145439290) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 6124985642184786214924) (lf 1777753) (lf 1777753)) (node (lf 958573) (lf 8781541988576371720240) (lf 958573) (lf 958573))) (node (node (lf 18143888236565) (lf 1117009264881107028) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412128323) (lf 1080973869248512072) (lf 46734412128323) (lf 46734412128323)) (node (lf 6376087639) (lf 8191264172823892541452) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 8781623067663315697738) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 401447) (lf 7896161312436369653788) (lf 401447) (lf 401447)) (node (lf 12175202411205714526218) (lf 101164465954828) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121000009) (lf 891813891624452122) (lf 8121000009) (lf 8121000009))) (node (node (lf 1302667) (lf 1116978478555529244) (lf 1302667) (lf 1302667)) (node (lf 7583834161) (lf 8855419034664868462636) (lf 7583834161) (lf 7583834161)) (node (lf 14698602707) (lf 7453223270889304653832) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011597390000) (lf 104465954029606) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1237015) (lf 981890277923356683) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 1035945568885194810) (lf 2039993) (lf 2039993)) (node (lf 14564368585) (lf 6125012663782550487052) (lf 14564368585) (lf 14564368585)) (node (lf 17248952513) (lf 909834889216999492) (lf 17248952513) (lf 17248952513))) (node (node (lf 120956816408716) (lf 1026940571136852058) (lf 120956816408716) (lf 120956816408716)) (node (lf 1026930679425286276) (lf 8486529204579442917448) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 5973352481) (lf 855775198597922836) (lf 5973352481) (lf 5973352481)) (lf 3391789))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (node (lf 59926672416811) (lf 9150620974244193681436) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 114361558278224) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 129757540335786) (lf 792724797103849504) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288473609) (lf 1026915282369413164) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 900819986133090358) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 7453277314084833198088) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 8191246172719034187814) (lf 1728691) (lf 1728691))) (node (node (lf 7896026205551422750854) (lf 963880280748900424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565935550638) (lf 8855337980866691924032) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245066907) (lf 7969732107153134878732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 1071975470918910040) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749213) (lf 1117019160485757030) (lf 35736342749213) (lf 35736342749213)) (node (lf 127008023060679) (lf 1026940568519524428) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 8781559987581718446100) (lf 1859747) (lf 1859747)) (lf 3440961)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 864776894657544220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 8855464092651374805076) (lf 5436416069) (lf 5436416069)) (node (lf 61029808365639) (lf 972881983183716374) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1400971) (lf 774704900767711243) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 9150449846254446313516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 828743704423596040) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143398363182) (lf 111063425695776) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 8412697182392592056374) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415303) (lf 7674737322161552801800) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 8191264189316566958122) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 136347495530507) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 8486484164185122619456) (lf 5033730115) (lf 5033730115)) (node (lf 14832853149) (lf 972878683977744396) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 8191291225207982391364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 7896107269240841109532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 8855464095949909688410) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584145509) (lf 828755800259641370) (lf 7584145509) (lf 7584145509))) (node (node (lf 774704907278172292) (lf 963856091224653852) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452267) (lf 8043735273822407524396) (lf 16040452267) (lf 16040452267)) (node (lf 131955422773392) (lf 7674539163777948139528) (lf 131955422773392) (lf 131955422773392)) (node (lf 13577312605488510795824) (lf 7453277329477995986980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117108525670547) (lf 126453166161978) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 109956263641146) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 855765302456254476) (lf 5973401673) (lf 5973401673)) (node (lf 761917) (lf 7969930285327948841008) (lf 761917) (lf 761917))) (node (node (lf 33537319477269) (lf 981902375839809622) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042086981) (lf 8486457146985404858440) (lf 55531042086981) (lf 55531042086981)) (node (lf 1004422578034032798) (lf 8781587004781436207116) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178785) (lf 8781650092559614853200) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 303113) (lf 8412679153700431380508) (lf 303113) (lf 303113)) (node (lf 981897982089117834) (lf 1071933684980760588) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 991345) (lf 909831588668850202) (lf 991345) (lf 991345))) (node (node (lf 1433735) (lf 819749699509993516) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 9150611975841031946284) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569875) (lf 828753600028393480) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 936849888703545382) (lf 974947) (lf 974947))) (node (node (lf 10256777031044682629126) (lf 1035933476472012864) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414163272302936090) (lf 1117012562409111610) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1794139) (lf 855768600991186956) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 909835988728627270) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 1117012563415990362) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 9150620998433449492552) (lf 1630279) (lf 1630279)) (node (lf 1585317652275527712) (lf 7453277320681902964756) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3408183))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 8043600165833586163756) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 936857581996605510) (lf 6376005711) (lf 6376005711)) (node (lf 7584194637) (lf 936839987327189024) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8412616117599299239990) (lf 12282388643) (lf 12282388643)) (node (lf 990909030104334484) (lf 891813890416492552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958549) (lf 8781559997477323096102) (lf 958549) (lf 958549))) (node (node (lf 12416376969) (lf 1035937872303685643) (lf 12416376969) (lf 12416376969)) (node (lf 105015575691422) (lf 981890277923455040) (lf 105015575691422) (lf 105015575691422)) (node (lf 999920078253867162) (lf 7453232280287582666764) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 909835989131280454) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 1117024657037197323) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 1035953265466703948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162520133) (lf 909809593067241494) (lf 59930162520133) (lf 59930162520133)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 981870486714007580) (lf 11611185315) (lf 11611185315)) (node (lf 4899512329) (lf 9150666041026793046100) (lf 4899512329) (lf 4899512329)) (node (lf 131407143526567) (lf 7674755344256643710998) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 819740903416971292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8412616112101741101100) (lf 3288719403) (lf 3288719403)) (node (lf 5436465225) (lf 7453151213295266594824) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 130854635290656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 1116992772206690358) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8486529194683838267446) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 8191264170624869285896) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956299993) (lf 999900284157935664) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 120407060603027) (lf 981901273039798283) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 8855464081656258527296) (lf 14161584323) (lf 14161584323)) (node (lf 6376087639) (lf 936853185493598220) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 7969930297422576746566) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 8855337961075482624028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7969930299079227113608) (lf 9150666044325327929434) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121098343) (lf 7969759136447480545306) (lf 8121098343) (lf 8121098343))) (node (node (lf 647185) (lf 1026906483658555403) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 9150539918246993887276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 101164196823048) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 909831589339938852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295474325) (lf 136348770959418) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 1080973869248479290) (lf 12953526455) (lf 12953526455)) (node (lf 8120901705) (lf 7674512144379207122956) (lf 8120901705) (lf 8120901705)) (node (lf 1941725) (lf 107764891713604) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663781805736280076) (lf 1035945568885194763) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571876035) (lf 8412679177889687191624) (lf 125907571876035) (lf 125907571876035)) (node (lf 1004422578034032798) (lf 7453178241490100633620) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 8412697168098940895260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 936833392740794394) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906463915) (lf 7674755346455666966554) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695919) (lf 94567060308012) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 900819985864540214) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 7674593206973476683784) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 891817190964641830) (lf 811059) (lf 811059))) (node (node (lf 10671546515) (lf 1080969471201902603) (lf 10671546515) (lf 10671546515)) (node (lf 4094124077) (lf 1117019159478976570) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955625000986) (lf 7969687071156861091852) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3285391) (lf 1071965575314260038) (lf 3285391) (lf 3285391))) (node (node (lf 6375596059) (lf 1035953267949748324) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 1026937269984591948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023779) (lf 972878684514615316) (lf 15504023779) (lf 15504023779)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 864785690750566444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731147) (lf 999913474338046032) (lf 7449731147) (lf 7449731147)) (node (lf 7315497005) (lf 909820588183601184) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 864791193341919286) (lf 11879456905) (lf 11879456905)) (node (lf 12416491669) (lf 954863182198439990) (lf 12416491669) (lf 12416491669)) (node (lf 52232775720983) (lf 999900281473581064) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 104465954062378) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563844233) (lf 1080973871060746312) (lf 14563844233) (lf 14563844233)) (node (lf 175926223011872) (lf 7896161332227578953792) (lf 175926223011872) (lf 175926223011872)) (node (lf 1810525) (lf 7231889365801174908940) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 1071965575716913222) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 7084324429206577840156) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 1117019159478976588) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 7453250300183650320406) (lf 125909316706469) (lf 125909316706469)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 7822284264148849655836) (lf 15369347237) (lf 15369347237)) (node (lf 5973286921) (lf 9150566962934502342742) (lf 5973286921) (lf 5973286921)) (node (lf 131407143297191) (lf 101165404782618) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136196747268) (lf 864776899422322716) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449468971) (lf 954857684640301100) (lf 7449468971) (lf 7449468971)) (node (lf 7583965261) (lf 7231799291609604079624) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 1071971067906097184) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 109955995090955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 9150620988537844842550) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 5534689831825006821388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754200477880) (lf 7453367408067613327408) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 981871590655615114) (lf 1035944471588290644) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235342531) (lf 9150666030031676768320) (lf 15235342531) (lf 15235342531)) (node (lf 778327) (lf 7453376395475658784780) (lf 778327) (lf 778327)) (node (lf 3195163) (lf 7969930299621600002122) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 3288653861) (lf 1026906483658948636) (lf 3288653861) (lf 3288653861)) (node (lf 972891882211803272) (lf 9150666050922397696102) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 843849) (lf 7674638252865355120666) (lf 843849) (lf 843849))) (node (node (lf 1187975) (lf 1035913685531148316) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 8855401020266358947884) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 6125057697579801018376) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837104) (lf 7453250308979743342630) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537312389) (lf 954868683179196480) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 136347495530554) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043081) (lf 5682272791614206427148) (lf 136903762043081) (lf 136903762043081)) (node (lf 25636552798) (lf 118760007991384) (lf 25636552798) (lf 25636552798))) (node (node (lf 121506572230797) (lf 1117010364392734806) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907571875973) (lf 8412697192288196706376) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376071201) (lf 104463537012756) (lf 6376071201) (lf 6376071201)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 783720904639398026) (lf 8486529180390187106332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114947140) (lf 909818392046288934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15235375275) (lf 8781587012478017601562) (lf 15235375275) (lf 15235375275))) (node (node (lf 2214731789) (lf 954857688331354156) (lf 2214731789) (lf 2214731789)) (node (lf 8855301943827497320592) (lf 7379562420672666271798) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 102762974726248130400518164) (lf 7453250292487068925960) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 1071961176059789350) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 109956263641099) (lf 14429708439) (lf 14429708439)) (node (lf 4094009373) (lf 7896107289032050409536) (lf 4094009373) (lf 4094009373)) (node (lf 122610379350219) (lf 104463000141836) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 972891881070067792) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 1117018059967332363) (lf 14966579355) (lf 14966579355)) (node (lf 118210990497987) (lf 981902372551442508) (lf 118210990497987) (lf 118210990497987)) (node (lf 1892579) (lf 7453367392674450538516) (lf 1892579) (lf 1892579)) (lf 3522875))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1116987273641410604) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 5682227753418909384712) (lf 14027448523) (lf 14027448523)) (node (lf 16175177957) (lf 1071953475719790624) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 100064886882358) (lf 1204243) (lf 1204243)) (node (lf 11946721428) (lf 1116992771199696950) (lf 11946721428) (lf 11946721428)) (node (lf 52232641372183) (lf 972881982244192264) (lf 52232641372183) (lf 52232641372183)) (node (lf 974903) (lf 936853187506864170) (lf 974903) (lf 974903))) (node (node (lf 118757323341960) (lf 117656804573260) (lf 118757323341960) (lf 118757323341960)) (node (lf 141300197695665) (lf 8855392024062220468288) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241869853) (lf 828759097855049740) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 999913479236993104) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 8412490002516081475612) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8486466160781729382484) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909249589412) (lf 8781442895090918227990) (lf 125909249589412) (lf 125909249589412)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 8043600157037493141532) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 8855419056655101018196) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 891817189890899990) (lf 7449927751) (lf 7449927751))) (node (node (lf 614411) (lf 3539327) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 8043645201829859950636) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 855760904141242376) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897071) (lf 114361557975072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 963870385144250422) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289686) (lf 8412679167994082541622) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610110881991) (lf 7969876220142187741192) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130743) (lf 7969885246033140170794) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 126453166161996) (lf 1269787) (lf 1269787)) (node (lf 140750441873584) (lf 8855401031261475225664) (lf 140750441873584) (lf 140750441873584)) (node (lf 6241820701) (lf 891813890684928012) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 7969885260326791331908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 3691307043) (lf 9150449837458353291292) (lf 3691307043) (lf 3691307043)) (node (lf 114912455614601) (lf 9150621006130030886998) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108012517094375590) (lf 828753601236353050) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 702640716170477700) (lf 954848891969896476) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040468655) (lf 1080958476085723180) (lf 16040468655) (lf 16040468655)) (node (lf 132505178546321) (lf 855768600722751496) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856716849) (lf 8191102056431446442020) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220755) (lf 125351036928011) (lf 1220755) (lf 1220755)) (node (lf 135801968320663) (lf 981890277923356730) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 6272559594774731063308) (lf 5973401685) (lf 5973401685)) (node (lf 958525) (lf 7674755358550294872112) (lf 958525) (lf 958525))) (node (node (lf 18143888236557) (lf 1117009263874179083) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 1117002666804346952) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245099727) (lf 8781559983183671934988) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473693) (lf 8781650089261079969866) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 319497) (lf 8043735265026314502172) (lf 319497) (lf 319497)) (node (lf 12175256455500754599946) (lf 104463000838156) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 991333) (lf 909828290133966874) (lf 991333) (lf 991333))) (node (node (lf 1433739) (lf 1116978477548142603) (lf 1433739) (lf 1433739)) (node (lf 62126769446929) (lf 9150566939844758159404) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134467) (lf 7674584199774221926408) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 882806693175001126) (lf 974965) (lf 974965))) (node (node (lf 47830836371475) (lf 981890281211904064) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711688377) (lf 1117010363385823290) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 6272586616372495335436) (lf 16711885013) (lf 16711885013)) (node (lf 141303889133760) (lf 936856486981271620) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 990878240020267148) (lf 1035947767908483083) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670170696942895236) (lf 8855464086054305038408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585318752055656528) (lf 7453232284685629177876) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3457325))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 9150666010240467468316) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 111063426048074) (lf 1695823) (lf 1695823)) (node (lf 130857051963562) (lf 101166210138144) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957257) (lf 1035922479140667403) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 7822320307239519846454) (lf 1499315) (lf 1499315)) (node (lf 990910679573217476) (lf 7674638242969750470664) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 135255098540210) (lf 7674755353052736733222) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659209) (lf 981894678989979720) (lf 10134659209) (lf 10134659209)) (node (lf 105565935550622) (lf 9150485886046581620800) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245001371) (lf 6494001588452941152268) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 1071978769453793374) (lf 3211529) (lf 3211529))) (node (node (lf 2214846493) (lf 1117019159478976523) (lf 2214846493) (lf 2214846493)) (node (lf 127008023044291) (lf 1035947767908483148) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 7453178242589612261398) (lf 1876069) (lf 1876069)) (lf 3473729)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 900805692213379100) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 9150611997831264501844) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808365607) (lf 999903580947988502) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1663115) (lf 774704907143184412) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 900814488574951468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 855765302187819016) (lf 16040845519) (lf 16040845519)) (node (lf 16175194343) (lf 114361960628256) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 1026920779927552054) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 8486484158687564480566) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 7969885227341442498568) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117028512710705334) (lf 104465954111536) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85232590831888008332066826) (lf 136348770959436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 8855419045659984740416) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 999900281742016524) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 8191327254005001420868) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 8043681221830785957916) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 9150612001129799385178) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121016421) (lf 855777398023864346) (lf 8121016421) (lf 8121016421))) (node (node (lf 139275) (lf 963856087935844363) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 8412670155297269645356) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360086160) (lf 738665108095631368) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192107185) (lf 104465954013220) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408787) (lf 131948912001035) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 963880277192015930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 7231790286609372577804) (lf 8120901719) (lf 8120901719)) (node (lf 1711431637323710524) (lf 8191291214212866113584) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 33537319477261) (lf 1026938371845161046) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926090784102505085681668) (lf 8855392028460266979400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610177982622) (lf 8781623033578455236620) (lf 122610177982622) (lf 122610177982622)) (lf 3211553))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 401417) (lf 8486466129995403804700) (lf 401417) (lf 401417)) (node (lf 44535388921925) (lf 104463537709076) (lf 44535388921925) (lf 44535388921925)) (node (lf 925769) (lf 936853186433122330) (lf 925769) (lf 925769))) (node (node (lf 1695879) (lf 94561892663307) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 8855473077860397006892) (lf 106114751766673) (lf 106114751766673)) (node (lf 8043744303020015894674) (lf 855775197792616456) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974931) (lf 972878685722574886) (lf 974931) (lf 974931))) (node (node (lf 10256777044238822162438) (lf 1035933474257109003) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11584825526706189451290) (lf 1035953265466703930) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909905947) (lf 7305604284502109274124) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 936857586492899398) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 1117012562409111563) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 9150666034429723279432) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859683) (lf 891813891221798932) (lf 1859683) (lf 1859683)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 8412535047308448284716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449747535) (lf 999907976779907142) (lf 7449747535) (lf 7449747535)) (node (lf 7584194605) (lf 972868784883023904) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 8486403093894271664182) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573102740) (lf 909828288926007304) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023543) (lf 8781587019075087368230) (lf 2023543) (lf 2023543))) (node (node (lf 14563860617) (lf 1035937874786959432) (lf 14563860617) (lf 14563860617)) (node (lf 1581121) (lf 1026926274868248640) (lf 1581121) (lf 1581121)) (node (lf 999920078253801626) (lf 8781397853597086302220) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 936857586895552582) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 1117024658312331376) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 1080989262411497548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 7453223278585886048278) (lf 7315693637) (lf 7315693637)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1026906483658801180) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 8412697199984778100822) (lf 5973352521) (lf 5973352521)) (node (lf 127008828350631) (lf 7969903249436533407766) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 85770967138332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 8486403088396713525292) (lf 3288719399) (lf 3288719399)) (node (lf 7583965263) (lf 7674512142180183867400) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 909834881834975264) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 1116992771199516683) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8855464076158700388406) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 8781559980984648679432) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956299961) (lf 909831590145245232) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120407194820755) (lf 981901276328181844) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235326147) (lf 9150611986836148224064) (lf 15235326147) (lf 15235326147)) (node (lf 6376087631) (lf 972881982512627724) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 8781587036667273412678) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 9150485866255372320796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936859236700815496) (lf 8855473108646722584676) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584145481) (lf 8191120065332397817882) (lf 7584145481) (lf 7584145481))) (node (node (lf 647199) (lf 1026906486276390940) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 8043744281021662281772) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 891787497707929608) (lf 6107603027) (lf 6107603027)) (node (lf 132507057660081) (lf 7969903257133114802212) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220741) (lf 900825487650652224) (lf 1220741) (lf 1220741)) (node (lf 1515703) (lf 1117002666804314170) (lf 1515703) (lf 1515703)) (node (lf 119311441764553) (lf 7969660049559096819724) (lf 119311441764553) (lf 119311441764553)) (node (lf 17181802716) (lf 108864403341382) (lf 17181802716) (lf 17181802716))) (node (node (lf 85837127663780156267462668) (lf 1035945571368353878) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377182403) (lf 8486466154184659615816) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376104025) (lf 7969687075554907602964) (lf 6376104025) (lf 6376104025)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 8486484144393913319452) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 96764875374624) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040878283) (lf 8191264180520473935898) (lf 16040878283) (lf 16040878283))) (node (node (lf 7600842271574581133446) (lf 94563100622859) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 981884780365168694) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632900) (lf 8191102041038283653128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 909831589474156582) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 1116998269764829248) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 1117024657037197370) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955624935450) (lf 8191048000041778364428) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293443) (lf 936859785516154954) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 1080989262411497483) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1035944469373550668) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876195) (lf 909831588266197012) (lf 1876195) (lf 1876195)) (lf 3440955))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 94563100737580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6375989319) (lf 1071971068376105040) (lf 6375989319) (lf 6375989319)) (node (lf 1974509) (lf 909823886718533664) (lf 1974509) (lf 1974509))) (node (node (lf 14026940553) (lf 900819990092513334) (lf 14026940553) (lf 14026940553)) (node (lf 12349489316) (lf 981884780365316150) (lf 12349489316) (lf 12349489316)) (node (lf 48934106488855) (lf 891817188951375880) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 909828291207708714) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139157) (lf 1117002667811340360) (lf 14564139157) (lf 14564139157)) (node (lf 1441187618913386528) (lf 8043735284817523802176) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 761947) (lf 7305676342096147333132) (lf 761947) (lf 761947)) (node (lf 3293453) (lf 936859785918808138) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 7379472334386467536924) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 1117024657037197388) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 855780696290361366) (lf 130307497435301) (lf 130307497435301)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 7896071240443822080028) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 8486529212276024311894) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 104463939665946) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 86321394720901) (lf 864776894657298443) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 963864884029259820) (lf 7449468967) (lf 7449468967)) (node (lf 7583965257) (lf 7305586267904576503816) (lf 7583965257) (lf 7583965257)) (node (lf 7584211053) (lf 6494001601647080685604) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 5100748811) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 9150666024534118629430) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 5682263784414951669772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315055288) (lf 7969876242132420296752) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 981870491076804746) (lf 1035944469373550603) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 954873077803089992) (lf 14161633475) (lf 14161633475)) (node (lf 778319) (lf 8781541968785162420236) (lf 778319) (lf 778319)) (node (lf 3244315) (lf 8191291228506517274698) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 2617548809) (lf 1035913683047907356) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 999873891919446024) (lf 1663051) (lf 1663051)) (node (lf 8121098341) (lf 7969786158045244817434) (lf 8121098341) (lf 8121098341))) (node (node (lf 1302673) (lf 1080949681536499740) (lf 1302673) (lf 1302673)) (node (lf 7583703085) (lf 9150548925446248644652) (lf 7583703085) (lf 7583703085)) (node (lf 14698586323) (lf 6493992579054663139336) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919390896) (lf 828759099599880230) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670533) (lf 954868679756480523) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 981901273039798330) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 855766401967898636) (lf 14564384969) (lf 14564384969)) (node (lf 25636487262) (lf 122058542874718) (lf 25636487262) (lf 25636487262))) (node (node (lf 121506572181645) (lf 1117010363385823243) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182341) (lf 8486484168583169130568) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376005665) (lf 909808493555613716) (lf 6376005665) (lf 6376005665)) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 8855464061865049227292) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 101166881873968) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723248842) (lf 8781650062872800903194) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3288473613) (lf 963864884028997643) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880016) (lf 7822284278442500816950) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 117112149942421) (lf 828759097586614280) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 7453367402570055188518) (lf 2023603) (lf 2023603))) (node (node (lf 14429905047) (lf 109960491532360) (lf 14429905047) (lf 14429905047)) (node (lf 106115691372719) (lf 8043681241621995257920) (lf 106115691372719) (lf 106115691372719)) (node (lf 121510733439179) (lf 909804095509102604) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 999913478834339920) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 1117018061242564708) (lf 12819095703) (lf 12819095703)) (node (lf 127007083520195) (lf 1026938369496236108) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007363) (lf 7674737328758622568468) (lf 15504007363) (lf 15504007363)) (lf 3350935))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 7379562415175108132908) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 6124949611188743929864) (lf 14027448519) (lf 14027448519)) (node (lf 16175177901) (lf 12752191520) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 954863185621057590) (lf 1543675923) (lf 1543675923)) (node (lf 12349374612) (lf 8043735279319965663286) (lf 12349374612) (lf 12349374612)) (node (lf 103367511432038939215151174) (lf 999903580008464392) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 972881984525893674) (lf 7986798679) (lf 7986798679))) (node (node (lf 118759605059732) (lf 117653516156939) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115624272048) (lf 9150539929242110165056) (lf 106115624272048) (lf 106115624272048)) (node (lf 761941) (lf 855780695619272716) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 1071971073275052112) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 8486276978811053899804) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 8855401042256591503444) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062975421309026468) (lf 104465953898518) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 8486322014807327686684) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 9150566961834990714964) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 909831588400414742) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155211) (lf 85771235328007) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 8412580083304722071596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 7453115184498247565320) (lf 16040714443) (lf 16040714443)) (node (lf 7584211023) (lf 122058139484192) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 981884780365135883) (lf 5570256915) (lf 5570256915)) (node (lf 11437512780695877238806) (lf 8486466144289054965814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653084887) (lf 8781532959386884407304) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 7674755355251759988778) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437539397651) (lf 131948912148491) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 9150548936441364922432) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 909828289194442764) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 7969903274725300846660) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 3691372583) (lf 900805692481929244) (lf 3691372583) (lf 3691372583)) (node (lf 119310502125705) (lf 9150666042126304673878) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720617126) (lf 7453232287984164061210) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 774698310208405636) (lf 954848888546885643) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452199) (lf 1116987273641558060) (lf 11745452199) (lf 11745452199)) (node (lf 131955422773448) (lf 7305604282303086018568) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584194641) (lf 828759099465662500) (lf 7584194641) (lf 7584194641))) (node (node (lf 14295408787) (lf 125353654517818) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 1026926274868150330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 6493920523659648335884) (lf 48934106603593) (lf 48934106603593)) (node (lf 893021) (lf 7969903263730184568880) (lf 893021) (lf 893021))) (node (node (lf 15944730714125) (lf 1117009265149542484) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 7896161336625625464904) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099679) (lf 7969930265536739541004) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490077) (lf 8191327260602071187536) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 3288637449) (lf 8412670146501176623132) (lf 3288637449) (lf 3288637449)) (node (lf 14698537163) (lf 936825696159399948) (lf 14698537163) (lf 14698537163)) (node (lf 827465) (lf 972878684917268506) (lf 827465) (lf 827465))) (node (node (lf 1695883) (lf 1116978478823964700) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 8486529189186280128556) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 8191093033839028895752) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 891813892429758502) (lf 958547) (lf 958547))) (node (node (lf 47832447049751) (lf 1026926277217255488) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414163272303001642) (lf 1026940568519524410) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 16711885001) (lf 6493947545257412608012) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 972885284000301124) (lf 3162371) (lf 3162371))) (node (node (lf 120956816359564) (lf 1035947770391609434) (lf 120956816359564) (lf 120956816359564)) (node (lf 1026937276495052932) (lf 9150611991234194735176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1585318752055656480) (lf 7453250299084138692628) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3522861))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 33538124898317) (lf 7084369473998944649260) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465227) (lf 114361960931408) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 891803990382395424) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 1080958476085461003) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 7896107283534492270646) (lf 1466531) (lf 1466531)) (node (lf 990910679573217428) (lf 104465953783816) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991349) (lf 7969903258232626429990) (lf 991349) (lf 991349))) (node (node (lf 12416376981) (lf 1026930675263766600) (lf 12416376981) (lf 12416376981)) (node (lf 105565935485086) (lf 954868679756578880) (lf 105565935485086) (lf 105565935485086)) (node (lf 120410684874907) (lf 828753600296828940) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 909834889619652676) (lf 3227913) (lf 3227913))) (node (node (lf 4362346527) (lf 1117019160754192486) (lf 4362346527) (lf 4362346527)) (node (lf 127008023109831) (lf 1080983764853276748) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693667) (lf 747680004065984534) (lf 7315693667) (lf 7315693667)) (lf 3506497)))) (node (node (node (node (lf 548875) (lf 3539277) (lf 548875) (lf 548875)) (node (lf 3020201989) (lf 954848888547131420) (lf 3020201989) (lf 3020201989)) (node (lf 5973286981) (lf 8855473099850629562452) (lf 5973286981) (lf 5973286981)) (node (lf 61029808136231) (lf 1071961174986047510) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 819740903148535836) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 7822320301741961707564) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 7231790284410349322248) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 118760007204896) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 1035927979182309430) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 8855419040162426601526) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 8191246156226359771144) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 909828291610361904) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 963886877550231636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 9150566950839874437184) (lf 13356277955) (lf 13356277955)) (node (lf 121510666338460) (lf 891817189219811340) (lf 121510666338460) (lf 121510666338460)) (node (lf 3211543) (lf 7674755370644922777670) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 8412616103305648078876) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013001) (lf 8855473103149164445786) (lf 119311039013001) (lf 119311039013001)) (node (lf 6913040457) (lf 7453250302382673575962) (lf 6913040457) (lf 6913040457))) (node (node (lf 253969) (lf 981870486713761803) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 8486457131592242069548) (lf 16040452263) (lf 16040452263)) (node (lf 131955422724240) (lf 747672307484590088) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303419363537) (lf 882806693040783396) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10537312389) (lf 136348502523962) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 1026930672914726970) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 7305577262904345001996) (lf 5973385289) (lf 5973385289)) (node (lf 2105581) (lf 8191327243009885143088) (lf 2105581) (lf 2105581))) (node (node (lf 33537050976269) (lf 1026938369496236043) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 9150539933640156676168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177917086) (lf 828747003763834900) (lf 122610177917086) (lf 122610177917086)) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8855401011470265925660) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 936830094205911060) (lf 59928820162635) (lf 59928820162635)) (node (lf 991305) (lf 972881983452151834) (lf 991305) (lf 991305))) (node (node (lf 1433759) (lf 864785690750451723) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 9150620983040286703660) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 7305658325498614562824) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 999900283486847014) (lf 974899) (lf 974899))) (node (node (lf 10256777044239291965446) (lf 1035933476740448320) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414162721943142426) (lf 1080989262411497530) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 7453178237092054122508) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 972886383511928902) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 1117012563684425818) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 963886874261880908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913040483) (lf 909828289731313684) (lf 6913040483) (lf 6913040483)) (lf 3522871))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 8486322023603420708908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214727) (lf 936859781019861066) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 999890383049900064) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 100059450884107) (lf 11879456909) (lf 11879456909)) (node (lf 12416606373) (lf 8855337975369133785142) (lf 12416606373) (lf 12416606373)) (node (lf 1761367) (lf 936849886690279432) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 8781650069469870669862) (lf 991351) (lf 991351))) (node (node (lf 14564139159) (lf 1080973869248479239) (lf 14564139159) (lf 14564139159)) (node (lf 35738221944865) (lf 1035933474257207360) (lf 35738221944865) (lf 35738221944865)) (node (lf 990912328639266970) (lf 828755799320117260) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 972886383914582086) (lf 3195149) (lf 3195149))) (node (node (lf 10625612834976808796176) (lf 6715389547731715719196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486466157489772093574) (lf 1117018059967332428) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6778560549) (lf 828753600967917590) (lf 6778560549) (lf 6778560549)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 1116978477548388380) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 8486484176279750525014) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 747682203089240090) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017446539126980612) (lf 85765799510027) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 8855337969871575646252) (lf 7449485359) (lf 7449485359)) (node (lf 5436448841) (lf 828744803935240200) (lf 5436448841) (lf 5436448841)) (node (lf 16040911023) (lf 936859778536783904) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 9150611981338590085174) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 7969930263337716285448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956054201) (lf 936853187909517360) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 711654513434574986) (lf 1026937272333533268) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 8855473088855513284672) (lf 13624729795) (lf 13624729795)) (node (lf 778331) (lf 999903580276899852) (lf 778331) (lf 778331)) (node (lf 3326231) (lf 8191327255104513048646) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 954848888547278876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 9150621013826612281444) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 925799) (lf 8781415875692177211418) (lf 925799) (lf 925799))) (node (node (lf 81605370723245044590002182) (lf 1035913685262712860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 8412679162496524402732) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 909801896485847048) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 8191264186018032074788) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14295408773) (lf 105562176585792) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 116553870311482) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043093) (lf 8191020978444014092300) (lf 136903762043093) (lf 136903762043093)) (node (lf 210014640652382) (lf 111063426596938) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85837127663781805736230924) (lf 1080981567373705302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377215173) (lf 8855401035659521736776) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376103969) (lf 747678904554356756) (lf 6376103969) (lf 6376103969)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3506547) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 8855419025868775440412) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 122053643190304) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040878251) (lf 8781559990880253329434) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187857) (lf 94567328743468) (lf 1187857) (lf 1187857)) (node (lf 1080969475564880044) (lf 1026920777309962294) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400632852) (lf 855777396815904776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13651122103079349665842) (lf 972881984257458214) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14429642899) (lf 1116998268757737483) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 900825483691229248) (lf 4362575917) (lf 4362575917)) (node (lf 12765561280206010400794) (lf 747674506507845644) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 1080989264223535204) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 1080980466318344268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 936853186030469140) (lf 15369789635) (lf 15369789635)) (lf 3473723))) (node (node (node (lf 13490004101) (lf 3539325) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238059478307602444) (lf 981879282807029804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731143) (lf 1071978764957499486) (lf 7449731143) (lf 7449731143)) (node (lf 1941733) (lf 936845484885409824) (lf 1941733) (lf 1941733))) (node (node (lf 14027202705) (lf 900819990360948790) (lf 14027202705) (lf 14027202705)) (node (lf 12349489300) (lf 1026920777310109750) (lf 12349489300) (lf 12349489300)) (node (lf 52232641470487) (lf 909831587460890632) (lf 52232641470487) (lf 52232641470487)) (node (lf 974951) (lf 936849888971980842) (lf 974951) (lf 974951))) (node (node (lf 14564139145) (lf 1117002668079775816) (lf 14564139145) (lf 14564139145)) (node (lf 1441187618913386528) (lf 8412670166292385923136) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869909) (lf 7453250294686092181516) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 972888582937837642) (lf 3326221) (lf 3326221))) (node (node (lf 3422904355) (lf 774704902915325980) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964805) (lf 8043744303011894837332) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757741859012) (lf 7453277321781414592534) (lf 129757741859012) (lf 129757741859012)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 8043645193033766928412) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125765) (lf 8855464093750886432854) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846534) (lf 909811792090497050) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 95118293082253) (lf 864776899690758172) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 981879282807177260) (lf 11879702699) (lf 11879702699)) (node (lf 5436416017) (lf 7453160220494521352200) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946257) (lf 828753601907441700) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243008891726479364) (lf 116553870163979) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015642742935) (lf 900825483422728250) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 666609712812425228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905708208312) (lf 7453376415266868084784) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 981871590588432522) (lf 1080980467862077524) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 1026930672914759752) (lf 15235375299) (lf 15235375299)) (node (lf 778271) (lf 7674755338759085572108) (lf 778271) (lf 778271)) (node (lf 3277083) (lf 8781587038866296668234) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 319525) (lf 1080949679992700956) (lf 319525) (lf 319525)) (node (lf 50033081294923) (lf 76973665943564) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584129097) (lf 8191147086930162090010) (lf 7584129097) (lf 7584129097))) (node (node (lf 1433745) (lf 1080949679992307723) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 8412697176895033917484) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 828752500516749320) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464107209818288) (lf 855780697364103206) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295474325) (lf 963875882433953856) (lf 14295474325) (lf 14295474325)) (node (lf 1581241) (lf 1117009263874179130) (lf 1581241) (lf 1581241)) (node (lf 16711885015) (lf 7453160222693544607756) (lf 16711885015) (lf 16711885015)) (node (lf 17249018097) (lf 130854635896942) (lf 17249018097) (lf 17249018097))) (node (node (lf 86321998758028) (lf 1117010364661170262) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276696404162) (lf 8855419050058031251528) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6241853473) (lf 855774099086278676) (lf 6241853473) (lf 6241853473)) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 9150611967044938924060) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 104465416757296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857723248810) (lf 747687700647411744) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5435957261) (lf 981879282806915083) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564863632) (lf 7896071254737473241142) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510599237829) (lf 855780695350837256) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859795) (lf 7453376409769309945894) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 954873081225707592) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372703) (lf 8412616123096857378880) (lf 106115691372703) (lf 106115691372703)) (node (lf 121510733373595) (lf 1071933684510359564) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 1071971072872398928) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 1080990361923141643) (lf 14966579351) (lf 14966579351)) (node (lf 118211393167559) (lf 1035945568885194828) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007331) (lf 7674755343157132083220) (lf 15504007331) (lf 15504007331)) (lf 3375425))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 864785691555921964) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 6272523563778688778248) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 107764488110112) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 954863185889493046) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 8486457137089800208438) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 7305793433487435923464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 7453367404769078444074) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684649324680) (lf 119852807847947) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1153027620231119024) (lf 8043744292016778559552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 761933) (lf 7453277316283856453644) (lf 761933) (lf 761933)) (node (lf 3260687) (lf 999917877283504216) (lf 3260687) (lf 3260687))) (node (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 5436416071) (lf 9150548947436481200212) (lf 5436416071) (lf 5436416071)) (node (lf 129757741613220) (lf 909828289865531414) (lf 129757741613220) (lf 129757741613220)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 9150404801462079504412) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 8486529211176512684116) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 936853186164686870) (lf 6912794663) (lf 6912794663))) (node (node (lf 1269899) (lf 117656804573195) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 8486367059599694495788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 7674476113383164837896) (lf 14966972615) (lf 14966972615)) (node (lf 7584210991) (lf 130854232637472) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 981884783653765174) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362191382) (lf 9150548930943806783542) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610110881943) (lf 7453376393276635529224) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 7969903260431649685546) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 136348502523980) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8412697187890150195264) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 936849886958714892) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 7969930296323065118788) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 6912663591) (lf 7822320292945868685340) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013061) (lf 8486529214475047567450) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870067985174806694) (lf 6494019610548032061466) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774704907479523466) (lf 954848892238331932) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819226795) (lf 7896161321232462676012) (lf 12819226795) (lf 12819226795)) (node (lf 114912791167120) (lf 7453178234893030866952) (lf 114912791167120) (lf 114912791167120)) (node (lf 7583965233) (lf 855780697229885476) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537312403) (lf 126450682773515) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1116998268757737530) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 828743704692031500) (lf 66526426882133) (lf 66526426882133)) (node (lf 892989) (lf 8191264192615101841456) (lf 892989) (lf 892989))) (node (node (lf 18143888187405) (lf 981902372551442443) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 8412670170690432434248) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610177982670) (lf 8191291194421656813580) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522845) (lf 8781623070961850581072) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 401445) (lf 9150539909450900865052) (lf 401445) (lf 401445)) (node (lf 14698504387) (lf 999876090942701580) (lf 14698504387) (lf 14698504387)) (node (lf 8121098313) (lf 999900282681540634) (lf 8121098313) (lf 8121098313))) (node (node (lf 1302663) (lf 819749693805658123) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 8855464070661142249516) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 6494001586253917896712) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 909828290939273254) (lf 958515) (lf 958515))) (node (node (lf 10256632915856606773254) (lf 1026926274868150283) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414163272303001626) (lf 1035947767908483130) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1117012018962530504) (lf 828747003226963980) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195139) (lf 999906881764573252) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1080983764853276683) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404100) (lf 8855473093253559795784) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1585318752055590944) (lf 828759098391920660) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3359031))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 59926403964941) (lf 819749695282135084) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465223) (lf 122058542325854) (lf 5436465223) (lf 5436465223)) (node (lf 7584194661) (lf 909818389160312864) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 1116987274648551468) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 8043681236124437119030) (lf 1466515) (lf 1466515)) (node (lf 972894631594852500) (lf 882806691161735176) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958565) (lf 8191264187117543702566) (lf 958565) (lf 958565))) (node (node (lf 14563860629) (lf 1035937874518523976) (lf 14563860629) (lf 14563860629)) (node (lf 864796144030826654) (lf 963875879145537600) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999920078253867210) (lf 855775198061051916) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 936856487383924804) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732817) (lf 1117024658043895920) (lf 35736342732817) (lf 35736342732817)) (node (lf 7896134315035445444742) (lf 1117012562409111628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778806341) (lf 104463671230486) (lf 6778806341) (lf 6778806341)) (lf 3522881)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 963856087936090140) (lf 6778363941) (lf 6778363941)) (node (lf 48933166948361) (lf 9150621005030519259220) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 7674728322658879438870) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 819740897712504843) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 7896107278036934131756) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 7305577260705321746440) (lf 5436465229) (lf 5436465229)) (node (lf 16175194287) (lf 122058542137376) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403111059) (lf 1080963973643681803) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 9150566945342316298294) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 7674755336560062316552) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264583256) (lf 936849889374634032) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120407194837147) (lf 963886877818667092) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624713411) (lf 8486529200181396406336) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 909831587729326092) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 7969903275824812474438) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 8486403079600620503068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882211819716) (lf 9150621008329054142554) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 843877) (lf 7674611231267590848538) (lf 843877) (lf 843877))) (node (node (lf 385041) (lf 981870490002604060) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 8855392013067104190508) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 792708304429383688) (lf 1728595) (lf 1728595)) (node (lf 141303419363505) (lf 909828290805055524) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1286293) (lf 136347495383051) (lf 1286293) (lf 1286293)) (node (lf 9076653868811560468630) (lf 1035937872303685690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 7453151215494289850380) (lf 8120901717) (lf 8120901717)) (node (lf 2105565) (lf 8781623053369664536624) (lf 2105565) (lf 2105565))) (node (node (lf 51129237020685) (lf 1035945571099918422) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111478853827) (lf 8043744296414825070664) (lf 117111478853827) (lf 117111478853827)) (node (lf 122609909481630) (lf 855768601528057876) (lf 122609909481630) (lf 122609909481630)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 9150548916650155622428) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 104463940362266) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960227) (lf 999903581216423962) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695903) (lf 900814492534374444) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 7453232278088559411208) (lf 46734814781461) (lf 46734814781461)) (node (lf 811091) (lf 1071957877524906022) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 1080969472745799744) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575931) (lf 1117018059967332410) (lf 4362575931) (lf 4362575931)) (node (lf 12765570287955625001034) (lf 7674539165976971395084) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260675) (lf 999907981276201030) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 1035953265466703883) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 981901273039798348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806339) (lf 936849887495585812) (lf 6778806339) (lf 6778806339)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 9150404810258172526636) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6375989323) (lf 999910175803162698) (lf 6375989323) (lf 6375989323)) (node (lf 7315693613) (lf 1071947978161569824) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 864791188308672523) (lf 14026940557) (lf 14026940557)) (node (lf 12013838485) (lf 9150485880549023481910) (lf 12013838485) (lf 12013838485)) (node (lf 52232775721031) (lf 972878683709308936) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 7453277332776530870314) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416360585) (lf 1080973869248479243) (lf 12416360585) (lf 12416360585)) (node (lf 175926223011888) (lf 1116998268757835840) (lf 175926223011888) (lf 175926223011888)) (node (lf 999919527894007962) (lf 855777397084340236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 999907981678854214) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 774704901707366428) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 1080990361923141708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 7453232285785140805654) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 7379562406379015110684) (lf 11611185285) (lf 11611185285)) (node (lf 5436416009) (lf 8855419057754612645974) (lf 5436416009) (lf 5436416009)) (node (lf 135805726941351) (lf 765696601867157530) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017453136398098442) (lf 85771235573788) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 9150485875051465343020) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 855766401699463176) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317645164718) (lf 972891874627551264) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161240211) (lf 105557411708939) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 8855473083357955145782) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 8191291192222633558024) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754200477912) (lf 972881984928546864) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 8043492070650799079562) (lf 1026937272601968724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 9150620994035402981440) (lf 14161600707) (lf 14161600707)) (node (lf 6376054863) (lf 7969876222341210996748) (lf 6376054863) (lf 6376054863)) (node (lf 3162395) (lf 8781650087062056714310) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 981870486714155036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819656) (lf 9150666049822886068324) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 991335) (lf 7453277323980437848090) (lf 991335) (lf 991335))) (node (node (lf 1187979) (lf 1035913683047514123) (lf 1187979) (lf 1187979)) (node (lf 62126769446959) (lf 8486466138791496826924) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 936823494652723208) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011731837136) (lf 828755801064947750) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1745045) (lf 105558217064459) (lf 1745045) (lf 1745045)) (node (lf 12953526455) (lf 131948912148538) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 8781316788803793485836) (lf 14564384981) (lf 14564384981)) (node (lf 25636552814) (lf 114361961480272) (lf 25636552814) (lf 25636552814))) (node (node (lf 86322065875085) (lf 1080981565829988363) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853765) (lf 9150548940839411433544) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376071249) (lf 101165002129428) (lf 6376071249) (lf 6376071249)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 11745452195) (lf 9150566931048665137180) (lf 11745452195) (lf 11745452195)) (node (lf 59928820162573) (lf 101166210785318) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040681643) (lf 8191291202118238208026) (lf 16040681643) (lf 16040681643))) (node (node (lf 1140957193) (lf 954857688062918700) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 1116992771199549494) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726246480931749908) (lf 7231889363602151653384) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 999903582021730342) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 1116998270033264704) (lf 12282224791) (lf 12282224791)) (node (lf 4362575901) (lf 7822320312737077985344) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287405265141786) (lf 101164465258508) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3350935) (lf 999910180299456586) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 1117018060974129252) (lf 12819095707) (lf 12819095707)) (node (lf 113812943986883) (lf 1117009263874179148) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789603) (lf 7305793440084505690132) (lf 15369789603) (lf 15369789603)) (lf 3506491))) (node (node (node (lf 13490069641) (lf 3359103) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 1026915279751823404) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 5460866824533992112136) (lf 7449862223) (lf 7449862223)) (node (lf 1941677) (lf 972874282441244704) (lf 1941677) (lf 1941677))) (node (node (lf 936845489248239752) (lf 100060658843659) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101167016476820) (lf 1035927976699068470) (lf 101167016476820) (lf 101167016476820)) (node (lf 47834326425623) (lf 936853185225162760) (lf 47834326425623) (lf 47834326425623)) (node (lf 974935) (lf 909831589742592042) (lf 974935) (lf 974935))) (node (node (lf 101165137297544) (lf 116557292929100) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115691389105) (lf 8486457142587358347328) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869901) (lf 7969759128750899150860) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 972891881472720976) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 8043555121041219354652) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 8412679184486756958292) (lf 4899528773) (lf 4899528773)) (node (lf 129757741858980) (lf 7969786155846221561878) (lf 129757741858980) (lf 129757741858980)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 8412580074508629049372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 9150611998930776129622) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720846502) (lf 972862187813208090) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293049477) (lf 85770967285788) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 1026915279751970860) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 7674521149379438624776) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211025) (lf 7453232293481722200100) (lf 7584211025) (lf 7584211025))) (node (node (lf 10182981046450943836164) (lf 117656804573242) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322663) (lf 954868679756480570) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 6051198665889813790732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200232120) (lf 7969885249331675054128) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1286173) (lf 1080980466318344203) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1035937872303718472) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 7969903243938975268876) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 8191327257303536304202) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 3288653833) (lf 1116978477548535836) (lf 3288653833) (lf 3288653833)) (node (lf 99739700883462732043010058) (lf 792710508083281932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925797) (lf 104465953931290) (lf 925797) (lf 925797))) (node (node (lf 1695889) (lf 1080949681804935196) (lf 1695889) (lf 1695889)) (node (lf 4362477585) (lf 8486484153190006341676) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 855774098280972296) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731607728) (lf 7453277330577507614758) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14295408773) (lf 963875879145439243) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1026938369496236090) (lf 16711688377) (lf 16711688377)) (node (lf 136903762026697) (lf 693631310576697356) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249018049) (lf 891820490707484740) (lf 17249018049) (lf 17249018049))) (node (node (lf 120956816408724) (lf 1026940568519524363) (lf 120956816408724) (lf 120956816408724)) (node (lf 954873085387358340) (lf 9150566955237920948296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6241787937) (lf 828753600833699860) (lf 6241787937) (lf 6241787937)) (lf 3326251))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 8855473069064303984668) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 999895882152001584) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857723052202) (lf 909817289648668704) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731785) (lf 981879286095626284) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 7305703361494888349704) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 7674737338654227218470) (lf 1859763) (lf 1859763))) (node (node (lf 118209782210711) (lf 963880280480464968) (lf 118209782210711) (lf 118209782210711)) (node (lf 864796144030826654) (lf 8486403099391829803072) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 855774098549407756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 999917876880851032) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 1080990363735162982) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 1117010363385823308) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859779) (lf 8191264177221939052564) (lf 1859779) (lf 1859779)) (lf 3408193))) (node (node (node (lf 221195) (lf 3473791) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 7822284272944942678060) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 6493884492663606050824) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 108863999754272) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 963870384875814966) (lf 3422724115) (lf 3422724115)) (node (lf 1396146124410372118) (lf 9150539923744552026166) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610110882003) (lf 7453367386077380771848) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130791) (lf 7969876238833885413418) (lf 16712130791) (lf 16712130791))) (node (node (lf 118759605059720) (lf 125353654517836) (lf 118759605059720) (lf 118759605059720)) (node (lf 140750441922744) (lf 8412679173491640680512) (lf 140750441922744) (lf 140750441922744)) (node (lf 761885) (lf 104465953816588) (lf 761885) (lf 761885)) (node (lf 3293455) (lf 1071975471321563224) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 7084369465202851627036) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 8412697198885266473044) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 936849887629803542) (lf 1892455) (lf 1892455)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p33344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447e0b48e42a23b3b4c1208f12a20f05bc79a47b7810a441a3c7c4730ef33b8c2118edc816b1ee43db885710ce1e3c3bc80b502910fbe03783ee816b167c05a511b8b5a16bc88cc4c10ad9445e397837c9567166455948018fb620023cbc8650f2d445607d8146a22700bc1e25111810e0764880510f821200ca886c1f7043d442e1f0851aa21301a40268078a20f096c052477d8efa02d2882c169065d440e07a847b01a5440607a90ff88fa034a5ecc4f917b11e264208788a1fb1a8c24f50fb8fde1d823abc06101061d5c87750f981ea1fca83ec7f10ffb219c3fe47f381120a7406942cf859e034a003c061000d1dee05a907d02911dde05a87770ef6219442b87610fe6001e039800707990c7618e8368a1ef01b414f80d2a1eb21ec39a50f3890e16b2878c0bf05b543be232806107160ffc1e747818f0202d2876c061029143ae3bb80b4a1d304f4274485190da214436a50e7819e02ec25350e586660ca2871c061007a1044039505f819a031c82f50e186d6437e12d82d2a1bb41fc3cd47bd90621ef2858c30f21611fe63ed87f8a1b71de405a50d985461ada86bc03900c2037c0d0807321ab1e1408e50d3a1720dd2868c0ed05a541ee0fb907aa19f018406b809100e643363b2876ea19715cc25a85910aa142ce03690b2a1930a841b250c786aa0ae41ba50c586660bd2861c34f06dd430643d87d190da1f4285fc8130fb61dd285ec7bd10621dca85dc0ed04fe0b4a848c08501da09fc84850b990ba1f8285bc29f045d42d60b2837ea1670a7c82f44ad895a1712858c37706c142be19e82f2a15b21ec413c86d104d416e160836e90f341fc3dc47cfa14a1f3c43c905a90bb217c42e477f8efe02d2855c8231072220240bc86d102d42a609782f48ebf0dbc3af87cea14f1bdc2cc8738a14b0b841a3487790f221dc82b47858f0a219c3b150a388fe034a850c48b0b59422e075908aa0e3094405a90710f6d1ed643287b4a13f0dac1b0509d8f5a1d9642b8764a137018c05a907d029d426643c87ce9fa7033c1b4476d90ce1db2427c6d50e563f4c4275097a1261ce284ac6e520ae424e3958fd310ed424602980a0a11f219c3db508d8392068c05a80930eee21943b5508b810a012405047578ff202d43ab8780a1131dec05a5087816a0f3c3bd908590ae1fca841c38b09f20f52840c08b08f2034a3a8c751016941fe42b878ea0fb1e3c42b877a8ea31d443be478b90ca1e2a3a4c0630e9141ee155806d061a08ba3cec8410f3941e620d83c08f230dac0f647518ea21e440a3507785fa0d8283ac1cf028d41ce155832a8f33219c3cc47ef90ca1fba838c8670ef1419e1b5846303da02d483387a88333021c0cc506f86d20a841c1474d81760b4a3a4c103016a1de43bd87490e9a1e643c7818b0b2205223d8c79110821ec2836c78b10ca1d82835c1ed023a1eac3d9c8670f091d563aa87b2a0d31dbc3a6878702390676043810f0339419e4328776a0cb031c0648368a0c702ec05e8368a0c301b4155905f83ee08ba82ec3350e31212e03682ab03ee08c23adc75b10953f860278fe086c7021c0ce436186c603341b047cd819e0d923aec75d0f99080e10082030dc5416e3ee8370a0b3056c19550578dda1ce2810d0210f9d415617182f4a06b1cac2e3903510d5414e38183350e354146381873f06721c6a827c73d0e2d41360ad851aa09707f4019475f8ebe1f72824c2c1158d411e0fc904580a6087a817c4b90a6a40ba821c6f90e71410625c9030a07f1f743e3c8790f8d40f606885aea077077c1b3503986820bd281bc5c3102e40d64368832a06712e429b90318b1640be09884e4a05b130429b8587026e1392815c33d026e0bd2387c6e50e1d40a6380853d204f1cfc812c33f0e35214e42986d49033217c40c5023905a20e43eb482590f22092810c87910b11d663ac87cb0605407e27d8815103f21e440f501d85a20b24069501b854e0962423c87710f2211a80cc5c3095b217442f8834894b129405f84aca02f17d439884e2a02b1be418045258dd2149425884d2a027006401783be9fc70e547f1501197ae190c5e8500fa01e34541fe8d0aa01f104c2008d08a01b02ec05f85aca017121c0ee85110b51402603783e90e0a0f9a803c7f5200b21043c85003818a032c01950018e5620ec42f886e83fb07ec0fe86e28a2f1c1428b806f09020fa27ffc06f09020f9a7fec7010b4d3fee35b86c105463fe624580d29fef04342654ff58dae1b7428c4ff38e7e1c7a7f8c6ff0e393fbe1c883931fdb0bbc3714feb88fa12aa7f4c06901e201e27f3c123042200ca7f2c2a30d2d3f8e04584810891147628e86d90a2d3f76045838f1fb916ae23d806f08360e341f445a78b56033c2d34fdb88f63f6a7f0c06901e610a403c4fdf80d211ec21183e89fbb11e42244fdb884612aa7ecc72b06de21ac43687de9faf087410a80329fab153c39588251fa721e44344fd183fe09627e7c72b0f8621344384fcd8dc204e417a4fcb8ae615427e4c10d022e06fa7e3c7371f8b21647e1c87910ed3f0608b81969f7f1b7436c86230c3a0ab41174bfb8a5614bc5fd4fbd8dca1bcc3874fbb897a12fc0194fb985c23ede1a783449f6b07fc15282369f6715cc2c884b50a9d3ec6334857d08b13ebe295853116b13eb65c2852916c53eae15e866b04d9) (ReplayFast.packedGroup 6 0x68c0788ed306ee0a84169825b02de05d40b48dc31dca37bc01f85b901223b9c0ef90bca2a30b6c8a7c67b05151d2e2cf8e251d72399c763874b1da50a0614086610dbe0bd28a6c2a103be44028a5c04901e244ce13f80a4a23b077c7394f0d8d2e3b6e2ec86609bbf0e1c1e647798d1a034a3a5c37701e20a84169825b00fe021402490bb02de05d40b480791d3e370c6f781f1008a03f40318779015e039c1288ee30f72108c214874b1dba0e1c76d47799bde018c77282a101e201a403f85b91dce077c8808e731dd20a646ef82508b3f167c3bc8f0c9ff3041c0b04f2783b601ac8994eef9f560f0a75fc5810e553aa619083190dc539ce1578ff89c6f121c28883ec9beb174c3304dc98f0e1dba6bec5d90c45338633986608f13121c1f3459fa23a1e243bc8ebf1dde33846be8ebf052e38dc73981a301b23f9c75482f11afa38dc73981a301b2372401f8ebf052e072407e807f00ca433c3c587970ff6062c2cf814902d237d22cfc54908c613b42cf8f2703be16c27f3c2631fcd45260a3913fa27e04723c7c03701ae1e3a3bcc2410ef1451e07e811ca28b11540494f198206072477e85c11e091de671287791d711e263c48f191d7e33861218ce0a28711ec1f347b182921ec4114474f829240143a7514188f6129a78cc7891e323ae411f8cd8a27302f405d8364a26f03bc0dd80a29bc31ee46f0907f05fa41d284fd09910d13c8e1c683be9e3b00c41e04f19a2721e2411f9137194d3c060fe821e8f1303ac0248f231e023afc71b8eef00ca07cc03f8e7302de05d46e48f25034203f47f080791e32108c02384d10f123c72780cf23009203ac84f8e2d1ce207240b7817502d237147838df1034203f403c8efd8852108c77e8f01008e1344279811f029244fe3c58782a27b13440238788a2731de47124f23a2723c8c0ba8e730b823c9289dc4f9029d44e684f8f0502ea39c42e08f06a13f44dc1208e249bbf07243dc87bb211e41fc3ce8ddf21b53eb6268811e9a270abc34b4d1188c611a4233846b1a22341c68981df00de3eb27c6cf8d03be3e6a7cfc14921ba062a6f0c1c90f761ebc84f81ec9bbf07246ef81a101fa062c2a485931bc2077c7cd85c11f3d378623180d3055e378423585c11f4137867088f9b029213b42d44ddf88c63774234846b1bbe37840ef8fac8f130e1c08f87890e9d44de12087788f6f1edc12850ed8c0e3e3a7c6c6070c0a3e348768f9ca2630e1c1e7511588f60fba881c677050d43b6157848901a543ae3338838a00340042f74fad855e034a3bcd11d1cce1de47d650d790461b52867c78302391de63bc8ec6a11b024400282508ef31de40b7908ca17b040c0e4876f0ee241fc3d7814703da0bf41b5835ea11b03946b4825f0346370c07e803f20d202423bcc08501d61de2841c0ef01493f9e02081f10f1f024485e82508ef303940e48291010205a40b781751bde370c7728063020606847f38e9f22121e3c844907f0292170427987789fcf0a4412e81f1008a09443dc878720fe047c29181488f1f44c40ef8ee708d21e3a7d8c72b0fce0dc27d6c24b199d3eae1c983910dc521d6157836690e71cf438f432d90de20dc2e14325864a1b6c19640b583a602d23a4c1d10e9121c606c908c8eaf11b43ab45178a2e1462436c1331fcd21ae237908290cf03f486b486580fa433a42fcfaf1f59215e0e5911490a701bc881484d839643b2039c06100e517be37385ee831301fc0c4409580fa025204cc07d013109460408250831701fc0c543d180ce0f421e7c067079d024603e80908883020c22043cd80ce0f321eac06707a90f4e03383d2831b01fc0c6422980ca08a20a7c063029d052603181488297018c0a5414d80c605320a3c063028d10fe041843e812701f4049409780fa025a422c4991f61136637484d889af1ba426b44d58dd21352221c0830885134e37484d290870d547d5484190be214a410c85f10411f2e42f87ca9077217c41d483990da21aa402c86d10091f0643687c08f4321b43d0474b90ae1d2a3c3c8570f0d1fee43290ea8e8b21943a247e990ca1fea3f3c7e90fcd1f663f487d88f8b1fa43e247a78fd21e9a41bc839106d20b641c882c904720e4411481d90722072405c83910151e9641c87a490132134404483d909a20f23edc7db1089204e3ed88128fdb1f6c3f648319062210a3d7c8410f5d1d1e43387468fd7219c3f5472b90ea1caa437c8730e5521ae435872a90d321a4395485590e21caa3a9c86f0e551b5642a86d480271d4c009474f8e9e004a3a5c74b00251d1e3a380128e8b1d1400950758206018c83a50b780da42da817c58b205d406e044901a9fb703cc7ed444981161122054c0850151029604280a4845f01b4117423780da08da119c06d046508c60368230846b01b411a4259811209627e8c0891fa10fa603783e882c301ac0b040a3810a028a050c0850141029e04280a680f301a403c4fc1810e3f020cbc087032d065604381948337021c0cd43eb80de0faa1f6c06f07d90f9e03783e6a26b1bfc8274fff872a3ffa7f4c04d1fd13ed60368fb4a2670abc851513180d2118c06982af1dd211ac23a8778a25f1eb40f6512d82d23cd2895cf7308463da2894c5df0065449e3a187328f8721343e151258a72448e3808716a24344840d181a11a5d44866ad81a51b75)) (q (ReplayFast.packedGroup 6 0x44846dd869904b603f412887b90f7e1ef43c3907f0fb6004c06c80e71a7a367483a86b1044e1a246d140138ee602ac6ad80dd007e026474a811f00260e847f08e92808b1eec6488d1119d632d41508377216242ec64e8cc120ee01123ddc085054207cc05880ad015e035403480491b623a0403c80e707e237740bd81db1bc245344298dd31eae373412d80fd034209443dc87bb210a1e740c585910b723e3c87683d29bc33a040738f529bbb10b47a94dd3809202926d8c069010a0a840f980b1015a02bc06a837702d242ec16982db02ea096c34c82510f721efc83f87db1ba6039c6d8914d0d62377408190750292089c3448fa309e23e826eec23d1bd536c60348e111f3236c4081814909e21a247cd911d1f39374e11e8e5e9b6301a47088f99020605242788f8c999f333c79a816f19e90de61bc8732999f041404b8ccf19ea374c6d88f349ba7363c06c8e889b7736ec06c8d2e9b6307cc05580d500ca01240ba80791ba63a247ba80fd01ce3dcc7f084231eca44f47b44d119922068465a4ccf9ba606847444097820a090c04b48b98966153a3dbc0ed1dc9025e04b8e2d0b3e33643db8ef3054203c41bb816902de22e41698df11b8a35d412d81cf020600fc0d28e7101221dbc3b590bd20fe1e5c0ef8149031616447844c5985c60bca45cc16f1b8a03c473881a102d237c4024807902ea3c6478347b7812e3bda3d5c2d70f531d041bf479188d21fea3a5c06b03b6034a247c37705a50a0e01b840b08aa01cc140d0cd0125025e04b826784860412132d03f06dd02d602880a4812f04142cf8265012e329c3a5828101e20a8414b81f30102019405a82d305b6096c12887b9211e41fc86d82831ca6077c1338e1d1b620d7c17e8856850711dc2348e550d623942140c1cb1c3902d61bb8e42812f025c05d80f105420d941bb8cea81430ddc1af4097812e028464e90b119d5028667582a1052e07cc1bb80a1190a32d40d180b481430ddc150829703e632d405080b59bc202d2050c377196a02140e782a1052e07cc04080650142068412d828319220944028908f21b6344468791370e661ad416d40b598b20b4a04bc2a1016a025c0ed8169091e058c14081c91d010a0614b8fe700d207cc0328eaf009a3a043c887a903da0dac14082d28f2302043da87fb04a2118c12d80d305ae00a410f86731be9123e0b4848e812f0a5c0f98065199e025c2478fe70f22077c6fe8eaf1fd23a043d58f550b723d5a3d5c297010210947ab8f4908e61d223c8c06503e60a5c6678097091e3f9c03482a10f221edc6fe81711d5e3a0409782a121920dac0f68f550206005c03c8029052e07cc3d687ab20fe423c83a814904a2089c279825b11723d2416b821f0bb2107c6ecc6730be91e4666782a1052e07cc040806501a6118c3fd90db0f52423c128825b1c0a0b4c3c88de88f6f00a400b807902f610ac757828105ae087c3d7c6730f1f174c2fa448f83463a0204bc08d054202041bb816f05a6448412d8251211e1ef486d87730122025c01f8043091e37647f08ddc816b02d43c790b11b091e3e0ed806905420a5c0f9808100ca02140b480d308c63a040e4878f0efe1df40cf87bd0f5e07b48708250816b0a5c0f98065199e1edc69e8d85054202041bb82d304b609443dc907f20ea0bf40b79121016a40ec6d047b7999e378c6f78dfd0092021403482a1052e07cc04080651c0a077c7ab80b50f6d381614b808100ca034c231908920fe41d417e8e051d0137be6f18ccf05420a5c0f98065033e02843c7825b03be09443dc907f1bde37f2702c0d320ce0d7a6f7c10302923a047ab84f103423d540b88dcc9bc70214667806905420a5c0f9808100ca0ddc16990bb02ea096c128908f049e436c0cf846301a6077c6f180b51bd216e470940b58f761e7408180b50315378e11e8eb4999f07240e78de898b3096c128478f80d20204042908b01a6096c231907084cb167c13280f119e909961328e48808b019442b804501f644fa3a5d11f1bc5099e0b78e4284cb04142cf874b0f1e33d414b8fe71d623fa489691071c0a040c74482651ba63cd401f8175219e3dd43c582668f1f068c744474b99ea363c082912d1c0a0a5c0f98f3502063a24024826500f205d47ba87b70f7241fc133c14909e61704895426583923a22050c19f2116028465a805103423242127c049014504162cf8c591c4a3ae43a58ccf1d3e35a401b80d71da60a848998e670392456c3c78def01ea3b8c20b807310ca1d843b1826504ce093c3cb876d0312063404981050aee16ec7ea4def85323ba40e480d7006e31648ab87610ec61e5c3b680910126096c1328267049e15f416c8189031a21a43588105104a3b8c2dd854e8f1f167c712874b199e3a7c6b48e67039244cc06b803700c201fc3c780f51dc6105c03987610ec61fec3b6848f01251e3e75c859f1c4a1d2c6678e9f1ad23b4c89980d71cce456c150803721be456c0e491330542035c01b806100fe455c77482d304b61e3c048800f0ed61e5c3fd818b08ee11d42a48ee71dba077c80590bd1bdd456e1bb8ec6a2b31ad43598732a2af01cc16d86b1082e3b8a86fc7630eda437c0485155853242228a9c0d1094d44ce0d18e669d3f1d2c667859f01da092474f8ee580a644ca6e1c05101451d2e712859f0e96399c7638d6901b2) (ReplayFast.packedGroup 6 0x277424d8497133615ec2968eaf1b2e20cc40b84d509b212c41d389b1139e174c3808fed0bf5365e2aa89e308b6125c4cd857b04fa046c4b4852d1ca6270c39e89dd09363abc39f894b0e5e01f42e485c303d6163c2cc88b70ad2159c4d881b70e02369428a8479101b0e541f4449792d215544f1845b0e7a277424d872f078e138c25d84b91eaa270c4d888270ae616542948e9488b709f408d896900fe020c03e84970ae2116c4cd858b0b0e260445b89c3092a154c415882f10121e9c22e87270365125e1e3855513c6125c4cd84e30db21c5a24bc80d11c60f1c4b4852d0e6619f433d8981094a273c4ee83a5092e3e1a406ceb3078e365c4cd880d1d69365e759827d023625a46cb8e5f074e3ad63998675139d3ace75a827c901b138c7aa882b0f8620326cbc45b0aaa278c332866b1b2d397e374857b0a5a37367cd84d8901b19bc03e80811b990f1e13e8981078e20342c28e5e9b3f19e4360480d84fa26041e38d9f09c20e7c041807d08be20343d38eb311c619dc77f4eb3823601fc03e8eb306b2397a77fc7330aaa278c39f894b059e397a759c1b31cbd367e270855513c619943348d9793ba358639e8732878f260413e839f023625a4041807d133616047838807103214b426c427d92d23e3c13e8d610cea0ef61de801d078d358613e89691f1e266c296845b0aaa278c03e8d611fce1ccc39e89dd093612946d24d6192d23e3c4cd852d08b615544f180830e66260439e8495094a3e6213ec9691f1e266c13e83a3130109f64b48f8f13363584296845b0aaa278c03e80811b2e3bfc13e87330e7a277424d84a51f0d35864b48f8f133614b422d855513c6020c0408eb3139e0e9c6b08f851dfe1944399873d0c7a27726b0cd9f1d66273c4b48f8f1336238c296820f00fa358402a83c69d6725a47c7899b0a5a19d47d085d31d6617d46cfc05b12d23e3c4cd852d010601f44c083bf092a0e3c6cf90831f313ace041807d1ac23acc2fe8fe780aa3e8e1c783be9f43082c6ee4f9d8dbe17ea7cdc81d10dd37d66fa88549bd30d0438d445b8ae21cbc2aa89e3010601f47cd8de9116e260424a83a308b6201c40688190f4e149416789b112961c048124f9b8ae2020c03e882b1012260424a83a308b53e3e03f808300fa3e344e18f8f0e6215c44c084950aa620ac404845d08b619b41cf878f139d3e3e7c689c309ca12e47aa89b1105a1bdc2d088810e713e362c384bb09c915562aa8643139d3dce1cf884513013da66e289809ecb0ea422f4f5580fe020c25784bb0972270c4d885a10aad3d2625d84e89e33086417c45558cea15541cf878e9c3b0cf417d45558aaa26026f8c67f0e69155670e8df110b620144138555133615ec33a808300fa117c33888e30ba63c2610c85f68aab01fc041807d1ba615542a989c30b0e13a41cf83b512d22604783c49508b537c66f889690dda14c43874f05900a20ca77ec15b0e12147a779c709065137c63768df11c3a1bb4387852f0a56266c4d883b51dd312e42734ee7876a13aa771c6dd0bee17d402d8391077d3b7625c84e49da70b8c17b4e1d9c3a3b4c4cd858113013b4e70e813d116e16144c04eb98e12056c1944e559caa22da75ac359025e22da758c669130138b62e9865a9c3b046c70e8137133614bc041807d1c5a216c3e88805102e13543698eb10e4e11744c04eb180fe02047274e2d826e38b44cd4eaf9ca6270c25784c109aa26c474fc8170b323a5641985c29d271c240ad85370a3139c61da90169c3b387409b899a9cbf04c445b45538b2a154a2aac07f010612bc25d8555138539561a989269ca701fc0418d9d096620a4728c81909a9387608d852f0dda387440b84d913020e7c24c83a913ba1ebc4e74e4f8696249a716c52f1c4b1bb43874e21854e0d9270ec85b0e1d384e3a08732906b20cc41a88171c23217426a86cb0e1d381624c866908b936ee2eb85d500650b3e2bf8dba858f0b1c1674d9d8aea36726fed0b906e137d61a889269be314843874def827a0be26f5c2bd04e137a603f80830b1616244e18d9d1335378e16686c09bc305cc0df4ddd8ba617da6e2c08300fa37126e9c57d1301373610782729b8b126422e4dbb80fe01f41ab81eb036136c686588291b472174387434d85c20d326cec4b30aa936661c6841d07cd356e02a80a28f7b1ef4727414f80c613e44359007029d34f63c5876a9a23176432d4ceb807a0fe41e78cd9a1f601ca667cda30c1a3662660c5a30982159a65ac1d5021e0652653c1150329327610f82e505e91e261c685110f11324606e804308aa0252642c6751be91ef60ca8199022e159a3ddc76d211e4232307c1df0b5d167e2f091288743183c30a86e284cf02140e140ad8b161cca04bc399072e1b8a009c097002602b466c80df1ce102b60098097015a035473880d901ce35d4782826702de3bca133ce711c5a371407e81a11de601240b480791be205d477e8f068027099c00941059f560efa04cc0d10951011623d83e88027025c082859f0026329c022914b047a3882022cd4d01b23872009c097020a167c6678013008a0e840b780988ee7162c0e040458026011467582a106ee42ec11e8cc0808b05bc8a5823d1d5d004e02280130743321406c8cb48027004c04ccd8501b23a02009c2a103e602c405780d500ca0ddc0b482db05a6))) (q (q (ReplayFast.packedGroup 6 0x3a2285ac0871106313c4e681871c7d313e0458087098215bc2c790429897021404386e91886313c4d281a5026e312a70fc0c50186022c044853d226e3566396873d22ad22be01380c102c2224448a853d02ca44dc397915f115e241a0b2c1651ab135fe33d8288917f0a24459c0c3016e0b6a44ec21905151ef63de9129112e22746bf88910de61b944598649117d22ce2b887310116022470f888b06a2321432f88b30cfe19bc849d0930e6d387e398808501120b341444d7f913a1ef406080c306d235fa70dc8550eb61aa26dccc8512fd36ce36f82f89aff3564478c72f2169227689480c301820d7c44e88f1112122763de85710e621b9489488970282021404482e10de635fc44e834f06061f243e587d110721f847dc836f05660984144888a9aff0304061835f11e302146ac81651afd22be043889111e2061c0f58e1a8f7b1ef40b681670a4244a40a0912b115e36bc44848af912e1ef40b3816d22da009c06087bd02c214848af88970282387c48347bd8182009c0b0915f2252030c3de8db3115e0da46ac4daf8de645aa6acc0851b5e44b46dc81a51ab145be3e887c89b5f02140438dae8eb31d6443e4daf9b5e386a8b3c7d92149387e37982e122d536ce060802702c21ef476e9129112e387c448915b030e36ca70fc0c1004e058476e814122cd36ce04280871c3e36ca8b6c187010a021c70c8d47034e36b28b3c2e122ce1bcc453852f22d70c0c387875d10c545a67f48382a2cf1bcc1708353030e0d1c3ac87d29c3f387c0d38d508f7b030406183690f7945963ec8346a2c720744308fbca2bb022c044866f22b945862c790948f7b009c060816502c244a444b81370f7939362ca85508f7b457c04280870f7a264c4578e4d1d1a068c6c9515f8116021c88c47bd8f7a061c453852f1e711ef604580c50182021c7268e1b0b72446c3de515d990a242a4c9c52f1325456e29788fca2530214043812f0379225e8948897025e44a444b8085010e06f289bc7010e3544ae16f82f4a25344ac8949137018a030c04580890e5a1d048abcf0d0cbd452e420887ca26f03040618369226d44f606180b705ad394672887529f373e6c2695137a2560dfc89451338e0214f439f871aa25703040b280c3010a021c19e835f225644b46d7cdaf034e3522896c1a1034634a2895c085010e356470d81a51b7144a606080c306be44860428d7fa24235fc0d18e7aa243021c71f4dd19ba239140d28d88a23f0a940ff8230a20f0a7c86e50ed80aa0292870c205040e1b8a86fc08105221dfa86ec1f70461433e2d780bb0951433607a84a8a17b040c3bd50b1810611bc3fd508d8b72170468b507782660bea833c0ed04f2029281fc6f50e6d40ee24483eca04f0a7413b902583f2096280bc7050bb6187a43bc87710b10c1e0358306a0170d5415e8fd899b333641e64feda15a15427d6c4490cc50c1e037851c85ff0bfc36683069f4300dc22780928f7f1f6c3df47718f3a1dc40494f99906e21ba7c7c0471f593e1604482a701a51e1620784d10f0a01ca7b9c0fb0206346a3c2c785023d3da608a83628ef7018c3bd4189839e062486e81489ecb016c0194f558bb63c1e38386e29dff11d430183ce9d6b034405f8231003601e2758c1d5021e0582757c5031cbf121c1f6480d8902203272ac29f05ad0b7607680a485ab0b7405e82d49ca73ef47e287389ba70a841b44b1f89163f92506c72913ba166440a8fc30e69278e5068357163d2776258852309a9273e394899b8962266a4d8c8371101266e29190a709aa260640c887c92d30d041bf4927868242a2471c73f116f0cfc38f482b8e06208e39e87188aab13042b443c78212065213ec92704fa0f1c6e98837104620742aa89e30a42150c2a2853d12d2266a1e3c7a5078d09f66e988e313361ba413e892710dd09f6440855513c626c413e873d1d62277213ec27d0aaa278c8928980878f374c41588b70aaa278c03f807d0366046c1e389c38db640e24d8c55513c614f44c0d0a7136125a64b489b10b3212c42928e5f0b85238e2aa89e30a86270c471827d130219b44e78e4f8ba60ed42fa49c39ba6249c43787d7124e01fc04086c71c9d249e4158e5491c720ac45b86650cea273c4c086e70b0a21bc33b835911c520ae7298927138615544f1807f010615cc2a98829105620644048eaf133612cc75a8eff139e3c1c39e89dd0ba63dcc2fa4f078aaa278c13e91250e2e26c436b85230bea0e7c2694eff924e270c2b9808300fe154c41588091d5e266c03e89810cda3d9275ac6650ce63da44ee4eaf810601fc49389c30ae6154c41588091ca6162c09e8eae9d67138c36e85f49d5f09f4041807d09d63b9c1cf89cf130219b422f4e5f8a4215544f186f709f60fcc2a289689ca7249c4e185210aaa278c03f80830ae616542a98829104e206441088330b86150c2a2853d133625a44d884b30a4a1bdc1f984fa924f04bc4934df58976138a493c55513c6249c2bd899b0a863e32493c5890aaa278c49389dd12971cf46cb49278b12252c4938732929719947b48665101219d44e786770dce37d447149278aaa278c03f80810e7e252c4c086691b8a200c84c89271b4b0d3c1a44d978ce61cca24bc48b0d2d116e23c80ef09510f1e2aa89e3059e409c4a5427d8aaa278c4b4827d02360f1c22d872d0e7a) (ReplayFast.packedGroup 6 0x31c3bd829319e6337c1bb8364a38301a403780cb018e020c03f8d07194a46fe2b185aca37b14dc1df51bba0fa10fa874c58b21d146e61c5843ea17b073c85e51b78b0e1cca6e4c0931b92047a443c77b0a6e221a8dad1a119d146ce037806907fa323a8d8c817106646be2bd85c4a35b01bc035806907fa326a8d5c06f00d20ff465951a9807a01cc1d687eb0ec5469e1668382a34b032c06385aea34715cc84b51a187fe102c79f43398e060ce4492519f8cfa1cca8cec4b109a5466e160837499d70e1c67551998196031c037806b0b5e46642d6506580de01ac25c851a9e9f266411388fa9c030d04832919b00d601bc28e806d1ebe3d3c7008ecd09e61c7437f8703135e089c47f519b8196031c037806b0b5e16b438091998982146a8cbc06919d93e5e06580b9094d3bb60348cf09dc33e5c77086031dd93e5e30386051f2d41961a09197018e032c29e85af019241941b38f3aa0cb465c832873f06fd465e06480c700da01ac1928703124a0d928cad04323270dbc8c8c7e711053b7e037806d080a090c76f4caf995a09046574e618486092c730518f84ee0b4a750c5890e65330e75082431985463611f823b1d49462e33e82191f3a0bca8c4c06d00d60b8c195518780de01b48c2c5d10c45001e3b387f507fe001a8c1c6570cb21872104c6dd0dc208228c0c589038945fe1c383f5079945f600e8025005600c47dd84e6a2f7400c1f4517989120fa28bbc69322eb176430e431d85560c728b9c38f089145c614a80db211115862b08362a2db080c117477f80c6074c3bf46bf873a1b8a35dc6bb0e5a1afa8b5c2fd06d233da7cfc1cf020606847cf516781d601e270fce1f0d1145860c18346a2bf01ac0348178a2bb12e48adc7090dc5445621a9115087144ce1999054899f1b3c26785ee933715ec4cd4ff386b23fca05ac731038202d40df51298ba217d241fc80b107d3e8e2fb85f500b63e8a889c5d304a619727f9c671011e3b6e42a880908c13ab6173812b05f1153e2b985950a9d37461d883b9006536e600c91129aa319bc1aa820f057209d24e0c055015126a604580891db5264e6648ec307f23b124b8c993089a44b419e89c113be18dc31c89eb135225c24e0c64913260cf4325863513ca25ac4d4c5451fe5264e226912d011602244c986ff132e192431f8c8513b5265e045808913d6190c64289d493271134896833d124a264c4f58643113a27524c9c649067a2494226863f113a276a4bfc6ff124b1cfc38c49078e7e150c38d48a1876a10d2226c44d114223f6498808b0112190c49248eb818a030c04580890dae1bfc47a444d889a228419e88fd06be27344758085010e241c3b9c7731189241e4c58085010e023c0c38d46920717dc36f82f291fb0cf422688a101160224642898b134a23ac01580170052276c1e2821f0752083c75648f98dfe1c62464c029045d22be37082f4914f3e642e248a18e7e0cf406180c111230da41bf488b8dbe087c17946d58daa207426946418cf21cca226c88b0c820cf422680170052237c09b821f05f51136894844d114e15ec29786f306a21b946dc88a0889b0d443728085010e4574448912b22b623f42bd886f103a07040de858902361132320c88b06a21b9419e81650afe1904457915d11fa1cac434835f0f4e209448381872196240c47c8085010e14dc4648d5091f315fc29088f9011e06cc08d817a915f19042bf888b06a21b9419e88af0cde1cac41c87d910b625fc7de852b131e265c4c981872149265e0458087098245842b7497f82ca0cf444586410dca15fc1a888af0cde21a47e1872b0fb20b843798347030e0d7c4bf90a7135125fe1af80c50182022c04485370b5a3fd489948f58cc2198c3398696915f022c0428089010e32144cb835f1382061c4bf808f1a8d225e33888968c8315fc44583510dca0cf404580890a5e237c32086f30e1e216c42c88391f86199471f865e8c8314bc2bf86e5010a021c8ae890b107222bc42d811b0e1e37443788641120614ec47a51338cc638fe33f87369b6f1a2c35c48df8116022464248c9811e23e2445c8c911be222a46cc53b0a31222e46c8e3f2266222a6d6cdb71b5a068c69351338de623641a985830dca14bc387885b1072448647088d49c7f1bcc297857b0e1e216c40b913291bf232419e8085010e0d7c46f857322be448406180c1010e061c1b48e3ea2cb19cc32f515f86be237c17086e50b16222c46a8353030e23848b2872aa24344844455157a2ce1caa470c08b01122382899c085010e07040de858902361ef446f48e18cda3214470489d810a022433e889ca25b021404482cd1afd44ae04280870ee5448609e81c2a16b1c148854925990a249270fc8310efd384631b864313a136e63388d5f9b461d4a12ec26304ba35ea627c0c50182022c043915f0b5e15aa625cd5f04be3a9a457c57b0dca14bc4378753103a384244bc08b011219bc6dc47bd89661352226c4d50966241a1afc08b010e161c25d856c82cb0d7c06180c122521ef41b48027018205840b29133224223120b2c34302ca23121afc7bd2252225c01380c102c2030c1af88af089a05941a088c4889b387c4628c4b089a15c42bc915f139911364ab88c506a60b840458087216a1f641a38187139a1304627856f131621ec440858f03d620e441b85c7089a)) (q (ReplayFast.packedGroup 6 0x75c1b24e95904e3a5292bc0f300f1495636e861ca4a7130c01950d3a1a61c3a928c15b240d493e37c8736a49b1c1428a439d873a0e3c2fa524b840e07e42fb5249898a00ca923c6dd0dae1452922c5d1247d06d60f581b4a4871bd43408734a48303d416d523f8dfe187291ec545085d48ee2ca859917e92e962958531174948e6259854ea46f131437152359f86410a919c52f09b148c643b870ea45f166429181eb235f429c4d891aea45b07ac6fecdfd1f7948ae340903e99c70b34671522980b60a32443c1eb110d489e333872aa44b14b42978bc4a44705ec215817692bb09a44ae52218a5a148c5ac521f83d62e6290ec52d0a5e148c5db521ba14a430439b51718dda357a7f9c52b1abd394e2c28ff298971be47294121808e0482003c0e3000d097612e8c4aa19f01f48b84a0d8dee2832739c47d219d053e0e9814e8eaf038c3ab4095810a39ca020c0410129324e2028c92a28b03748a24189820606222a9c5730aa537163348dc485070374141486b80ce21aa432c03710c9480e1009202887f119421f4cb383b232ca90cc1d923f1323e01f8c8ea34f1d048d351138cee444a483c343120d0c760ed831c9cab03c472a487583be21d24eec57b13b9377633c8ddc90af018c42b4e2d8cea38b22b0c1d90ac1238633888e0a42f04bc89951678092459a7e8c2a51fa148562b9857d12f9484e24582a901a5484624385031b31483e0fb822ea41b3f3c138520b8a66138a904c7c104e1481e29d851ca40b0a7c11a412189a204823bbc7770002003466c5203861608ca900c1f7046547fe36f8622a3fb174c33a85f6a3f71b8419543d1870e0f427fccff9030147d624581df0b59278e4f1834f06a628628f7c34f06a6286a8e6c575239947a631d8631169547362c18581146d470e384870707d546fe38385d10c39419632486351791403e832900ea35b03c416d5065880a41928d2c64b0c922f1285dcc0f07522fc22b0c1170ac139ce03480eb1ce5093e075824e9f3307e410f4e0f897615a26e4c1d9078d345e2ee80329a1f0e348a14ce38e821af221fc389089610fa65bc1170aca0d8a659c483237d32a639e8c9f86821c62191c6210c3a0c8c382816099330a7c118498d8a5e14ac4c6426999661014034826900d6470c8d68c9e990f01ac64c83f907fe383a4bcc1490f1a1ecc09044918aea12cc269437990661722134ccb304d247a41bc83fd0921221e7cc85c889230fc47cb80fb00da01a46878cd1196e11b41c581cb092205243ca87f90c0e0f52248c06909da13e48d28d1686f347d48f491ef04d203ec659811b07e2032c05c806d00d2009400a8f97077e112426684dd0a6e12446688cb703960de46718ca90526039464380a3037e158c68b847309f2221a1bcc01507e247d401283c123de0efc29b84910ba619d426e8f9723d24734064806906f2372464390bb0bed1246659849512f213e42484dc9802a0fc48fa802501960efc26684491f2e47a4659826900d2372465451ab8d161882654c03f0a9203ec65b81cb034e047c3c1878b0f2e47940c58d170ac632a26e4d1e91b9246aa8fcc563032d47de0e580e50ef547d68f491c3239147ce26586e2a3e301ac037851d0196031c7c685aca3df09a408d915ea3db03240638366a3d70dd42e488370fc947a62028cb2a3cf01ac0be51e583a6478e27c8148a3c3046c0be51df9fba47767c683bea3b70af41aa8374a3af104420b8f809dbf133408f4cb3a3ae470c76f8cb2a3b316241b151d7882e32ca8e6c2691bb7046c035806902ed32ce034806f19660fc47cb8d091b9316ec2484c8f834e03640494c8d8e120cba644c4510125189601f80d91b9109a603780690c4a32241348ddb191a05cc6474ddb84d2322403780691bb5472603780692367324c67e84091a11323603483f702e632326edd1cd19d1375e037806d0e0a188a64cc06b00d232641f98c9e99270ff48e442698822324a04ac2690129324e2028c890c4a01bc79f81731bad32263128c89080a01a41f88025002a0efc26f80cb017246cc6494c8980de470c6448ddb00de01a420b8c8e991332240b986249b9701bc03586dd0dae147a644c3f1004a00541df80690c4a01bc26f8c89080a372a8eac025002a13741df51d38dc21b6c28f508da11a33a42078f3ea11b100c1fa8ce69a171bc438746258c4a0fc40378f971a1610140378069201d342e832858f00de01a4659908d1a1547461268fb8a39f19ec39947bd8aea1ef28e6c3f719cd419620b84191f2118961f880cb017201a4248862520ca324e2538c92a3971fd48429005211200240a451c987ee34028e3c5d10bed470636e86d70a35419631291c320c945ae46081eb12a541962488e010192031c03491c11a2a14c42968529134226e4832870922d624428e0c069092205cc676487180fe21c2312c62523821244202817308320fc406580b900de129c7c84625880a12441f880cb017201bc8e346218c4a1b5c31051c7894e376a8e2c3f91e85470624883f1080a47028e1c3f11f2d47060378f971e951246037806907fa12448c3c41719d137260d38dc899371c148c3449d8dda1cd2248c417092a38042488531130d12461fe806900de34348e08491093a032c0638d0b02e6323c6598c9b19bf13b42d74c9b80d201bc0358c9b039603ec0368ccd0192) (q (ReplayFast.packedGroup 6 0x1b8a9dac679276708648e353a9a73e1b8a9d3c12705e93f9e9d3825b1bba17c410a93a91fce46329d4d39d00aa02142c583b3027a43b40df80b9017e03b401986bb032211249d453b18ce209d29d7c38d273d463633c93a51c5909161228cbd231a3a729d6c2b904d54e9e02a938305ba4e9a8c3c3fd230d4eae3849236a74f4e0c9ce80850cf21aec360872f274e3f9c1c7848521da194c8b980b90bee04f47eb8191037d4ea633c85d30cc2492c9d253a78cf24e0c9ce86bb00aa021446793a3042a17c49d2c6610d1e09629d1c5f70dbe17542eb82f92743049c0194a8d8a5e2a329cfc2e505ce00ca8b8c6e522e14e5e1749396a6cb01b40649364a73b0154841539b952e14b4558539983ba05fa66dc4c126dd09161228cdaa72f0bac019539588fa129a9c9c2ad04613f1e3768fc6a71f15f49c753919e6e170473d538f892a17229c6c59918310d261a7873921820d229c5c3b302624e2675682f905ca00ca9c3c49516d10916122823919914e1609e82faa70708646ee53818b163eec019812909c932368fa85ad0b4e0774646537f84320a3282cc70920b14df609782faa6f73bf42a352cfa59e2bfa5fecbfd16c614b45bd4bfd8a5e2ff29bcc6f51631336e75d918d19b51dde0338776a6ef16240c7856ca6eb16545c651d9a3b206f29b9c7cb10f9042e085810d0dc54d3e376934ea6c34d8475d824319b54dc68328bc70c6e2f2a9b7c5890acd4db62e98f098cee3c229b5cd610b1211229b4c2e1202b089c80a5367858246529aec49526b94d9603580c706ca0c929b1c4c90ad14d86120935f849633229aec3a30a5a3e1a9adc015004a01a403783c508694d66382861e919f09a446753578dea308a9aac38d07d54d4e2ba858115e54d2e1d4934aa5f34be443453518dee42ac39a534f8dee1be4583534da3221cda9a5c3a717454d262c584e4a68f0e7c21a4bf78a562fda7f9c6e51fe51b162ca86f9208621ec84b88270d8a3f2a9a2c741203a0e0a9a1c7050dc6345e2ed8d16a6834adc019533f80b60f04018821ea15742ac27e533d8da6154299dc817109d48c63769230a4bf429c92f887c954f14ac2978aa6a5e30d549784db18a5636c299cc5331db94cde3e087dea66b130c2ed92a6a667130c7aa53318af6165472690ad20854cbe1d483a717414cb61f08620a6570cd47f84fed8dee12d42d08fed0e71413e2a2904ea6531cf482ec70320b94c9e3808539209d4c9629c871ca64716542cc8c169567165455953218262150c272520d857a483298fc4830b514c765c3835515794c6e01884caa633046c26c5317812e0fba98ac11b0a421352879c51921e6146a989c2ad22d94c4605f85aea61f04bc17c4fc79f8e1c3a6d8c6f11b614c3606784a6a617130c7eb5309891616a2983c0cf09514c161608a7aa6073f0c71f4e1b857a0d5470d484f906621ec4275301867a42a297fc4c30dc54bf63d987f0a5f70cd482a52f9904a154274fc139043a0be2292c52d1d3e149281bc3a3092a14b481b8490909f1bdc2cc884ea5ef151447152438b32490a97ac33b0e394bce1dc85f8a5e30ae48ca52ef83ee188a976c72d07054bae41c90f4a5d30f8433f926ea5cf174496f52e5830606fa96dc70525b54b8e156822ea5c317442fc52df87c249ba96ec679238d4b6e1f08622a5af15ec96b5019a0321c3a96cc01b00620efa96bc57d0ae62f3a783c5d11e0d4b562be8b9a9c9b12cc72652d38c6e19345d44afd8de61bbc57e52d1857609b2967c52d15dd487615c836e97fb14c45ab4ba5a43a2e945fe52338af648ca966c3e70c412ff65fe85291759357e3728d5ea59701a403780b9019612a421952c9817e16a27bcd2c91ef2170474752c98b7216dc74552c78b763ca2962ce8d1eee16ec7be4267810e099a95dc0d1017e0b5a7d9c58b25753a562c88e951f6512762cc852b24ca1272961c58b026215042754f579eae3d1c2288d8aa327464c39b52c18c46187c95fc48907cd4aee2a192baa57b15147f8445d8932023c22e51b18a4646c295dc13109d549862ca9260a57315cc2be8be6a56f1c1c2ee86e2a56b15cc2bf8a56a55f1b7436c92aea56712542e152b1a0662ec2957c22b0c4d3e06209840d08023e02956c4ad0e1d4aae2bf8a22a55319e489452a78e0a1b8a952c57f0afa28fa2dec54109c916ce2de85b325470dc48c89042a54315f42bf8a38a53f161c25d805b00ae13a294ec2b91fb1338e33d8ce2a4ab495428a528b8cde20e23fbc8310fed213e39a928b0b85179e2f3884ea53719b41d48f9aa533151438f52978b321cd294ac58110a9436686c86c0a5271c1c19551238a7a448a8d7c599235d3e6e3748f9aa5231c240ad8518a51f1c240ad88d8a51b1c141f08514907f117c41f85eea517123433f86b6a513014c05452878cfe493a35fc39b0d7d4a0e06880bf25054a1607a82d2a5070b4c93a52819f9e09ca93fc08f10de202c22f4a358af615fc2be8a34a4fb014c051527b83d63ec293cc2b3050d49de0f590d2a4eb11e424286bca36316648d889dca4e7148c60f527187524672937c7050c3949b637686f5186949ae3828626a4d3061c51652678dee168484b52659362170a931c0cf06cd443e04584e309ca0e3c88752618b32304a92fc6ed1b4549761348972926709a44994ff38de23fca92dc2a724b3) (ReplayFast.packedGroup 6 0x44062e986752201533e081818aa99b1a5412b865ca2034fd488050e1a1c20962683cd0d0a9a341aa65c48322e55326870901a9a1f106c68754c7871611b41e754c5806e01caa61c5cb0cc152fe00c94bea983020403f8d42a97f00bc1e047ed8fda1dd2962c67d0be928ae2ca8a2a9ef33de496254bd83fe0a9411754bb81e20a7c16d54b9980e14bc61a54b789020e541f754b5a21a52ce171833100ae0bd2a58c2a321e23f92a57c60307aa1fde3fb8688a95b11dc23585c2a8e319d4a38430580c6019418254ab8e5a0a1aa53c67b050d52960ad817ea64b528c9cb9058a4bf119424f4a9b8e024c9253ec52b24bd23569cf94a70065234646888d5294a2a6c53e8aa50c8619243268a9f15462a2c96e92a9042a08741d88dd1273e529e09182f4a44746449274a7d9536529491186ff12fe3fc438c8a7d0e5a1cf455182d50c7e192c1608a9f15163c2c2e891291206418420e862295372a6c551864906822a9254dd4a5294e1bfc3828aa529562a6aa53d4a52446234446a8341154a190c3268a9f15164b7495483b5042a0e7c6e88a99154a299c297857b1f7a216c40b919d09a62a6c25783e10a76055428d54a5954218dc31c8635154a2a2c551834125331cf494c5223a4462a9419a870329522a8c62c94a50c6a2a82a52c707294a2a6ca538aa329522a94a55c6430c9a2a7c54592a9073e0ed454c857b289952a619a8822a94f1c1c17188d111aa192431f864b154a2a7c5458335042a1c6439691291e0e41540868dd0a94b1c1c9118aa5066a1c7438c85390e7a2a2c3258aa2a947176c1f18622a44718dc3248aa124462a8aa0bc33305c6505ca4352238666234446a86430c9a2a7c54592a925ba0ec47eb81530246488aa50c1370a82139a8a5d14b0e71527e2c48d60a93b120c224549b86ae0dc2a4cc5d90c3d525e7dd84e2a4eb49d4346865aa92b0d741bd5493888e159aa48c4c50a35523e1989054a91b0d4c41c548b86623162a44c05b27c1521e19993cca90b20cc43d85c30d3e1cd2a41d0230aa15136293944d1c4952060389360a8ff153471147598df21d6482150fd81d243f23ccc03901fa068406f818b0f3201ca901d20307de4c5c0188313046551f60e984f127b945fe239917ea1ff03cc03481df21fd51ee04482a501a551e6236838b079951de20d8788a8eb03f40e4818a840f0964103865a8f0b00e43c2513b83a644eaa39c42d01e64e52a38c5d30cb9383e2c38e0ea8df1d9c039546d8fea40140a4546ba3224f12a34c9531c021c04a33c59912795196037806b11fe481c479516185c2458225bc0fb096e13f2a31c43b0cb5432e134895e8b7b061c86541318b1604c42de54618a823e3284ec0df03da4274039545f84d251762cc895ea8b70ed46ec52ad8af614bc956545980de01b4a2bcec528ab13e476654478a82511aa29c4f9000551461708300a89f19ec3a082cd0d71513642d944b902e46728c4c7072311512637f8d7ca88f0ed46fa5445876a44a2a21c4ed131a148c4d054418c324e4a4b4c73f12d1001e2338006a81319cca0453218b164c8204ac1df0129010606d80409b8b15f46e253638b124d8aa0cc67d283137d62c38df48ea3018c3a8474980fe1d228e5c063239533660e593dc909b102c01e80728007001c1ff9005109a00440018cd8a17b01fc85e543f809a412a945c6e7251550f62e1943b93621ce2a1cc5770ea550de02c83bea86b07ac2bf85c4a86716548215431810e022c2b6542f82ba0caa292c57b0a4950b69cb93aaa8571b6436d8118a85317541d985f4a83f1624a0f54278e12146aa12c6df0dae0ca23ccc7990ec54d5e3769356a847185c371542183be0d92a0fd36f0ada33040ec80d2a5ab15ec96a541d88f2129a9eac7070c454b3e9ea92ce9fcf4e0c7f3538b87764e2a7f9c57d1fe5506e25d84bf06c5070671081d7038150662eb82130bed4e362ca938ca5ff1c2497f432d8b320cb29d3c21d274d505e0fb9058a82b0b8c7aa54138a5e2572a08c68f27ea1af2a07c63716bd503603c81789d2b15cc74a540b876612f427454098d161972a03c6cd0e7148de3829236a79f09349e753eb8af615f45eb405d825a01727f3c12f1fce4fac0e253e181164f82a02c12f0389500e9cb915aa80344642b593ff88fa16ba9fec58f0aa94fee2bd857d16c94fe605c80c905a54fde31093591ffd4d8e0c89362a2b713048ad52cda6b24b329f3c0d127cd4fd614e82a30cb94fce2e98679238e1a2c9f8d0270cb94fbe7d18e2ca7db0a7412c52d380b617d26dbc6791b6d4b1e29792d29cef4b1c73b53eb8b164f923a6c0cd0e994f969f28ddca7d319e42fb53e7817e0b4a8a2c04322894f9633c85d31f464ee29f1c1d706c54f861c78032a7bf0cf49be53dd81f605229edc6791c254f661cd8448a7af162c09e84e909d61b7437084bb097a12fc2fd82f51fae37840638362a7ab14c49dd530ba6164f029d6c35527594c2e9d5930aa7a70d5490e53798e72410c9bc53d1823a1ecc40752c981764b229e7c67f0cb9152e3e888510a960d1a9abc6f726ad4f360ad90591de64f2e1558230a793121c1f44fe79fce1eba9e3c4f921794f161a78370a773174c9dc53c3869e42929e0c2e322b54efe1a890a4a77b063c2b453bb95c614bc57753a79fae4e7c9d353b9842a46329dbc707272e))))) (q (q (q (ReplayFast.packedGroup 6 0x262c498835f139a15cc06280c1010a021c2d68ca513d625ac24c8da71cae31c481a81a30ee53296062802b194a276c1da92a924160fba498c085026e24c40e283531189329633686e70116022441c887b29ba19cc4f2865f0dea37c2651c0b72282106c210813709d523664e289a50af61ba400980c50182022c044808711be276c46c858f223616b439885891352197c462898b13ca19fc33686f50e6a24c4a46887a91b303140158027002e00a46528ca3199a1b5c2ec917b07de23640ad8164999b32944e6859511be276c4d280c5016e00ac00b808910d650244f584a913160f1424c83a91f11328e01580270dba132c435850107c2328a652c08b0112021c627856f0e621b743304ca39316269405b802b002e25d41df914126b9271600980c50056009c00b8029138a45ec1f78c8386822a6a4e2c013018a00ac37f89df07ce14f44e249df8a8a274637f89c586821c724d9c6771351260e36d86df0c3925ae33388df13b5256e335900a929b023c230463d810a02246bf401f880a475a009c0130c7a253400f895b0e06030c05b8085011252a419a82db199a1c624adc01f0e06253406280c3016e022c00b808900520b4c17194a9066a0bcc38c9481043e1cb41188f0d237d007e1a0801e91930314060835f0a6a16a200fc01f0182031405b80c3119225344ad88eb0e31256e06180b70e7a0b6ca40494d867225c2494c2430496092474d490d818623d606083648c7b022446f863d13b5004e46f8012910f0cdc1bf48238afe221a3ddd3911e71004e009882311ea1eea485c6db23fd23d605b801711ea1cf403c854506821c7a2f6cd1f0bda34aa47ac0c50186030400f80b7119223ac05b801700f2151406280c301160224a7187170e5a197a411c0130f761c0c05b801700f2151497a47bb93b6022431ec62f0c7e2794a6e89ea8027004c411863d13a22794994863f13bd18f600988231216181c31780c3018200a44ed833906ca08c466540139046242c47a895b0c0e27940098607121a1be44e886e70116022432f86630cca1cb439886dd0e321c5ca1889830c7a271419e89290b4215dc4a6834f212d004e48686f9018600a411b8067018a0304045808500f60224043867f0d2e004c23683692a462534494924f069e4d346418ca319aa220c0d181c901b20a5c3f390db243a1eea4adc0c3005208dc0608369199518f630389d1011600ac00b80891366449429a896b07860fdc31e8cd719fe341414b846d071652ba47ac6d710d70314061808b011223d2411c0c3018221ac411870706d1208e8ba88231afa21ac6838ca490471764311886b1a0e208c67a895b139a16546784cf590d6031406180c1011602240438cf50ad615bc39886d90dba187431183691e1a34341b24cf5818a0304045808722361cc44d44ca5818a030c04580891e1a1cb438c8ca4922b0e2c23683f708a246ec1e7488b8056005c1e0486b92162454445816510d5325e84283ce92b7031406085ac90d717fc045808719ea328c4ad8c9710d633ea4adc08b19ea021464180c50056030405b8017010e446c2d685af0e5e0d7c89284a7078a33dc649844f12b521ae0e7810309f251b4435488b8dfe031406180b70116021400b808900520ce419a87190e5a1cf478682db247e0a24445491599ca0ccc4ed80c50186030400f80b7122a232431f862113d619fca918957249e332c4418931048235663f390c29a1b005ca45912d221933363968288994b276c31f89ea9217242c6668ca49a0f030c060830d06d1333637f83410e321cb44d4490baa6a341c3178d59018600a41188ccd044e0cd44854d078c5e276a652c9db018a03040158017194a16b41af898b078a26941d48cfc994b021c652808b1a1a341c2cc89cd137a54de260856e9ab3022404580c5018623ac6ac8718aa6b031406089e52a6a0d0438e87010b5e26cc2cc8d0caa6b2744322854512d554ce36d82f2aa6319ec6b0552f824a055429b817caa5b15fc50c48998afe2262a95c57b148d54a62bf857b1489549e14580ed01454d369a693c4aa4b0d642bf8838a11709e48454d13890a344aa91d12d0899548607d81d30291547e3fb83d2a1f743eca3c551d8eda323a071c0e310992f6e333866917b526364c689b8aa3748946055519a44a2e9aa8bc66d1db5545625186c0aa270f9428e51798a3e14642999178aa231be41a99092aa1f19dca86c5d90cb9542e2fa85f705da016c10a86e31f5613240195279869e3ee41b7824d24f1542604e828caa0f0d3c7ec550588763442a81c5031ffd540608580329b9337242b3501f8792407a78ec01b1e3953fe02880a8a9fb0b9417954fb85aa4ece33e93b2a9f319f42fb542da85a00caa7bc4c127b14136384904ca15712c437b90a70b32148c85554f5834e00fc06c80910ce2323aa4bc58b292d3a4e25c8e92a9e70164271501fa33a12c480f54ed85c20d12a6ec5d92811536ea7694db29b953c62c584e8a41712e490554ef8d163442a76c1a729b953ae79986071d8153a623d83ec8ebf1d7c7dc54e7a49e464486354e58dd2160c41c54e39afa1a5aa70d14329bf007403c54dd9aae06846a354db834a3862a6cd4d9186718dc321864918655366a6c8c370c6a30d2a6cc62f0c7e30e2a6bc645186d232646480d2a9ab0bc41c154d3867a05faa68c1030291) (ReplayFast.packedGroup 6 0x77c1e9c5bb1a690f460738d1c82870fcc6ef403b8076348405d83d318ee08f468f910908460f4469687f5200a050c69443d187a631dc01d8d2107e210b421184291a6634b4695860707a213bc2798d3503ba34623a3c6b10955123e1a7875e87a700ec191c2431a410c362ec86570c3d080632b8d2e838f039468e4143838e076c0eb81df1a323dcc8f18d34807700ec68c8da7040100ee18680cd045e08d405d803b028634a201dc0cd045e006c05d820100f20fc40fb8d1f046a17fc0e38d2d0076091c6938d2502ea34cc27983231a62119c1e987f5200a34a40a481d71ee50c8e066822f297a07dc3588e550cee0a2a01dc0cd045e02ec1008235007634a2186c3331a4d080663b80cd0492347c693830d241d07fe17e822e8287186401d8c7703ee454201dc1f704020aac2ee80310052006c03c803b1a5a3abc1ef874b02f63e242478ed28077006c03c83f103fe348c69b8299010208ac0fb82ab0bba00b401485ff079211d401d83d3028634640ed832282871fd48028d1d055605040e591cb029203940738f731a4a34c40eb90f7094210b4920837702f500ee01684ed22ea346401d84f903be34d201dcd1f1a3213cc69984f91a6a07bc014802301a611f42418d311a5e00ec72e8c7680770e2c033803b21de1d5c3f881430e8d45d60ed8160a2a3092468f514fa25a52f243ac8751a5144b6693830d861a34a2892c06d06361b8c7d581131f76132a3d8c42329be3f7a005c00900161ec2890cd3701a202f423584751a6234b41f094dd09550c460e5831090eb0ddc43a511b80ee03da87cc2fd0142349a87acd25217f4534694503580d203c4069502185260a5c69290f91a45402e23f85ae9ecb3eac7b243119a4e0c4468c40e981d20fcc40886a719793e5e05e80bf0d2d3e461fd8e5e9f1307fc0fb828501e20a7c693915106ee34a2769ced31a3d3cfe0788ed3848e3492757c4251a120f9c74dc0bf00f138462398e111a691efe14c82510f7e1a22730c30d1a4d397e6998e5d82ea349a708c46d08ce34bc698808b21fd37c61578d289b5b349c6908d1f20f634a26d3c1691a4d35f62be867106aa3b6a6b1c4b922f135662978b749a1b536c6d64d098a1214043714d07a72e3bca682c589277933d61c38efe829b072c279814c99ab00741f44cc780b60f12220c44b197a203c3fe8440997b112c92f4cbba17e127a65cc3570afe47aa411c357104532be3459498995b1dec8e58c7f80220f3263dcc7b048608f465e4c7b9d3a0924664462d9d92398c7668ded1d8a332423494528a6b14d463f824118f514d6121824b1ac5005e39e80170c5a14d438b4cab9cc232ba649c9e3141b39741218caa93c7092411e8cac8a6b11f429e8534925316b462780d28e3f278c494871f13c624a465d49e3848e092411e8cc68e3f090465c46c18ce64fd434786b88c5b1c0423e8535a1ce16ba00bc6730e7a14d438b8017236e3ff200bc73d0a6a1c7c19f873d0ce61ccc29a87170e021c0c37586d70db6005c35b867f0d820acc2c78ffd293e1564330902723fa18b44f182f90236321c5068b58990f0d5c1a78a0a8c5b43d440b92d5190e1cd43168d591105321e5ab9221192518b65689195163914d6339862d0f1e005c39e86b70d161a3433f858f0a7a16bc2d381df236e1484339873d25aa14d437a873510f6205c643896919252a2e3368a8a99272d645aa8b5d24e22d5a643c6f50e6a220441b887b286a321a29acba90a6a2e7c1d48bc0990f1bd4643949f1459321e2e68c93190e527c5134c878962321a649d49f1451321e373881710a2134c16f83a9124e2892464c981092118b6339873d0d6e1a3486c86c10a8614f42d780bb03be33d44b483bd23fa463c642453597662ea42bd84b12676134a00bc73d0ce61b046498d050e7a19cc35b868b19aa321c00b81df080a0ff467b40178e7a19cc35b868b19aa321c3608d071926005c346862d0a6a342438088c89a131cf433986b70d1a16ba464c8c90e31324e39e86730d6e1a2c66a8c8719261cf433986c10d6e1a2c66a8c871a0e05d41fb83fd1e85341e80780f100f2013c20083f707fa3e1a66aceaf1cbe143c38b45358a6a16ba464c3bd0ba6542c8504017802e00ac46f88c90785321e339873d0d82321c66a8d0581e233fe027807899ab33fc0ba8cd499ff3e047c18cfd88123e4266acf3f08123d2a643c6730e7a1b048078cd51a12102467e8c871ac133d63298cd79f460ef266ac6730e7a1b048eb8733190f13744b183bd23fa409c64249638ab2532a316c06f00d2009400a86730e7a38044b186ff0e0251747cb900f19aa0f048e491d70c5a13e4643462d935e18b44d54cd58f1e475439949639c02163c037806b04d251742ca851f0982258a009c8df002524c625c92a691b31b947ec40139262004c46f88d8999b0ccc7694ca581160224670498f8a5e14ac4c74ca38962149c26a49d59f7a40847dc49cda91e25c2498c08929ba24c24e2c0850112453a498ce110025225e44b912091b3236432489d491b3190c009477389725282009c8d9126215043b9873106be004c06280c1011600ac04489a90cc216b41f78e9302ca3fd2498c7730e62004c062802b13520fa23b9c8d90026031401580170ee60f9c25c853709c6237c1e04773938a23641af89cd0b2a271446c80131946)) (q (ReplayFast.packedGroup 6 0x3b4c0f890f7053e128416b825b21dd08fe0a58d31045234b47f08d2b07ee397469980f3221217b43ab8d3509de349c0b4851d17664b845d8414b8296397a114c22908f634c468e848707a508a60098069000208a46928241048e348468f8d27009a07dc019839707320bb47c886e304661c249014229802600ec8f590348403119c0e583fb09e608040068cac84030fec0e584f31f11053e23383f32261045e24583d281c3174c2fd40b38cee0a32058c4051dfd002e0e690b0800b03d48514001805e000469682291a360014231847308da34d40a78d2e800b002c69a80b1022e00141148d1b000234b41878d19052603e40108027007602cc69291111a6234740e5800318ee40d42418d2f01061dea059c0e1028d02c60708d21016634a2002c00b1a6a00141e881c71a6202c46924005861e34648bd80e11a4234a400280b385420faa002c30f1a32038469080b31a4e0bf469480011a5a13cc699803b000a08fc19140b389da02cc1878d19052603e43a8800b1a6a08a468d8021004e00ec0418d2f0906158c96480d28167002c69a82291a3600ec06880b3010634bc2b185b081670c3c0598d1883ff120c0a7c5630891045e0108027007603541e880d308fa34c2005c02d0016348469482ab03fe002c6908d2905560c3c68c81d3000234b427c82291a36045c08a829301f200b489d87950ff2053c84d8081010600346918d2f07aa17fc11b8659063e1b8a0a7c02d029e17fc118400b80160b2c694400b848234940008d2d040234dc30691eb061e34640e984f9052603e40a7800b21350b2e1208d2523d600ec87c4201848234941878d1903a6000469684f9052603e415190210ef6020404182011a4508a61658228864705d463b42cb864634dc1878d19039e01fc0008d2d052603e4010802700760a8c81082cb01a603d469884671a4e4f1c3a88d3505fa21d2165c3231a6e0c3c68c81cf00fe000469680630526118c242848b08fe1e046978d351a621fe41c584f905960f32114c4691a520bf41f7822888d334941f780e11a4200046968d2908d2384411f8c7688d3349469481c7064634dc1878d19039e01fc0008d2d052603e401080270076426c27684f909e634d4699911d2016397407b43ef9b4e0c8e0708d2107d647ac0708d2106460fae1208d248647349c6949179000234b423a80e11a4218341878d19039e01fc14980f905fa1d440a7c0011a5a0c3c68c80f90042009c01d80d507a2034c698847d08f234d40a78d2e81c300b469482ab1cc208ba059c0f905261d42050c115022e3e42000c0b300023482002c0a11a4900060008c771a52038400282fd045300ec1b440e1854208fc69240b3800a0bf401680b3045d000669480e100020084013803b07be01dc06982a1055634940a3c2411a410386187802f00321d7c03c80bf07ce40242628e5d0a3102ce1558d288163008401390be80030c3c68c80f9005e051c1f783e909da08a4698842318ee000405980b1029241b49054001805e051c1f482291a62108c63b830f1a320084013803b07d634d40e9800101aa03840698d25053e0c8a1f5c2291a62008401390f5005e051c1f482291a62108c8e54229805e051c1f791d71a6a140c757414b8b823472000c02f028e0fa41f883ef09da0c3c68c829301f205243bd9005000251ba0a3c30f1a320a4c07c8463090e120423d8d351a5e34c40e9808307a21dec23d8d3107a20c3c68c806308c6121c69a81d30526120469780830ff61d8401784ed09e20fac699841d084a34ac4268c76800b00142438d35061e346423181d308f634c41e880f90526120469780830ea1001600c8f73000a34c40a3925718ed051e90e80051a6200bc7b983e907ce0084013803b028e03d442990a30fe64482002c02f1ee60fa42ff83e705260f442348d350a0634cc3af8c770496052c20a8d250f2640148c787550ece34840398005045111a61e8802f1ee60fa42ff83e7098a13b41878d19052603e40e98469213601fc0058d1b1a4204547c84f739ee631dc8ff8d21231e48761258d24a417106c8718d2aa31f00b401d8147053e463a8ffcf73048631da7b9c423084a3dca8bdc1cb1a39052e1878d1901f213b40a54147a3d60c3c68c829301f20084013803b01a6214c81a80d51a6231dc68e81cb028e1d4480280010ece45ea8c7d18f1a6e18641184da79be234da187c30f1b4e34948f5c2a11a51369e6d391ca861f34a401d8369061e349a896c03b0482090c692903518ed40860108027007603541e880d308fe34c27c8c6130c361b8a149c293051e00b4117912d05250b2e1ff8f9118ed0a6e3089422852734841498d250076009c147829b1a52008406982971a4600b480d82cb1c410a6e0108d21204234c414d8d3723c7122c69a91d78b763472810c29b1a6e00ec23f9020a3ab15247f151cb849631da8e4c7070456187a8ddc2e9255e4ada8c7c46b08ea11c46988d2d1a5e022c429517b882e01ca8bcc03b0141428e15190a2a2a3037c03950ef853209423abc7571a4a03cc88482471a3d1d5e23e80f30076004c87b87571a413e268e583cc8ebf1d7c72e8f739a623abe68e8e558b8234ca3afc75f01e6537a3afc4871a3a0f9c2818d330eae34842e08d31002600ec079910921ee3b4a3abc23d0482347c7f48d24807700ec6988d1d1a52) (q (ReplayFast.packedGroup 6 0x8060738200a52f1bdc94b50fd88d643f293ac67324e946e623691b8a35b15048d6474781ea1d1a69ac7411a6934be19d8d2e8287119c0a14d1d8e0a3472823c27b208d4d76026910ca6831774a66533d81ae531299dc2cd294d4cbe38294a2a2ff13bc8bf531f834251d298cc06d28f54c2e19b94948f1f19d43c752f98ce653ba979c07d298106760ea819ca5a303bc6ad52c580d250fa362c5730d891b5637486d4a56f415c9bc52b38ce64e92957c67326d532362458c8c88bb15fc22e4e1b8cd6386a41fc66d107d40de2bd9036a5030d3c1a3527f8ce65042702c57d1c0939362ba8e4c85d30ba495b5271871a0e5c2744baf8b322eba92fc5b71e6d495620d91408f23158c3c8504b80ae412a929c1cf29a148860eb8f8499eb0fdc67a51fb8db247ea8dad1b51e9541b639f906ca0f30e3483c521d826e1d42905c57d0cda20e265cc1eb1971480e2cc943ca3ff19ec05651eb8f960c028f1c599224126c62cc90a7136250d28ebc74105a219e4a8a51cb8b32425a256c4ad1a1546be0a0851ea25f12c4378852f0af61c3c956885b10b2218440b881f106e328c8ce84fd096e170c02381cb023a039c3c3912ea24307ac89051ad826a0edc2734e518dd239428c7c6f72186464439c44e3875e138a8bdc579030e4be28bcc70507c249528a7c39f2631211e39b88470d5144ee1f0870509721452898c39f225144b64188688a17342e49e25121a0864644a4d47558e821d5288cc66b25a1444631a8a2e8e8f11fc3a3510b8e0a146a87cc33311aa04cc82a50f5a83e11140698d058b4a34127e7c359011e16147e78274a17f1b9c3748ba6a1631c04a7b86e2a14719c4a92509b8cc2196c1548696a0e30204838403b86520cac155803a9dff1cf477f42d785420b5c05d8dd2a11f0cd462c506d867e0bcc36d871aa06b0b8c9855021825e0602070c67501c1214617088509f3b505ca454f7388ce127a71fc523235d1fb602183ab0fda024a364c5cb0d9238fc32e4f3fa2e2389491888630b6a1f9c9e24f2b86763bfe29e91369da714ac6854eb583ba16ba1eac52307a93abe21583bc9d474cbc5d583a517a939862be92b29cbf1d046cb4e5d9cba5012001c467000539762c491f48d571abc355873293e3415c43d87d1104e4cf41a349ef941227c41a789ee94130d541a88a089cab0d641a98a789c2301bc9d74dcd8dd237326f8c195033607642b34de3812e0f9a6e4c0591ddd36ce07e87849b5b015c02981c29b4f04349294d3785c650549a04d358cf646da699cdc92231334e6dd92c499a304240cb461784321cc430b8f9d05f1331626484c71fad330e29d910a941b2f9c3388ac28ee3010c06c81a30ee2062a05ac67b0169278e0168019043d09261a98d5e847b08f450682490b76330a124cea30486331211ec9e3049208f466985bb19a134c633994ef29ba3f8c8c14d2f8a8a1c0c38e4d2d8e8219ec6f147798d1e1de2695d39f05f134a66d985f89a4f17449794d25a966522a17bc2e3066604cc17b4d23842e04e417c4d2185c60ccc75c4d1f8666316268ec5db07c6187268dc033024644ca68cc2e30666416266ac30b04564eac7b24c9787c2461263bc2e30ba24c2c96e4bd9a91644e243ac39f231521361ab834f14210df6396837c8fe71a8479547b18b3230523c9c70706511e460ec931e8ebf1b6437083288eaf4e4c32e4755859a0df20a3c06d028d1d4629b8edc8c2f0ecc1dd84e12711183617381271e3117b61ac867124fd134e1ac8671011e16149404469876a139c36e8dd8888319f42fd43ef8cfe51c21f5c30309e2410a1eac4b10752160426943d386aa4a2a1e8c127037d0e1e10b813f05f10c8e2bf952a8527039414943118a9a2f62187c72f03890b2e0eb81bc847f039c3c84229853e42cca4782d283e301549f041c78d2e1214330414b817a08ba0a3c1f71ec9045e1c683e68003000463b8243049236b201dc20304610006000803b047e349201dc001029634dc00980690076071c000814b1a6e004c034803b028e0ab48f180d281d30e2c64b4001822e17fc1148d2d029634dc0098069000202f407880f31a4a34c423383fd03e2348430b82471a3e349c026920f03ee0c2c019829b1eca0e141cd8d2b079e34bc84280e883e302fc05e80132259045e00981f11a42045c05e80bf2259045e0f8814b1a6e004c68e80690076051c08b8d24838f34c423f81c6847f052c69b80131a3a01a401d8117800a0a8c698811701a507c60a58d37002601a401d82ad21ba347c79f80d31a3a052c69b847f022e34c20e3cdf101a5052e00980690002052c2ff86050c06348469681c71a620f44235869f047e347c02681f721ba00cc05e8385071a0e540f88d2b1a5e0fc4220423f9e7e052c2ff86031a5a071c69886051a4234740f884251ca907c603c8eb519a9071e07987b08297052c698823f038e3484079801300d200ec1208d251a4e34a4150837701a612848d641c7859609f41148d2d08ea052c6988fe11a560fdc1c383cf0ff2019c68e911f1a460a6418783110f02071c692910703e10c3e90292011da50b2e114867f002601a40008621059601340fb80330bb6187438390611a510b2e33f82290c42453c0f84293852a42220f8c14b1a623f8468f823f045234b423a8d2b07ee0e1c1e787f1211e03cc009803b1a46) (ReplayFast.packedGroup 6 0x1ad60fb804d00d20bd4171822f01860ab435a431f83ee0134034831f02c605a479082f502220b8c117816511aa03341568d1d02c10c7e0fb831f27963dfc0b78dfa9eff0c7c6dcd13324011ad64c183db273d0c7e0fb80db0d6a3dfc86f8db9085e08bc068831f210f01dc2544de780ce11d48434db983ee036c7bf90df216601a4026822f018637cc7068de70d6a0c7c211861b0c260f6c7a5817b068236e27bfcde703ee0134034907b20c23dfc1ed801311a93dfe00980e89bcf1ad406d831f00ee18642178d1b88fe12a248ac54d12291ad60fb842502e205d468d431f83ee0c7c216842502e205d435a8d1b85ea44cc97189828d6b07dc64c93930d750c7e06d81f7009a01a468d8423063e47046ec910d0d6a505c90046b59be649bc358863c863f036c68d8423094207dc02680691efe4aa4886867b1bce41ec830831f062e183c82a90a9026e44b435886b501d218743998f03010e1b742b7858ca25b18f4872c68b01d1379e0fb8f7f21be42cc11782ad1bcd437e3838f749bcf036c7bf92a91a36108c026910d03ee1284034863d01d208bc06685af1bce382c2dc8e089eff036c0fb804d1932480488f93cb0666485ca128d7f849e37646bf910c9a37036c0fb804d00d210bca2086bb220e42cc14f92a90c360f6c8868f751a36338c47a4f7b826a139a7bac2e321c93c869008f1582c644ca781c08b021a43e2706cfbb2941381e3718199899206626f9ccc3098649226dcce071be63824a6d8e0c8333131c019410d87365052050c3db014200ca06dc1f700d2004c06d92011a5e3f849c98c990d7653646e88f15024610aca6840db80d2107c00980db01d2184438381f722660bbc199810c81d31c1c0fb861d0bb643e206dc013083e01340fb8069045e0ab407494891a2e48fc06d40e99e0607dc11782ad1e2a066206dc1f7045e0ab478194bd20c23c5485980e920c23f8406d816f1e6d03a60268fe10d76107c21580691f7e442c14785ff0026066401983af01d1080619e837a81d30fc41008bfb01d1066620f8983019a01a47df842b024604646dc81311f1a0662781c1f7045e0ab477dd4bd28e137e61ab8fb081d33a347bf8e0908d6039c03181cb01d23c7c781912d21bd03a60e5806301ce3c5c7ba8efb01d252a2100ce790d4e1a7c79786a70d3e37e41008f209e2b107c0fb816329bd3a2e7f88d2f24011dee9298e4a81b73f8406d913320c2375206dc77b29de3f84745833301b53a2e7f090611d151dee89994ef0856107c7f081f7297a42cc1179061051e0ab470380fb0ef53be65c8864317311dee7038f151ed63dec77c8f770396039423a808109e61deaa77c41f03ee537e0b4905505ea08bc90082ad1305536e3518bfaa9a30ccc0bd543d85c61c1c8df85d1012e3d2a3c9d10702c61e4a7fbc5d3287a426a26dc4db1fed2fee5fd8c250a463042a66c599183953160f9829704a1530633b85e104aa1972a59c4c9023150fe7fa9358a427022490951e183ae329a835c0bb019e12aa7e2cfbd1f8a493a630cc6107d2203432f873119813d66a1f8ff48297052c03c4f4b80d2012ca804ee5832616942aa4e83898214626ffc6730d71373e36c86d70ad21cc432e4c618bbe111c3314a09809a32723d5cfa70d423ca23a6c0cd0176076c3d5874c81b7373c6ff8e831dca0bd437086db01b6361c8f08f591e9605da06dc1cb01f6318401f81a701b20474835878706d61dbc048809329ea096c504857d01b63f6277acef503793b9679b82f505ce0bec7728f5b837a07142c493e29e1f41541b04ee59eb63b94787905520c2090476454af87b6189a7adc0bd017641541b48f369e97459c0758085295e01a407d842b084a3d0c7a58047023a1e0c3f7878b19ea47947ae8f5b223a3cdaa57c19f049d47861278521028247828c0c4051e953bd68c0819c81b703ec06d803f023a1e1c3b7809104be3bd4a648f36821b1b8c17a810d1ec952a604082912111528e07a84aa9ae7020403e8d72a0fb46e483e9478a86319f4a1894191ba1380e27784f11c05526636d86df0c3d5256a4a8bed0ce22b22a4ac66f0cda2a92468c66f0cda234281bc595206d520e37a85950e7152063738667291909961329368a2df42948b793688da71f4441383470da63f2a811d0230aa51ef629787bca3ef091c86148238936208a7cfc59513e1164e1708fbd1bfa36bc42d886301f61f443f38fb9214a0dbc04082911f3e164c8fb547b890a1122a08c82f105a1f644409410a8eb464482b546f8582298aa18d4310be951b60ae8118966f2cdc3368b4c8ebf1c243af5453849a5372a1fd3c9238150f634a8d10a86336ec10d85fca847160c0c384b329064292839c06f086e24ca4f8c1870af227c228dcfe327b2146a3afc51b05571d7c15591fa9a0f030c9cb870920e6341aa0fc57f24f55046a039280a81307aca4d4edba9ca20cc37483a3092a14b46e685c9034e3b6a74cc1eb278939e673c8e750d423a6273cc6a70d3e39e228bc4c10a2d4f1e2bd952ca77b07ac9a650b9a172389228bc5170acd4ebe2c781410eb14eae2c79230a74b3de42118178a43f487c53145178982155465a85169f6b3ed411b82ad28e14e4636d851a86130c241b05379822245d26f8cdf10ad94dae3218bb0826b049409a803299871c14661479983921e62805c1df2015)))) (q (q (ReplayFast.packedGroup 6 0x235c31582191329226609e88af29e10c1e4998899060e326429d893c860f0c1c64c893c860f01bc03583072382466449a9468927337ec70449359bae18c44a448999132253c499893912a624d453e8c9d127924e699394671c0124d649989350afa12343768d1b127214bc80c858f0b3224f41838dcb084e375c6ec89490c56251268dc6ed1266346c80c858f0b3224f429983069a3714ac819893c9133253c4998c99127a4c9c4a986ed1132346c2468d83060e163c80c852f1272362609b91f09b0714ec4994d1b9266327629d806920e532662cc8e0114fa254a648c6f10de623fa4e6c35106a627f23aacfe50cb913763328d1a858b0b144e6902b05ce1b8464881371c3a0cf426e84e900b600cca058c9c89bb0b1464c813720561b8436d86df19223874398858709ba17d410f801d0ea935fe6bf8c350c8a2f226bfc6390c5e2f123aacd1b0892121406882590cb90b164e68c990a6e150481582e7192204dc70e821700660b1493887550e5e0cf482a8e1d26f20e0c483cfe902ed1d5619e81372056387410c8c990a821b6c4838754858b40ac09b8e1d043232642a086db120e0b14a278310858b04dc19e90551c3a40ac36d89cd130648041628d7f017602fc9a294e29aff04dc19e90551c3a40ac36d89071932150410c853722121d549bc81768eab1d5418842c5867a0b14157837a93071b7c36d86e10c464c4c4c149cd826e273264cc137067a415467e8971193133f603491e6993304dc70e902b0dc2139c02d833d05ce1b6c4838c91193200cc1d98cfd0621355e02d8c9c9a9b0d441a989f29a37196c33082a921c133f602d91a7043d32b63218b2c993346b446a83af1c193246172902a975f3ffc7164a4d876a14fc38b872d0e5e3aca275c58b09d5245636b86d90a7e39c23c9c6b70d721e4c94244698a8211a23c9c0bd01a2129c86c46b58bae07dc2fb461b809601e2217c69f0d4e3cba1fbc40908aa28921cdc2f700f10c461888643234a19345e143118622535c5e543118c7e4692101c5951855052e8ec81c481d3107c1c680e902964d549e483e91fbe0344067823725b214dc1b48f788297107c02780a100d23a6c1c683bf0c360f9c25c85370296049410180130065052e1df8edd0e62471c1e040e9809e107c03c838d083e013c03480b7017e4e5c1f483e70456184c3bd40a1809a07dc0508079029602f486e80e90e0e02dc03482e3012e43e2074c1f7009a02840a58079017a43741cd80e90f2505361fb8cfc81d30134050807900d207dc7f480f3017e03a405b814b017a437430882e30ef61c1c703839b259202ec90b86e31f823eec199842f0bfe03548b3948f02e23d2c7f7814d29aa4d1439683110bea443412d86b50c7a192ca668ea311eb3e1c1fe8f828d6b1fcc7d28f951f161a9c35a47f38b2a2eba3c9c04d00f244e486f4311862237da31ecf9507fa3e92217c0a1009a01e407480bd21ba18440fb842f0295157e18d815b1c0e4492217c5210e0e02dc03482e306661dec3718ff1085d03a60fb804d0142052c03c80bd21ba02dc03480e8885f3eec5d2439b809a02840fb8f1502950036656800d1f110c7e03e80831a99053604586e307363d2a06dc55f09064f62050c31f029a028406d816f0fe63a2c217878f26b910be10c94d8863f02840fb80db029a48040b7831f02824f2ca12812f223e32640268d7e829b02840fb804d00d2048c0a6842f01820334019920f07b64392217c04d192244340a6867b014207dc06d812f024601dc3f980690c7a00cc1ed842f09424c6487b824f051118f6050804d192244340b7814d234e0bbc061863d241e43243c9414d809a02840fb812300ee0c7c0a080691a361c1c11690df029a0d74009803301a60f6c8bb414d863e05040fb80db1a36437c116870705fa0134648910d01420bbc09781230bfe05bc3f98e8b00ee0fc403494bb11ea37cc68b80331c0e0e141ed91770cee10bc30e8f0301a643fc78681d7208e29346c5814d1d0239fc73e8d57122a38620a6c14d20ea068c3ca8d811b12360c3fc917e829b39147208e43298e401c0a64d8b9d0a362c0d18e46949b29347888e851b163d7c7a38f571e42039429787ec949b29343248a570b42293a526ca4d0b4229526d0c1871fd9346e02680a103ee036c09187f300ee01a411780c301a200cc1ed8d1a992302840fb80db02461fcc03b804d00d2324411780c300660f6c0fb822f2552034468dc4a9085d324606d81f7014201dc3f98c912882004ca1e4c91a55210bc68d91be86233c7c78d8f2d1e4a3ca471d844b06211fce0b880a08d6b053c3f890850eda20446488cbd1b4102860508db8875b1e343f583ac81431ad40fb80db01421234176907b063e050402680690fe608bc82f80c301a205d46f9842f0c36184c7038dd49edf0ae41608ace9ecf1b9c3748c0a9e43293c5118a1528de463a6eac5a927491fce35a907b063e050486f45b19f7613a2050c6b5066652f4a6e80a0855b190c5bf41218b020ea4a8b40a183ee1ad419980a1045e034484340a180d201340fb80db0d6a0ccc11780c31c1a0c7c0a08df3055a034482f90b3068205d4176907b085e1aec30d86130142381c7bb85b1024213c45fd87f31f511dee97f942c82431dec3c687b31baa03ec0908f669bf737ec27c84f11ed937ee7b784f31ef9) (ReplayFast.packedGroup 6 0x84037806d00d609a4a0980c711e60cdc8fd93ab1df9031ea098021067a3ef442d881712ba15ec6ed84d5095e4eac134806f00d6147c382863712cd02e600a80b9219614dc6c440b989da0054295826928ba48c200ac021067a253c00a853b0172523c8c4811b119e031c4cd86371331031e31b89ae8173031c010833d0c5a1cbc0648890802b008419e894f09fa18b42b880cb018e02e4037806b002a22d445d92071142163c45189111342230437491990b5a1bac382855913c2028c4c382270192031c0368369125a3cd41a98d6708a6425a451c021067a253c45a88bb114201bc03592070a5e008419e84fd114602e4036801523321b6c38290af1e9e028c4bb8d65011e22ba467c9a1133626e245ac021067a01b40348ecb048633ba112c22505f122a609e8def0dc253c2446c13d1bde1b84272462d80420cf445a888d1152031c06585af048601b473180df00de3b140358ded00d218b4a2c8ecd084e26e42398ec30c6e33aa45ac88d0042032c06380690b5e0cf46588cf10b7622d245dd443131922d644680cb018e16bc010806b00d222d419e8176916b223445481731dda24cc4dc893300da01a48cb93610c9245644da48a9804201ac03494d291430084036806b066e47ec4a9488d80420cf44a2483586a6508a40fc6770cb913f60358069127911a6035806902fd0de62c38f4886db060c9e1430782060c1a1b3c54908910c1e2a4818a844b1b84274414b9db2181c7b84145827a13aa011c6770e6500864a48333129209a40108023068225ca011c02100464fe413486430c6e25949d98966804709a401088f3060e0324063806f00da01ac034801500460514467871f043e18dc4b38c9b0c420d9c4af867f1f8e380c9784145804209a403680690e3e0864321896480432524010814b09fa0db437282f104320de4112814486f30c1c234897711ae19c41aa82b90afa3f621b6c02112920db41bc84fd829600844a482f1068213f44d085411f1a47c44dc89c901960324063806f00d616a42c883670b2f37ec70544fd804208943218994895b14ac256437980de01a42a088a086db0d044d0414b860e052c0108225114601b403481eb192508962a088fe8297017c40f802100de01b44d0812f05f218dc4858998828b19244ce405f8a82009681886e11bdd0086010805f056601b4034871e80430de409780c70172008400a8025014a052a012c14509fa1bcc297870f10b23f0c02f82b3099a086432180250a76429c4d5414580be0de440f857b060e0acc036806b00d204bc0bc82b919561c7c290883511ce0db410c84b113ae4a6c4c3402580de01b40348025002a1c7c21a82190789017e1bc819f09fa09a406580c9018e01b4035806900be04bc44684ed0dfa05e4290857b06ce16bc85390ab240616644cd8e3f19f621f40a280e71dae00e441082250b2d223640f84fd06f222a4183806f00d626e4903858f111a4652454c6f3060e04bc035806902f2148429d870f10c61f9c1b78307069e247c37985210e1e2164449cfc3214d165e03987610ec61ecc08e8009096e165c3fd488d869e24b241ac5450a7626e21bcc4fd00de01ac41a8379111a224c47d88bb115214ec8e08dd70c6222d247dc8fb0a42252406480b900da01ac034817905e20b6c38f48fb860e0d5c7de88630fce0dba449c379106a13f42938fbd10b6205c2bd919d073e4b2a446c835060e2234449489f8cca17da446c30703d62232449c2c111752236159806d00d232aa1bcc8351292032405c806d00d20b6c1bc82f10e3d0de61bc852122bd0de60378069111a10dc21a848d073e252403580690af605e408d84d90682205c8b58378911b1ba426683070a8a23044f3832322d6261c3348df8906b20d440f8987111a13f444f852f1125227e27e888d0a5e160c44f8fbd10b6205c037806922be453c21a489f860e148444983571361224e47d88b4911b20d427e889f126a224c44689b1860e1484916488d860e01b429781eb111924d640f8835130d227e41a889e91270c1c1ab889e906b0c1c449883491f701bc03686210cfe3f1241ac4cd09fa2524035806911f624d40bc811b05e20d0441a8c9113c214bc4d84c91a5ba4d6a41ac06f00d223049a38834926b0c1c29085450a7624d47de88591f8626c485388a893630c1c7de88630fce502249ac8c1136226e247dc5810dd213f44a4834111f6148429d81730c6e005405c80a30196031c037806d00d626e48b588c1044e37947328d551b6a13e445381a51cda114c70a85a90ac6399a47dc94906821334037806d00d601a40bc811b05e210d49ad93e9073e470441a89b922d6148c446c2271cd520d629791632465207e1a0894889fb0c1c41a84ed192214842a28541122223ec76986f10af612c4446885b10b2218440b881f106e46740238599126a13f4a1a84b703ca4522648c06b00d205e408d888d11f623fe034806b026e05e2446c8351292148c4ee881d10c2342c6484835860e09a4035806911fe519429d858f02f2380408d8911026e23ec2bd852f106a50d4097888c99230d0448845e78bce3e6a4a9c06f00d614eca13494f8a8204dc67e4949a6ca2522449c357069e224a4a4c06d00d247b4760824319c9251603580690a7605fa49ec12f02ed24d664892ac926701bc0358069192a13e467448af9332)) (q (ReplayFast.packedGroup 6 0xd5ca72425193564a9a0f9c4c3133906161888149178a2bbc59986e7030a094451983530afe07cc1308bbf1a6a36e454b866f10d109861a994330b2a061c369887a83e70c440a48bc515de2ccc0c2825114662eb417081f3177e15fc1a986e70df2098454b85eb239621a484b8bb72132163c26090a526962e8c0c188910bd909863738ba30cda544433f944e84a30c440c28149178a2bbc599874104a22eb42c58d9684a30b840f98bbf0b12365a0f9c6e70df250cc2ca84b310f6452c41385cd247218b45e4418582922ccc5e28b6303e628cc1a786e7030a507a0f9c14916c62ccc5e286e715de09445d68185027a162c5b18b33069e2bbc0f98d371b6216d40df8dbb20850946373857b030a07ce1a786f91b6a472c4349097177e2edc84c858f1ba106163368ba28293094416282611412052414b8cad2a322e942bf82e10a421bcc372852f030a1f2443d8303060218ac8218737028208840f98ba889eb0d4c7cf41f38b1e19fc7fa9513202e4b320c2d48d0cda2e6a0a4c2610de6094450483110d32389442d88590fa23f0c3e385e5195a0b8462583531f8e36bc180858f214a53b40a081850bce15fc0f9847703a61bcc3728dd5298a1efc3dc85cd20fe214427a81488bcf1f441a994ed049a42940c1867f1ace429c5d884c129ba373c630851e8bcb389442d8a2d14163f1c33f944f144e35344f985e7251509861288a0915d20b145008ae30b061bb456892cf15cd094650486d504a21794515852115b20b8443c8b5d142e3ebc2bf826090f3190c51681eb10f12b6636a86e5165a2c745058b29283d28ae36a8e252462375c42d885910c61f446dc87e7214a28ac0c38e9916b521e63e78db11acd179636a86e515d2280456c8ae1283d094612883058c86546214bc52f144d0986130866d16a90986372862b1aaa2d7a128ca090daa3354379870f10b6216443187d10f8e1f9c6eb82e1214a53b46d783050602073c0f9829704c2094474c8d8684a31bcc387885b0dca4f1c5ab928b0bca094443c92529baf1b5458e922d1415098671288630fce48c47e3847710b62e9c5168b5d29ca37f41b7826103ce41c2594c66d165133565748ad114022b8c376858315cf2b841244a0999aa0b141888cd515ce1484097833d1c3a469c504818095cf0c4466a8ae7195a0b846d78141025e0cf470e91a7141205da573ccd515ce0c426eac35125152b9e9dd8741246216545738589025e4c0470e91cf038a0b948224dcb888e196a66accd50c8629f49584cd59b96067c656864319a937462c491610aa933565d38cd516ba48946c3c2e11f7a312c6c38fc49b972ba45688dcb14fa40cc5724dcb95b20d3c9dd8f3f15c319b45704dbb830621ec3e890a49b733f0c84c90430b1e369c8524db58b2a468a6d8d2a30f9e163c6d3c1831c1d34de5df90330ae634da6d1c1a12149362e0c3857922ad3626a5e93f69b0f37f442d886308ee36bc3e887e7214a53b41b7829901ca1d226c1c20b1b03046c70e4d67a4d22ee26aac6f91072425c3e4887b0b1e0c0418187370442050433f943e9a6f2efc9338bb69a571a4c34a80d28b6352fc2d84d1b80b622d268bc1871b61342e19988a29a0f18dc5e04ccd916a1392643c1371999228e09b9054844b13a411284bf097a085c10880328dab321c36a8b1c815302a44518b9c99fb33f4683844f08963602683cf4108aa361267ecd871ea611447a14cfb85223ada678c01b04b133a610888b499ab2cb41a78b5c99a703b416d4cc58a562eca176c2ed1aad32ae0eb81be8abf03b40534015802a157a2d8c0150b61327600a9212993700547034199802a06623bdc0150ef5326600a8f02992b00547bd4c93802a37ca162c0150589324600a904a826b005409a4c77802a50c2545c0151a0d279e00a90f493c3005491049d7802a43e230bc0150c2d272600a8c769373005469549b5802a33124d8c01519a526be00a8cd4935700546d349a1802a345a4cec0152685266e00a9324933300549d44995802a34da3bcc0150ef1263600a908083e300540f84987802a3d924bbc0152911001600a800492e700549db4967802a36ea494c0151251259600a910092bf0054a4b48d5802a23524aec0152745254e00a93e0929f0054a014949802a4e9a4a2c015206924f600a9380926b00549cf4933802a4e2a496c0152711247e00a9396922300549a248ff802a443a47dc0151ba123ce00a8f84858f005416348e7802a447246bc0152299233e00a901c918300547fd486d802a21b245dc0151fad034e00a80d28067005401948b5802a3eea457c0151f7d228e33686671741228637885271b45224621d856e8dab0d3c1a98a168bd719bc54545e78b06160451245e58de212c417085e70bca17ac36a4801a42e28b2316c43b25f1167e126865c8ab3414c98a92fa89fb00b498d40a98cd219b45e140518152270402884e8895f02a44e0805301c111a69fa82d981da0b62229c13709d109a600a8199292600ca065c6e3019300542cf40c78a6e3e3205cc24d07dd01be40084428043005409c93a0802b008400a833f002a11a42a2802120520054a2f8e0080db086433e890280d719b4a1c40698dc24e4200ac01524ba02e400a802100d601a403684ed2886151c769895d10b615ec258881709aa046c19e817c80db005486580b9002a) (q (ReplayFast.packedGroup 6 0x2f1a4a7c01306fb130c68f4229825619d409585d10e0e004c8e385f505c63eac261401586fa04ac11480148eaf447c3ab48c180262302114c67900260ccc4a7821d042a08a46ec83b111a9253e19985f705ee08a2460c8fb12ce17d2430c3b525850f9634691728453004c114815312cd0df609580150cf244a41d892dd0026130a185c41f014246120bec10b02f9005600a812b1fce19e41be830b285221844a788c10dda0f924a7c4b925224f2482648618dda148429b83e58e1e1934430940f106e18dc5d983e5145d2306326863719890c2e199830a8adf49f4144430b8256004c2b781530616259c10e82f6861704ac33c870d002a3b8c185856f258e3aa479c456f8e1a04ac00a8679061608a46ec85f7282e05fc7f48fe10d7619fc4a7430b8cf2151c171830a86fb00540958fe706fa0b140a98679066e1d040098ee31a4a259c754837e86fb0b141be42298dbe08a21bec679066e3e743a080131dc63494a45948f024608544b3837d1f460c94399835d0b1a06542b78a2b272a23024d7c2c50a8d266e00985fd0bee0eec4b342298dae08a24cac8bb0baa25124a7c70d174a3f1a348c1231175130e10a89d684530cac114832887cb1664a1a437da7964e4c883837c865f175c09a43178baa3d62185d3cd0d6a4162114c6b527950056386812b0cf24aa496e822900b61744383801307ca016c2e8870700264b641df8ee30a8e0e348c280a11e0e3fbc00a830b02f908a6383812b0ba24aa496e805b0cf2004c0ad8229285212e429b8e93129e247c87981df062d08a60ad870d025608a495492dd00b619e41df8ee3265e0f8c116910b26f65084690431782b61c1c75c89af065d08a695492dd00b617443838679002608a418b83e5a8524b0411584c2862f4aa496e805b0cf2004c7719013132908a695492dd00b61c1c33c8013066e266c11580a1045250a4a97803284534b7419b870700264aa402d899b0ba20f943a08679077e3b8c1f18efd062e367c69682d11fde08a218bd0e70d2216b418b915a95c30d541ab89f894e32a141a88b2491ff15ec2be8bd28c6315047c686311be909261d7893c8257485c09586190492190c47f870902b614ec5388637171e29645a594751d3123fe32188ff1da6218c3f38637171e296474c8b4a94e3163c2ca8e8313df18dc61349118c6e52e2443c637171d0c164f7830506a60d6453843778062007410f4249866e0ddc124888706ba1a3457048ff8c6e306a1bbc249289e2b9c1ae80130256186447f87410d6e1aec1bb88cf1a4a522c10f8031291e046ca5a87310cca04bc162941712220f1c1e28643163a18dc60d89cf180d2c76376812b0c321b9458e90970b1e15ac2b4848123f6058c2194b1d8dda1b943219261212d2b9e12488878e82221a56cc63717d1244632192a08c3b130468246198c861934683437d8e820df435c412b8c32092409583370026187423f86b12616244230ec12b0492513c19b86190c3a0d7456c8621296a522a571c17b02fe012c92b4ad9802611ec488461d849204aca2787070c391a4625380f506f51866124812b066e2b641ae8ae10d2234b4692948b221a1862570c7410026233c1c14ad98e0e04ac1248d2d0c3b0b8c198948b296a0c9a2b6c4bb0b0e37c4084856c87cb1a441f2861c95a353743458caf289e3f42515c0bb2621283e339868b0d6d23fe1ae835b144d04ae685812a89cf139c27485330b0e169a3c9c38719d118461ab8a0e8bb712ec37144c3916a25ca095c12b0bb623fc308812b0bb623fc26186188c231e4c261822b0e0e184430e479384560f6c3c94a278942128c0694a0ba89621ea4f8d105064d23fe297864317ed176e38383e102b627c2095c2e3025604dc862431b941223fa095c12b0bb619fc18d8fc68bb70b8c383861904561e4c2ed80970c391e4e00989d68c330b8c38380130c42187c04b85dd13ad184600985db13ad0e8667f8178863719343218bb10a4e2e9a182c35713dd04ae09584c31a3a004c68c822b13ad057e01081c48257004c2908305063612e417183a102be32342c38f8d22b6282409589a0874312e438383a10a290c6e18285210492347400982e30636184409589a1239200ca308c4b90782139a18dc4b9070e2824398872f0f25057e30c86112216057c18d915b21412826a7984e4860b1c34326830494031a441ef862093e7077c06949f18a76330c92891c1098218748fa8d20833704240cd42a389160a8c06942498c860922448c599225d21e63388fce8f730d4c4f846a58572430a34dc5791b4118c61d781348c5b160c2ba8a508bd708ac9ea4249a42e092224ec5990dca12722f3c57d0af62f42261c67f1f8d1276a4288390d4a1a6c24e425186ba034a124c24904a24a8416286e5098617ac2f38a13143e18b44fc45e785c6179a2f5c6310dca2e3c562862d23d1179e38385d912621b8c25d85e689871b945a68b9114b62b1c74c87df21462faa128c25104921c343a1867705c630cc26191b70bb224c42f342498bd61924a948b4d14b6302456386ed0a5e092436ac67117d517ae2f5825180260b8ca458d25291e30cc26182110e0e17641288c9b0bcd18b633582bd2a0d18ae53e8a488bd7130c3248b4d172230240f5852f2171179e3248b4d183a345c61445e585c644cc199886d05e5130e3248a5a852f) (ReplayFast.packedGroup 6 0x4cc19e87410ce6469c1c1837f05a20fdc30a868d0d621a2c1f6902711d6022c1e187790f1e007c1ae818491d7338464285e1043d185677380891f3203249f743f780da1d0419e837f070642441688ed905de048c0998d97002e0ce44928def11e21b5c475892d0d6218543bc81d7204e33841e18ed719ce32c46508c8119da068c1fb492d8ce61adca0e865a8fe73e64773406d80da1fcc8fe83108fe701b476e47559d8a0ffc76446158c2a40ea0e3c1c70cb90aa63f98f5e84030aa412c406d867a3bf43aa8181125a05fc1778eed070608041bd872d06420c4446f806d1dc63aca776c755204e3bb41884efd8eaa151a776c5d30cea3e8c6424ee78cba197c04580c892d3007c0c24755867e24944bf83390dae1cfc19f89691dce0b5c72890270cee1d52773c33f0e7e0e0a681cf87082e340a76ec33f2a66249276cc7411d0b0cf4742837e8c2b4afc30a80969daf090c7628e631bda3b3476484f900053ae68b48e9a9d67015c0fe86e31922175410f48f1a2ea23c2131ce9d1aca098c75b4ead867a39fa6f9c3531be53aa619e8a449d3f0cf4a4782e3296a059c1954defa166418488b4201867a08042a38dee9d373164749c2fb00963a2e03c80bd017603c41b482009bc7025c8018de2878725dc1c78215078539fe39f91691cfd3a1617a831902ed3a0e01c803700013a0602c805b05f539fe836817105f522be36e86d9115d291652284170812339a73ecc1f0b4230aa736d1b51cda47146764cef99de3d12738c49517e539b68d083f319cd39460688fd28dfb1bf48e54cef99de0fe47a649cf8962273c7284a4599da10447a142d787060b5c1bf462d8a5e14c45d545798c5a2ffc2bc8a44978f3d544d0897293ff4d4c5e349b1936227fa1b6c36d037d22fe0448085117d39ae8b38cc89ccf14bc91643c7994e0f1a6bfc2191afd31de1138c26938b2714163950901a52f3663b8fe6870f04dc1c34b358a562f324dcc57d1669227610c889d23160bcc1d883b91269185e10889b8870f185c44e8219070e3c64a0583bb12692c8659083511501355e44c8d569ccb0934a764e45926a0bca55cc2b91571390615d8a809133226489583b3129138ee1d989349aaf4e1409e8d57113135fe44e867d0bee1b7c4aece9f12b927b644e860d18ed26c61ab835513d911062b98a36870f3ab44d884410dbe0e1a499c34f22dd186630c8d7e8007037c001488d92660b7689582dc8c6344ac44644db86be18c21c8c39109b50c7e03f831e9c331b947b3431986324de21f5c6f707d517b62c285ec9c2b122c30749e78982279a699c4c11a6508fe0e6823e951b0b8ca434a6594ca4e6a22ec67108b9185e44e8616936322744d8496591be25924a4c949027129962988a8c948314bc2958a408c2347bc3088e1493ff27fc1ac8a649c2b47bc5904933a25624ca313c7050dbe189c49a4e0d9f56382e02c83c48c4f0f8c31347ab867a01b2095c649025510be21787aa9c13190c5a64131916a04c2509ce0914260d6453b4e0986a20d4c4fc4e0795560d645224e019c02284c1ab8b249c030d3c1a98a1e9b77162c6dd4dfb992e4b8c9734df79c9e150409b87311dcd33a62c7928c85bb04f445494f1043a33a213fc27f05b937ce25a85a122f537c6299913a9bdf05fc49691749bcb004c5f54d27843a349a5f5c98307b624d252fc64914bd2f265f585851791297e31b8a5e9b170d4c6c54ddb802a190c5894c098c86149e604852718391bc637886f3160524b60c0810702fd138e2c5813d044a0edc1d7892d042222d42714dd7826e0be26eac6e10db645b4a4c44e38a8213942a084e302691bbe48886ee9a0f0cf48d34bf782460be25dfc4a305a2446a538cbbf14e12bf62978bf68ddf00546af86cb0de61bbc57e8d0725362c423d8c5950f61374636f82e505ce373e47d8dd89b7704f499c4daf8c8618dc5a54bd594b20d645624ae195c22f5450f48878c86221a6d0cda113f60d545104da186ae0d6454349118c861c3448843c7878e0bd26c3c3b7075e24d2578c57d0af62bc26b3c74d06fe077c28f413985e60bec09c89348043008417c4d55804224d417a4d4d83be076c28e45838e1a190c2c190110b0a29122c1c5830b0228e269bc13728c134a637286ed212522be97788ae9a3b0cf43a083829a2f04cc49a46cf8d9e17ba683c0150c862bd264bc705192d34164c1815513390c5e0aa83168adf15bc1434ce9842a22d2446c58b027a502c44684e5097e22ea66acba10b0a28c2662c01502931c340a44a3d90d23f0c82185b91f6115de6628a3d0aee2952662c5850af22f92200c40119e5007e00f91b2995b461c8c08cec991b03bc93e4c61826a1d425f5ca510aee28e25eac35915092f262bc8be0978f2bec2bb8af0977f0d3c1aa8a76974f268430f4b5b8e1a2ca63268148963b004c4c183e312692b9e88f8b1c954308ac193499580a6015c0e2449d8afe1272450c66b0cd22a82197c57b0afa2f52114c67d26fd04ae31b8aca802b00541148ae70256004c45083b5065e085410e88b529410cbe00985f91a52175419748a1845200545948d1f0c9218dc60683330dda18dc324812b132a3084450859910fa1ce24cac2e300261c24195815d13292ca60958229223e347c0fb939328e12c76118829f050d026605e809895cf193438690650c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x275612689d49c77361ca504e1183d61f3a6f7cabb011e2f7a6e7c2151acd373652e81eb1725372e18289fd283e2a226b3c9671b9d355615d88789a3b148c5ef49e3948e148c52747f393c61fca650cca1154a19a45674907838a241c0df4cb99972288c1a98b26958f2b1c2fd4d1b948e27745274d1594c216145f84d038dce4002680cc1f13ba302a036c06d17e5339e6118523181d33065588bd7011e291a346c2550d1932e61ab834f142932b624c8cb89957197432f85df08913286338866b17e52e9e0858032963b189c1ae4ad1876604d2563cfab23e52a8e3bc865c953f4964a10856886d33b9c04480c91b9600ca1afc35f1f1a0da409a4a738916426a483c055120d299e336872a93eb1a2c435c5d925bd14262848a890a1221aa4e6d3c5269a1f7c33f87d123a251c24e4c5891ed126be1a788390e561f7c3ec92789207160494d474d92061d324c7c671147125c64c6865e92d3064c2b442c98bc20b224a4c3bb1c7524961b08f3089d30f1c27442c981920b240448ee6812f025c80193168c7b0ef431e8f30920f071405280bb06c5240e1a88355164d23d606892628e9b29e41a78a888c9f18143018ed08a0314043a68c36899f21546e68f9b107a133a164c0c90caa193c06182c8919f1be439b91eb10f922d6a8c85312a3521ae1ab89fc829b3e040a688f487af0e541eb909a8e9b199c3368bf28d1b549c143463d8c7a1a3460546d58cde19b44fa8a7314ce098454e468d87460e9c5f6463d874a0e9c5eb456f89362b422b6c54309ca1cbc38d450986b20d5451145018cd2199c5f643c78dba21ac45a43c38b32308a1c0cf7719f20ffc7b6437b8ce64acc32d4369888e15b2176c98f134a148c4de42cb84b2071a164c5df1dce400c34b428587b210d213fc445198101b61d48c10809b013433586690cce2a7a026c04d0daa2b1a026c66d0cde2a8a00fc33d003e01b4026948b020b028468c404d803e04140268e8a820b3a4c00fc01f242e041200fc105067a09fc8d3801f04324df200fc06d2052041419e806d058a04bc65081770a16129400f41398272084410b8d5484ff1134082833d050a252400e802f04fe0dec1c1872f025e0e0465582c884ff1134082833d050a252400e812f26fa05dc13f8ef4850b0a14082833d00da04bc9be817706f60e0c187815900a60b261b480bd01490a16082930107860a141bb844d020a0cf43a082ef126a014c1648e5106fd0b263a088cf05960dfa142c10526020f0c036828520520612142c28505de0bb436d82c9078d0f8e1a8909f277d0f1e19e892512d10f0e9ef810486bb26a44bc42d1939a395450a42c9878e26ba142d2bb29450416082948b00da505c036810505c63494a47948b2666346409181f7002600ca082c06d2052041419e835d050a0bd44b882c919de1a349b842c985a24dc2142c28506ba041416282c900ae048c30c821925763f941f183c31c590f8e3c7861885930cf4164435d867a0d7417a898303020f1e19e806d0a1605da1aec285020a01b41ae85d1078e015c1778215043244f40f943c786ba0b1419e806d05e64b8414f943686bb0b140c283bd020a129475442c985e631ec17290b6850b0cf414282fb06ba0cf414282f505f60b14082806d0592087458e42c9894a0ef431e4285820a0a1419e82c906bb48049b042d1894a32b2164c33d06224bb44814285867a01b40918133050a0bbc1648089016e1134976856e859326840f981f726c10a1609982f305ca0b2446a8089010a0a1422642c985e601b414fc3e3130504160369029067a01b468e82cd053e522c69282e30e120b2408282d10e12522ca528f9d13923a7a168c029043e4aa454642c98e120b8c25c915d03fa174c10f429f8e820cf41bf829f019e374c68e429f9a3a0b3422682d105920cf4069874d053e241c17d429f867a1ea41ae8d1d05920b44166844d01a60b141e3874100da077c0eb8ce72a6e163432086ab030a0ef44d785090a0204cc091829f174e1862673d4f7072a339c80494c886bb347416482d1059a113406982c5078e1d0419e806d0f52077c0eb835d2a6e1634320801f830a0ef400f435d867a01b43a082cd0592113416880d329ee359c36d82f300ae048c1e1801f06b933be7408e1099cf537440643c79a3a0b4419e806d21ce339c253939508f20b142c683c72a6d33b678c82190dbe53e214fc29f22d9339e8ac84a499c30d64658c08f276132061c69008935f320420c840d082634024bcc5d903e748dc0f98032926303ec4bc48f18bb224c2036c8f1067a39fc03689af025e0cf4478948f05f60bd47f482e706f645d40bd4381861e3d6c1c048f180da32c439f88f0996326bc650806c925b24b41de888b1e3a04f40128d1b09c9328619e90208a4b0e9c2924c819a0610242088d1495a32f2c24c8ba2925b162c1de48f1825e3a12036c2c500d923ae34592f91b1253723aac20f10f11a362528a4480df01bc3c046638eaa3322323d091070518f652281848c2b423467743f79ffe4afc33142a9855218143038f5085533b143018ece80db01b41548741067a3ae2154c06d067a3a6c756833d22d20134884872f016e03cc5158547174a0c443c7821511aa00bc1c68269055218f4991864727190d769f2818480db01b41ae90af1dba47f436d8ad10c310d760368ed90246) (ReplayFast.packedGroup 6 0x7ac1ab91211bfa1654297853117c22f4469b8b9c8167005432191fd09964a8409280b30dca45c441c852115fa216c43d813706be410c7c69260899705748fe86431c01049668f812482df10ec1268660824b02cc092816f02ba0d848fe86430de21c9c09f84cb0e1e148457e8137113e3e343ee92612469132e39388630fce227a22fc9d529b90d7e7698b02827f29f4581412582ba47f432180b314fa2dfa059c7cd024a347c32191fd02de4a840ae91fd0c8619dc70088d9056602cc143824f297a1c7a092c5fb190e47f432187cd0e4e05742fd813f06c2117c44f87dd1f861f843e5885d0fbe1f4437681250996389439b85210cfe53041af8dcb1b5e4294a2881870c0a309a22fc64d0c6e28b422f8a588bf7347c33887270e1a1f34321815d23fa17ec1b0889f0fc21f7442e8fc31c4a1bb444388b512221cdc36e92e8913f0dbc15980b3048e092c1278cbe910f1c343f087dd10ba3f0c71290570a4222d467489108bf71c9c32191fd155617ec9168a6a82df004c0b7413f8e1a238409f41258c8647f456a84f5024a2c22346c9f51221049633b85370972161c7c68df51a662824092868d12a51f3668f815d23fa190c3868637171e17643b8c649172227d426e44d78752135a174c4bb05d2136a3aac5d912e511de1268fb683cf52f4a8741e18dca37e47ec81e103ce34a484a829508ee387a377c6dd0ad11b5633980cd054e2a8a30bc2bb0ea917ee4c789f88bf30f8448544418afa110200dc01b0c2d160e33a85828baf2454526449d8dee12722d9c5811db5048637481208b270d3c2c944538e5216ca18bc5d1062d09a622982688b0703447fb456b8dee480a27ec1c90ee105760ae91fd0e1a522c19e84fd234e536227ec01f1c3a42bc0998de489973f0c3938669166e2c4c6dc8b13286630a20aed48b02b9117e1f0898311e1114e043808b0ad50576226870d1c3a04bc09f403b82ba00ea02ec09f00b910e633f946287cb19c45f243df897214dc64a437b8ba619d433083e528e10da606887cc868f162c09d81c48647056c0bd4305a0662ed217cc38f1c590b9e2c2845e85cb07ac5aa42399d563b0411c8f0a85a3055438541959a560da2010c6df0baa175c010416f8e1a04fe09f91fd02de007c32186370c92284c168819505ca0b14a9442e5803e1b948b882c5297227d44358b1314b619fca884195832a0132168cdaf13ea2d320b7c16f0c9a190c0a48bc91a6e54a20b7c2d10dda0c14372816f10d219347e181490e6e19fc43586ee85a30134326864305a105be18286e502de1cac434864d0c8618dc3f38fc30292415c2c78df1110e4f4c562416f809a05bc32682d18c6e05240cac9f5158a05ce3388be882df04dc06386d4827f06540b982e7027e05bc1688e19292a0c8c437881d05f21cac3ae801f269e0b9436f86db05be387408d8eb31a02346c1a393692a22425c18083c30cfe0884a574347960e2be41ea8afe85f30c8c5a78b3d16862ce41d484b11b02135a173c2c502e6065409f82df254a52549a782d105ce1b9c58a8b4f1726349c6e68db085cf1cac84b8e8b0fb2163c9c68da7068d05ce09f82e705ca1b7c0b9801f11f617e20b9c19505f204fc36f889f06c21b7c19181730cf217ec4e083df269e0b7c1bd43df8dd23304621437b85a21cac84987d90cfe51c412683451d1505ce1b082d1095e05ca11dcdc1191608ec6de42f9827e1b7c37089490bf61cc422941958872065470e8133027e0b94759801f23fa1b7c6f294d90e820dec6cb84470b19065609f91fd0872132c37086db0dbe0be418284dd13060f6c1ef85830dda1b9417386df0dc2425c849858f0cfe52646ea94bd019a19747d681950e6215a226ec8eb0621132e37086db0dbe0be41828a350ddd0be626584dd009a0be4a6e44cb91a218dc56c8671158910e68fe813f16521b8471d42f9a97a0c320b9c2d51d0a328462e8fd91af62a242658b6e827f2fdc6eb813f215e47f40b7c32305a213f209fcdd705f204fc09989a123fa160c857813323fa3024a6e94bd25f21a2c3398e0d1b960bcc1b4844702e605bc9a08e0b08724a1438f4e0d91d63026182804d0dda357c3248c089b971a2ca6e92f9297a2b1e7f1862089fb13f470845dba8e238b412c80d122e5132e0478a22827f0be438584cb027e47f409980cb098e176a27ec323292a0c1470c84fc8bb70bcc3858e0d02e605bc88a8618827f04fc06485da89fb372c15c8eb88997375c27e82f90e16536409984ca89fb0be43858137158d132e06486e3099613f435f837a9dc702ec9834ac78cea174c5634edd8656059c8994aab8a5e2aaa76cc96719353b5e29b8ee89da30d5ca0f4eb99c323f647084e859ede2e647b78e8484db0d54136933727a53ace0918133006509be15d826e9d5b16240c883d09d5344ac09e8225076e0ebc30b8032953315f42bd8a989d3f18fc61848a9814a43b44544e9ba60204bc19e8e1d05ce0e0c1bf87b71eb5271633d89c49153014c4544c078c6e301a3e7c34f0f9d3a4e374895a9d1732e4593941f14293a1615d8a88968f089c5a34e818cd2199c5b54e7f857249da708cb7b17262dbc5c284b10a464a6a693ca5d162a30ac16281871c222e4a5f5cab10a462aea2fecd2717d508a6166867b003e08648eb82291ab617f2119c233240253f272ad2731815)) (q (ReplayFast.packedGroup 6 0x14c5d98635176a4ca408644a380a62ecc1a0810d8c6e2eda029c053176204345db850f07231bfc654410da6d6014e4b08053021a0b8c38385d1066a316438c8215043a3c1c3968c9b0bea0e4497d405389862ed49d984a3151e0aec57280530cfe0d5433586f929ce46542dd884689871a2c02943f78e7a1ae2029c053003e2d642618a8f07ee06bc5d8866f041e09b412694dd0a1d0fde5db85d90c9223ac5da405380a6043600a8bb680a70b8c38385d90dc6007c4b08335265204345da8a8f15720b5433581af1762083c75283f700a6087a0d7cbaf2489014e62d801f16b2015c7e680531b8e28a46bc8b2b035e541a1fbc5d9006246ec0fc83f6821b0cd42ec870720aa5304086908f00ae2e9a287c63f1769130e33b85d92a1e362468844a3803e2d6221bc6e120710b4e1ff84a285a32cdc5c882bb150909de15c8ac08327022c33c80db073a064c224878f23fa034405f80cf090a0dec50586bb04ee1d0416941938cf2036c16886bb0ca617dc34587570cf2036c16886bb0ca617dc6ec805b073a1a2c6cf873d0116064c26184370976383c10a8999117604d43858513285510de26181930cf20e7406d82d10d76194c242868f0d16022c33c85f71bb2016c1df8d9f0e7a1cbc4da8999117615a43858ee50a0a143c4948077086d130e33c80db05a21aec32985f701160e74261419381b60b4435d8679073a194c2fb81930116130a0c9c0db05a2367c397873d03263f9c35d8679073a1a2c32985f71bb21594152870b1f4632cc29b85168327036c16886bb0cf20e74329808b0d56064c3bc807715151aae33c88bb0bed156e53c86711671128e741807285a347f481382d10aba1aaca38431b8b32463a168c6790ba617dc2e982d0862729044f142d181b60c4c3578679073a283c8db8fa30d56156c6ec805b01160c6c01689991ba20b4418aceb328550b4608382f5062a0d04168431b811622ea189c6790ba64fc206dc78f071e022c1be80da82a334745eb40db811611e42e991fd0f1e45cc1c7805b01b626d44cc40db8626128c2e9878f23fa11e48b980db0db20c6c10a841b23561b64213847922e6022c4bb86ad0ad21cbc3608a2702a21474a15870b05e221ca356c193021e289c28e86c10e7a1c2a18dd0b303ee3ed44bb8db729ba1cbc4b49318862719e43c791fd08f245cc06d85d319ae2ee425384bb1c1e03cc152831b03ee25dc084810f241e0c4c0bb431b8cf211e43c791730ba6335c2c3831b0d5a51c218dc31b0cf21e3c045838f2496275a18dc6790f1e0e3c23c85d323fa45cc66b84bb01b6383c15290092356161c483870b0a86085418d4907a3fa085433c85d30f1e11e48b98cd7071e161c0458c60854b1b8c0fe811512ed036e3c791fd00b6022c1c785d3120e4ffc06d82a50a0a2662152c4790f1e45cc33c85d3054a335c7c6878f0cf2174c1528cd712c61ab43c7808b0ba619e432e924b15a10a9648389650f1e174c04586790852128c5138aa3054a2a2a483c78f12c6241c356c6ad0c812a2e545824b04863af2545ccdd0482332a483c0cd23fa174c33c865d04324092273c067010611b484443db83d62a12124c355253904ee1ed8982825312ec09d8249006609a420e812909cd13ae2c58f8d269213ac25f890690af34c43838dca8943128450546d190ae3e640298057061e1b424afc6430bcd215e4af8857011207e43c788fb27723ab47ee495f83f2409c54586ba90af1b443978fe7132a3e62368c1f904b2409c3478dfe89f71b4427d48218dce15f44ea8d030e5621ec36887d909f711dc36443cb990a160c81242cd8cf60b34144933b191a338a1d6c4b10dea15ec2cc8523252e257c9a8887b10fa220440b8821106e277427d85c5008e215c1e583ac997f1ba494a4c958a864c8436c871c98ff0fcc7b944738f161fbc27c847318fe4792645c03d00e6038c06f8e68990f03346434aaf955e0b0415d8a7e955f2abc15c8b788b2f380c2cb4c8781760b6a621c2530515302667983fb19ed2ae655c8e41170509b615c826c97ef034487842258b1608925e8c6bf08912ee605e915295730b0455c4b9d88fe1a5a4f5cec508e63b324b5c96b13d500ee82a8057042a00ec4a24b4d9c4243241444b378572412259acba3165328cc54b8ad9857221e256ac21918b12aae24185ac876b0ed49eb403b8dba1754384891f007600ca4c7c709131d2a2e32a865723191d5e0fb875694e717d42fb805b0ef529ae2ca8bb8949b007c69288e11f3928e633b8447113e09a2509d2ed0511282e33987790d6d2756373920a938316543e681872821208e2a2801e86570b8c1958f74899f1b9c26746678cce208a4c7c2eb285d04ee09d83b729e125ce2be8bf0922b1b9c333891492bf282c94b49158df61a0448a49498dee166480f49158b324baa2b7c56f1ce22f2a478c52f166911062bf844091c3056c6618c93045647ea46cc25504d10d1e04f8346821b19dc0868d109097043497c432b90960caa3afd50f0cc21a4c9ec43d995160f643af42498492257a468c5d911d522d62ec8d2b25bd227e539865a910f1d0474d42698b124d8c134437fa0de0dfa1ebc3db07ad1f360c38e4c83cf079c9ac471fa15e345c70e45fb8d1653743a086730997409c35c435f8d16513a092d1fd02ba190c0598b6b1472049400a8af4824b) (q (ReplayFast.packedGroup 6 0x86c2b893db12bd086e9f58a350e7e3a6a109c33f12fd03860708a990ae2084c39f919f0bce54c41bd40e181c22a64109d3eb146a190c6bf85e681c32a6496b825d065e0dec2f3867d01c244a431a88fe81c30384578837b0bce50642b88c4f065e084c47d864b25a9084e51a872926c6163c1e140e186f6179c2b88a35189e0b8c3819419233e166c0c882131db2027c0708059061d084e109821b1db1166e38191fd042636b42e98c9a87df15ec4dc43c3a6ce4fea1bdc63f065d0b3633b828d2206027c46c425d953215c4a9842258dfe1c5a0fac37b0f1d00865a882cd172e2794112820b03ea298412e8acd041e30d44468021181e4fa43748c390c2e256a12ec22504160b345cb834f04ba30d437386d907861f7c43d90c320b60acc61c94a70cf6447c4b990a7135e308c68c8b188787097461a86d90dce0b345cb834f12e620e212ec1f51afe29820fac19f1a2a0f0c3ef83ef159a07d461c825d290230d21f7c3c30fba3f0c3ef87c1033e34545f88225059a2e5c1a7820f057219c40478c35291a09c4361824d07a70fbc39b41f587861f747e18225041607d42c78d1f256d0f0e1668e99172d08961668b97069e089453083c3159a1a9415c87df0f8232c45f843c3844a29841668b97069e27941e9867b03d63a6425187df0fba308c3e88fc30bde30bc0fa858f0b46169495b8739058e1b341a2824d282e0a1a0fac2cd172e096c34c81f503060d3c74c87df0bde30bc0f584a3184615543978bf1078627541b08c3505c6174c8ad41f59d321f747e187df0fa24a046d286cd03ea4ef439c859b0f7d17be2ca81870da50f4e1128a61059a2e5c1a78c3920b61f7c12e8c351a2a520212ec2cd172e0d3c61c905b0fbe0e1c607885929c9089612e82cd172e0d3c1128c3920b61f7c6bf8c3513aa2fc2112c25d13ca08943068bcc844b30d436c825d0cf630d437382cd172e0d3c1128c0f0af61cac3a988390fb220ec43d84fb217617ba112cc3504ba0b345cb834f13ca04f4112839f10422fc212ec2cd172e2b3435287df0fba3f0c12e90a718461c2c61a83d30af618646dd8c0e8e1719cc1668b970d4a1f9c1a789e5076a2fc44b98c0f0ce21ba4395425d959a0b345cb82b90d4a1f7c3e087dd1f860d3c4f28c3905aa210c335824d04ea0234a6c85d328e2321433f8d132326493c12e9357128a2c621e1c2cd172e0f0c1a78b50878719ec38591b7181e2fc442383c30982224c53088a38b12473a449c6e9059a2e5c0f5941f0cda30d42e993c116321be44e68b50908f0b345cb8ea114c207ac747470b8cf60b345cb8c2f0b2a2d441a787330e1629840c38e990da61f7a385c2cd172e0d3c617859517e2162c60784b30e164e0c61a470b981e2754481887b19ce348495b46d98cda2fc21c1cc5d2a0d0b361668b508453007c4f68228859b0e0c166870b0db208a461c46d987060b34423870b14c215fc1a986d916321be442c90930e5619fc3ec8e6528e121663348bf0908f1ba41c38c0e8e170e0c6bf82cc876b0ed47f342cda9b2221c53082cd185e1b641308b18859b1c2ca6c83830cee15ec61a86e70db22c643a08ea117e2298433683532a2221a433f90991cca0b3230bc58117e1167e37c8db487070b141c1445d8dce185a1c1c59f14c215fc5668359181e1ba41c18c390cd62154404875b17e20aec335849908ba1aa421d94d90cfe38b21c1c01f181e1ba42cf8a61159a27943a0833d17e20e0c105820f215e374461a44398b2a48e421c92ea8b3f25cc566859f16a11d5e46494328b3f1b6458c86f9003e2fc433883510b3e30d43738db5185e162472f94d88b3f1be443086750ba6303c37488692126426433f859f29d91c2e1628c0e8db3485ca4586d90432536436c8331234d1b66a45820b291e0cc45f88a61159a53fc0478c411aaa30e43a0838390f20acc1c146d18da253721a1c34325791aee4d48d2a8ca70d841c0c3810ca63022357c7652679165e2cb89388d5b16649329296834b069407e807f00ce11d414a877d0f3a0d9e1b3818a8d5711f44f9468f81024552329c41508063daa316c0951cb915b634f849e8a2f15242d344918da24fa221bc89f0acd0c1600f836083c304dc21b856c829307845188239179605241828b3104722f2c7128859029200545768653189636e4347414984722f2c00a814923fa1e3c02d839f0cea174c0f08a31175618b42bd8e25289a216c029881709222ef42c4827f25b20efc7d1909b053e0d72182c52b0609078611c8bcb003e2d841ab819f12de25b428b863719aa078228bc5170d562f0a28bd36d152a19c45d0423984722f0c28b8053214e21ec5d089d50ca62cc228bc51720521ab4518903304722f0c75183bd0682249228bc5170d5b007c5b081eb0afe08e45e186e71bf21aae3368ba08d1f16545de4653869e007c5b045138682228a11cc01f16c22cc411c85130fba3a6428bd21714610c8e29e83228a270d047e190a70a1e014a11cc51300a608e444987dc8473007c5b0836116620d0486186a5056608e2289c3410a1f1c0429e871c84732a5410c867d238e08cc11c44c38df20c049b99042894751ac853410d802a2f12029c053176604343178bb0821b128c00f80531766043456a823315ca089c1b08ec0821b007c5ac805317662a3c1aa82b9021a2b941328b2a821b) (ReplayFast.packedGroup 6 0x4cc0b88cc9007a067c0068d65032e024c3b78765267a45044c94307802e3b0c0998171199200f40cf81b71aca065c049876f04731d948714197801a11448738bb9131a3b1a07ac133002e3b0c09b854702e2398c6648197026605c400b8ec3001a063407a8992832f00f406f84ed001a01cc3b087ef032e3b248a093951d8a27ac6ef4197881217ba099cecb0472005c76181971992103c0998185026e08e47658d19174904ce09b80170472065c7618ecb1992103c0708c570266048c00f918b17fa2994760895b121a05244b38dd88473005c761800d05de0c1c11c8ec90c36169c2a48cc901c61d843f4843f1d8e120c9cc85ae860f0bbc765800d226e1cf47f581ec85df3b2c102cecd0b72398a07ad1411d91005e0068059040a3b1417780171d960c1c76684ef01e90c1e00b82ef1d9607b411cd3ff03ba2b8a00bc171199204dc1778e6302ce37b42a382051d8a0c1c7648663000613e4766801704721a9c34f8ebb1d9e512458f4307801a4e5476684f9080a014a177c2051d8a04dc00684ed05de05c46649437077a0e3c76381671cc637b40018ec9094a3f9c6e18d65080a03b2177cecb001a398c2dc8ecd0b8209169ca8ec881eb014c20180f4840b016409b8f2283e313b427883e7090e3b320cbc00d0c35063620581711991042634c80131d8a00340698779051e3b3c15484752a3d03d603c8cc881e3494c71140eda1f64cf2075c0dd1976024a06ac4550fd90036006870a808316ec764400d80820ff407a800d1cc6044406a8ec301d6332464587610f2e03b471180f10212104a076c0d51d860ff407a80eb1992322c3b087e901da010476480bb022a065c90c818c8213035476183fd01ea03ac6648c8b0ec21fa40768e6300823b2405d81a30212388c7638115032e050e2a4843e81d703b47318041017603ac6b281f101aa3b0c07a8ec901d635940768041001a398c08891450ed61e5c760831923c24b246f683071c4503c69648ec10a920c640c581031bd903b60cf80d51d8603d476480ed19920a0c20940ed833e035476183fd01ea3b2407880eb1d76359422a91450eea204c87e8ecf0c5a3b0206ac041001a398c08880f51d9203540768cc901e203ac75d8d6500fa0dec76592111d8a019c2338205048a05c46df803f028602443b587fb1d820a5472e8ece848b398c0768cc901d635941bd8ecb040a10ac90880410dbe1b6c1fe8623222228bc31b8149002e28ca102c0410176067c0f8c1a3194e388a088c1cb1d820c646f640ed80e20444076817e8213069c08440f78f32388a076ce63022237b40e5807100c2010407a8ec901aa4844762846701ee03b475d82450eca52a475b820505de020c03f8ec71c4604540f842ef80e2398c9088ec501ee03b475d8061022237b40e580f51d92119c1228765001a3b041498e151d9d0916038804107fa0354039824500720bba088c041001a02ec08882e302c106362a484de8287010436d86e1017a096c12f849e801b03d476484ed001a3b0c0c68cc901c61d843f781431d8a140c1e144df887e3b1a0c6c0f51d9206347318ec50a061704765418d801a3b0c0758d65008603d4764845509da050c3f887fd0eda063224fd0e11d6d003607a8ec9001a119c76292110785003627680f51d923b041bd8ecb0a06141c6f6800d19921024731400d9d8a010436d83fd01ea035405f80bb017a03c475d8e630396003414a82911d9e3adc10282591c4234b4a7142ef85de36fa204c5030e523b121f7c5c11d9104260848dbe808301041e1cecb06f703d40f6cec9034b1704731418d81d635947318c8f1b7e035405d80930812067c0d1854919a2388a020c70b0e2e3b141bd8d65031a010476180f51d92115473180f11d760ff40d28ecf07de43f20d2cec123ea03d4764845507fa15240d28e230ac63b1c83e84ed1455069607a8ec908aa398c27e80fd078501060c68e6301e23aec1bd8d6500fa03d476487171d8a119c033870b01aa02fc027842b0082113c763838f299607fc1df85491c46137c0e48dbf263e06943ce8ecf0efa195c67d4041831a03c475d837b1aca03d476487171d8a119c1fe80d503da3a74020877510261a9c24f41ed831a1c2c0f68a2a87df203c3b683ee83db10ac027850509fe3eac37185f10781063638587171d8a0dec73180f79aca332401b80f51d921abc39480f70ede1e6c3d687ff056603d476480d518ae16fc96485490812113c22b8ec70ac6388c0d181c903da541c0c6440981aa02ec6478093237210221bdc0eb01da0dea394c4ed0a0e000c6f644138826359238bc70b0a061c5a2b6c46b0ad91c5e515870b9d9a03d476486d98b76398a35ac54922e51abe1fe86ae882703b4075936087fb03d476483fd08263b2a204cdbf02123b1a1fec0f51d920ff42048ec30c2f4844306ce630bdf16ec76643fd81ea3b241fe8ec48bcf436c0e5859b82d637b21f7cc8f078705c46df437ba6be3aea084c19f0346388c08491f886df16e4766432fa0163b0207ac0f3199203d41258eba861f1ad4971427585aa086e1a08f0a83871cf447c40e181c2070c105820f23fa179a0e1c0e104364fec15c825b146a15c43928729242e2bc41b7826d0fbe09343e087d104ea02341f78265278623fc0c194dd03860b541b0825d9d4e0bc4785421b84ba0cbc324821a84bb)))) (q (q (ReplayFast.packedGroup 6 0x3b0c8a2876f0f0e0a0c66480171b7e00fc06a80eb9d96047400b8dbf01f6166a06ad1450ede1e1c06e84d11f1e004406a4037806e07b476540378d323b2406e80171b7e00fc01b81d309da047c76280eb1d86001c731816b1d8e37b42278cd91a7a024a075c46701d5047e00b8dbf007e1094281850b1d9a37b40c580fb0f1a1db43d99145023e3b0c266804f1e45074e01b8ec901ba005c6df803f03a63b142128fff1d8e113c049876b0fd2185c2128fff1d8e3b24761843f0a92169c30641d38d323b2400b8dbf007e119c0e98ec301d711541f980ea83a700dc006842b19fd00de76480171b7e00fc66482831d86074c99e80370ec2113c3cb8ec7000e1b6476687912996388c2a4931f1cc5081620e8ffe83a73b2420b8cc88317005c6df84ed0a1654846f64059801a356c045838f027243b2003c38f09da01641f8841d0856109c7628cc91d924cf4233800680b30e3c27680171b7e081402c95030a163b346f681d327ba40143b3933d03163322102c2051d9202d47314205847e332429b8204847f037411f8ec508ce005c6df803f071e13b403980078ec21fbc1e68011000e37b4283860c800f001c802925323ca388c0ff8ecc840b0e3c102423f871e123476283f107f6198c765818b809e46f202cc3f1001a08fc0c58058847f3b341f88481001a1b642538ec8840b013c1df418b87e20034a818ecb082a09120a1cded03161e1c08380171b7e03ec0d381d71d863e3c765842d0285075e2768ded002e343c0bd8ec528e651520a1c00d2282050a0c5c107002e36fc006876f191e1144761842924aa050e9ca9456820f005c6df80fb034e00fc89f8cd8816b11e400680b5020e332205ac1431d8a062c3b087ef001a06947618cf51d9e042405a898c834b11e40068427094d062e06f80171b7e00e4762840500e5050e76281431992037c00b8dbf0072388c0d0852108f2123421d800d094e0fc421380730f323b0c3b087651d2a1fbc3c5813324a6377c6f681dd13d5050e23c800d020f10b425340f1802e36fc0d080fd1d9603c47c78cc9020e3b0a099c00d131a04cc75d82a11d8104ce00b8dbf01fa07243cd818b0a9200344c681091d9e04cc7f18ec48267072403f806708ea0a4a084c2af1d81041e1c7804f0852477a078c0171b7e170476480ed01be16e46d98ecd1d8651dc7ee8ec50a92100c3cc40ed802e14840bd40d7a2fe4bf47c740c989de13e42cd8eca80b333fc664403d9fc2332201bd33d01ae0a0200bc12f001a370c0068037007a11e400b84a880872e043178b7e802f010c6648e6302e23b2c1b780431992398c01b8171002e21cc2118ec51d9604dc0b18ded09e6359401e847900b20fc43c791ab0212244401081d90c5e388c0d18a5c8087005c1f88d65267a1d843f78071006e00f423c800d26c231ec2548057007a022c02c8ec3006e1ebc35886b31d9e33d4762839510da1fca01ec043007a059c765403d808600f40ee8204807b00dc021816300b2148400b843508f6398c2dc803d1d99010e6f68ec70192010c76540c9806e005c1f881710842332476280f101da51e46b287f526c231ec80280c9212103c601b801708423b1423681711992016476184ed09f23b3473180db9d8a037c675832f0551010e6f68037002e148402184f31d8a108c0bf40439bda3b1c02c8ec3006e005c1f880db08463b14a3c87f10fea1db480292531c4603c40cf81b71cc6359402180d9191103c600b83f1006e108c76294790fea40149298e2300b23b0c73180f108a2093c6b240f1802e0fc483e854919a207641b740db8a4205fa02cc037002e109c214805902fd03260db80f080b300dc0098059026e00340838133071e11e406484a9078a036c36a874a8267005c01b8e6308363b142148cc9084e3b2c1f88ec7026607540a181b70b72359476680ed08fa337a0a1c1d525a2359407684ed09de4ffc7664133801a005c01b80131cc6388c0e4841b1d8a3b1c23684291992037c2138ecb07e216e4766847d03ba034c1478cdf0eed00de764803701eb069476540b583ae3b0201ec5110b5d00de76480170a7605c40b38e63199237b401b8ec5083a3b0c07187610fd216ec76680b5007a388a05ac4870f22076476381430b5100f6071876100263b140e5806101ce003403f803d047e1fec766846b032d00f6006828f1d8216ec766848713e500de73181671bda072c0b88cc900c23b2407380170a760fc409b80e118ae119c00184f909ee3b3401e8059002602d4711807f02661dbc3cd81bb1d7603d46b28037034621940498457213a533c7d083551fa906ee0068293032f3b3c0c6c8e71d8103d60b880f4826733243b2933d1aca4d8407ac7b718f502d66648061002e0fc43c881d91d8e02d43b2933d1aca4d8463d81b7212102d60098467001a2044273828f01a6122c767856d0d1e0a542278eb71d76419c6b2403d82e20f2421980179cc604cc0b88cc9002e3b0c01e80f5082202d207ac0171d8600346e18d6508aa065c76440b5807a007c1728a24807b04cc0b88cc901ea005c761819f060e3b2401e82831ac900f60c6819f001a06dc0dd8e23016a01fc0e4814902e2039c0068cc900c200f4071909d0ec20dac24987fb051e0adc16d8eba860f03d4099800d02e2332406f8307063206ec25280b5816a358218cc0171d86) (ReplayFast.packedGroup 6 0xdc76380171b7e03f42a68799263e33243cd907f02d637b48f2803d99b23b142768d0e801f16e4003c0371d8e005c6df8ecd000e3b2c007846d08ca3b14764803d0092332401c91510ec21e2c0488ec308361e241c68ded03e23362048cecd000e00dc763800f08da3b142388ecf007a3b2c00b8dbf0092332401c91510ec61fac231800d09a20e241d58451087a35943cc80851c46076408480d280933b3400380371d8e003c2368ec508ca3b2401e8ecb002e36fc21180491d86134404881dd0a2238dc8a18ff1005e45f45d6801502c1024600b817a807b3b2c00b83f100921034761400f801e3b02008d51d21b5003e00380170302005c6df80071d96003c76184d11d9a00dc763800d00223b3c04a88e71aca021c228862501fa388a008c0171b7e003c76180471d9a077c00680a308fa23cc75b8007006e3b1c14c801111ae021c0428e23037a34346b2888508a221c2008cebb1d6e0a6401b867f1d963b0c20686a100223b1421191650291004667a86030fed003e051803d000e3b2c20c80df002e36fc01c8ecd03be0034051847d11e645443b1876d001e35940d380910022098a007c7630f661d843da80171b7e00e40ef800d08fa23cc75b8085273a4b44473825b033e3b3c877800f0239028e00383ef1d9501263c4817a800f3b3402480a30162036c00380b50cc5036e76680a3001a4e5205ad1671ac902c676680a3001a4e5400b8dbf1d9a036c664803901be01cc3b087650162012476280071aca015405a8ded039603c407140b59d9a02c40038d6500aa021405180b500a6012476280371d8e11b41c580171b7e036c664803901be01cc3b087ef079e1bec3b280670a42020c0068c5703ba038c0e481111c463b040878eb111ce0c847678fab0c1200cc0f7874501fe040486b84b681c7021401b8ec708da019c041800d0ff60a3c0dd80d31d76122c767868f20ce3ada06dc0b10146003467f4007802e36fc0d3800681630034058847d0146129a058c0371d8e0124762846d0716028c05a8ec30162203c3b180db079e019c0418ec91916039c65e8cc90bce1a642ff828f0d06125c76740db816a028c3f880b1806e3b1c00682450ffa02c205ac0491d8a00dc763801701b636fa051c0491d8a00dc76380171b7e0fc405a80a301b713b4283947901ea37b205ac3f1006e3b1c0248ec5071611b400b8dbf001a109c2158ec91992039c01c807300261d843f783cf031a0aa2051c0371d8e0124762846d1d86028c21680db1991028e02480a28163145c21f40a39d8600dc7638ec90896039c1f88ec50146388c0ec80b118fe204440790850ffa053c21f82a90a924c22058c013001a1a9c34f8ebb05463b3a051c013006e3b1c764844b01ce005c6df800d014615b40cb40a3834203f402393d0809300dc763800d24223b0c1c480491d92039c22580a307e2109466480e323521da4409863f1979028e281848707ce007400b800d00f23ad40bb4049890e02c201bc0a30092359473180171b7e069c00380b5006d028e73180491aca005c6df81a70146001a075c06300c237b406ac16b1991012673180d51d92012424185ee809303547648e6300923b0c01b80171b7e03b407584ed0a06141c7628ded08ce0fcc6ef80f5a00e3362075c0eb1992093c07680170f2206fc2c485a901e3077c76040eb81aa3b2407580ed1cc6005c6df879110ce388a076ce6301aa17bc76440eb80923b0c1f883f31ffe3b1206ace63006e003405a84212281028e06a803680b3479427c87950ff2377a024c0171b7e01646b28049000e069c7314049834a00de00b80eb1aca022c02480a301da3b0c20f803681db03d40cf80a3072a12040788e2301da3b340e880171b7e03f47658f8f0f061e5c1b340a381d635940458049001a028c0768ecd1d963b1400b8dbf01e2388c07e80eb1aca067c06b80591d8503b600b8dbf01ee3b0c24180f11c4603ac6b28ecb01da007402484491992152420787991cc503b607b8ec301d6359400680a3033e398c00b8dbf1d9603c471180fd1f1e1e1c2e08ec90266077407640f781d601646b240f581d63594127808a81e332cc17740eb9cc6037476680eb1966388a075ce6301ba3b3400b8dbf034e001c76580ed03ba04cc3c380f081bb16e476540d589020034058c421094d024e00b8dbf03aa03dc731408b802e060201fd0fb00e50046003803d000e005c6df803f267a21943b087630fde1ecc0458011228e388a008cebb00b6004c00b8dbf01260354767947120f23b14058838500223b7c66340d588fe1ac486640939d76096c02d80171b7e3e640fc85f30be2047400b8dbf01f203ec4a98ded0cb60754002408b84b6016c00b8dbf007e097c75b8f9903f217cc2f8811d040203e44a9865a800f005c6df800701f637b407e8e23011a3bd465a4037871e47747f140079d9203d476480dd002e36fc01f80371992001c76390691f41001e01b8cc901aa3b2406e80171b7e00fc0468007040a3b1486a82d2806f035476480171b7e10ac731816b1bda03ac762846701263b1c003808b006e3b242dd8ecd09061e44711811f092a12640a4411f80c6005c6df803f001a21c414789f31d81024e06e803f089e41a404940eb81aa398c76492110bdd035676480171b7e00fc7618283228a33243b7878701aa101c07540d59d92)) (q (ReplayFast.packedGroup 6 0x7be294856a83db28ec3198a2483c314a42e141df8dce43aa0edc0871c5a1d041b0819283af0844146403b866a00ea0eac63f16f1074e01892ae81f31a2c07c40178df2005a0e8c33b0645073633b8c428397160426b41c98b163aa2053c8a9014d065e2c28196831b0d540c641bb8aea22e2014c5dd0bd5006e014801a835f14ac24e41a78df227320d2c34f1b61065e338894c831b19ac6f5418b843a373a0b7c5df07ad05ae2ec82c882c3452c43d85e92895055e29e8f3882870d0444c4133a8e20934421410d8fa211da076c1eb094502a659680a9178a00540c240a981520e4400f8b5d01da04341b08ae9015219ec39e834f17824da413287c90eba1f2c15987d111061f847dc903f24f2093433f920105121af415880ef261a25c2086d329015103b600f8b5d15221a943ef87e10fba1f443e58fc3021a03b4574410d81520b847dc9015049a53745e040ed81521cf479590a700a502a609980a9021a02a45968143094603b402940a9965a0d3c0a48ae9030a1be417080a902ae067c0b080e1217e1d4c39595072126425c3e587d905860adc34283030e9242920b0d02f00a60524160831a82af2ba40548a2d069e448476881eb14d636c485f414f8c6a05220a1c1eb100104ce00f8b5c823f0d8410d4087810e47f208ec6c323250126a6e82530d16530497c85d90cf64aa40398fa311f61cbc024885681f3176439e8673141e03e435c411180e2041a087c6790769042606e8fe6820f134c0b785ec82030ec489440ff8cd621ba07ec6730ba6124475081f481f74f4c1aa92090fbd03e69fa9284812b0d6404a40598466016207bc6e91fb103d639f8823116d03c61a0937c81db0cd428740eb86820782073c67f035d038e380873d0a7a37a206fcdef149d03762e9945a80bf017c09240db8402176a06cc2c12a0d035e9fa8cd281ab1ba441c40c999f2090c76a40b5a5a617da058c639004102be94286b681471b5c64f40978dea464a04ac5850ce21d4a049cba3152e28cc5b1808f057230fc594409188321002045d3e724e9021e33984cb28e101ce9f98db6801b47f410a800d11f60a1445d40078dee16640034071873e1e3a02cc227000901260c984c9153d011e02d83c10a7e331a020c08f187d00fe38192f4807b1cf489b403b98b2085c108905505c61c0c99481230076151495e871b282e0cac04b872d02c6055c45f8987086200f488f827b169a0c9a01ecc59042e00f477382af173900f662c821704220b8c19393931dcd00ee381871d05c61c0c82a816706523164195853d121a3164108821720aa048c4d0932905c61c0c56a8dc91bc63264381905d0e3a4f54396817102ce08b4194866104f60d948358e6d19fa2e6a01cc233000900de0708fd8802f0d5415c91928023004464b91fd002600ea008c013002217448fe81f7128a37ea008d1fd24024374061803a801b47f446f878f076222ec0508c970f1e17c42f9800d083e10ac0178027005a05549039491113e07fc36d848322e63acca59400b867a002a007ceeb0c0e3e4a006c78f0856107c0178027005a055403b920729220c540ec81ff0ef238b2005c02f004e00b446a40078dd2425a002ce63000e010400381cd006e3b1c00b8dbf00163b0c0238005001a003c1f8842d0842332476280df00e61d94273400f800a002c76180371d8e001c23781cd010600446b28039001e33240308239211100e606f8e6a80230034002800b1d8600dc763800708de073404180171b7e036422880eb0021003e00680371d8e459c6b2816b0285003606e8006800b001c006803909da0014664800f007a5384762403d8192001a007c423085a3b142778eca800b02bc14780171b7e002c7618047006e3b1c003846f001e01241f880730ec201647628ceb08e637b401e803f1d76004c00282a880b30fc400b8dbf001a108423d8ecb28fa004c6f6803f01a501260058ec30822002c038803909da0a3c00b8ec3000e00340248ec508f6450c01580d3007e05da024c0171b7e011c05780730ec20a3c01b8ec708de0f2467584730bfe37b401e8ebb05521ac45ce403f806e3b1c0ea947f012500e605780171b7e002c7618047006e3b1c01c8ded0092332402c808b010e3b144c9803e810f142c208805280b3005c6df800b1d86011c01b8ec7000e11bc1f880730ec21fbc6ef8ec508420372024c007009210b406e4049807237b401e8ebb051e002c76180070b1e00dc00b8dbf009203f4711808703aa214c0ce8cb51d8a336c02983f500b1012601c8ded007a3aec0248eb705321d1c7674049807237b401e8ebb051e002c7618007002e36fc0448ec103b6214c762804901ae01660b58eca8093005c6df819f034e422c6b2403d801a0a4414a8ec11d6e3b3c0448f268073002c76180171b7e001c66c800f1992041c6b29167002e36fc07d80371d8e11bc1f8842300b23b12007d0050ece02bc00590e31d85002e00b800b1fc205da005c00b1fc2332420c84051d963b142858d0e8017003c76580491c46021c01e81d501aa00dc763800708de005c6df800d00c200e406f80730ec21fbc3f4800b051e034c23d8ec5071651e42c88442807b001c00b8dbf1bda0244664803901be01cc3b0878b08e600f2048c00f1d96109c01b8ec70286359496881d700a614dc7578fe7094901260078ecb000e) (q (ReplayFast.packedGroup 6 0xf1c27484e5071e011a055c6f5242a01fc04080ab02de166449b8349123505be041807d0b9a20fc1d48629133d045603d802319661cf422d872d013e07a408a873d08b61cb40b7838f247907a60118cb30e7a116c39681e9006200bc2ef8447072a0d8c1148657247e459c573823c84531cf464394aa83d301ec0118cb30e7a116c396809f022b0454a5581e904d22fdc22441e9813a07a4a60818f088a1aec7f241158372027c12a82530cb200cc92c8fc9022a1b8c3888f78804706e401140ab935a18a44db40098156002403e808118fa35dc3c28d708437231c37c8348840b245c97888ec83ff063499b91da83df07fc041807f03de03d44e582c51346367441688811052206403d833d2086244ca478a4d023627744dd41ff83de03d42ca89ca83df03d40f741f180fa18143038d9b0cae35ca0f7c1ef11861624041807d003e26242be8e5f13d23814403880b0f9607c44ec886113461ba40ff88e900de24ba0ffc01f113a4ecc198827d125e4da448941f183de230c2c48e5f0c7e27a20f7c1ef11d207c400f807f010601f44c4820513d23814401909903fe276444e8331125e244c1a990a483ff020c03e8e05101215fc37381fe840b07bc47481f10afe020c03e8d350452268c4ec8e1907520b9c40481ff90aa0d4c49741f1931219b49b689d883df07bc338898883df0d642bf807f00fa020416289a30dd21cac3d387c50366360c13941ed8656059c82a41e18ce222845654169897e12ec25e8077068e00ca0acc589059a265413440c9827a150427540b3a97a5264987409185c6522c19894b520b102263218ae1254202244fc8a8507b61bb432680a901220b440598e9914ed02ce3f0885d0c6e3b4c56289f51569024632680a90dca0dd486987df0a5620e455a804d0c6e27d456240898ce24a8457080b304161b9439587e70122023c43c80890566032415c8d5922e103260929289026e4a7c88683791f1a4cfc215853481234f4c50f40898dca21e415c8b8709ea2c92042c35b04a1013e09b804e80ab28fc0f58b6e809f14dc0138d0b09723ba402780550a3a02240424055804e3ba425c8d0b009e056427280550112491c0f08185017e1cc40b48653283a11fc32d408991ea11ec7bc4055804e3ba425c8d0b00aa013c0ac8f1d111607b40b48091071a0f0404482c70621024678e924d06c206143298bb9046e024406441ed9dd2009c25c804f02b2078677490331a16078479c8e7b02f316e479d4159819e0564042c51d19021462027cf8d1dd2009c806804f03ba0e82027cf8d0b5a121c68588f5214240340138ee9272a12e427289630e6202141e0804f07020612042c3930cb5015609b9033049e02140138d0b0a6e3b5ca5f8f1d25a20154019838d201e0612060c027003d022629b84b9003a28241ef87312451009e25c8027294101de01881e8804f12e48d68d0b075e19dc90e858709c207a4013808900ee527429984b9216a05e420f91c1113d02260aa8165006501de25c8533251a009c90e85870cee0ebc7fa920703be3f8c1ee82530d2e196a013d21d0b0e19dc1d784b9235a342c4fa80770112009c06080c5194a3b9c2d686d702ca358a03bc3af243a161c0f484e10e5e19dc25c91ad0a6600cc0aa81791b0e10a420f807702321adc28e81d90ef107a633b85e104aa077a0f1cb150b3e30aa0f0d0631ca20d846e98d5b11e6284a0efc65d28f619820d7c4c505d63e444c741a3a97a481414341a18cd219b458940ff8a463d7a073c14905764c12037c35101fd019e10994fa80c30d4c2bf85990dee039c334909706a6039c334849903421a1c34284ed0d3201842d38e730a92068c0f481e300ce183c63240678906121c6368c690106019c1c5806e8347039c24c86f70b3215fca1d85c680c30d4c07386690932068434386850d02166434c8c7118aa12941f881e903c6018423d847918d631bc1c580831bcd018625283f10952433407980ef18be30ec6238061267a1d9486741a18d3215fc2cc86f709da4a5c975887f11021d6c41b86a90b8e068463a8c7108fe12a4079824b187506860cf8e73145631cc24585af03b231440d081a3189a370c62240e7835e03b407341af835e0d4c2bf859903c207c40f681ef208621ec0ef834317d107be1a18af70a8a41420f6c5990dee1ce41a9857f10f6220c0ef87e71d322daa0f0c3530afe07b407681e083db067c0f68213035d07865b58b551d021b9c24d85290659039e0d7857f033e13b40f081ed03de2d5424d852901ce1ab20f7c21303d907860d781f10bae07845e992f7245e2db20f0c1af03fe175c85388830fce4bdc74c8b64835f0d4c0d781e103de07c401081ff1bee2f5a0ffc3530afe166437b852303fe20cc43d85c30e6a1a7400341ff902e53948ce8665226107be1a981af0afe1a645d1856f03dd07861a981af0afe166434c8bed0a021b9c48a81df0dfa37cc010883315f22f9c0038bd705d22e8c2b781e083e30d4c2bf83f10d02490c48a887b11021f4440b8827106e16f40d781f103fe2f9c5f6944717ad07fe1f886810afe0d4c48a924310f61f4440b8881106e07c441385bd11061f9c2cc92f703fe2d940f585c70d4e0dca0ffc5d71a6e2f820f8c3530afe166429184b1075a13546d185c483db1bdc0f681f1173e1a049de801f16a907c60f6857f0936) (ReplayFast.packedGroup 6 0x351c35f88bb208d008e0018cb300fe020401183611c55008e03f8081067638a2007cdc511a500260db92fa8007000c00781b700124bec1a0836101023bc2007c00900fa02046b7804706c10026001925b0002195c7e886590012003c011809d04fa3b84a5b85391ef1008e9fb827d101a3b82007c0090002000c011807d24b63652004c6590002195c7e880030012003c0458099031e05ec04e868104f9026632c86571fa2026404ec6ff0c3d026613e8cb7013243843808681013d022e32880010cae1cf435c847903a64fb2007c6590002003c39e927f04b200c404592ae801f003c004800324b60274055869f0a7a027a055c07d013a16dc6c9409d80fa3642007c0090cb2194400086571fa2000c0dc81b7004602743998469001e034c05585b71cd2090473a40d38a7a39e404f40ab9d2e39dc351817b031e3884746400f8ca2196432b809d08d23f442dc800f013e10bc38a87110a8a0c347ff82a904f9003e2dc85bb0a7a07441b08f768013196432880010cae000c00481b9004602743998469001e16ec2dc8fa70e2a3d72007ce7902f6063c7108e908013000c007865700fa00246d485b70a7a36aa004c003001e01f400080090cae357432b807d0b7236ac29c84a501f209f440681f0801f01f400080090cae003c62480ab091a35742da80d3013e03e413e94b703e1034e2cc88db1c3624fa055c65700fa36a42dd8d5c801f000432c86510cae3f440dc8023013a1ccc234809f1cf216ec2dc8fa70e220c3413e94b7001d027e2cc89b68013195c7e88d6b004639bc2dd8eea8007000c32b8003000201fc03e80810ca219640048d531cb6008c72b809d08d238f4351817b12a224ac2c4855506921bdc4db40238cb2116c841873d0d8233c2004c0030ca200047e8800900460a74942402380460fdc22d402380fe01f46a082411a89002600186590ca2000403f807d0012353c72c809d004611a43508e38813b1cf435e927f21a1002600186590ca2000404e807f00fa16ec00480230d7a49fc8688d3e804705ec2cc858900450276397873d001205ec2cc80238aaa26da004c5bb0932234c49b807d010207fa001c07f01024bcc7198003013a38bc01180090b6e38c204ec45b08f219cc655865d0b121bba011c08100fe38d497980010046116c16a8e2f1c4e1a8c47282b912a1008e339949f250632aa004c07f01021c54714400380fe0204719848525e601fc0408e170b7616e47178e3101de151425340018006008c000831f00fa020c0408d751b1e44e44f040038046000403e808301a20c7c92c8d8e8003000c000802300120344067848106ca02ac0ce809e8013000c000802300121c0438186ff06c252dc055819d013902ae011807f00fa3522004c0030002008c7f1844917a200bc004819d27c6027e055809d80fa36546c68d3b09f216544d34009804601fc03e8d490612351a001c001004601fc03e8ffd001202ec06781d903ba0c7c0de8d3f1a723f8c6a585a709da146c29c8171283a31e40018d4e801300040118aab1ffa0c7c1b18f690ac200b437185ad00fa020c068848b090e1764004827c808f01f4040833b1ad9002666782311ad100062c4802300fe01f404080011a8607046a440018046020c03e8081031e00046ba8e211b1d0006659809f09821c040c8818f013a1624a988023033e01ec03e8cdb088e011c4f380d3039a094c88992c51922331c000853d0011027e04f8a2b008f02fc0c8802300f605ac9b784470cee1624a9881c5025a09a40eb825529823f94023828a82d7008c2c4807b010601f404085651aea09540b58198813f01ec01185892a62027c0b5c12d0389034e33b808300fa020435d80d31aea195421b40d38cee111432b8fe50511027e33b8191031e05ac04f803303ae0954a6093f50d76071a04fc677032205ac0c78031032a28e204ec4bb2641011e37f8c908047008c33d949f0e7a47fc0708115102a011c4be8941124226441a786e910d219b49b689be808f1cf403f80830aa616544168881008e24ec82184b30ab223ba023c07f0106154c4168881105e1f642ca80811b4a410c48d891d11da40dc381904f1231008e0b780230b1207a40238985013a052424a81fc813b008c2c481e9008e254404e809f00f601fc040892b1b4a1f6444190a7136e15542d185390c3a163c0699043121e0cec0ad83d883fb16240f4807f010208a2023c09d00fe020402381fd045338bc725827b04f20a9ca1082cc83fb01ec03f8081093612644ac891b1b4a1f6444190a7245625ec13e861d116907a622d8ee32801011e03f8081126e245c6e288032132485c1a688ee8047008c396873d008e07a40c7819103f7027404f816b0cb6198412a8c9d04d107a6011873d02df01fc041807d01020454401817b1c0a24dc48d816f12f905ee03f80830102254449589c702df408c6d2411580fe020484c8115128236944904115904a01fc0418552808f04540118cb30e7a1cb40db809f008e4d8c2b28269088a05ac0fd81fd21621c0c38987111d6205ea023c023022a4db40db81b9013a027c65980ab242a01fc02389bf1fda26b2055c19d1fc61c048e9851f17a2033c65b4047833a01dc7f1827b0e7a116c396804704fa1bfc2ec875f2a1e0a943498695015648f4a0640ab8e7a1c54a7180a102ed011e10585ff0156))))) (q (q (q (ReplayFast.packedGroup 6 0x1f400f890d035e0b8c949850d026632441794133803e3c3a079c0f3000504168e18a45000602fc1f483e700fa04145ec407d85c63bcc03e8326825b48040d141218afa126433583551c3621548fe867f0f86082c09940fb85aa22cca5880fb05f2462a08ac0bb21522724a0240fb81f2391410888d481f3085c83b40ef91ea183a075ca5d04c22d3a069c2e10dce1be42588599214e148c0b086fc810703ac09b89c28033020c320400b8032002a060c18b043a002a05ac2771715027e15d82c115050266108822b04aa082204ac22701030d0401c407f867e084c01c407d8a1a3e4203dced504823c5a01dc339167600ec6418bf480772dcc01d8aa905720c6a037c6f92435008e3748ebe801f091c68140098182013a001d109073500060008015001e000c000800910f6415c42d87df1c4a16e49e2400f8002003c33a8673124618ec495400f80461f5c3d2800910f6000c476924f0cfe000432182cf124622542e98e2d28e202d41ce924b001d008e004800311da21ec927867f0fbe027c04a85d30cea38b4a3880b5073a492c00794091129003e004885b00023ef4290807b127a14bc48e40098fa20004004936d0c860252004c00f0fa202543e0800300fa00246a888ca801f1f04001807d010247f41058009275a232a004c7d10012000e00780010006057431b85fb04f9003e000800f00de027c001801f0046274c4878fbd1bee14bc4cf400f8006216c007807f0132027e321800081331f4404ac0011246026400a8908810703742c6407f8002216c42e801526da209c3e887c100021b9403f8083013e24ac46587410cf2154c4908ea1112a025448d409fa3fa082c04f8099118d027e03f807d01020d441a5827305c219c447b400f800601bc42d80010c861f4400789091246026603f80810699003e9b6809910b62014007409990b61f04335809f0416026204fc15d0001026603e808104dd01be00a80008007000c4a880238c920002001c0010046000c44d807b0ba647f49b68fe7042a08742488d671d5a07d2001c003119a00049b680238c86251a001c001033e049410589370dca02042694001800607bc03788ef0132233403f80010f3e42649df8916800307bc0018023068201bc4778001013223341ac807f00fa02042bf81b10366046c1b0891729da09843ec89411106429c821893f0b1e16e42dd8701098214f428a8f77007a3f6c0c0406f800207bc04c8003119a0d64011807f00fa0cec2bf806f0366046c0e8893f122e018404f406f800607bc011851312761ba43d280010afe0cec04c88cd122e01bc04fc82b12a1000e000809900fe020400182cf0f3e42646d288ca800700041ab807f00fa020415c809f000609c439281b10f4a1f94863409f83d60002001c7c30fc6431a000c1ef0002226c04c888900fa020415c80030e4a03ea001c00103de226c04c8889013e22943748003117a0ae41aa807d01024f4c7ec87df0cde1f04458826b0416377204fc09f0a86008a04fc0230002027c45e873d03de226c04c888905720d5489a905304fa223c1328894813f00040f7889b0132222415c807d010219ac07d4099813e000403f808301a622b42a9882f0fb20262069c1ef01a60d4c1ab891681a715fc04f802303de01fc041807d01a625042a9882f0f4e06cc08d92fb11de098448b40d383de027c16781150f3d027e04f81ef01a62544000889b126e371433488031012426448b857f00fe02041a9834b0d8e2152069c1ef0002027c44d867700461cf48db893b126e245c1a980d32706251a069c08300fa19b41d48cbf10120b9a04fc07f0102027c1ab857f059e1e7c3d390991b4a246c071892300fe020404f82cf0f3e42646d280d3270624aa071c6e714cd034e03f8081013e0b3c3cf90991b4a1e8c404808300fa381448d40ab8dce489a04fc0230002225404c834f0fb21f4444187df214e22ac82d80e31179026600081ef00fe020444a8da51135022e291884e808f1f7c82d40238002230c0f78955059e1e7c84c892f03de2554004c07f01023692001c35500fa020400440018002000c90b8912800707bc00089550102000c47482b9091e24ba001c00103de255400189cb0b121be403f807d010224bc1a787cf069216642dd89bb1afe48744ec89a302422622000c1ef00010026335920c800701fc0418553215a50ca000c001066a0004001807f010601f46c280091c850006001800100fe020c03e808106c2008c02388cb1c923bdc6c781b9129624ac15e8f13053a0b62023c0010006008c1b0807f010601f40408da50faa1f647248ef71b1e318c3e1888303723a2402390430e72022c37a818d04fa03e4487404780fe02046d287d911061f5c41680830b1e011c2a990a7120a336c48040478b1e01fc0408da50fb2220c3eb882d0faa1f0c041924f0cfe011c2a990a711ba336c46d4047869e01f4040818d0b6a1cac332866f1ac2081c2c189d2804701fc04188cd122e23bc1a890a50fae1f6441688830aa6410c85389410b1e336c49f4003800201fc001858f008e008c466891711de0d4485290c12085008e02380230006163c000807f010601f4040808b040a36941a487d50fae1b2c37c87c3105a155c328818d120a527c487408b80fe020410d88ca808f008c0018cb30e0601ec03f807d25f6049c19a82e3211e) (ReplayFast.packedGroup 6 0x29642ec864909ba296c4fa862a80531f6c4188029007e019417f41359bee000a099d4bd2a19048e57e8e54819f033c05f84a0823f12541d187270af6047c26c881b102e202441984610356172208fc4950e4e06a40d6938f1e0a1182073cb6f01ce288c6fb8b930dce047c544820f08ba18bc2698b9928a6008208fcdf71726039c65c866d25561b9c0138b850dfa342c56f40e792ae138c06440a98c7a014a02dc20f15b1014e001801f00a60d84073805b00a64ecc05483910265039e02d839101ce09d2055d19b0fce02aa029c12301c204d4575801f16be014c05486e70df2051c08f834f165d051e09a866d173d047e09a811f00b63f646da8ed105822eec517949f0291014e00f8135028e014c2cc805b15d62d7c853912110f628bc40b814306824bc40708ba91526148c43a919c828f016c0a38083026a016c39f8b5f014605240708ba90dd20b045cf86692a0e2cba0a3d12300b504d602d862f0152028c0a7411f823e19f4054805b0e6254c4099c63f0291047e339811e8247020c02d411f803e0b540738003003e047c02dc05b198a048a02dc1230c9205249b68003003e234402d4123803e2d8c091834f1665048e00181850246052400f8b6300062bbc82d87df0fa21be416091930cfe51c41268fb91665048e0918a97003e000c5b18aef0572005c33f8b33030a123c126947082472e8c33d8975003e2d8c0918a3306ae50243ef89d5012e02a2091c0031afe061208bc09d0a462e12089c8f102a1042e24881f4812f506410c8ced0bee1754759405b8cf2016c39780970226042c376870f10c61f9c9e94113a3fa087410a88df0a424b1ca1481351999025e7f391fd0f1e174c33c839f04161b943268a7b142e041c5aa405b80b6025c3c7839f23fa082c31b86e50ba63f9c33c8a87020b28840838b6c80b7025c33c85d30d82016c33f8105002e042e31b864d1525041600186ed1fce26c431b8aeb140a29b42988e7e812f19e42e986c100b619fc0518021020a3f9c00180a30a12025c4fe8a6f2446502204bc2b9012d0416051863916c503ce2cb803701d3193c0a540c386c2064c9dc40a38146020c1a0929927c9028e39e80a31e1102be5b7885f170a12542b54037815e306c9b68036815f02bc3368bdc815f18fc61080c3160a03a482180af170200dc31f8c210cf61b9c32187b11da20084a4f8a4a81d32c1401b863f184219ec0578b810dce220c3f3864328120084525949f168230541a7859e818700549948020806f2adc01b8c1b0cde1b9c0578b8106aa0ae47ec857d17b900de55b803700421bb43248c210cf2030c3f0885d0c9a1c3c029852f1c9e2fe2061c0af17021a945a04037956e030c52580af17020d5415c9217160a00dc33c9195293e1ec201bcab7015e308416a83410cd602bc5c082b90186292c1aa8c5b192a00da061c0af170207ac86387df01062fe437490a317b902be07a82c5015e306c01086e517f20384297936d156e389442e8b4106a21d4c3388bdc815f190c010409d813a030c5ba409d813a02bc02b8b768187024c0ea409d813a2d5c049864b16f102c62e88efb0c3d02760498b790162030c5bd80e90cfe1a045bb85d328e252f404e40e981862dec0588c8316e203a4396809316f24a5c43f875b015e2ddc8e38b650cd212643548219155d03a60618b7b0a8a024c5bc82250c6a2dda061c0930c922de2058c09316f22dd4058863b16f502c62a280af13a22dda057c0930c6a2de2049c0af16f6024c31b8b76815f024c5bb9329012a2b6a049c39101262dd496e820b25520e7c5bd936d14fe174433c86e50da228640838b648127190c5bd405b815e1ae202bc00306660072022c33714990006000874e807f00043bf402980021e0200ec78f007e0ec400983b9123e1c1c2e8802918b217cc00e88c0807f1c1c62c830b0762004c1dc891f1e0e174420e88bb022605f200ec10b05e9000e171833305e6011400e803f0416485c1998003003e00541888ad505aa4a240494045808a0ccc685801d007e082c90b8003003e005430c8b63175a2b543748b34808b007401f820b242e000c00f8d0b002a2d8c5d686e9166a00ae009884b0bc90076022801d00ae07dc0158c9925f1011600e804500af0ccc1718edc808b0ccc00e82e3003e0bd40918167065224340a3800302921e3c31f80a88057007419981ec803b0ccc17182f50e061c2409b854680070ccc00e8003005618547368c59226601140b38123026e015c17180c3017a034415584ab178e4ca4a0b8546808b059c09b8057003e011448691390d560d94835932926f6151c8fd81f71355011619290df21b900ae00e800301e641540b8814c803b347c00e82e300b644cc09b8eef0e061c1c30c401d85c600ac4a7801d1f5500ae17187071f56253a00ec703002a02c2001c01f003a0e348e18003005601141998f75121a3acc0bb4045805600741c691c305c6056c0a98de300b60bda015c01d00560e348e182e3003e0ccc0ad811726aa0da45504003871a470c171801f000603a489c89f080570e34015838d2386007c1b48f7480570fa41f3822b1a3100760228399003a0b8c01580310ef600bc1cb8bc707da02fc00194e906662912022c333008901f60f985d1043d01160828133238601148a1807d05c6184c18e8d0915c504ce8e180452286)) (q (ReplayFast.packedGroup 6 0x22e39e91fe808700643218b850bc602741d4804315ba1cf411285210ead01fe1b080f280e34b947e540678cea174c08540498c9a014a00bc017279e09b201cc675061e04ca00cc019009201c401c80a31716019c0a6401980e200e40338053270e01c401c8b8700fe0064033804901060ef200cc07100722df4024806700a600647d98525013901fe045807100722e1c024806700a601fc04e83a70a7a0d0403380530a5a3d12045c067077a01fe024902f003101c600f80678092320c01c80490b4e019c5be859901060d042a280ff0139019e97b80488073012401c89df00a601c403380390092192c1c88c2880cf00e402480a32766019c029807f0c962b0203fc0190092050c03f809500721bfc00b867f0161019e0248c8300920dac01c85a70032050c03f80a32766027c033808b15660d04788408b81c24bc49918e93247501fe04a8049007201c403f93b314d219ac57d80e10dd203645694039812a01c402483410072022c63b8b08811701241a0801906d602541b080f1014603ec10c809f1e1501c600c921700e22b4c00c921700e2022c02480190dce0dac1b08a690cde0ae410786a5049218bc3ef857116161f041c88d5105aa023412e81c48117006490b80190092191402980b500e22bec1a786e715e627fc33680d910722c3439e867b264e022c580407186d60bf4024836100e202ac04f8274815718fc0388be5003201c4024863f0c8a014c05580b5827a14fc0e484bf269102ae0248c0301c6320c60b40718032012403886db124d01c66548049816a01c400c81210092096c05589ef00e2048407680950092096c00c80b501562c245a282e1263a19cca6e868b1a2217641268fd1068a053c9fb404980920524090936d168901260388095003202d40a4812100924db45848a7d182640cc31b8bff184e14bc22f4049824201c407680b50032250c5c38109009218dc5c44149824202d400c80ab157902d60388649016a02540768b8b161a4db456080170cfe47f410a85db0f1d02d603880b50c8630a2076c0ed0243190c03840fd8e8203f2076c0ed26da174c33a878f23fa007c1d8810b83be036c12b902481db006405a8887185102d632480718032485c0388c2b016a00846e58e9e81c70f544c090a6816b01c43178c2a80e300646bf80b518622b0c5a48351141a2f9c95c80e3171a03b442a91fd10120f2c21d8071108903b600c86e9180a218400f40e38cea02d46188ac317ce00641b581210e861ba40568c04816b0064055c5d30215025690b801880ff2c240518b0c80770ea436781ca8033006405a803b00fe29445f080ab1612038c04a8c2681c7084c5c3940923c644843ee8c130b1e3f0c29c928722f102ae19c9329170e30a416080ab2656148465640aba65230a431a8c2680ff01fc055863f0c5e30b2055c0190e7a365c041858c80ff00641c880190882084c03f80e3146e2da45f281eb0155038e03f80e30fce0064076863f28122952076c2130c7e2e2a00cc03b003230ac0768b8d029218bc010835f1d3d052600c8be7007630ac52b8ac30c5e11740108857186103b600c803b185602d452b8e9f0c5e00844fa8c1901da2d2205ac053003202d401d8645185502d602980b50a5a020c029803b0c8a2ffa05ac3410106007c0018053007602d45ff809d1486052437381c30cce300a0a4cafb012a300207bc64500a502d602986450106007c01d807f14a22e1c2bc81eb003e2e1c0018b090dd237e4a4d87df0fc21f743e887cb1f86493c5a294ed26d2052c613409f813e02d201dd36d003205240a9803b1586295c6188df7057630143748be710f2082c8fe403b82a6175c0a4815b25ee00ec69781508077054c01d863513be2e2201dc09f02a6175c0ad807f01ee2a7451b866b007503de04f81530bae01fc334816101ee290a0b0c6690077175c64180f700762fd48f18afa82b747345e785851485054e0a48153029a15da0a9c01f0006014c0a4864b02a30b545608b8b04ee0544124836118b9053632580528293006403f80a31586295c95a81490006007c5878b8d0df24bc49e991e30b3a1f7c3f087e70f961f043d08ac305722f9c506808f2146008c67081b50d8e08344988302829300640518a571bee30143748ac317ce428c3ef858d0cf22d243528e131719006600c81250416053437286430c9230a45608be514aa19d40a44019802a372c00c41498ba6044200cc6430c6e19346138053003205220a8c3e51581053600a936d0c8605320a7c2e10fa61f6442e87cb11063894821852107d6163c8bc8c12829b18dc61386491b9630a20a5c24d0cca19fca864149a3fa082c9b688570dca18dc55f8a5317122b645f1407f909a052c1a98b2302922d2419c807f04262d1c569414982960d4c0a486431689052e4268149143a29440a5864314ad052e19c807f0426280c1138a5282934db40a489f706a629d20a4c35106b2284200cc7410031051e321806505fa1c3431b8b8f0bb229f43b88b7e805300a434440658c6e0bf401f912105fa18dc01f94090de61f7498187e110ba3ef43ef82fd007e190c38686e50c92051c032861917d2244485191e3158a009c60d406585fa019446841478b1e148438694d9062245e4a6640658b1e1f8442e8fbd0a4245e4321870d29ba498409184db03f2049201fc6430e1a) (q (ReplayFast.packedGroup 6 0x1366d089fb150e399c5564045808a2b2c1608a86808b0ae415d8b94807318dc32180331622051c01c8d07186500e632192a1006618dc6198ac517d22f543388ff322e200dc0228068806700cc00a8b5b0072013402bc3e10bb221ac96d8983115e0a6a026c033002a2d6c01c83e1024a260c9874039806600545ad804d00be00e4019801500ee015a026c0390c8600cc00a870d01c2048c712885b102e018403b804d00b20dac8b880ed007200cc00a806100ee013407580598c861c3409180e10de2016203bc6430bf61b440a3808915e901860198643002a1c3409180e10de2049403094dd0d1602ca030c15d007200cc321804d00b329c46af403f8bb2079a01cc03906be00fc02bc0330c8629f4030403f807e00cc00a8b5b0bb21c1426083e113061b8a01fc033002a2d6c2ec807700ca4b6c019801900720d7c02c805700f616840588015006617fc3dc803e80f7190c3728c1d167e29245ed8d8a80c3192460e4057806600544d98b5b012a015a02cc6430066005401c835f0c922c4a01cc0330c8600543728039003201dc42b806500b201845e481471c022bd458181a124cd018601c8033002a2d6c42b807700ca26cc03d867f1f8e138c030407b8cee1764563865a80cb1764a5e822f0d2a207a02cc033002a01645ad40578c861c3403392610246312a01cc0330cee1c3401c868b0c923be402b80651bb500e60198643002a26cc33b8b5b0bb2530440f865b049a52f422380390e0a1884033814702522bf4712885b0fa229f40208fb9167d019e321813e80af1c343a18ea08073176400a881f297a187a019c675009247f49b681012252019c06b88df0cea012408091fd042a00cc49a936d12f2015c01c80ff0402321475685d9193644a41cf820b288a03ec0838081001600cc16a88d506c20bc4a15816d00f5041e2ae87330e1a002c3a140ff8092035c46f8675020247f410a803300ae00e489480fb28e2188420f800b23fa08549b682d520362a2a07dc68b00ae076a079c00b11f503b63218e0701e60d640768ab481e7190c4488a4881db15fc2cc84ad0352328a075ce9b26024f7c39786e10db6265478040dba772064c80d83d281af08748fe40d58cee0a1c06b828a81873d543aa40b986f2006205ac567003102c63248e0881570ec42e988df0cea085445d8ead01b6077a04fc0c323f902562c5854102d201dc504813081031c3437283130226041c55340698c9a014c321868d15f9018632680530c861924619852700b3176496d40458c862d6c013804515ea0b140444045858a051a018cb4f00622e4c4ed801f008a006402c833d0a76293458a82e100860f8410180eb0eb24c040a0806880b300c45c98059162a523c19880451cfa00645a7921714ba066c0c385a71c8d01660228e7d183e00640188b93169e0b146058575106a297474d812f0e5e06fc0c18fec808b00c45c98045183e0cf45a780ab14ba0d4c0188b93214e018443d8c37058a469c605949529c901160188b9313b601640228b1480b300c45c98059067a010a02ccb4f05c200c45c9801f098214ec94693af1985010e17e8059004100c60188a5d013e00641b582030086307c2d392170dee12d48538b1510f621f43e888270a9e10ec5a78361069e0254a7682e118ce1cc412694c3108100c61b58031159202045a74031813e080c1b59121162a0ccc001819f1b9a276c89985e501f2342c08d8031181646c460f88e11519006e018801a813f0dac0558b4f013e307c6e684a2813f0dac5a780ab14ba373474c87df01620a5c04f8c0a816302ac52e8b4f1d321f747e187e10f961f7c3e884c10a0202d47db824d29ba00849369369016102d636682e101631ce458a858f251e000a055c0ab172616245a78043012b025460f40ab816202ac5a740b19d3602c42c4940481630cf439680b113b604e401784c7088e4ddc0fd40b18e82228a016c02d0b6102ae564808117da15f45649495242e02ac1628e1881572c5437c835107c6078c37e9097030616249fe8c1e80df52ac12989c48087485c58a8b4f01560dac4ed8081159240cc70c80e1016200642c484c10c3a010c2c785690306429403787d90cfe1cac28094c104fe0b1c0ac40438086410a058d03318160b8405584ed0b2a50cc99891950eb221ec15a82bf104e42f45f6843d037502ae1a78b4e804b04f40a28025269213ac4968d870f25027e0d28d0b16290256853804390f61f44021408197264f4c5f687dd1f861f7c3e887e717260d54338857d004620e460586c30d8e1ce4940858f1b4e080a021d217025e0db458a40418082184404a808d01462dfc040804316cd025604a8b7f0c7e2e0a04ac0410c220204046821901e102065908041811a01045c1809500822e0c0468081072200da040c2270bfe0bf4040808c812b4ca456e4041808218fc5bf4041812a21245b3808d0146027c50d91fd04324a240558a8105aa2ae402040ab811a028c5c1820b04323554540409f811a028c5c186690286027424c802323fa1f14105821915022ae488c80b90d51025604680a317062d9c33480951436050c04e80e101a9025604680a3170619a4a728083013902365c2808b1502190c5bf91fd04161b9433a85d30c921e3c31b8b6717060e7c01b81070da2286a045d36d0559010e3218b850cf6527c04593290085) (ReplayFast.packedGroup 6 0x35c07689c1242e02ca0c7c18f0ead059604481730945048604a807b138202b2089c21924f2347c034410381f60384089919d01b903162d08036804f174c46f8a728027009c0418013012703dc01840138126004c09b8ed70be20ecc1dd8027010612e40c980210e0a2662049c1370ea21cc429b80270bee0c5c4cd404f8e820dfa013cdf7026e12e42998027216a342c0b2804e804f020c2999041004e024c162814e8127024c10580130ee6361c6eb40938a66410404180310042173401381330972024c1cf94a0812704b4681404f8a663ba41db8d0b09720f8468290b4808715cc2ca834f009e1b4c3658042803700040a3872f003619b401880930189006e000801b029203169b6814a8037020406b858b01f6006c0a3872f012600c40da92f929ba10ec12681bb105e20b43ec8881280e3eda049cd7f1fce47f43c780c50d6a4ee2000c1470b16000400d8103036e048404986e90d86025439c91910d4906de04e86e90b3e062690b80aa8207006c00081470b1601c437480938ae2425c0818092824300040a3858b1afe386401881b50036040e2b888691f86425c36581b6803716540a34001828e165439881450b16051c000808100e235fc01881b501c6041c0cf812f242e006c03a933103121d6416f8d2306b900060a28001006b35fc0184001869e035c2c5809d028a1c8c0a381b50752038c020809d096604840979217003602ac17086f90eae1d6499884c322962ff40a081cf0206088c2e78c93006a00020dbc5710e623f5439d867f2a0906d631780208367485c03741b1a42e03b20d7c069035b4da403b408f80f6023c04041ab827e02d20d4c0210c5e00c20d2c1eb1879068e00b813f09c9068621d92f90041014e1fc8052833b0ffc029419b8816014a0ccc41700a5065e2028052832b103c02941938c72014a0c8c41500a5063e2968052831b15242c641878a920d8a00cc5690031061622280188303063c00c417d888e00620bdc5a3003105de2d2801882d3132400c41478b12006209fc5870031033e2608018804b18c4012403b8cda00ea035c6e700d5031606280ce826344ac271411f8af6273a031c453147900060318000800f15ec00340afa7720f2a049c6f50041013ea088550807321ec01c91fc8013007c004804f00624db40b9867100a9013e004801f0cda0152004c01f00ce014c04980310dce013c2cc85b90b76010402a83a51ca605cc004809d023e16ca027c09300621b9c00f814700ce014c02a8495074a394c0b98131009e02ba098c01f00ce014c5fe809d023e05a2049c01f029a04fc001805326da053c0b9817700ce04c404985b300a904c600f800326da053c0b98177026e05ec063c1310b32031c020417b803e000c9b6814f02e605dc09b805300aa12540bd887b208602aa0bdc06702e6015404788052a4a065c1cf83791dae04c42d384af188d05de0f582b9009a46549e985990b2a16d43ef8059003220e4374902d009105ce05681eb011105be24a805282db0274768804882d719b40184169825a21bc41b88a71cc201520b3c1910031010e43d8738802b00540214031802a00c2054c0150151039e00a80e6815f00540574161802a2faa08bc015022d057600a8cc080ab005402a40df802a037a0adc0150ab5008600a802082b300544b54153802a3dba0a8c0151971053e00a850880db0054036414b802a32820a4c0150a01051e00a92aa828b00543a64143802a3a1209fc015243d04ce00a9494826300549ba412d802a4a92095c015131504a600a88c4824b00544de4123802a2692090c01512ad042e00a8c24821300545834107802a2d0a082c015164d03fe00a8b9881f700545eb40ed802a2be2075c0151549037600a8bde81af00545b740c1802a2fca059c015147d02c600a8a62815b00544fe40ab802a2b7a04fc01515fd025600a8ab0811700545674089802a2a22040c015167101ee00a8a7880ef00545a94075802a2b5a038c015167901be00a8a6e80d3005458d4067802a288a030c0151429017e00a8aba80b30054527404d802a281a024c015148d00ce00a8c10802f12ec00c4015802a4db400b80150cee00cc321870d009201643979217025e04b413380610e860d8453e80690a5e017c9188fc70032163c33f94c104d2085c03a804d0476022c59f859300cd01a60248017002a0164397812f04ce138c0198643180d0186019870d00b21d04a6c405f9c4a216c413881700b21cbc00b87bd0b2a12cc08d807080b3016400b80150cee02b401986430e1a18dca5c8e2480b3005c00a86771d4200642ca8876809b19dc750858904fe1874022c2c700dd00560268015008a2d6c00b80330c861c3431b8b4b06a229f401b8dbb297203840b99170809b011401986430c6e2b12022c01723fa0124055878e802f005400b402f805e062c1bb40178c6e005a01cc21501b5005e00b803923fa237c02480c1006601143248bee808b011401c91fd0416174c33a86e5022200cc52f404580724db4019812a802f00e49b680330c6e013400b86491595005e026804500724db4019863723fa082c3728059002e288443c8b6c802f174c33a8033002e07843358bee80b300cc3248b16809b00e49b6809e808b18dc01c91fd04164db42e98675009200cc37280451bb203741cf8059009a29b202cc2b90209)))) (q (q (ReplayFast.packedGroup 6 0x19c06c80608053001c0968001004e00a40a881050056001c09686e9004e1cac3ec8635004200d410c80398c7e00c201ac5d90002035412694ed1a3e02aa015c089028618d4010802b0416083c0188675238d00ae374872b0f8a338406b402986ae009c14b804680470274003804906ae04b401380710582047406c401b85c6030c04c8978800f485c0008027000e006c03880770dd20b0401181451fb2160404040238002001c014807680370414003c01b0002009c00380ff013a02ac3748023005202241f18183025e06fa014c63f0069008e04e858101ad001e0008027000e01a404f86e901b21604076400781c20d84000801b004e001c0978027004635fc70c4023869e4b948ab400782860b541c14001800e4e0c70c8023020a0004096815100c2009c93d4001800e008c47e8071270600c4014808101c6041c067812f000200ac0aa81670231000601380072706008c03880e10052000404080310752485c0718107019e01d416f86df0c5e008401c88030086233c261867f0b1e02d421d845925be05ba021c2210bf203da01cc007270600c401180710052020490b807505be18bc01086db01c6041c06786f906c223f47e187c70e6e1ce418083030cfe163c1108141265a189c28c83bd0152085c0ba805c8057033c691899d036900a6040938300620ea40148003031e01d2014c0e3020e27d40da40238052485c01480030046001c9c18e19004e04b40a8883910f600ac094926700b2520c199802101f22382015c007270638640118151004e04b40b68869104a1f32014c0072706008c01481511c32009c0968869104a3864013816d0f9a167c0264029800e008c9c18e190062009c014809d0156167c01c802a8053009c000812f037e060c0214023800e4e0c70c802701c2008c04e834f02da21a40009099242e04bc1b6809e8047008c37480e10d32009c022802b10721f24419887b01ae3f647d880e501da07940319043249e4da415a94ad00510116011802b00461ba400380e1004e20e406b887b0fbe04ac74c90a70166037400080451b2d00ae1a780d68047001c0db80070b021ba401383a900aa0d3c65f8023107220243ec887b0c5e008497c94dd0876093422c802b1f72429c0b789f5021101561d485e30b0200e4001805503510116065804480ab4be4a6e89f50e0e010408b8949230500e6071808d0c5e0084a6e8705297a32ba003c039000e00c470c805500b6035c0448067075218bc0d085ec80b7001c70c8039029e04b401388390fbe016c05686a500c1016e0138039029e04b40038e1910721f7c018805500b603ac03291f700f5019601383a90c5e008426780f713ea058202dc72b0f8a20e43ef86a5011e354202ac0fb012a027402d8048800f00e40a78027000e025404e804902ba0ae402a81eb18a6157c61e40078072009c039812d029e1ba439587d910721f2403280ab0006001c1998011011901ce096814f0dd220e43ef805500f63a640564055825a20e43ef86a5218e07ac0304039804e00040a2805500e619e446f8fe71ba225740c583d10072060c36240739c32009c02a86f9028a038441c872b0f921f7c3ec806527a63f6403d824128a101960a2810526d253b4a29802080ab01543748e19024601f202ac14501c2015490b807480ab009c41c87df03661a940c4402780ca052c09988970ba6009c338807b00fa015402f80970e8201cc8fe8021128a021c037867f05c2089c467409780f6174c04481730242069c06793c100dd01f62e98fe701fa4fa403e818b003600e202ac165003e002c0c591fc804f01940a5813301d6174c44b8665004e165403e818d00aa384c6ec83b101ae4bc41be80ec80fb174c24893e927723764a3884850d69009e03281330ba6225c0a58027028e3f9c9f4818b0073059c1e8402780ca04cc2e9814b112e199402a91fd1ba237641dc818b042a0e7c0b486e30dd600e440b810300fa009c0ad80db004203b49b9936880ab000c00f80ed01ae01540d3808080cb01ac032819280d704ac46f816a80cb01940cf814900d61c9c069809723fa00c433680fb23fa00c4683805506e238fc3ef80dd0fa2033c0da85d929ba4f0412694ed01d9025e0698065033e0524683806b043200c433680fb0422085c02a8e3f01ba033c09385d929ba1a2c04b81f3297a189a093c7270cda067c0a48d0700aa0dc43f087cb01f638fc06e802126d2505c07640d38292341c06940658292341c03280d38372035a032c06501a606e405940d3837206c2065c709019e0b8c10b80cb024e059ca3640978bb24f02032c14900d61c94332872705fa06e409580fb0166025c0a38d970062034c06e80450422085c0ac868b00ca2c720acc021002a24cc17892e4808b033c0ac817b02ee01120acc147016a00640c2818100890526332815880d701ac68387ab029101ae035819383720202035c665037612cc0c9806b02b3056404b814880d71be417087210cca1c9c0e090430e6e168433f806b049a53b43e987cb10820c042e582210c16196c01091d5276a49ac018866d01b901ae37c87370cfe410c2d0858f05c2207c32f86c928e21b7436b91d50a96210401887c900d60c0c8d780dc83831be4170887b10fa1f4442887cb29da0c0412694dd0c0200820ddc1b901f5064e0c981b98cda06de9b680308327) (ReplayFast.packedGroup 5 0x162c087888d05ba17cc893400b802a002c00680158042007404980310dce001c0008013004604b40a8872b0fce499c083801500b1008e00081310125008600e809300620004009866d026601ac06e80810d36138c059401d812600042a081370345006e00380ad01124484037400b803600046ab8013027a44ac2c580251bc2071405380bb1456026ca0d802d21d2061c78e89530015006e0648000802b001c0008e9901cd00360068133000e053c09680310dce000400988691f8600548538040802b04b409980310dce0922006c133000e00c437380891da202b2005c0170355001e16280018016000400f8331000e007400a80208017002c003c039000d002e00a8021000200340038699003e11342fe833d00160bcc45d81010e5a0b5a00ac635000d0046066903c801f166402f400d800e00349d98038801b008400680310c52001a006c7ab0001001e003800f001a000400f8d07291611341798dd1006206d409d871e801b001c0078001003e341c006844d005e004410a821d11a900460038031036a17ec000400d801a000400f87411a0e523c08d8011005e485c3488647006252d43d48bbf010a28040da4011804e048c176811f02490036000801f001614ec00a800d0022548a00ac001003e14ec00a87a91a9a0f840d440158002341c048804e800f001c00a80b106a601da00ac001000e007c019899700ee0d4404580c1001e04e444e8031242e01a4071801502160a7c99a400f867a0002003c0330182160437489970002009c437881d000e003c011803107aa53640858d250035008e007800700020864a45400f800e00cc06085810dd2009c395875d00d2003c9d981ad0041003e034800f02161be401980c10b021ba4013800729b200fc33f9092801f00cc01380c10b021ba437e4007811600cc374802701821604395875d0002003c01180210052082c0034029800200cc06085810dd2009c045800f00460084395875d000e00cc06086e90116003c33a85d30052044405840298116003c10e8215000200cc06085810dd2009c01180210dea19d42e98869104a265c05782cb087205f405e8147014a057a011c675003e265c8e39129042a03ca007c001003e00cc374802701821604437881d10aa20f4018806d041e133ca6c803b0236523c5fd80571c39001ea4581ae800300040118027000e04b401980ff01620d5c0148077052e1f7c43d86e91fb21cac3ec867709f6044c018806d001d00a60138001000e04b40118033016203fc1ab86e902a63f62011c007025a009c014809d058201c401180d9218619fc3638e190fbe0434a384029800e04b401386e90052)) (q (ReplayFast.packedGroup 4 0x563028f3c8023003c2ff8235000a004400a86051ec216e47b140159d0e003c2ff82350c0a0012009cf3b24be3ce2008c5450001003e000800f060a4bdc1b0400f8002020c06880bd0022001c672800f1e7214f400984ab1e6e066c0ce8f311b323cca009c001000e3394051839107da3ccc02983bd1e61003e0008007019a1484007817f007a3fe2008c0011cf6151479c8013002205e2009c50f0001003e06880bd000e12ac67281911e6d00360cd8f36801733940cc8f3680130d8407a8000800734bc0014007800e00048b3800901e204bc8848115037900260008003003e0d842878009001a1b6c36f8ca90e321cb417d80a1221202dc05e80bb017e28ac653800b19de17d479d814d01ee5332005c0010db61c6439786e11216538c005400da0720002005c361003203a40628f3a80130004287801f0006058c025817100f221cc7f880bf14563e5c11983ed00fd001e1a080018002002c1c38007001e000409b8013001600242ca80b9073e003409f801700a237dc2cc80dd01be01640b781a51af9001e0048001026e001c0634009801e002c0068001002604d49a78df70e72220c44087e7106e00549e98008802b002c0068007029e04b40008df700260dc442f85c4801f002c0068001026a004c007801a801b0004005800711be) (q (ReplayFast.packedGroup 3 0x240008007253200040058005002200dc003800f0026020c2a28f39001a148c785809d05823032009c00125ee001a008c00715360002006d2410f75002e00092bd000f0034182800103861294003800a801b0004182800719ca0044799800d00263cc40ca815680270004182800719ca0044799800d0b563cdc0c8815680230c14003819719c9001600785ff046a0044003830519ca0014a75800da6aa53a40068f30800b0044182800f0bfe08d40028015000217fca7584891dfe1a5a008c001153600042ff80110a8a000400788e310e61a5c5ce88f50916004a008c00100221514000800f0bfe08d400288e301de) (ReplayFast.packedGroup 0 0x41a080010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33344 : (runProg 6 (evenMask 217) (s33344,get4 s33344 0) p33344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h90 h93 h94 h102 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33344 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4954,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1826 52),Z5763,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2617 52),(R Z7254 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,Z5238,Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R Z6721 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2830 63),(R (R Z7447 u28 28) u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z396 1),Z4335,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5473,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2217,Z6858,Z2217,Z2217⟩,⟨(R u121 Z3047 121),Z7667,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4535 u102 102),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5620,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u62 Z2365 62),(R Z6993 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,Z7798,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z4986,Z917,Z917⟩,⟨Z1849,Z5808,Z1849,Z1849⟩,⟨(R Z2662 u116 116),Z7314,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z294,(R Z4080 u102 102),Z294,Z294⟩,⟨(R u71 Z1163 71),(R Z5263 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2062,(R Z6769 u28 28),Z2062,Z2062⟩,⟨(R u52 Z2885 52),Z7496,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4391 u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1386,(R Z5512 u93 93),Z1386,Z1386⟩,⟨Z2242,Z6888,Z2242,Z2242⟩,⟨(R u62 Z3188 62),Z7717,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z653,Z4582,Z653,Z653⟩,⟨Z1717,(R Z5660 u102 102),Z1717,Z1717⟩,⟨(R u63 Z2413 63),Z7024,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3452,Z7839,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 (R u20 Z977 20) 52),Z5012,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z1894 u53 53),(R Z6061 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u52 Z2680 52),(R Z7355 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4114,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1200 20),Z5289,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2121 121),Z6800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2930 u116 116),(R (R Z7588 u28 28) u31 31),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z493,Z4439,Z493,Z493⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5554 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2283 76),Z6919,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3305 126),(R Z7742 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4628,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1761 u102 102),Z5693,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u48 Z2472 48),(R Z7098 u31 31),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1080,Z5049,Z1080,Z1080⟩,⟨Z1950,(R Z6549 u28 28),Z1950,Z1950⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7412 u80 80),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4232,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5443 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6833,Z2180,Z2180⟩,⟨(R u121 Z2963 121),Z7615,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z545,Z4480,Z545,Z545⟩,⟨(R (R Z1601 u93 93) u127 127),Z5595,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2334,Z6955,Z2334,Z2334⟩,⟨Z3351,(R Z7765 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z761,Z4702,Z761,Z761⟩,⟨Z1799,(R Z5726 u102 102),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7162,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R Z4966 u93 93),Z859,Z859⟩,⟨(R u52 Z1830 52),Z5776,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2625,(R Z7261 u31 31),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4055,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),Z5245,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),(R Z6738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2848 u53 53),(R (R Z7455 u31 31) u80 80),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4347,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,Z5482,Z1368,Z1368⟩,⟨Z2223,Z6864,Z2223,Z2223⟩,⟨(R u121 Z3060 121),Z7675,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,(R Z4547 u102 102),Z620,Z620⟩,⟨(R u1 Z1666 1),Z5627,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2384 126),(R Z6997 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z7809,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,Z4993,Z943,Z943⟩,⟨Z1857,Z5825,Z1857,Z1857⟩,⟨(R u52 Z2667 52),(R Z7333 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z298 u102 102),Z4086,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1171 71),Z5269,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6774,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2902 u64 64),Z7516,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z473,(R Z4404 u93 93),Z473,Z473⟩,⟨Z1390,(R (R Z5521 u93 93) u102 102),Z1390,Z1390⟩,⟨(R u48 Z2247 48),(R Z6892 u31 31),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u62 Z3193 62),Z7723,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z664,Z4592,Z664,Z664⟩,⟨Z1729,Z5667,Z1729,Z1729⟩,⟨(R Z2449 u112 112),Z7030,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3469,Z7847,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5023,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z1919 u102 102),Z6097,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z7364 u31 31),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4196,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1217,Z5301,Z1217,Z1217⟩,⟨(R u121 Z2128 121),(R Z6808 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),(R Z7592 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4450,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5564 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2295,(R Z6923 u31 31),Z2295,Z2295⟩,⟨Z3320,(R Z7748 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),Z4642,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R (R u48 Z2480 48) u64 64),Z7122,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5214,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6633,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2786 62),(R Z7418 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5448,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2187 u122 122),(R Z6841 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7622,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4495,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5600 u102 102),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2344 u125 125),Z6965,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,(R Z7776 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u48 Z773 48),Z4723,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1814,(R Z5738 u102 102),Z1814,Z1814⟩,⟨Z2566,(R Z7196 u80 80),Z2566,Z2566⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z895 90),(R Z4971 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u52 Z1834 52),Z5786,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2652,Z7278,Z2652,Z2652⟩⟩,⟨⟨Z268,Z4064,Z268,Z268⟩,⟨(R u7 Z1132 7),Z5252,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2035 48),Z6742,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2857,(R (R Z7460 u31 31) u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z427 65),Z4362,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨Z2233,Z6871,Z2233,Z2233⟩,⟨Z3103,(R Z7694 u28 28),Z3103,Z3103⟩⟩,⟨⟨Z632,Z4559,Z632,Z632⟩,⟨(R u65 Z1694 65),Z5640,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2402 48),(R Z7004 u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,Z7823,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z4999,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1866,Z5835,Z1866,Z1866⟩,⟨(R u52 Z2671 52),Z7339,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4099,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1177,Z5275,Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,(R Z7533 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z479 76),(R Z4416 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 Z1421 90),(R Z5529 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u48 Z2259 48),Z6896,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u126 Z3207 126),(R (R Z7733 u28 28) u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z676,Z4603,Z676,Z676⟩,⟨Z1741,Z5674,Z1741,Z1741⟩,⟨(R Z2453 u127 127),Z7062,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),Z5030,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,Z6273,Z1931,Z1931⟩,⟨(R u117 Z2755 117),Z7383,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4210 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,(R Z5419 u93 93),Z1228,Z1228⟩,⟨Z2151,Z6813,Z2151,Z2151⟩,⟨(R u57 Z2946 57),(R Z7598 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4459,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 Z1509 62),(R Z5579 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2318 u61 61),Z6928,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3324,(R Z7753 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z720 7),Z4676,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,(R Z5711 u102 102),Z1789,Z1789⟩,⟨(R u121 Z2535 121),(R Z7133 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨Z1100,(R Z5222 u93 93),Z1100,Z1100⟩,⟨(R u7 Z1993 7),Z6677,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2792 62),(R Z7428 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4320,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1328 90),(R Z5454 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2196,(R Z6845 u28 28),Z2196,Z2196⟩,⟨(R u57 Z3021 57),(R (R Z7643 u28 28) u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4504,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5608,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2348,Z6974,Z2348,Z2348⟩,⟨Z3376,(R Z7781 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4924,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R Z5745 u102 102),Z1818,Z1818⟩,⟨Z2596,Z7232,Z2596,Z2596⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z4981,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u52 Z1838 52),Z5794,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2658,(R (R Z7297 u28 28) u80 80),Z2658,Z2658⟩⟩,⟨⟨Z272,Z4070,Z272,Z272⟩,⟨(R u7 Z1145 7),(R Z5258 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2044 48),Z6756,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2878,(R Z7482 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4375 u93 93),Z436,Z436⟩,⟨Z1379,Z5501,Z1379,Z1379⟩,⟨Z2238,Z6884,Z2238,Z2238⟩,⟨(R (R Z3119 u116 116) u122 122),Z7706,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z649 u93 93),Z4570,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1701 65),Z5650,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7016,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3443,Z7833,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z971 20),(R Z5006 u102 102),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1870 u116 116),Z5866,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7348,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4104,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1193 20),Z5282,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2112 121),Z6793,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2926 u116 116),Z7572,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u90 Z483 90),Z4430,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1427,(R (R Z5540 u93 93) u102 102),Z1427,Z1427⟩,⟨Z2276,Z6901,Z2276,Z2276⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7737 u28 28) u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,Z4614,Z687,Z687⟩,⟨Z1754,Z5681,Z1754,Z1754⟩,⟨(R u48 Z2461 48),(R (R Z7073 u31 31) u80 80),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u93 93),Z5042,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1945,Z6425,Z1945,Z1945⟩,⟨(R u117 Z2764 117),Z7391,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4216,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1232,Z5431,Z1232,Z1232⟩,⟨Z2162,Z6823,Z2162,Z2162⟩,⟨(R u121 Z2956 121),(R Z7604 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4471 u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1520 62),Z5589,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2323,(R (R Z6937 u31 31) u80 80),Z2323,Z2323⟩,⟨Z3333,(R Z7759 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),Z4687,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1793,(R Z5717 u102 102),Z1793,Z1793⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7146,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1105,(R Z5233 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6715,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2809 126),(R Z7443 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,(R Z4328 u102 102),Z387,Z387⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5462 u102 102),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2207,(R Z6852 u31 31),Z2207,Z2207⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7655 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4518 u102 102),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1650,Z5614,Z1650,Z1650⟩,⟨(R u62 Z2358 62),(R Z6982 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R Z7788 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4931,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5756,Z1822,Z1822⟩,⟨(R (R Z2610 u116 116) u122 122),Z7247,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4958,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z5765,Z1827,Z1827⟩,⟨(R u52 Z2619 52),(R Z7258 u31 31),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z5239,Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z6722 u31 31),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2832,(R (R Z7448 u28 28) u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),Z4336,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5475,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2220,Z6859,Z2220,Z2220⟩,⟨(R u121 Z3048 121),Z7669,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,(R Z4536 u102 102),Z599,Z599⟩,⟨(R (R Z1658 u80 80) u94 94),Z5622,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u62 Z2367 62),(R Z6994 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3412,Z7799,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z919 20),Z4989,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1851,Z5809,Z1851,Z1851⟩,⟨(R Z2663 u116 116),(R Z7322 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z295 u102 102),Z4082,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5265 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2075,(R Z6770 u31 31),Z2075,Z2075⟩,⟨Z2888,Z7498,Z2888,Z2888⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4399 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1387,(R Z5513 u93 93),Z1387,Z1387⟩,⟨(R u48 Z2243 48),Z6889,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u62 Z3190 62),Z7718,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z654,Z4583,Z654,Z654⟩,⟨Z1723,(R Z5661 u102 102),Z1723,Z1723⟩,⟨Z2438,Z7026,Z2438,Z2438⟩,⟨Z3455,Z7841,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5013,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1897 u53 53),(R Z6065 u31 31),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z7356 u28 28),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4115,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1202,Z5290,Z1202,Z1202⟩,⟨(R u121 Z2123 121),Z6801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2933 57),(R Z7589 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z506,Z4440,Z506,Z506⟩,⟨(R u76 Z1439 76),(R Z5557 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2284 76),Z6920,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7743 u28 28),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R Z703 u94 94),Z4631,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1762,Z5695,Z1762,Z1762⟩,⟨(R (R u48 Z2475 48) u64 64),Z7101,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5054,Z1082,Z1082⟩,⟨Z1977,(R Z6577 u31 31),Z1977,Z1977⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7413 u28 28) u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4235,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5444,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2183 u122 122),Z6834,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7618,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z574 76),Z4482,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5596,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2336,Z6960,Z2336,Z2336⟩,⟨Z3352,(R Z7767 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u48 Z762 48),Z4703,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1805,(R Z5727 u102 102),Z1805,Z1805⟩,⟨Z2560,Z7182,Z2560,Z2560⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z4967 u93 93),Z864,Z864⟩,⟨Z1831,Z5777,Z1831,Z1831⟩,⟨Z2626,(R Z7262 u31 31),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5247 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6739 u31 31),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2852 117),(R (R Z7456 u31 31) u80 80),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4348,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,Z5483,Z1369,Z1369⟩,⟨Z2224,Z6865,Z2224,Z2224⟩,⟨(R Z3069 u127 127),(R (R Z7688 u28 28) u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z621,(R Z4548 u102 102),Z621,Z621⟩,⟨(R u1 Z1672 1),Z5629,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),(R Z6998 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,Z7812,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,Z4994,Z958,Z958⟩,⟨Z1859,Z5826,Z1859,Z1859⟩,⟨(R u52 Z2668 52),(R Z7334 u31 31),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4087,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5271,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u112 112),(R Z6779 u80 80),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2908,(R (R Z7522 u28 28) u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u90 Z476 90),(R Z4411 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1391,(R Z5523 u93 93),Z1391,Z1391⟩,⟨(R u48 Z2248 48),Z6893,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7724,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z666,Z4598,Z666,Z666⟩,⟨Z1734,Z5669,Z1734,Z1734⟩,⟨(R (R Z2450 u112 112) u127 127),Z7033,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5024,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1925,(R Z6133 u31 31),Z1925,Z1925⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z7365 u31 31),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4199 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,Z5304,Z1222,Z1222⟩,⟨Z2131,(R Z6809 u31 31),Z2131,Z2131⟩,⟨(R u57 Z2940 57),(R Z7593 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4451,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1472 u61 61),(R Z5572 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2308,Z6925,Z2308,Z2308⟩,⟨Z3321,(R Z7749 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z4643,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1779,Z5705,Z1779,Z1779⟩,⟨Z2507,(R Z7130 u28 28),Z2507,Z2507⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1097,Z5216,Z1097,Z1097⟩,⟨(R u7 Z1987 7),Z6641,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2787 62),(R Z7419 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z5449,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u122 122),(R Z6842 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3018,Z7626,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z581 76),Z4496,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1606,(R Z5602 u102 102),Z1606,Z1606⟩,⟨(R Z2345 u125 125),Z6970,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,(R Z7777 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R u48 Z774 48),Z4724,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1815,(R Z5740 u102 102),Z1815,Z1815⟩,⟨(R u52 Z2572 52),Z7209,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z4973 u93 93),Z897,Z897⟩,⟨(R u52 Z1835 52),Z5790,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2655,Z7279,Z2655,Z2655⟩⟩,⟨⟨Z269,(R Z4066 u93 93),Z269,Z269⟩,⟨(R u7 Z1135 7),Z5253,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2038 48),Z6743,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2863 117),(R Z7462 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4363,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,Z5496,Z1376,Z1376⟩,⟨Z2234,Z6873,Z2234,Z2234⟩,⟨Z3104,(R Z7699 u31 31),Z3104,Z3104⟩⟩,⟨⟨Z638,Z4560,Z638,Z638⟩,⟨(R u65 Z1695 65),Z5641,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 Z2403 48),(R Z7005 u31 31),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3428,Z7826,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z5000,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1867 u116 116),Z5854,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2672 52),Z7340,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4100,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5277,Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z6786 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2920,Z7553,Z2920,Z2920⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4422,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5530 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2270,Z6897,Z2270,Z2270⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7734 u28 28) u31 31),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z677,Z4604,Z677,Z677⟩,⟨Z1746,Z5675,Z1746,Z1746⟩,⟨(R u48 Z2455 48),Z7064,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1053 117),Z5031,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1934,(R Z6305 u80 80),Z1934,Z1934⟩,⟨(R u117 Z2757 117),Z7385,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4211 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R Z5423 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2157,Z6815,Z2157,Z2157⟩,⟨(R u57 Z2947 57),(R Z7599 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4462,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1510 62),(R Z5584 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2319 u61 61),Z6929,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3325,(R Z7754 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),Z4683,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z5712 u102 102),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7139 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3878,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1101,(R (R Z5224 u93 93) u102 102),Z1101,Z1101⟩,⟨(R u7 Z1995 7),Z6685,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7438 u80 80),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4322,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5456 u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2198,(R Z6849 u31 31),Z2198,Z2198⟩,⟨(R u57 Z3022 57),(R Z7646 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4506,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5609,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6975,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3378,(R Z7782 u31 31),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),Z4925,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z5750 u102 102),Z1819,Z1819⟩,⟨Z2605,(R Z7239 u31 31),Z2605,Z2605⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z4982,Z909,Z909⟩,⟨Z1845,Z5802,Z1845,Z1845⟩,⟨Z2659,(R (R Z7298 u31 31) u80 80),Z2659,Z2659⟩⟩,⟨⟨Z284,Z4071,Z284,Z284⟩,⟨(R u7 Z1148 7),(R Z5259 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2047 48),Z6757,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u52 Z2879 52),Z7490,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨Z440,(R (R Z4379 u93 93) u102 102),Z440,Z440⟩,⟨Z1381,Z5506,Z1381,Z1381⟩,⟨Z2239,Z6885,Z2239,Z2239⟩,⟨(R Z3120 u122 122),Z7708,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z650 u93 93),Z4571,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5653 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7021,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3445,Z7834,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z5007 u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1871,Z6017,Z1871,Z1871⟩,⟨(R u52 Z2677 52),Z7349,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4110,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1195 20),Z5283,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2115 121),Z6795,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2927 u116 116),(R Z7578 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z484,Z4431,Z484,Z484⟩,⟨(R u76 Z1430 76),(R Z5543 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2277 76),(R Z6908 u31 31),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7738 u28 28) u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,Z4615,Z696,Z696⟩,⟨Z1758,Z5682,Z1758,Z1758⟩,⟨(R u48 Z2463 48),(R Z7076 u80 80),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5044,Z1076,Z1076⟩,⟨Z1946,(R Z6493 u28 28),Z1946,Z1946⟩,⟨(R (R u117 Z2766 117) u125 125),Z7396,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4219,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1233 u84 84),Z5433,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2171,(R Z6829 u28 28),Z2171,Z2171⟩,⟨(R u121 Z2957 121),Z7606,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4472 u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1584,Z5590,Z1584,Z1584⟩,⟨Z2326,(R Z6940 u80 80),Z2326,Z2326⟩,⟨Z3335,(R Z7760 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),Z4688,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1794,(R Z5719 u102 102),Z1794,Z1794⟩,⟨(R u121 Z2547 121),Z7153,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩⟩,⟨⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1108,Z5235,Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z6718,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2813 126),(R (R (R Z7444 u28 28) u31 31) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4330,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5465,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2210,(R Z6853 u31 31),Z2210,Z2210⟩,⟨(R u57 Z3032 57),(R Z7656 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4519 u102 102),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5615,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6983 u31 31),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3385,(R Z7790 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),Z4932,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z5758,Z1823,Z1823⟩,⟨(R Z2611 u122 122),(R (R Z7248 u28 28) u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4961,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1828 52),Z5766,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2620 52),(R Z7259 u31 31),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3898,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),Z5241,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z6725,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2833 63),(R (R Z7450 u28 28) u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4339,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1365 u28 28),Z5476,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2221,Z6862,Z2221,Z2221⟩,⟨(R u121 Z3058 121),Z7673,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z605,(R Z4543 u102 102),Z605,Z605⟩,⟨Z1659,Z5623,Z1659,Z1659⟩,⟨(R u62 Z2368 62),(R Z6995 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,Z7804,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z922 20),(R Z4991 u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1853,Z5814,Z1853,Z1853⟩,⟨(R Z2664 u116 116),Z7326,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z296 u102 102),Z4083,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5266 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6772,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u52 Z2890 52),(R Z7512 u28 28),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4400 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1388,(R Z5515 u93 93),Z1388,Z1388⟩,⟨Z2244,Z6890,Z2244,Z2244⟩,⟨(R u62 Z3191 62),Z7719,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z657,Z4584,Z657,Z657⟩,⟨Z1724,Z5663,Z1724,Z1724⟩,⟨Z2440,Z7027,Z2440,Z2440⟩,⟨Z3456,Z7843,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z982 20),Z5015,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u117 Z1911 117),Z6081,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z7358 u28 28),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4116,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,Z5298,Z1210,Z1210⟩,⟨(R u121 Z2125 121),Z6803,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2936 57),(R Z7590 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z512,Z4446,Z512,Z512⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5560 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u76 Z2288 76),Z6921,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3317,(R Z7744 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4632,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1763 u102 102),Z5696,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u48 Z2477 48) u64 64),Z7112,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1084,Z5209,Z1084,Z1084⟩,⟨(R u7 Z1981 7),(R Z6581 u31 31),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2772,(R Z7416 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z342 7),Z4243,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5445,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2185 u122 122),(R (R Z6839 u28 28) u31 31),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7619,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4490,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5598 u102 102),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2339,(R Z6961 u28 28),Z2339,Z2339⟩,⟨Z3353,(R Z7770 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u48 Z768 48),Z4704,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1808,(R Z5729 u102 102),Z1808,Z1808⟩,⟨(R u52 Z2561 52),(R Z7189 u80 80),(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3679,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z876 20),(R Z4969 u93 93),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u52 Z1832 52),Z5780,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2632,(R Z7264 u31 31),Z2632,Z2632⟩⟩,⟨⟨Z247,Z4062,Z247,Z247⟩,⟨(R Z1128 u94 94),Z5248,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,Z6740,Z2030,Z2030⟩,⟨(R u117 Z2854 117),(R (R Z7457 u31 31) u80 80),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4352,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5485,Z1372,Z1372⟩,⟨Z2230,Z6866,Z2230,Z2230⟩,⟨Z3071,(R Z7691 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z623,Z4554,Z623,Z623⟩,⟨(R u65 Z1689 65),Z5630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7002 u31 31),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3424,Z7818,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z4996,Z961,Z961⟩,⟨Z1862,Z5829,Z1862,Z1862⟩,⟨(R u52 Z2669 52),Z7337,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4091,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z5272,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6780 u80 80),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2912,(R Z7523 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z477 76),(R Z4414 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1392,(R Z5526 u93 93),Z1392,Z1392⟩,⟨(R u48 Z2253 48),Z6894,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u126 Z3201 126),Z7727,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z669,Z4599,Z669,Z669⟩,⟨Z1735,Z5670,Z1735,Z1735⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7058 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5026,Z1023,Z1023⟩,⟨Z1927,Z6149,Z1927,Z1927⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z7366 u31 31),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4203,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,Z5305,Z1223,Z1223⟩,⟨Z2136,Z6811,Z2136,Z2136⟩,⟨(R u57 Z2941 57),(R Z7594 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4452,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5574 u93 93),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2310,Z6926,Z2310,Z2310⟩,⟨Z3322,(R Z7750 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z714 7),Z4644,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R Z5708 u102 102),Z1787,Z1787⟩,⟨(R u57 Z2509 57),(R Z7131 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1098,Z5217,Z1098,Z1098⟩,⟨(R u7 Z1990 7),Z6653,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),(R Z7420 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4315 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1316 90),Z5451,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2189,(R Z6843 u28 28),Z2189,Z2189⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7631,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z582 76),Z4501,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1620,(R Z5603 u102 102),Z1620,Z1620⟩,⟨(R Z2346 u125 125),(R Z6972 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z7778 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R Z779 u12 12),Z4922,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1816,(R Z5741 u102 102),Z1816,Z1816⟩,⟨(R u52 Z2576 52),(R Z7217 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z899 90),(R Z4977 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1836,Z5791,Z1836,Z1836⟩,⟨Z2656,(R Z7294 u80 80),Z2656,Z2656⟩⟩,⟨⟨Z270,(R Z4067 u93 93),Z270,Z270⟩,⟨(R u7 Z1139 7),Z5255,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2041 48),(R Z6754 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u117 Z2864 117),(R Z7474 u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,Z5497,Z1377,Z1377⟩,⟨Z2236,Z6874,Z2236,Z2236⟩,⟨Z3116,(R Z7700 u31 31),Z3116,Z3116⟩⟩,⟨⟨(R Z646 u93 93),Z4566,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1698 65),Z5644,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7006 u31 31),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3430,Z7827,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R Z968 u84 84),(R Z5002 u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1868 u116 116),Z5855,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 (R u20 Z2673 20) 52),Z7342,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4102,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1187 20),Z5279,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2095 57),(R Z6787 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2924,Z7554,Z2924,Z2924⟩⟩,⟨⟨(R u76 Z481 76),(R Z4426 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 Z1424 90),(R (R Z5532 u93 93) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2271,Z6898,Z2271,Z2271⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7735 u28 28) u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z678,Z4610,Z678,Z678⟩,⟨Z1752,Z5677,Z1752,Z1752⟩,⟨(R u48 Z2458 48),(R Z7069 u80 80),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1056 117),Z5033,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,(R Z6337 u80 80),Z1937,Z1937⟩,⟨(R u117 Z2758 117),Z7387,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z334,(R Z4212 u102 102),Z334,Z334⟩,⟨(R Z1230 u84 84),(R Z5425 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2159,(R Z6820 u31 31),Z2159,Z2159⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7601 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z523 76),Z4463,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1515 62),(R Z5587 u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2320 u61 61),(R Z6933 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3326,(R Z7755 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),Z4684,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R Z5714 u102 102),Z1791,Z1791⟩,⟨(R u121 Z2541 121),(R Z7140 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3879,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1102,(R Z5227 u93 93),Z1102,Z1102⟩,⟨(R u7 Z1996 7),Z6705,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7439 u80 80),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4324,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5458 u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2202,(R Z6850 u31 31),Z2202,Z2202⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7647 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z592 76),Z4508,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5611,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),Z6976,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R Z7783 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z828 1),(R Z4926 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1820,Z5753,Z1820,Z1820⟩,⟨(R (R Z2607 u116 116) u122 122),Z7242,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z910 90),Z4983,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1846,Z5804,Z1846,Z1846⟩,⟨(R Z2660 u116 116),(R Z7301 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z287,Z4072,Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z5260 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2048 48),Z6758,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2881,(R Z7491 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4383 u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1384,(R Z5509 u93 93),Z1384,Z1384⟩,⟨Z2240,(R Z6886 u80 80),Z2240,Z2240⟩,⟨(R (R Z3121 u116 116) u122 122),Z7712,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z651 u93 93),Z4578,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5657 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7022,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3446,Z7836,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5009 u102 102),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1873,(R Z6041 u80 80),Z1873,Z1873⟩,⟨(R u52 Z2678 52),Z7350,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4111,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z5286,Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R Z6796 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2928,(R Z7579 u31 31),Z2928,Z2928⟩⟩,⟨⟨(R u90 Z485 90),Z4434,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5549 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2278 76),Z6911,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3301 126),(R (R Z7740 u28 28) u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4616,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1759 u102 102),Z5684,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u48 Z2467 48),(R Z7086 u31 31),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3524⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,⟨Z1077,Z5045,Z1077,Z1077⟩,⟨Z1948,(R Z6497 u31 31),Z1948,Z1948⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7398 u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4223,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1234 u84 84),Z5434,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2173,(R Z6830 u31 31),Z2173,Z2173⟩,⟨(R u121 Z2961 121),Z7612,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z535,Z4474,Z535,Z535⟩,⟨Z1585,Z5592,Z1585,Z1585⟩,⟨Z2330,(R Z6945 u80 80),Z2330,Z2330⟩,⟨Z3339,(R Z7762 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),Z4699,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1796,(R Z5720 u102 102),Z1796,Z1796⟩,⟨(R u121 Z2548 121),Z7158,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z5236 u102 102),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6719,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),(R (R Z7445 u28 28) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4332,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5468,Z1341,Z1341⟩,⟨Z2212,Z6856,Z2212,Z2212⟩,⟨(R u57 Z3034 57),Z7661,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4523 u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1654 u94 94),Z5617,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6986,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3386,(R Z7791 u31 31),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1824 52),Z5759,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7251 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4964,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z5774,Z1829,Z1829⟩,⟨(R u52 Z2623 52),(R Z7260 u31 31),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3939,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),Z5242,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z6726,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2834 63),(R (R Z7452 u28 28) u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4340,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5479,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2222,Z6863,Z2222,Z2222⟩,⟨(R u121 Z3059 121),Z7674,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,(R Z4546 u102 102),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5626,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),(R Z6996 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z7808,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),Z4992,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1855,Z5823,Z1855,Z1855⟩,⟨Z2665,Z7332,Z2665,Z2665⟩⟩,⟨⟨(R Z297 u102 102),Z4084,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1169 71),Z5268,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6773,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u52 Z2897 52),(R Z7513 u31 31),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4403 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1389,(R Z5519 u93 93),Z1389,Z1389⟩,⟨Z2245,(R Z6891 u28 28),Z2245,Z2245⟩,⟨(R u62 Z3192 62),Z7720,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z663,Z4591,Z663,Z663⟩,⟨Z1726,Z5666,Z1726,Z1726⟩,⟨(R (R Z2448 u112 112) u127 127),Z7028,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3458,Z7845,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5019,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u117 Z1914 117),Z6089,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2683 52),(R Z7359 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4195,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,Z5300,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z6807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2937 57),(R Z7591 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4447,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5561 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2289 u112 112),(R Z6922 u28 28),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3319,(R Z7745 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z705,Z4639,Z705,Z705⟩,⟨(R Z1764 u102 102),Z5699,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z7118 u28 28),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1086,(R Z5211 u102 102),Z1086,Z1086⟩,⟨(R u7 Z1984 7),(R Z6589 u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2783 62),(R Z7417 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4246,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5446,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2186 u122 122),(R Z6840 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7620,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4494,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1604 u127 127),(R Z5599 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2342 u125 125),(R Z6962 u31 31),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,(R Z7771 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z772,Z4722,Z772,Z772⟩,⟨Z1813,(R Z5730 u102 102),Z1813,Z1813⟩,⟨(R u52 Z2563 52),(R (R Z7193 u31 31) u80 80),(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z877 20),(R Z4970 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1833,Z5781,Z1833,Z1833⟩,⟨Z2651,Z7267,Z2651,Z2651⟩⟩,⟨⟨Z267,Z4063,Z267,Z267⟩,⟨Z1129,Z5249,Z1129,Z1129⟩,⟨(R u48 Z2032 48),Z6741,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2855 117),(R (R Z7458 u31 31) u80 80),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4359,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5486,Z1373,Z1373⟩,⟨Z2232,Z6869,Z2232,Z2232⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7692 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z629,Z4556,Z629,Z629⟩,⟨(R u65 Z1692 65),Z5638,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,(R Z7003 u31 31),Z2401,Z2401⟩,⟨Z3425,Z7819,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z4997,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1865 u116 116),Z5830,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z7338,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4092,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),Z5274,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z6782 u80 80),Z2083,Z2083⟩,⟨Z2913,(R Z7525 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4415 u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1393,(R Z5527 u93 93),Z1393,Z1393⟩,⟨(R u48 Z2254 48),Z6895,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 Z3202 126),Z7729,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z670,Z4602,Z670,Z670⟩,⟨Z1740,Z5672,Z1740,Z1740⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7059 u31 31),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5027,Z1025,Z1025⟩,⟨Z1928,(R Z6257 u31 31),Z1928,Z1928⟩,⟨(R u117 Z2746 117),(R Z7367 u31 31),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4206,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨Z2145,Z6812,Z2145,Z2145⟩,⟨(R u57 Z2945 57),(R Z7596 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,Z4458,Z519,Z519⟩,⟨(R u62 Z1504 62),(R Z5575 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2316 u61 61),Z6927,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3323,(R Z7751 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),Z4675,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5709 u102 102),Z1788,Z1788⟩,⟨(R u57 Z2515 57),(R Z7132 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1099,Z5220,Z1099,Z1099⟩,⟨(R u7 Z1992 7),Z6661,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2790 62),(R Z7422 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4319,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1322 90),Z5452,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2194,(R Z6844 u28 28),Z2194,Z2194⟩,⟨(R u57 Z3020 57),Z7637,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4503,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5606 u102 102),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2347 u125 125),(R Z6973 u31 31),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,(R Z7779 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z811,(R Z4923 u93 93),Z811,Z811⟩,⟨Z1817,(R Z5744 u102 102),Z1817,Z1817⟩,⟨Z2585,Z7221,Z2585,Z2585⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z4979,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u52 Z1837 52),Z5793,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2657,(R Z7295 u80 80),Z2657,Z2657⟩⟩,⟨⟨Z271,(R Z4068 u93 93),Z271,Z271⟩,⟨(R u7 Z1141 7),Z5256,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,(R Z6755 u31 31),Z2042,Z2042⟩,⟨(R Z2876 u127 127),(R Z7479 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4371 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,Z5500,Z1378,Z1378⟩,⟨Z2237,Z6875,Z2237,Z2237⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7701 u31 31),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z647,Z4568,Z647,Z647⟩,⟨(R u65 Z1700 65),Z5645,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2406 48),Z7012,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3441,Z7831,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5004 u102 102),Z969,Z969⟩,⟨(R Z1869 u116 116),Z5860,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7347,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4103,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1191,Z5280,Z1191,Z1191⟩,⟨(R u57 Z2099 57),(R Z6788 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2925 u116 116),(R Z7568 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4427 u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u76 Z1426 76),(R (R Z5539 u93 93) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2272 76),Z6900,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7736 u28 28) u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,Z4611,Z683,Z683⟩,⟨Z1753,Z5678,Z1753,Z1753⟩,⟨(R u48 Z2459 48),(R (R Z7072 u28 28) u80 80),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1062 117),Z5034,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1940,(R Z6409 u28 28),Z1940,Z1940⟩,⟨(R u117 Z2761 117),Z7389,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4214,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1231 u84 84),(R Z5429 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2161,Z6821,Z2161,Z2161⟩,⟨(R u121 Z2955 121),(R Z7602 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4464,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1516 62),Z5588,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2321 u61 61),(R (R Z6936 u28 28) u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3328,(R Z7756 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),Z4686,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1792,(R Z5715 u102 102),Z1792,Z1792⟩,⟨(R u121 Z2542 121),Z7145,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3880,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1103,(R Z5229 u93 93),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6713,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7440 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4327 u102 102),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5459 u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2204,(R Z6851 u31 31),Z2204,Z2204⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7654 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4514 u102 102),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1637,Z5612,Z1637,Z1637⟩,⟨(R u62 Z2356 62),Z6978,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R Z7787 u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4929,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1821 52),Z5755,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7244,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z4985,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1848,Z5805,Z1848,Z1848⟩,⟨(R Z2661 u116 116),(R Z7303 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z290,(R Z4078 u102 102),Z290,Z290⟩,⟨(R u71 Z1161 71),(R Z5262 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,Z6759,Z2053,Z2053⟩,⟨(R u52 Z2884 52),Z7495,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4386 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1385,(R Z5511 u93 93),Z1385,Z1385⟩,⟨Z2241,Z6887,Z2241,Z2241⟩,⟨(R (R Z3123 u116 116) u122 122),Z7714,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z652,Z4579,Z652,Z652⟩,⟨Z1712,(R Z5658 u102 102),Z1712,Z1712⟩,⟨Z2412,Z7023,Z2412,Z2412⟩,⟨Z3451,Z7837,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z976 20),(R Z5010 u102 102),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1893,Z6057,Z1893,Z1893⟩,⟨(R u52 (R u20 Z2679 20) 52),(R (R Z7353 u28 28) u31 31),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4112,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1199 20),Z5287,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2119 121),(R Z6797 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2929 u116 116),Z7582,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u90 Z486 90),Z4435,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1433 90),(R Z5553 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2282,(R Z6917 u80 80),Z2282,Z2282⟩,⟨(R u126 Z3303 126),(R Z7741 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4627,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1760 u102 102),Z5685,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u48 Z2469 48),(R Z7097 u28 28),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3525⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1079,Z5048,Z1079,Z1079⟩,⟨Z1949,Z6521,Z1949,Z1949⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7405 u80 80),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4224,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨Z2177,Z6832,Z2177,Z2177⟩,⟨(R u121 Z2962 121),Z7613,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z538,Z4478,Z538,Z538⟩,⟨(R Z1600 u93 93),Z5593,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2332,(R Z6950 u31 31),Z2332,Z2332⟩,⟨Z3341,(R Z7763 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),Z4700,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,(R Z5723 u102 102),Z1797,Z1797⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7160,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6720,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2825,(R (R Z7446 u28 28) u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z395 1),Z4334,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5471,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2216,Z6857,Z2216,Z2216⟩,⟨(R u121 Z3046 121),Z7663,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4532 u102 102),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5619,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R (R Z6992 u28 28) u31 31),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3388,(R Z7793 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),Z4953,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z5762,Z1825,Z1825⟩,⟨Z2613,(R Z7252 u28 28),Z2613,Z2613⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33344 ok33344)
