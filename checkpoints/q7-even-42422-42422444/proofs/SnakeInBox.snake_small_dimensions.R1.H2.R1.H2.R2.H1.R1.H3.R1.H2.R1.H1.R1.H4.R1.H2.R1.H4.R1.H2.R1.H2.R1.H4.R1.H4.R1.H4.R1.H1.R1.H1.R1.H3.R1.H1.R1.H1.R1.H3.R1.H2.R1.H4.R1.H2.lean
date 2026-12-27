import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s36201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309867) (lf 7305604288900155785236) (lf 90117)) (node (lf 18143888220177) (lf 1035933474257109003) (lf 999917871512141912) (lf 18143888220177)) (node (lf 12953575599) (lf 918828887755554860) (lf 12953575599) (lf 12953575599)) (node (lf 1810651) (lf 130852219371546) (lf 1810651) (lf 1810651))) (node (node (lf 900799099506311300) (lf 3408225) (lf 828753600967917590) (lf 900799099506311300)) (node (lf 10847144907794593103878) (lf 1080989262411497479) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1035947773143072820) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 6051162634893771505672) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14027071633) (lf 123154362794008) (lf 7674638256163890004000) (lf 14027071633)) (node (lf 7449468971) (lf 119860189790232) (lf 7449468971) (lf 7449468971)) (node (lf 1679437) (lf 1080983770222166080) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 747672311913824264) (lf 1958119) (lf 1958119))) (node (node (lf 1270031589404983306) (lf 1116987274916986924) (lf 909828291610361904) (lf 1270031589404983306)) (node (lf 1396149973036613654) (lf 8855301932278463594524) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 132505178579145) (lf 1117018059967332438) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227907) (lf 7969669056758351577100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3359031) (lf 7305703368091958116372) (lf 1204359)) (node (lf 123708011454609) (lf 1035937874518523976) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421873) (lf 8412724198492798189612) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321435) (lf 96768163708966) (lf 15101321435) (lf 15101321435))) (node (node (lf 95118293082253) (lf 3309935) (lf 972878684648833046) (lf 95118293082253)) (node (lf 828759099600830600) (lf 774704900767711256) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1646665) (lf 981890284097372214) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 7231790284410349322248) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 810733703893778460) (lf 8781541979780278698016) (lf 14161240211)) (node (lf 62125695688749) (lf 126450683002904) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510062301381) (lf 119860189904968) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192107185) (lf 999900281473581064) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10477894764999764770828) (lf 1008905279020367879) (lf 936856486981271620) (lf 10477894764999764770828)) (node (lf 9076653869361651826838) (lf 1116978477548617756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 9150621011627589025888) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 7305649320498383061004) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 8191246162823429537812) (lf 4630618117)) (node (lf 12013854883) (lf 125353654517846) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8855256909476329340980) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 111062486171696) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1302673) (lf 3219847) (lf 7969903249436533407766) (lf 1302673)) (node (lf 1417261) (lf 918828887084204056) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1080983769551077430) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906463915) (lf 7453160220494521352200) (lf 15906463915) (lf 15906463915))) (node (node (lf 1237015) (lf 1026906486007955484) (lf 101166076461092) (lf 1237015)) (node (lf 132504104607917) (lf 1117024657037197336) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989323) (lf 9150611991234194735176) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 8781541966586139164680) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638221) (lf 900819985864507399) (lf 122058139566174) (lf 103914654638221)) (node (lf 12684976283) (lf 6715425585324827770924) (lf 12684976283) (lf 12684976283)) (node (lf 52232641372183) (lf 93467883945996) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 882806691430170636) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3391821) (lf 828750302432985110) (lf 188423)) (node (lf 15369281699) (lf 131956025982987) (lf 15369281699) (lf 15369281699)) (node (lf 13490495683) (lf 8486403092794760036404) (lf 13490495683) (lf 13490495683)) (node (lf 15369789635) (lf 130854635290686) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288473613) (lf 94567328481304) (lf 909828290133966874) (lf 3288473613)) (node (lf 97318390243469) (lf 1080962874132037656) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819716) (lf 918839882871832640) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16175177901) (lf 7305631303900850290696) (lf 16175177901) (lf 16175177901))) (node (node (lf 13745439023113) (lf 900814492534374444) (lf 7674737338654227218470) (lf 13745439023113)) (node (lf 20669964324) (lf 8264952078723155656732) (lf 20669964324) (lf 20669964324)) (node (lf 62127843434573) (lf 8855464088253328293964) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941693) (lf 828743704692031500) (lf 1941693) (lf 1941693))) (node (node (lf 6375596055) (lf 1080963973643681803) (lf 972885278631592004) (lf 6375596055)) (node (lf 12953559197) (lf 9150404810258172526636) (lf 12953559197) (lf 12953559197)) (node (lf 15101272265) (lf 91269531746326) (lf 15101272265) (lf 15101272265)) (node (lf 3178785) (lf 5682272796012252938260) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3506477) (lf 6272613642368306118676) (lf 155659)) (node (lf 35736342700049) (lf 1116998270033264704) (lf 35736342700049) (lf 35736342700049)) (node (lf 1564855) (lf 9150503889449974857772) (lf 1564855) (lf 1564855)) (node (lf 15101305037) (lf 12349341728) (lf 15101305037) (lf 15101305037))) (node (node (lf 352267) (lf 3514795) (lf 7969741119849947774998) (lf 352267)) (node (lf 15503515811) (lf 1117018059967332363) (lf 15503515811) (lf 15503515811)) (node (lf 56630687883331) (lf 8486511179185817124916) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 7231754255613330292744) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1543675923) (lf 125351036649483) (lf 936849888300892192) (lf 1543675923)) (node (lf 11879702699) (lf 1080973869248479256) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 8855446067257749012544) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 765686710423339016) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537361555) (lf 864790093830291508) (lf 7674737344151785357360) (lf 10537361555)) (node (lf 1396149973036613654) (lf 8412616103305648078876) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 132506252353737) (lf 1080987070501879904) (lf 132506252353737) (lf 132506252353737)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3162431) (lf 936849887495585812) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1117002667811340360) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691323553) (lf 8486529189186280128556) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070927) (lf 11140923430) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552835717) (lf 3457393) (lf 7969849206241004863510) (lf 112711552835717)) (node (lf 101166882275464) (lf 918820090991050776) (lf 101166882275464) (lf 101166882275464)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 7969660047360073564168) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 29139004465171) (lf 819740903416971292) (lf 999887085186564128) (lf 29139004465171)) (node (lf 62126769446929) (lf 125358956118040) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323533) (lf 1117002666804428872) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507124990128) (lf 7305793433487435923464) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1279039888305586188) (lf 1026919677798285323) (lf 972886383511928902) (lf 1279039888305586188)) (node (lf 12953526455) (lf 1080983767806246940) (lf 12953526455) (lf 12953526455)) (node (lf 14564352149) (lf 9150666049822886068324) (lf 14564352149) (lf 14564352149)) (node (lf 3162383) (lf 7453232280287582666764) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 7969930269934786052116) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 131950455947350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 864790090273521716) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 12752191550) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433739) (lf 85770966892555) (lf 8191327228716233981974) (lf 1433739)) (node (lf 26941055082509) (lf 1026915279751708696) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 8855464076158700388406) (lf 57730333745161) (lf 57730333745161)) (node (lf 15235375275) (lf 675614717875765256) (lf 15235375275) (lf 15235375275))) (node (node (lf 47832447000599) (lf 1035913683047514123) (lf 891802893152731172) (lf 47832447000599)) (node (lf 132504104607889) (lf 7527046286976412385308) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449862223) (lf 119860458340428) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 7969930263337716285448) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939732) (lf 100064618528822) (lf 7969885257028256448574) (lf 8117414157133615939732)) (node (lf 12013887643) (lf 981883686356418604) (lf 12013887643) (lf 12013887643)) (node (lf 12617996333166656798742) (lf 108861046964236) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3490073) (lf 972878683977744396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1237127) (lf 3539277) (lf 7969714098252183502870) (lf 1237127)) (node (lf 11611185285) (lf 136354072559627) (lf 11611185285) (lf 11611185285)) (node (lf 15369543875) (lf 8265060178308352278580) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 118760812511306) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957257) (lf 105562176487448) (lf 7674737332057157451802) (lf 5435957257)) (node (lf 6936768500368374268044) (lf 1026920777309929496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 972891882211819656) (lf 8486421113790339317824) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1957999) (lf 720650714149552136) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 94567060389932) (lf 972868785957175334) (lf 48929945346057)) (node (lf 101716973740197) (lf 9150395794262824747036) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418129) (lf 9150666036628746534988) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577847487) (lf 7674512144379207122956) (lf 16577847487) (lf 16577847487))) (node (node (lf 12819112095) (lf 900825487650652224) (lf 909835983359918150) (lf 12819112095)) (node (lf 1564735) (lf 981890283426283564) (lf 1564735) (lf 1564735)) (node (lf 136354476007624) (lf 104463671476246) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195173) (lf 6272568606372032331796) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 7305631310497920057364) (lf 548883)) (node (lf 87045020344130017658339344) (lf 119860189790215) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819292319) (lf 1035922479141011500) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 10738270240) (lf 14832738461) (lf 14832738461))) (node (node (lf 1400971) (lf 3457381) (lf 828755799991205910) (lf 1400971)) (node (lf 11879637157) (lf 1080990361923141643) (lf 11879637157) (lf 11879637157)) (node (lf 113812943986883) (lf 8855464075059188760628) (lf 113812943986883) (lf 113812943986883)) (node (lf 1612349146718330950) (lf 7969624018563054534664) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 10134659219) (lf 131948911722503) (lf 7305793446681575456800) (lf 10134659219)) (node (lf 11745452199) (lf 1008918473160097816) (lf 11745452199) (lf 11745452199)) (node (lf 1495237412451287052) (lf 9150611986836148224064) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856913457) (lf 7969786148149640167432) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14698143899) (lf 918833285130780683) (lf 936845486496284720) (lf 14698143899)) (node (lf 101717107859607) (lf 8412634117704157593628) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609906966728) (lf 1117018066544164964) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3514795) (lf 7453178237092054122508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3350935) (lf 855765300040679444) (lf 1597603)) (node (lf 2617548835) (lf 1035940071326973963) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 9150620983040286703660) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 104465013653546) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7969876227838769135638) (lf 7527046280383705464964)) (node (lf 10994466657705893576714) (lf 1026906483658555416) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333745223) (lf 981896881167237174) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 6051207670890045292552) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516339626131) (lf 85770967367708) (lf 7453250307880231714852) (lf 99516339626131)) (node (lf 106114751783085) (lf 1035951066443415576) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 1080983770759037000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 8191237149027105013768) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682651) (lf 1080962875676033076) (lf 936859785516154954) (lf 121506840682651)) (node (lf 136902151184565) (lf 8855446047466539712540) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832672917) (lf 87970057289736) (lf 14832672917) (lf 14832672917)) (node (lf 3293455) (lf 7305676342096147333132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 1071938082557460500) (lf 11074117765)) (node (lf 55528894275619) (lf 123159932829703) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 8486367063997741006900) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 13960151120) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695879) (lf 9060401163) (lf 6272613645666841002010) (lf 1695879)) (node (lf 1351106279510409228) (lf 864790088797028376) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119310502125765) (lf 7527172407557188288576) (lf 119310502125765) (lf 119310502125765)) (node (lf 129757540335786) (lf 7305604282303086018568) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 84023517438318590189256710) (lf 1116978478555529244) (lf 891813892429758502) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 8486276978811053899804) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 1008926176989413452) (lf 16040730831) (lf 16040730831)) (node (lf 25233924184) (lf 972852293282758664) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214846491) (lf 1008906381149601846) (lf 972881980096708670) (lf 2214846491)) (node (lf 103366039781530) (lf 8855247897879028072492) (lf 103366039781530) (lf 103366039781530)) (node (lf 53332287348761) (lf 9396092940) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 7674728317161321299980) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 6125057705276382412822) (lf 40133852274697)) (node (lf 15369281669) (lf 1035951068658057312) (lf 15369281669) (lf 15369281669)) (node (lf 15369576645) (lf 119858847727668) (lf 15369576645) (lf 15369576645)) (node (lf 57731139018789) (lf 130855843250256) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9731940489) (lf 109960491499544) (lf 7674584212968361459744) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 119859652853784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1486230763019452426) (lf 1008911876090413120) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1648378493358686254) (lf 7969732104954111623176) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 48930482233353) (lf 119858311290924) (lf 891813892698193962) (lf 48930482233353)) (node (lf 101716973625493) (lf 8412535038512355262492) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553310987325458780586000) (lf 131956025983062) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16510730430) (lf 6051207673089068548108) (lf 16510730430) (lf 16510730430))) (node (node (lf 14966579355) (lf 105562176667712) (lf 8191327255104513048646) (lf 14966579355)) (node (lf 1432179870104207390) (lf 8855301941074556616748) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 122610245066955) (lf 10067181590) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 7453160227091591118868) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 8191075026037589147668) (lf 1138821)) (node (lf 123708011454623) (lf 1008916276754251848) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028256) (lf 1026940573351444524) (lf 175926223028256) (lf 175926223028256)) (node (lf 1576312652513787934) (lf 108862657576996) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 42334217805837) (lf 3457383) (lf 882806692101259286) (lf 42334217805837)) (node (lf 12416589989) (lf 1117019160754192486) (lf 12416589989) (lf 12416589989)) (node (lf 8486430125394151096454) (lf 9150666023434607001652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 5903624711100845686792) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 136348502523928) (lf 7453376406470775062560) (lf 10403111059)) (node (lf 16040452263) (lf 1117004865827602456) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323595) (lf 981896882375196744) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792662138928) (lf 891813890416492552) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 18143888236565) (lf 119858847449095) (lf 972881985465417790) (lf 18143888236565)) (node (lf 7010591510958326464662) (lf 119857237114908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906933904) (lf 8486529217773582450784) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227913) (lf 7305631306099873546252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 882786897804951572) (lf 2483101701)) (node (lf 11476967587) (lf 14630436875) (lf 11476967587) (lf 11476967587)) (node (lf 869298094524989600) (lf 819754093999734836) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1585320401457315872) (lf 130853293113386) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 647215) (lf 3473785) (lf 8191246163922941165590) (lf 647215)) (node (lf 1417387) (lf 810742494416699416) (lf 1417387) (lf 1417387)) (node (lf 57729796874309) (lf 1035927976699150390) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 828744803935240200) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10537312389) (lf 119857237549084) (lf 7305703376888051138596) (lf 10537312389)) (node (lf 12953460909) (lf 1080989262411497496) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 8855446071655795523656) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7674737322161552801800) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230797) (lf 1116991671687872523) (lf 114361558171728) (lf 121506572230797)) (node (lf 12819341483) (lf 9150611967044938924060) (lf 12819341483) (lf 12819341483)) (node (lf 120960776175764) (lf 81373255860236) (lf 120960776175764) (lf 120960776175764)) (node (lf 3162391) (lf 765688909446594572) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 693636812966674454) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 125358956118027) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505150531) (lf 900818887292551220) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013431976446263456) (lf 15973417070) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7600842271574581133446) (lf 85770966892568) (lf 7305658335394219212826) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 119858847449112) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 8412616123096857378880) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941709) (lf 6493974564656153624584) (lf 1941709) (lf 1941709))) (node (node (lf 100065692762246) (lf 819749699241558060) (lf 101166210678822) (lf 100065692762246)) (node (lf 12282388627) (lf 7084360458003596869660) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 8486511192379956658252) (lf 14966972615) (lf 14966972615)) (node (lf 16712122552) (lf 5534689831825006821388) (lf 16712122552) (lf 16712122552))) (node (node (lf 2080595991) (lf 1026920779927552054) (lf 891820485338775620) (lf 2080595991)) (node (lf 1548461) (lf 981884785868062764) (lf 1548461) (lf 1548461)) (node (lf 66526963769417) (lf 108861583835156) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 7969885229540465754124) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205143286557491204) (lf 3162463) (lf 7453223278585886048278) (lf 9740205143286557491204)) (node (lf 1368103) (lf 1117015860944044043) (lf 1368103) (lf 1368103)) (node (lf 13758931077) (lf 1080962874132316212) (lf 13758931077) (lf 13758931077)) (node (lf 1603338648727093284) (lf 14899019870) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10805715081) (lf 14630838296) (lf 7969741125347505913888) (lf 10805715081)) (node (lf 4228259887) (lf 1080969471201902616) (lf 4228259887) (lf 4228259887)) (node (lf 13893198019) (lf 1116998268757917760) (lf 13893198019) (lf 13893198019)) (node (lf 16175194287) (lf 7305658325498614562824) (lf 16175194287) (lf 16175194287))) (node (node (lf 10330573015638421438472) (lf 1035922479140667403) (lf 891806191687614506) (lf 10330573015638421438472)) (node (lf 846776247694688404) (lf 981890282352541724) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709085573321) (lf 1080987063388209238) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162371) (lf 7231799293808627335180) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 1008911878707740736) (lf 1071965570348154950) (lf 1318945)) (node (lf 12953575599) (lf 981894681472860204) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867162) (lf 12349292570) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 675621314945531924) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 693635713455046676) (lf 155653)) (node (lf 35736342732825) (lf 1080969472745799744) (lf 1071975465952804952) (lf 35736342732825)) (node (lf 12953575583) (lf 981896880496148524) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 90170691190816) (lf 14832853197) (lf 14832853197))) (node (node (lf 1138699) (lf 3440993) (lf 7010510428015306260502) (lf 1138699)) (node (lf 10847144912192639614982) (lf 1080989263955099748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47833655337027) (lf 1080983769416859700) (lf 47833655337027) (lf 47833655337027)) (node (lf 1062975421309026468) (lf 6272523563778688778248) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14027202705) (lf 123151744958475) (lf 882806692772347936) (lf 14027202705)) (node (lf 4228243495) (lf 1008916274136809496) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 1117012567241195584) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 6494019600652427411464) (lf 16040911055) (lf 16040911055))) (node (node (lf 87421711769747) (lf 819754097288069172) (lf 7305766433879904206896) (lf 87421711769747)) (node (lf 170428463505446) (lf 9150449837458353291292) (lf 170428463505446) (lf 170428463505446)) (node (lf 114912724066449) (lf 1080990361923141718) (lf 114912724066449) (lf 114912724066449)) (node (lf 3252619) (lf 675616916899020812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 3408183) (lf 792714905257377812) (lf 1335431)) (node (lf 864779649745649808) (lf 1035937872303685643) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691421857) (lf 8486511174787770613804) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195679) (lf 12349390886) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112711552868493) (lf 3342703) (lf 999900282413105174) (lf 112711552868493)) (node (lf 101166882275492) (lf 810733698323546136) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 7305577260705321746440) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7748434236364146507923) (lf 810733698323546123) (lf 909815092638990368) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 131948912230424) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306155323589) (lf 1008916274136924232) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507191877809) (lf 101164197412872) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1279039888305635348) (lf 1008905281637974068) (lf 972885284000301124) (lf 1279039888305635348)) (node (lf 9076653868811560468630) (lf 1008926173768187932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569923) (lf 9150666047623862812768) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 7969732107153134878732) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 891794097059708948) (lf 2483200005)) (node (lf 15235080355) (lf 126452897726550) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 9150404814656219037748) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 114361021104176) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1433745) (lf 3416479) (lf 909809595080851478) (lf 1433745)) (node (lf 26941055131685) (lf 94563771711512) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333810761) (lf 1117012566570106934) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040878283) (lf 7674521149379438624776) (lf 16040878283) (lf 16040878283))) (node (node (lf 30238247673875) (lf 1026906483658555403) (lf 7674728330355460833316) (lf 30238247673875)) (node (lf 12953460881) (lf 6641602571436743295004) (lf 12953460881) (lf 12953460881)) (node (lf 7449731147) (lf 8855473093253559795784) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7674755336560062316552) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386137229) (lf 900819990092513334) (lf 130854232637544) (lf 103914386137229)) (node (lf 12819259563) (lf 7379508371979579588652) (lf 12819259563) (lf 12819259563)) (node (lf 1540282755513507910) (lf 96766418878476) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3326231) (lf 891813890684928012) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3440973) (lf 7010483406417541988374) (lf 319495)) (node (lf 99517413499043) (lf 131956026204272) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 8855337974269622157364) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 13154189380) (lf 15369789603) (lf 15369789603))) (node (node (lf 5435957261) (lf 98965106622488) (lf 7305793443383040573466) (lf 5435957261)) (node (lf 130304007577741) (lf 1116991671687872536) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 981896881838325824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676941) (lf 7674566185375712411656) (lf 15906676941) (lf 15906676941))) (node (node (lf 48929945346069) (lf 900814488306286603) (lf 7969885243834116915238) (lf 48929945346069)) (node (lf 20669964308) (lf 8412526031313100505116) (lf 20669964308) (lf 20669964308)) (node (lf 53331750395977) (lf 9150611993433217990732) (lf 53331750395977) (lf 53331750395977)) (node (lf 1810621) (lf 7231790286609372577804) (lf 1810621) (lf 1810621))) (node (node (lf 6375858207) (lf 1080963975456096310) (lf 8781623064364780814404) (lf 6375858207)) (node (lf 12685058221) (lf 7379562415175108132908) (lf 12685058221) (lf 12685058221)) (node (lf 16711950553) (lf 93468555034646) (lf 16711950553) (lf 16711950553)) (node (lf 3211553) (lf 5903633724897170210836) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 6493974571253223391252) (lf 286731)) (node (lf 53328528744465) (lf 918844284206678088) (lf 53328528744465) (lf 53328528744465)) (node (lf 1564847) (lf 119858310856748) (lf 1564847) (lf 1564847)) (node (lf 15101304989) (lf 108862389141536) (lf 15101304989) (lf 15101304989))) (node (node (lf 614411) (lf 3539297) (lf 8191102048734865047574) (lf 614411)) (node (lf 15503581351) (lf 1117018061242564708) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 8855446060660679245876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 7305541231908302716936) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 125353654517784) (lf 972878685319921696) (lf 1812111379)) (node (lf 11879702695) (lf 1117002666804314136) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920104516) (lf 9150593972437638709312) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911023) (lf 7231916385199915925512) (lf 16040911023) (lf 16040911023))) (node (node (lf 120407060603027) (lf 900818890580885556) (lf 7969885249331675054128) (lf 120407060603027)) (node (lf 105015777091763) (lf 8486403079600620503068) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085524113) (lf 1117015867520909408) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326211) (lf 828747003226963980) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3244351) (lf 972878684514615316) (lf 1597579)) (node (lf 1008911880453079184) (lf 1117002666804314123) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557171377) (lf 8855464070661142249516) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070879) (lf 130853024677926) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552966797) (lf 3482023) (lf 7305793441184017317910) (lf 112711552966797)) (node (lf 101166882259080) (lf 85767678558232) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852103) (lf 981894682143948854) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642343) (lf 8191020976244990836744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 29139004497941) (lf 864776899422322716) (lf 1071944679627227168) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 131956025983000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130305886822541) (lf 1008926176720977992) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085498367919390896) (lf 7453367386077380771848) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88521223397525) (lf 1026919680415924276) (lf 999907981276201030) (lf 88521223397525)) (node (lf 136902151184567) (lf 1117012564825276444) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832836805) (lf 9150666050922397696102) (lf 14832836805) (lf 14832836805)) (node (lf 3211535) (lf 6494019602851450667020) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 936830093333495828) (lf 11074084997)) (node (lf 1351717) (lf 131950724382806) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 981890283963154484) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 13154844740) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1695883) (lf 98965106622475) (lf 972859989864153110) (lf 1695883)) (node (lf 1351106279510458404) (lf 1035922479140667416) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99135754527527676485877828) (lf 9150611981338590085174) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857723248842) (lf 8781325793804024987656) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 47832446984211) (lf 1080949681536499740) (lf 936838889426518052) (lf 47832446984211)) (node (lf 8855301943827497320592) (lf 981879287236100124) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027448523) (lf 1026932871938097228) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 8191291192222633558024) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 100061329932299) (lf 891817186803892286) (lf 8117414157133615939724)) (node (lf 104466222563498) (lf 8264952087519248678956) (lf 104466222563498) (lf 104466222563498)) (node (lf 1777753) (lf 111060070252556) (lf 1777753) (lf 1777753)) (node (lf 3522841) (lf 101164465848332) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 3178833) (lf 8191075027137100775446) (lf 1368199)) (node (lf 15369347237) (lf 136354072715384) (lf 15369347237) (lf 15369347237)) (node (lf 13758963909) (lf 8412634130898297126964) (lf 13758963909) (lf 13758963909)) (node (lf 1859779) (lf 13556842570) (lf 1859779) (lf 1859779))) (node (node (lf 3288604689) (lf 105557411430411) (lf 891797395594592282) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 900825483422728216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882211803272) (lf 8855355995265201438784) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129856897103) (lf 6272631650169745866760) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 18143619751945) (lf 94567328825388) (lf 7305703380186586021930) (lf 18143619751945)) (node (lf 101716973740181) (lf 7084369465202851627036) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 123159932829782) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577716415) (lf 666609717644263436) (lf 16577716415) (lf 16577716415))) (node (node (lf 14966595743) (lf 900825487919087680) (lf 7969930297422576746566) (lf 14966595743)) (node (lf 35738356211759) (lf 8265006130714777223212) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350219) (lf 107762206408726) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227941) (lf 6493929535256949604372) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 7453205263087864905748) (lf 548899)) (node (lf 87046200935750735069642768) (lf 119860190306376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 1080958476085805100) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 130852622024736) (lf 1826911) (lf 1826911))) (node (node (lf 1663115) (lf 3506533) (lf 7305703369191469744150) (lf 1663115)) (node (lf 12416508069) (lf 1080990363735162982) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520195) (lf 9150611980239078457396) (lf 127007083520195) (lf 127007083520195)) (node (lf 1612349146718330918) (lf 630578721601978376) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 10403094675) (lf 131950455947288) (lf 7674728328156437577760) (lf 10403094675)) (node (lf 12819226795) (lf 1026932871938015256) (lf 12819226795) (lf 12819226795)) (node (lf 1495239061920055308) (lf 8855473088855513284672) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856716849) (lf 792708308187611144) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14698111123) (lf 98965106901044) (lf 972874283515314224) (lf 14698111123)) (node (lf 135802102669479) (lf 8486421093999130017820) (lf 135802102669479) (lf 135802102669479)) (node (lf 8265082710607389065360) (lf 1080990369036763238) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3547567) (lf 7969687071156861091852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7305793440084505690132) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 1117004866834595916) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305118384) (lf 9150666019036560490540) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332689952801) (lf 111062083518506) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 882787997316579350) (lf 7527046286980976582794)) (node (lf 1342097980609806346) (lf 1035913683047514136) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 48933166964745) (lf 8412634131997808754742) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227529) (lf 6124994647185017716744) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10537312403) (lf 85771235803164) (lf 7969759141945038684196) (lf 10537312403)) (node (lf 12953460911) (lf 1080987063388209176) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898083468) (lf 1117012567778066504) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 882780300735184904) (lf 2023635) (lf 2023635))) (node (node (lf 86322065875085) (lf 1080962874132037643) (lf 972888582535184458) (lf 86322065875085)) (node (lf 16711622837) (lf 9150593952646429409308) (lf 16711622837) (lf 16711622837)) (node (lf 120960776290500) (lf 12349145096) (lf 120960776290500) (lf 120960776290500)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 5903651740395191353366) (lf 13221601413)) (node (lf 55528894341157) (lf 123159932829707) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 8855301945472603127860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764496) (lf 14497022040) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1433759) (lf 123154362793995) (lf 7305631313796454940698) (lf 1433759)) (node (lf 103915728511147) (lf 900818886352863256) (lf 103915728511147) (lf 103915728511147)) (node (lf 110514274869385) (lf 900825484362317888) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857051963562) (lf 7969687068957837836296) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 84023517546408279848181766) (lf 1116978477548142603) (lf 936849888703545382) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 8855211860285916020764) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 1026940575498928204) (lf 13893198023) (lf 13893198023)) (node (lf 206716307046488) (lf 8781623031379431981064) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2214846487) (lf 1008906378532012043) (lf 7674737355146901635140) (lf 2214846487)) (node (lf 104465551409306) (lf 9150395803058917769260) (lf 104465551409306) (lf 104465551409306)) (node (lf 66526426882121) (lf 82473304375316) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 882782499758440460) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9739988966106397196292) (lf 3408215) (lf 828752501456273430) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1035951066443415563) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 1008905279020646452) (lf 13490495621) (lf 13490495621)) (node (lf 195720049893444) (lf 122060286967896) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 10805715085) (lf 112159246352408) (lf 828753601639006240) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 1008911876090232856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893214411) (lf 1026926274868330560) (lf 13893214411) (lf 13893214411)) (node (lf 16175194343) (lf 738665112659066888) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573015638421454868) (lf 1008900880973791243) (lf 7969876238833885413418) (lf 10330573015638421454868)) (node (lf 103915996881045) (lf 8855256896282189807644) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553901283135817486237712) (lf 136354072559702) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510599358) (lf 6272568601973985820684) (lf 16510599358) (lf 16510599358))) (node (node (lf 12819095703) (lf 105562445103168) (lf 972886378143219782) (lf 12819095703)) (node (lf 1432179870104141854) (lf 9150449846254446313516) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 122610245066907) (lf 130851950936086) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 7674521155976508391444) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 720657311219318804) (lf 1204357)) (node (lf 106113677893777) (lf 1008916277022687304) (lf 106113677893777) (lf 106113677893777)) (node (lf 1441187619047604256) (lf 1035947772606201900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913153249393488019486) (lf 111061680865316) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 891813891356016662) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 1117024658043895920) (lf 11879620745) (lf 11879620745)) (node (lf 1035937878814244998) (lf 7379562420672666271798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720846534) (lf 6124985639985762959368) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013723795) (lf 136347495104523) (lf 7674737335355692335136) (lf 12013723795)) (node (lf 16040583343) (lf 14630436888) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871749) (lf 8265060189303468556360) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657386792661942320) (lf 909828288926007304) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143888236557) (lf 119858848129076) (lf 104465953521726) (lf 18143888236557)) (node (lf 9076653869361651925158) (lf 1008892084881113116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609772716176) (lf 8855464099248444571744) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3260681) (lf 7453205258689818394636) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 7453376399873705295892) (lf 4630585349)) (node (lf 12013838499) (lf 123154362794070) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 981884786404933684) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 12349472816) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 891795196571336726) (lf 81605370723245044590002182)) (node (lf 11745452195) (lf 819749693805658136) (lf 11745452195) (lf 11745452195)) (node (lf 44535120437257) (lf 1008926175513018422) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960227) (lf 7010438362724686807048) (lf 16040960227) (lf 16040960227))) (node (node (lf 12147990677) (lf 1008892084880637959) (lf 7969786163542802956324) (lf 12147990677)) (node (lf 11879686289) (lf 1117018059967332376) (lf 11879686289) (lf 11879686289)) (node (lf 6376005711) (lf 9150593976835685220424) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 7969885227341442498568) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 1116991672963498036) (lf 1071971072872398928) (lf 88521223348365)) (node (lf 12819341467) (lf 8855473069064303984668) (lf 12819341467) (lf 12819341467)) (node (lf 52232775721031) (lf 82472767504396) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211543) (lf 7305703363693911605260) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 6051252714582900473878) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 125358956437604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 981894682009731124) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013430876934635680) (lf 111063425695806) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1187857) (lf 85771235328024) (lf 7305676349792728727578) (lf 1187857)) (node (lf 130303739125925) (lf 1008905279020367896) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 8486403099391829803072) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941677) (lf 828750301493461000) (lf 1941677) (lf 1941677))) (node (node (lf 100066162565254) (lf 819749699509993516) (lf 1071957877524906022) (lf 100066162565254)) (node (lf 1466531) (lf 7379508363183486566428) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 8855446073854818779212) (lf 16040714439) (lf 16040714439)) (node (lf 136905708208312) (lf 5903624713299868942348) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 4228112411) (lf 1035927978913873974) (lf 7969930296323065118788) (lf 4228112411)) (node (lf 1548445) (lf 8264961094718503436332) (lf 1548445) (lf 1548445)) (node (lf 53332287234073) (lf 114359142055956) (lf 53332287234073) (lf 53332287234073)) (node (lf 3473693) (lf 891789699013197836) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205143287027277830) (lf 3293535) (lf 7969732112650693017622) (lf 9740205143287027277830)) (node (lf 30239724199971) (lf 1035953267681312868) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840311429) (lf 1116991671688151092) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 15972810856) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456905) (lf 14629928971) (lf 747685506053357600) (lf 11879456905)) (node (lf 7449485359) (lf 1116998268757737496) (lf 7449485359) (lf 7449485359)) (node (lf 14698537163) (lf 1008926176184107072) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 7453232278088559411208) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 1080958476085461003) (lf 7674755355251759988778) (lf 1269787)) (node (lf 846777897163456660) (lf 8265006121918684200988) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 132505178595529) (lf 1117015860944044118) (lf 132505178595529) (lf 132505178595529)) (node (lf 3187075) (lf 7305586270103599759372) (lf 3187075) (lf 3187075))) (node (node (lf 18144022470681) (lf 1026926277217255488) (lf 972888577166475338) (lf 18144022470681)) (node (lf 12953575583) (lf 8265042159511796252716) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253801626) (lf 108861986488346) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 5903651739295679725588) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 6051252713483388846100) (lf 286725)) (node (lf 53328528777241) (lf 1116998269764829248) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292335) (lf 8265060173910305767468) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 91270202834976) (lf 14832853149) (lf 14832853149))) (node (node (lf 106507) (lf 3473761) (lf 7305658333195195957270) (lf 106507)) (node (lf 10847144912193109417990) (lf 1080989262411497483) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47834058006599) (lf 1117012566435889204) (lf 47834058006599) (lf 47834058006599)) (node (lf 129757741613220) (lf 6493884492663606050824) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 7674638256168252833928) (lf 123154631229464) (lf 891813892027105312) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1026930672914726936) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 8412724209487914467392) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958095) (lf 7305676339897124077576) (lf 1958095) (lf 1958095))) (node (node (lf 10671595675) (lf 864790093561856052) (lf 7674728336952530599984) (lf 10671595675)) (node (lf 170428463505430) (lf 981894680399118364) (lf 170428463505430) (lf 170428463505430)) (node (lf 132506252353741) (lf 1117024657037197398) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260675) (lf 8781325796003048243212) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3424567) (lf 891813891221798932) (lf 1597575)) (node (lf 1008894837821505680) (lf 1080973870792310856) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691389105) (lf 8855446056262632734764) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 104464745218086) (lf 15101321423) (lf 15101321423))) (node (node (lf 95118293049477) (lf 3408241) (lf 101165136936982) (lf 95118293049477)) (node (lf 96768164659336) (lf 864776894657298456) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166964805) (lf 8412580088802280210486) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243941) (lf 7453151213295266594824) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 810733704162213916) (lf 936836690403262496) (lf 1220629)) (node (lf 62126769446957) (lf 136347495612440) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724033677) (lf 1035937872303800392) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 7305766411889671651336) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1279039888305635340) (lf 1008905279020367883) (lf 107764488405060) (lf 1279039888305635340)) (node (lf 106115288719541) (lf 1026940572277702684) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569875) (lf 8855473108646722584676) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 738667311682322444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 7674755343157132083220) (lf 4630814725)) (node (lf 12013887651) (lf 126450683002891) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 7379562419573154644020) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 11812012080) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695889) (lf 3383707) (lf 7969930271034297679894) (lf 1695889)) (node (lf 26941055131661) (lf 119858310512664) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852041) (lf 8412724203990356328502) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040878251) (lf 7969669054559328321544) (lf 16040878251) (lf 16040878251))) (node (node (lf 47830433718291) (lf 1026906486276390940) (lf 7674737337554715590692) (lf 47830433718291)) (node (lf 16174817457) (lf 7084324429206577840156) (lf 16174817457) (lf 16174817457)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 7969903241739952013320) (lf 2023655) (lf 2023655))) (node (node (lf 6936696433977169445004) (lf 918834388602028086) (lf 7969876249829001691198) (lf 6936696433977169445004)) (node (lf 12819259547) (lf 7527082324569524437036) (lf 12819259547) (lf 12819259547)) (node (lf 1540282755513507862) (lf 12349177868) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3408153) (lf 909828289194442764) (lf 3408153) (lf 3408153)))) (node (node (node (lf 581639) (lf 3457357) (lf 7305631311597431685142) (lf 581639)) (node (lf 125905692565667) (lf 136354072559623) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931139) (lf 918833285802065972) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 118760544075846) (lf 1892579) (lf 1892579))) (node (node (lf 2214731785) (lf 98965375057944) (lf 7969876230037792391194) (lf 2214731785)) (node (lf 103915460010125) (lf 864791188308672536) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 8265060184905422045248) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676909) (lf 7969714090555602108424) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619768329) (lf 918828887084204043) (lf 891803992664358950) (lf 18143619768329)) (node (lf 169328347742228) (lf 8486313007608072929308) (lf 169328347742228) (lf 169328347742228)) (node (lf 62127843418185) (lf 8855473095452583051340) (lf 62127843418185) (lf 62127843418185)) (node (lf 15839494332) (lf 7305577262904345001996) (lf 15839494332) (lf 15839494332))) (node (node (lf 10805829787) (lf 1116992772206690358) (lf 999906876395864132) (lf 10805829787)) (node (lf 12685058205) (lf 7527136367765052981292) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 96767089967126) (lf 16711885001) (lf 16711885001)) (node (lf 3244321) (lf 6051207677487115059220) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 828750302298767380) (lf 548875)) (node (lf 53330676293657) (lf 109960223178824) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564831) (lf 1008900880974135340) (lf 1564831) (lf 1564831)) (node (lf 1810637) (lf 114359947362336) (lf 1810637) (lf 1810637))) (node (node (lf 1155211) (lf 3391845) (lf 747680008495218710) (lf 1155211)) (node (lf 15503646887) (lf 1080990361923141639) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 9150593965840568942644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 7453115184498247565320) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 126452897726488) (lf 999900283084193824) (lf 1812127763)) (node (lf 12819243183) (lf 112155958018072) (lf 12819243183) (lf 12819243183)) (node (lf 12248998395249496195084) (lf 8486529200181396406336) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1974385) (lf 7305703361494888349704) (lf 1974385) (lf 1974385))) (node (node (lf 14698127515) (lf 900818886352863243) (lf 891809490222497840) (lf 14698127515)) (node (lf 105015777091751) (lf 8855337961075482624028) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178546321) (lf 1035953273251348580) (lf 132505178546321) (lf 132505178546321)) (node (lf 3449251) (lf 7010456379322219577356) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3277119) (lf 101165002719252) (lf 1335443)) (node (lf 1008911880453062800) (lf 112159514869836) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115557171361) (lf 9150611975841031946284) (lf 106115557171361) (lf 106115557171361)) (node (lf 1008928926708908190) (lf 96768432144426) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 6346382602072256233604) (lf 3539313) (lf 7453367393773962166294) (lf 6346382602072256233604)) (node (lf 1400875) (lf 119857236639768) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243913) (lf 666607518621007880) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 29138736029701) (lf 900805696441352220) (lf 828753601907441700) (lf 29138736029701)) (node (lf 11216124826914795126800) (lf 136354072559640) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854109071898132676) (lf 1026940575230492744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507124760752) (lf 7674728314962298044424) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 88521223397517) (lf 1035926879402246196) (lf 108864000032838) (lf 88521223397517)) (node (lf 16711622839) (lf 8412724189696705167388) (lf 16711622839) (lf 16711622839)) (node (lf 14832836757) (lf 76974940848136) (lf 14832836757) (lf 14832836757)) (node (lf 3244303) (lf 828755799320117260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 972858890352525332) (lf 13221568645)) (node (lf 29140078338083) (lf 136348502523990) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 8265006135112823734324) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961569) (lf 13289062470) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1302663) (lf 100064618266635) (lf 999881587628425238) (lf 1302663)) (node (lf 1351106279510458380) (lf 1080958476085461016) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99135754527527676485861384) (lf 8855473083357955145782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130857723248810) (lf 6125012661583527231496) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 47832447049751) (lf 1080949679992307723) (lf 972867686445547556) (lf 47832447049751)) (node (lf 12282405043) (lf 8264916049926136627228) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 1035940071327055948) (lf 14027448519) (lf 14027448519)) (node (lf 206716307046488) (lf 936823496263729160) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8117414155484147122316) (lf 119858982346806) (lf 909831585313407038) (lf 8117414155484147122316)) (node (lf 104466222563482) (lf 8412526040109193527340) (lf 104466222563482) (lf 104466222563482)) (node (lf 53332287348809) (lf 114358605185036) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 7305766414088694906892) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3244369) (lf 720658410730946582) (lf 1630343)) (node (lf 12148056197) (lf 1026943869403299936) (lf 12148056197) (lf 12148056197)) (node (lf 125907840344261) (lf 8855355988668131672116) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 118761215164496) (lf 1859747) (lf 1859747))) (node (node (lf 5436088337) (lf 105562444922904) (lf 909811794104107034) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 918839882200645656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 9150503900445091135552) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 6493992579054663139336) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48930482233365) (lf 119858310512647) (lf 7969786166841337839658) (lf 48930482233365)) (node (lf 103916265447589) (lf 981884784794320924) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843385361) (lf 125358956118102) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040845503) (lf 5682272791614206427148) (lf 16040845503) (lf 16040845503))) (node (node (lf 10671579287) (lf 918839886160166976) (lf 8191291226307494019142) (lf 10671579287)) (node (lf 35738356211743) (lf 8412580083304722071596) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610379350171) (lf 114359276273686) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 828744804740546580) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 7674566191972782178324) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 119860189790219) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356162593) (lf 1116987273641639980) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690001999) (lf 91270471270436) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1155085) (lf 3539301) (lf 7969786155846221561878) (lf 1155085)) (node (lf 12416589991) (lf 1117019160485757030) (lf 12416589991) (lf 12416589991)) (node (lf 127007486189767) (lf 8855473082258443518004) (lf 127007486189767) (lf 127007486189767)) (node (lf 1612345848116068390) (lf 5534689829625983565832) (lf 1612345848116068390) (lf 1612345848116068390))) (node (node (lf 12013707411) (lf 131948911722507) (lf 7969876233336327274528) (lf 12013707411)) (node (lf 16040452267) (lf 1035940071326973976) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 9150620994035402981440) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 855785093397463048) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8043492070650799079562) (lf 98961818288139) (lf 909831590682116158) (lf 8043492070650799079562)) (node (lf 135802102669463) (lf 8855355975473992138780) (lf 135802102669463) (lf 135802102669463)) (node (lf 8855378520966094717072) (lf 1117019166055792742) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3178761) (lf 6272613637970259607564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3408193) (lf 7453367392674450538516) (lf 872488965)) (node (lf 2886000675) (lf 1117004865827602443) (lf 2886000675) (lf 2886000675)) (node (lf 869299194305118368) (lf 7084369478396991160372) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332287299617) (lf 114360618450986) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7674737329858134196246) (lf 7527046286980775231620)) (node (lf 11745468587) (lf 1080949679992307736) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 9150503894947532996662) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 6272568599774962565128) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12147925139) (lf 119857237516316) (lf 8191120070829955956772) (lf 12147925139)) (node (lf 16174686383) (lf 1117015860944044056) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 8412724213885960978504) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 8781532959386884407304) (lf 2023603) (lf 2023603))) (node (node (lf 103914386186389) (lf 1080962875944468532) (lf 111063023288394) (lf 103914386186389)) (node (lf 16711688377) (lf 8486529180390187106332) (lf 16711688377) (lf 16711688377)) (node (lf 120960776290452) (lf 108860778528776) (lf 120960776290452) (lf 120960776290452)) (node (lf 3522835) (lf 7674611223571009454092) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11074183301) (lf 3490121) (lf 828747003898052630) (lf 11074183301)) (node (lf 55528357404677) (lf 123159933182048) (lf 55528357404677) (lf 55528357404677)) (node (lf 1613893) (lf 9150449850652492824628) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 14899675230) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1695903) (lf 126452897726475) (lf 6272631660065350516762) (lf 1695903)) (node (lf 97318390292621) (lf 918833285130780696) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013063) (lf 981894682815037504) (lf 119311039013063) (lf 119311039013063)) (node (lf 1974509) (lf 693629116385280008) (lf 1974509) (lf 1974509))) (node (node (lf 819742003734659206) (lf 1116978478823964700) (lf 972878685722574886) (lf 819742003734659206)) (node (lf 1499315) (lf 9150359765465805717532) (lf 1499315) (lf 1499315)) (node (lf 14966972619) (lf 1080983771027472460) (lf 14966972619) (lf 14966972619)) (node (lf 136905775325369) (lf 999873891047030792) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228128799) (lf 1026920779659116598) (lf 7969885260326791331908) (lf 4228128799)) (node (lf 1581245) (lf 7379517379178834346028) (lf 1581245) (lf 1581245)) (node (lf 48934106505241) (lf 90169885884436) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326235) (lf 7453376395475658784780) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 7231862349700968775702) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 1080987064931844192) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 1026919677798563892) (lf 125907571875973) (lf 125907571875973)) (node (lf 195720049893412) (lf 14496366680) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 11879456909) (lf 112159514787864) (lf 7305658338692754096160) (lf 11879456909)) (node (lf 3288719403) (lf 1026926274868150296) (lf 3288719403) (lf 3288719403)) (node (lf 13758980291) (lf 1035933474257289280) (lf 13758980291) (lf 13758980291)) (node (lf 1974511) (lf 828753600028393480) (lf 1974511) (lf 1974511))) (node (node (lf 10330573011789929414664) (lf 1026915279751708683) (lf 7674737340853250474026) (lf 10330573011789929414664)) (node (lf 846777897163571364) (lf 7379562406379015110684) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 101553901350691461298454544) (lf 1026943867054456918) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15973728446) (lf 6493929530858903093260) (lf 15973728446) (lf 15973728446))) (node (node (lf 14966579351) (lf 119859653435456) (lf 8781623065464292442182) (lf 14966579351)) (node (lf 1432179319744348190) (lf 7527172396562072010796) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122610245001371) (lf 93468823470106) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 7969669061156398088212) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 7305658332095684329492) (lf 1335429)) (node (lf 123705863938193) (lf 1026930675263766600) (lf 123705863938193) (lf 123705863938193)) (node (lf 1441187619047604256) (lf 1080983768879988780) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1576312102153994270) (lf 114360215797796) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 81000833945388945089052676) (lf 3162479) (lf 909828289865531414) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 1117024657037197323) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177416278150) (lf 7527136373262611120182) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108016365720846502) (lf 6493920521460625080328) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161207443) (lf 136348770959384) (lf 7969885240535582031904) (lf 14161207443)) (node (lf 1450033) (lf 123151745466392) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 8412634141893413404744) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792259289136) (lf 936849886690279432) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 15944730714125) (lf 119858847449099) (lf 891820490707484740) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 1026906483659030556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794259) (lf 9150612004428334268512) (lf 1794259) (lf 1794259)) (node (lf 3293449) (lf 7674566187574735667212) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 7674737328758622568468) (lf 1409392645)) (node (lf 15235063971) (lf 125353386082390) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 8264961099116549947444) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 104465416306736) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1187979) (lf 3539321) (lf 8781541974282720559126) (lf 1187979)) (node (lf 1433771) (lf 864785690750451736) (lf 1433771) (lf 1433771)) (node (lf 57730333745221) (lf 1026940574022533174) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960203) (lf 7231799291609604079624) (lf 16040960203) (lf 16040960203))) (node (node (lf 12147925125) (lf 1008892087498440732) (lf 792723701350400036) (lf 12147925125)) (node (lf 16174686381) (lf 1080990361923141656) (lf 16174686381) (lf 16174686381)) (node (lf 7449747535) (lf 8486529204579442917448) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 8191246156226359771144) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 103914654638229) (lf 864791193073483830) (lf 999917876880851032) (lf 103914654638229)) (node (lf 12685041835) (lf 9150620974244193681436) (lf 12685041835) (lf 12685041835)) (node (lf 52232775720983) (lf 87970325725196) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 7969786150348663422988) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3293515) (lf 6125039690877872898070) (lf 1105927)) (node (lf 11611185315) (lf 126458468032614) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150469) (lf 8265042163909842763828) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504023779) (lf 114361960628286) (lf 15504023779) (lf 15504023779))) (node (node (lf 1140957193) (lf 94567060045848) (lf 7453250302382673575962) (lf 1140957193)) (node (lf 103915460059277) (lf 1026919677798285336) (lf 103915460059277) (lf 103915460059277)) (node (lf 119310502109321) (lf 8855337980866691924032) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177957) (lf 7010483398720960593928) (lf 16175177957) (lf 16175177957))) (node (node (lf 819742003734659206) (lf 864785695515344940) (lf 7674728331454972461094) (lf 819742003734659206)) (node (lf 1466515) (lf 7527082315773431414812) (lf 1466515) (lf 1466515)) (node (lf 16040845519) (lf 9150593979034708475980) (lf 16040845519) (lf 16040845519)) (node (lf 16711876792) (lf 6124985642184786214924) (lf 16711876792) (lf 16711876792))) (node (node (lf 6375596059) (lf 1035927979182309430) (lf 936856481612562500) (lf 6375596059)) (node (lf 12953559221) (lf 8412535047308448284716) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769369) (lf 87970996813846) (lf 66526963769369) (lf 66526963769369)) (node (lf 3490077) (lf 909804097522712588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490004101) (lf 3318163) (lf 738672809240461334) (lf 13490004101)) (node (lf 56628540203047) (lf 1035953265466703883) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543813) (lf 1008926175378800692) (lf 15369543813) (lf 15369543813)) (node (lf 129757741859012) (lf 5534653800828964536328) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 14026940553) (lf 14630871064) (lf 7305676353091263610912) (lf 14026940553)) (node (lf 3154468903) (lf 918844280247222296) (lf 3154468903) (lf 3154468903)) (node (lf 14698504387) (lf 1026940574693621824) (lf 14698504387) (lf 14698504387)) (node (lf 16175194319) (lf 7674593206973476683784) (lf 16175194319) (lf 16175194319))) (node (node (lf 10404098780955983101962) (lf 1116987274648551468) (lf 972870984980430890) (lf 10404098780955983101962)) (node (lf 1499191) (lf 8412580074508629049372) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 1035953265466703958) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195139) (lf 7453160222693544607756) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749209) (lf 1026926274868150283) (lf 972891875701358672) (lf 35736342749209)) (node (lf 1581247) (lf 8486403088396713525292) (lf 1581247) (lf 1581247)) (node (lf 990912328639266970) (lf 111061009776666) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 6125012668180596998164) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 6125039689778361270292) (lf 548869)) (node (lf 53330676293661) (lf 1116998268757737483) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292319) (lf 8855355984270085161004) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 96767761055776) (lf 1843421) (lf 1843421))) (node (node (lf 221195) (lf 3490145) (lf 7674593214670058078230) (lf 221195)) (node (lf 12282290339) (lf 1117018060974129252) (lf 12282290339) (lf 12282290339)) (node (lf 56630687899719) (lf 8412724202890844700724) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 828739306377019400) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 125353386082328) (lf 909828290536620064) (lf 1204243)) (node (lf 7449600047) (lf 1035937872303685656) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 8486511185782886891584) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958063) (lf 7969759126551875895304) (lf 1958063) (lf 1958063))) (node (node (lf 120407194837147) (lf 864790088797028363) (lf 7969876242132420296752) (lf 120407194837147)) (node (lf 170427993604118) (lf 8265042150715703230492) (lf 170427993604118) (lf 170427993604118)) (node (lf 132505178579089) (lf 1026943874973335648) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293443) (lf 6125012663782550487052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3522871) (lf 909828289731313684) (lf 1204363)) (node (lf 1008911880453079196) (lf 1080973869248479243) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691389089) (lf 9150593961442522431532) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321375) (lf 114360350015526) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093893) (lf 3441009) (lf 7305766419586253045782) (lf 112710479093893)) (node (lf 101166211170440) (lf 900805692213133336) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259987013) (lf 8855301946572114755638) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 7674512142180183867400) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29138736029715) (lf 819740903148535836) (lf 972865487422292000) (lf 29138736029715)) (node (lf 62125695672337) (lf 123159932829720) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510062301325) (lf 1080973869248593992) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507124990160) (lf 7969849198544423469064) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1279038238836817932) (lf 1008905281906409524) (lf 936857586492899398) (lf 1279038238836817932)) (node (lf 12416639157) (lf 1035947771532460060) (lf 12416639157) (lf 12416639157)) (node (lf 14564352197) (lf 9150621013826612281444) (lf 14564352197) (lf 14564352197)) (node (lf 3260685) (lf 7305658327697637818380) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 909808495569223700) (lf 9463472261)) (node (lf 15235113123) (lf 126453166162006) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 7527136372163099492404) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 130853695766576) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1302667) (lf 9059893259) (lf 936831192845123606) (lf 1302667)) (node (lf 24741897609229) (lf 1008900880973791256) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 8486529194683838267446) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040681643) (lf 8191029983444245594120) (lf 16040681643) (lf 16040681643))) (node (node (lf 47830836387863) (lf 1035913685262712860) (lf 7969885242734605287460) (lf 47830836387863)) (node (lf 16174686353) (lf 7379472334386467536924) (lf 16174686353) (lf 16174686353)) (node (lf 7449731143) (lf 9150666034429723279432) (lf 7449731143) (lf 7449731143)) (node (lf 2023607) (lf 909801898499457032) (lf 2023607) (lf 2023607))) (node (node (lf 8117288054694580748428) (lf 918834388870463542) (lf 7674737351848366751806) (lf 8117288054694580748428)) (node (lf 12819194011) (lf 810742496698466348) (lf 12819194011) (lf 12819194011)) (node (lf 1540279456911376406) (lf 107761535320076) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3424537) (lf 936849886958714892) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122439) (lf 3490125) (lf 7674566193072293806102) (lf 1122439)) (node (lf 12148121765) (lf 136354072682616) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311491) (lf 981896881033019444) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 13288407110) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473609) (lf 100064618266648) (lf 7453376403172240179226) (lf 3288473609)) (node (lf 130303739076749) (lf 1008906378532012056) (lf 130303739076749) (lf 130303739076749)) (node (lf 972888033719779464) (lf 8412634137495366893632) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906480301) (lf 8191075019440519381000) (lf 15906480301) (lf 15906480301))) (node (node (lf 48930482233367) (lf 918828891312324652) (lf 936839988938145830) (lf 48930482233367)) (node (lf 169328347742228) (lf 8855247889082935050268) (lf 169328347742228) (lf 169328347742228)) (node (lf 62128917192781) (lf 9150621000632472748108) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577847519) (lf 7453151215494289850380) (lf 16577847519) (lf 16577847519))) (node (node (lf 10805829783) (lf 1116992772475125814) (lf 7969903275824812474438) (lf 10805829783)) (node (lf 12684992669) (lf 864785692227010604) (lf 12684992669) (lf 12684992669)) (node (lf 136904298930377) (lf 12349259798) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277089) (lf 6124994653782087483412) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 7010483405318030360596) (lf 286739)) (node (lf 53330676293649) (lf 109960491614280) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819292335) (lf 1026915279752052780) (lf 12819292335) (lf 12819292335)) (node (lf 1810589) (lf 118757993938976) (lf 1810589) (lf 1810589))) (node (node (lf 1269899) (lf 3424613) (lf 8781397859094644441110) (lf 1269899)) (node (lf 8486322024707295297670) (lf 1080990363466727526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 8486529193584326639668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1234000593027235859) (lf 126453166161944) (lf 101165808025632) (lf 1234000593027235859)) (node (lf 16040468655) (lf 119860458258456) (lf 16040468655) (lf 16040468655)) (node (lf 1495239061920104460) (lf 8855464081656258527296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913489) (lf 7674638242969750470664) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671579283) (lf 918833289090400308) (lf 909823888732012592) (lf 10671579283)) (node (lf 105015777091735) (lf 981896879422406684) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353681) (lf 1080989269525135460) (lf 132506252353681) (lf 132506252353681)) (node (lf 3482023) (lf 7305604284502109274124) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3309887) (lf 7305766418486741418004) (lf 1597587)) (node (lf 1335331) (lf 1026932871938015243) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 8855473077860397006892) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843297) (lf 12349423658) (lf 1843297) (lf 1843297))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7674728322658879438870) (lf 7526974222789667537028)) (node (lf 10994466657705893576714) (lf 1008892084880637976) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120453641) (lf 9150485880549023481910) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 5903633718300100444168) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182728842672787832836) (lf 918820094950866972) (lf 7305676355290286866468) (lf 10182728842672787832836)) (node (lf 11879702701) (lf 1026943867054456856) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 1035947774485250120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506990543024) (lf 7969876220142187741192) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 103914654638235) (lf 1035926877187244043) (lf 1071965575314260038) (lf 103914654638235)) (node (lf 12953526453) (lf 8486511165991677591580) (lf 12953526453) (lf 12953526453)) (node (lf 14564237461) (lf 82472499068936) (lf 14564237461) (lf 14564237461)) (node (lf 3260687) (lf 7010528436916257636364) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 999880488116797460) (lf 10000375941)) (node (lf 55528357404707) (lf 136348770959446) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161633475) (lf 8412580087702768582708) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 13557497930) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433735) (lf 105562176487435) (lf 1071939182069088278) (lf 1433735)) (node (lf 1351104630041640972) (lf 1116987273641295896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455614661) (lf 9150666024534118629430) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857723052202) (lf 828747002958528520) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 84022336846697872777953286) (lf 1080949681804935196) (lf 7305703377987562766374) (lf 84022336846697872777953286)) (node (lf 1482931) (lf 8412490002516081475612) (lf 1482931) (lf 1482931)) (node (lf 14966989007) (lf 1117004865827684428) (lf 14966989007) (lf 14966989007)) (node (lf 25233924200) (lf 8191327221019652587528) (lf 25233924200) (lf 25233924200))) (node (node (lf 8117414157133615890572) (lf 119858981683211) (lf 936853183077679166) (lf 8117414157133615890572)) (node (lf 104466222497946) (lf 8486313016404165951532) (lf 104466222497946) (lf 104466222497946)) (node (lf 66526963769431) (lf 122055186694156) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 7305793435686459179020) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3342673) (lf 8781370837496880168982) (lf 1122313)) (node (lf 15369412773) (lf 1026943867054456843) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342661) (lf 9150503893848021368884) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 13959495760) (lf 1876069) (lf 1876069))) (node (node (lf 5436219409) (lf 109960223064088) (lf 7305649331493499338784) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 105558888153112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175202411205714526218) (lf 119859653034048) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503521126143398363182) (lf 7305649318299359805448) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 48929945329673) (lf 119858310512651) (lf 792726999885283370) (lf 48929945329673)) (node (lf 103916265447573) (lf 8264961085922410414108) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192721) (lf 126458467762262) (lf 62128917192721) (lf 62128917192721)) (node (lf 16510730462) (lf 5903633720499123699724) (lf 16510730462) (lf 16510730462))) (node (node (lf 12819095707) (lf 918839886428602432) (lf 936857581124190278) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 8486367059599694495788) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 121510733373595) (lf 118757322850326) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 7305586274501646270484) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 7969714097152671875092) (lf 1106053)) (node (lf 123705863954589) (lf 119860190339144) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926223028272) (lf 1008926174841929772) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690001951) (lf 12349374500) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 42333143965709) (lf 3359079) (lf 792716004769005590) (lf 42333143965709)) (node (lf 12416508041) (lf 1117019159478976523) (lf 12416508041) (lf 12416508041)) (node (lf 927851487757353094) (lf 9150620987438333214772) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941383) (lf 5682263782215928414216) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161191059) (lf 131950724382744) (lf 882793494874718240) (lf 14161191059)) (node (lf 12819226791) (lf 1080976068271767576) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301387) (lf 9150666030031676768320) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657386792662138960) (lf 882806691161735176) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1286173) (lf 98965375336500) (lf 936853188446388286) (lf 1286173)) (node (lf 105015642841255) (lf 9150503880653881835548) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609906966672) (lf 1117024663613931632) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3211529) (lf 828750301761896460) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 7674728321559367811092) (lf 1409359877)) (node (lf 11208532131) (lf 14630838358) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305052832) (lf 7379517383576880857140) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457315920) (lf 11409358890) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 647185) (lf 3449251) (lf 7969885235038023893014) (lf 647185)) (node (lf 11611234467) (lf 1116978477548142616) (lf 11611234467) (lf 11611234467)) (node (lf 48933703852101) (lf 119858981945398) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642313) (lf 6493929528659879837704) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339626117) (lf 119857236639755) (lf 765702103586127908) (lf 99516339626117)) (node (lf 132504104607919) (lf 1035953265466703896) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465227) (lf 8486511190180933402696) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 7453376393276635529224) (lf 1859795) (lf 1859795))) (node (node (lf 103914386186381) (lf 1116991672695062580) (lf 972891881070067792) (lf 103914386186381)) (node (lf 1116998273120780468) (lf 8855464061865049227292) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 120960373522580) (lf 9127657480) (lf 120960373522580) (lf 120960373522580)) (node (lf 3195157) (lf 7969759128750899150860) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 7305604289999667413014) (lf 13221666949)) (node (lf 55528894275589) (lf 125358956118023) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530236715075) (lf 7527172400960118521908) (lf 55530236715075) (lf 55530236715075)) (node (lf 1013431976714698912) (lf 1507432) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1695919) (lf 136348502523915) (lf 7305649328194964455450) (lf 1695919)) (node (lf 103915460059301) (lf 98961818288152) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502125705) (lf 8265042170506912530496) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941733) (lf 6125039683181291503624) (lf 1941733) (lf 1941733))) (node (node (lf 86871553228934) (lf 810742494416699403) (lf 999900283486847014) (lf 86871553228934)) (node (lf 12282388643) (lf 6715425576528734748700) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 1117012568046501964) (lf 16040714443) (lf 16040714443)) (node (lf 16712122584) (lf 1071931485487693832) (lf 16712122584) (lf 16712122584))) (node (node (lf 6375612447) (lf 1026920777309929483) (lf 8191246189211708604484) (lf 6375612447)) (node (lf 1548469) (lf 7527091331768779194412) (lf 1548469) (lf 1548469)) (node (lf 66526426882073) (lf 12349243412) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391773) (lf 7674737324360576057356) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 7305649325995941199894) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 1117015861950873696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369609413) (lf 1035926877187522612) (lf 15369609413) (lf 15369609413)) (node (lf 195719848296484) (lf 130856380121176) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 14026940557) (lf 9060401176) (lf 7674593220167616217120) (lf 14026940557)) (node (lf 3288719399) (lf 1035933474257109016) (lf 3288719399) (lf 3288719399)) (node (lf 14698520779) (lf 1080969471202082880) (lf 14698520779) (lf 14698520779)) (node (lf 16175194319) (lf 7231871349203642138632) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573015638421454856) (lf 1035922481355735084) (lf 7969885246033140170794) (lf 10330573015638421454856)) (node (lf 846777897163571348) (lf 864776896133988380) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 132505178595533) (lf 1035951066443415638) (lf 132505178595533) (lf 132505178595533)) (node (lf 135255903944894) (lf 828744804203675660) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14966841503) (lf 119859652853771) (lf 999907975907491910) (lf 14966841503)) (node (lf 12953575607) (lf 900814489246040108) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867210) (lf 96767358402586) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 8191029990041315360788) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 747678908983590932) (lf 1597573)) (node (lf 123708011454621) (lf 1026930672914726923) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926222913568) (lf 1117012565899018284) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195727) (lf 130852890460196) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 936849887629803542) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 1117024658312331376) (lf 12416589961) (lf 12416589961)) (node (lf 1035941177349128326) (lf 864791189785149494) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071983720075411622) (lf 828743704423596040) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013756563) (lf 774704900767711243) (lf 891800694129475616) (lf 12013756563)) (node (lf 35737416622125) (lf 125351037157400) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793849485) (lf 9150503904843137646664) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192107217) (lf 972878683709308936) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18143888187405) (lf 119858848161844) (lf 909834889216999492) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 1080949679992782876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 8855473106447699329120) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 720652913172807692) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 7969885233938512265236) (lf 2483134469)) (node (lf 11476983971) (lf 125351037157387) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 8412535051706494795828) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 108863462883376) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1187975) (lf 3187075) (lf 7674755344256643710998) (lf 1187975)) (node (lf 1400995) (lf 900814488306286616) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 1035947773277290550) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960171) (lf 7305586267904576503816) (lf 16040960171) (lf 16040960171))) (node (node (lf 810733704834072708) (lf 1008892084880637963) (lf 891813892295540772) (lf 810733704834072708)) (node (lf 106114751766673) (lf 1117019159478976536) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302214727) (lf 8855464086054305038408) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 891787499989942280) (lf 2040055) (lf 2040055))) (node (node (lf 121506840682645) (lf 864791193341919286) (lf 118759604682840) (lf 121506840682645)) (node (lf 12685041819) (lf 9150666010240467468316) (lf 12685041819) (lf 12685041819)) (node (lf 48934106488855) (lf 90169349013516) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 792710507210866700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 73735) (lf 3342667) (lf 6493974572352735019030) (lf 73735)) (node (lf 12148056227) (lf 126458467762187) (lf 12148056227) (lf 12148056227)) (node (lf 11953832472922519257092) (lf 8412616116499787612212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876195) (lf 12751536190) (lf 1876195) (lf 1876195))) (node (node (lf 2214731789) (lf 94560952975371) (lf 891813891624452122) (lf 2214731789)) (node (lf 103915728511141) (lf 1035926877187244056) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013001) (lf 9150485886046581620800) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177933) (lf 7231844327605877866504) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143619768341) (lf 864785690750451723) (lf 7969876236634862157862) (lf 18143619768341)) (node (lf 1482805) (lf 981883685282676764) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 8486529206778466173004) (lf 1712209) (lf 1712209)) (node (lf 1941725) (lf 6272559594774731063308) (lf 1941725) (lf 1941725))) (node (node (lf 4228112407) (lf 1080963975187660854) (lf 8191327254005001420868) (lf 4228112407)) (node (lf 12953559213) (lf 8855256905078282829868) (lf 12953559213) (lf 12953559213)) (node (lf 66526426767385) (lf 90170020102166) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522845) (lf 972854492306014220) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13490069641) (lf 3342687) (lf 6494001593950499291158) (lf 13490069641)) (node (lf 10846928735012479320070) (lf 1035953267949748324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 1026940573888315444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741858980) (lf 5903588682303826657288) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 11879587985) (lf 123151744958471) (lf 7305703374689027883040) (lf 11879587985)) (node (lf 4228243499) (lf 109956934729752) (lf 4228243499) (lf 4228243499)) (node (lf 8043708269824413548682) (lf 1035947773948379200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 7969741112153366380552) (lf 16175194287) (lf 16175194287))) (node (node (lf 10404098780955983101962) (lf 1116987273641295883) (lf 891813893100847152) (lf 10404098780955983101962)) (node (lf 34638307581975) (lf 8486367050803601473564) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 1080989262411497558) (lf 123709085556937) (lf 123709085556937)) (node (lf 3219847) (lf 7674521151578461880332) (lf 3219847) (lf 3219847))) (node (node (lf 53328528793625) (lf 1035933476472012864) (lf 999913473465630800) (lf 53328528793625)) (node (lf 12953575607) (lf 9150485875051465343020) (lf 12953575607) (lf 12953575607)) (node (lf 15101305051) (lf 114359544709146) (lf 15101305051) (lf 15101305051)) (node (lf 3260715) (lf 6272586620770541846548) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p36201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c949417d83a205f298ac741250148c6080923089ff024c27f40b5811a02d2058c08d01610a3e035828e893301b424c415d80d20572040c067010102be04680ae815b023405640b3811a02ca0abc06902ad04860478120832b023c0ca449b80da126a24ec06d09394c4e3a08756a47f112491f5235809a48d211fc06b047d4c460b882128423084403947f380d21fca0bec087021606640be52d18cd600ca403c11102b301a40ac47fd90361fee4558806838f039c968415b80d2056a0e2c1c70ec60712140c0630ffa0a043fd4f9b9f36066c0cc8f669f373e6c0ce9012a5db01a40f3815a83b7076c031837f25d948e632492388f5f1ebc1fa530f83d6191c112449f80da127a986c3d9079d4ba637a8774905f21f441747f18fe222bc415485f8e661dca407c83110bd1fae2c0852c8f9b22fc3e64281915e23043f587f1101e096414086a506591fd600a92e90fe94c2e084815f029d4c260f380d8a5b74b6c15944db809a136a983c06305014c1608193038a9e0362980c33301b10cd619a80d8a5fb21143ca52ad915a20fc41e841ea5270bf49494847908e216646088588f53024418480d88177017c05d87a9117e1e5403b80052529212605d92ad02a11eb605d87a90f5a22fc457879510924bf424552ff80d60c2c06c52fd800e01da007c37f001d4bee3cc87fc8f07039c29f878290d7039c2a2868d0f0515ce43585728f671ecc05d52f981761ea445f879500ed4bde02f816502a11e0e25a805f0f054bd63d480baa52b4a5414047af8f5e02ea95bc05524791f0602f87c0a53f1e64408407b80be01ea3e0c03900e51e7602f928c801f017c3ce887d0fea09fc0078005253d1e7602f879d0f824ada3d7c7af105b227c41652a3802a02ec951877c900321f440052f382220552427c831109d1eae3d580baa5e34bac20f4211a5ae0842977c7990f494bb6086814e855f022415752cf811a03d417092cea5d722d441b52e990fa1e1a973c59b0c7122d645b88b48f631ec405d52e582be0d8a971c21f086d4b862c2872aa5bf1a9c90b48a981e622a23dbc7b711821e5a96ec55101b11fb618e82a8871f03c43f6415580d207cc1c7815485630ac496dc0bb25461fea3fcc8bf0ff14b6645787f0a5af1f943ccc8af0f314b4603192d0a5ab0404328822aa5a70d8493ed27d0e9d49160249244a5a300dc03947a391821e8a947d28f06594b3e02880aca57b02240318235257a0ac43f792cd91821fea965c21f08714b2603192bca58f07440cd80bb013a1ea445f87a0a5530384164832c8fdb023402380ac8f13011c02481cc8ef71fb43fa877b0f121e5442692a8a58b1eb405d478381761ea43d6877b0f061e5442492a9a55201da961c8af10914b060f98069071e056a95fc7f510fa213295ec23505014aee21f85c1091d4ae606c802702ad4ade0398003029d4ad604d832b25671e8c460880ea563024c2a580d8a55f4ab405d52aba55602ea3dec8af0f794ab63de88af0f594aae3d79243029d204e3c48812a553001c24648a9811a06ec45447b9917e1ee23bfc0610efd4a9e030803901ca0594946c07301764a343ca47d1913e1f4294dd29b0fd94a9645f87ec8f9f23043e74845917e2112951c8c10f554a863f082128eff043405d87ab0efe1f3c0bf47f3822205523dfc7bf113e1fca94fc14f00e64a763dc929b917e1e5294cc8c10f6d4a5e3c487f4a52b1fd405d87890f614a4e11a827ea5230cac947c0bb101a4a3645f87a89153013c056478f8f1e22a2929c26f24a54a2e37d8770a51311ac413c60d0b651e4e3c98826a50f0904121873ca17b42f4842868b21754a1639f9283876a1d62940c5e50ead49fe1028638a4fb22cc40bc8c3102d1e3645a878d106e105a93dc31d082d49e624385c2a4ef0d341bb5275841a1062939c385106720cc410c8c5104149c61038418a4df180c3b2526d82920e123e4c73f0ee11e463c887c8a4d7087c32d4871918a21c240cc7d9069322dc40c433786920cdc06c52698ba2499e0a485c4a4cb0f843b243298652082420f52638bc61d5a420c45f002a210445f8778a4c31b6492fc60309ee14b292ec74d24b718dc2cdc8b5116e220a2c8c591018a166a92cc67d24af1d7c2d9423b847608e41e8525587fa0f32915c4492455494e1d783dd06e9357e6af9251a4a21a943588d66a4a335a43538d649abf358c6b086ab1abd493e9278f49095a3cea927d2471e9a12c479c524d865a1fb445f880ca4970f641e84829917e20a2924c3df0ec9491e26184ab1e7d125e0368496a48b019c07c8080a487227c3df524187ae0d3c1ba423d847608f439e523f80da154c24b523d86e204fa91dc55d01b148e62a7923783d618b291ac0f900ce13740404879917e21e2919c6090a6508b605f80cd0451089e11680c1044d48c6324854f0b3148be0698228a45b03fc1a5522b8126154c27f52298c9e1d92913c6410ec948960f582250c861d92910c09308864882911c54d00da133c220849889b7019c07e84db0101488628a854b09fd487e2ee8750a43b18441f38764a4370f8490cc6110ec9485e3a792158cea484e459888d91862232908c5790b160362907c5d70ea104860908194a41b167c2d0803286230c9438e423f847e0c44147520b8b9a158c9025209864a0b2a903c5650ad63572902c4870995) (ReplayFast.packedGroup 6 0x17da211c3d90ec9087653e894914e64eac10e8733084526be37f80d888471bd43b7421d94fa252453993ab135e288c3b983e90daa1d9410e86570ca607e421185cb0bc6280454b8a458ea228c69758418843b29f44a48a732756288c3b786fd0dfe1dcc4d788d50106163c06c81ef0bf2297a10bc21d042e0362511c73f152e291453e894914e64eac4d793b30daa1d9437a8775277216245188a2310c6174c9c353b98cae1cac0f4842301fe088a9dbc5d30ea14ed62e587509463022c042855f0b0a143c51853b387b64ec636a8764a75f04ec1bc53ad864a0b329d5c62114bd29f64a48a73135e29f452f53a983f206929d2c5cb0e994e76434880b059d2a4627b85f694fb25245398621152216742fb939d0e7e2a5c53e874f116621849d284f7146129f635b86b1144629f42f084710b654e9e358874ca74b022c042850f0abe159432985e114454e764a48a730c4216742fc85f70ee61dbc9c8c6c3078a1cf24d7c5ff14bd25e615c86cc92934e744a493a514021d94042808927220f641eb87db12f226bc3fd82cf0496094c53e865f0cfd4e969ce894927430f543b2538b85720f2a4a4d38b274225229c5d38b14024e3c3ed886514be4e7404580850c0628c49cf850f1522157c9d1c6f50e4d4e2e9c5808701160ff43b98a5f0bda17ac6fe53a18c0a297a9ced39d0daa2a429ced39d273e1b64518539f811602149cd539da73a1b5c53e539d90d2202c04280890db625e416782cd0496094c19289af14020ebc9205399867210ca9c5ca450e7e2a5c2e7938b272b4e1c3ec538ba7161d843af8a450e7e2a5c2e78735011602149ca8a0107fa495452f818d12921d44459880310c21b54548939912f21b9c518939b8ace143a9ccc761010e021404482cd034a4e5e18e81f9086d4e5639a873314be4e3c4a4818d0bf24e4e3b583cca71f021c042938ca717291439f8a970b9e021c042938b14021d4445987d714be4e443b28605271d4e46043808507b64e3e4a4938d840e06929c5ca5f07aa4e263008764a70f22d43a853858a9e163c06c529790ca1f6a426c063109a4b0c94b92c500164c1a9c1c6030bf94e0622084d1092d4d1e0809346a6ff10fc25a9303891a4bf697e8076a12f07ac0809302a127425c25a9092a6fb199436543ef85f210543d8882f07dd4dee30581ce80eb00ec254848d25fa01d28c3c4a90966461a9bcc08f0c4a188406c802103294dde3738530a6eb17cc0905373882a0754108537183be0dfc0a7533b8dae4cea9b7c79500ed4b4633692d0a6db183c3b2529b861a0d2a226c44d08961cf23dfd29b260d076e1bf81db0f7e09fa9b5c37f02124a4c3df814e885f10bc3b253698a9a12629b3c60f03954d9611887c1253609fa9b1c34d06e94d863ca853b11114d7e324822aa6370bf498d535d88561d929adc6d90da14d664198416a6af1c143b753558cbe19f29a9c6d526a31bd4367534f821a05fa96dc2fd046a022403192daa61301a4984534d8a0202729a5c7250ec90c0618092c4a69303fc2c985950e4a48a29a3c64904514d161f386e105e14d0e18681f726094d0633286d0a67f156424f523b863648ea99ec55909394cee32f86d0a673199435052d7a5ae084a99bc441266b156424b532f8a9a4cba999c60d0b693f567ea868d1fb94cc61b08817106a105a997c441092d4cb6018847ea49b0bdc3458711249a4c1a950c889254115ce4448572a65700b413b532983ee18b2993c441093d4c6e11a931aa5f74bec157532583e6056a991c60d0ec94c8611e8276a63f1e6403b531d8ab6110424c531b8ff20aca98cc84f09191fce0f987f285db162439742e985da1d8417453178db21d92985c02d02360ddc13b521b8dc6486a97bc10d03a20e843d052f58f3201ea963c79900e54af607b852501614aee36d82eea56b0404112529da53a01ca295c6090451111622384450e790b9e02882e70a5602c2953c1dd11114a564108814a48f0bdc462c0e1007e0b2445f48c3894217a21d0c7cd02fd0e661cc87350741230695f848c8eff07743bf48bf810a4ad245bc063252922be06f92c68f07022c3c1486b85ee21aa3bdc0650ef522ae0e992a69147150495d48a183a64c2a44fc1d325ed227617e92bc91371314923407780be01da039c05f00e501e602f807880eb017c03a427f80c609fa04fc085013d05fe043817e8303021c0c0448d80ca123204dc0850135122e032848a891f0194247428380c60a0a142c06305090546030815082a701840a9414f80c2053a277c08b09dd0276042809c9133159c28542b381120aca278c08b09e121d645b887490a322dc4284825916e20923e3c8b70f8d223e45b888e90c3230c43048039186200a3ebc8c30fad1e064578780911322fc97a4779917e1de242bc8bf113920fe45f8856821f20fc087483d907e20f240fc83f103d202e41f880a8fbf20fc3ef47cb907e1f2a443c889110d21de444887690cf22244334855911221523eec8890fb9225e455889890cb22ac43248539156214a448c8ab112121fe4628896906320c4451487d9062226a437c83110fd210e418886e8fd321f445047e7913e1f9a3bec8c10ef91ed646088428f1723043f4410f8f6a043a00ac78b00291e1e3c380148f0b1e1400a47818f0200523bec77d00291de63bc80148423039402f8210a527)) (q (ReplayFast.packedGroup 6 0x540612594ff863a0a92a7ec06d00d601a40b2816b1fce3fbc3468ff8a9f32864477820d13d13fce0b2816b1fe5459e1b190938692220a807c0cd017e1cfca6d928304560eb4068806d00d217948b385990b261b7c3068765239e53e48078a71121a27fc4ed8a43041a052483684b520c9403ea7c80d1017e164c2cc80cd045601b40349093201e41b485d848729ca44a651d820d13e1403ea7c80cd017e08aca7e806d00d644a487d911f0d1e12a424394e52256445c4e481610eda16bc1bf900ea127033405f822b00da1aa425a84c1212653f488885af08ee40440b08906a9fb059448088e9040e53ee1ed88d8a127130425a86a900da01ac03490b920ca42f485587230eda11dc84990a7082a27eaa7cc0cd017e08ac036806b00d2286447789e913862834510820d29ef052482e906d0d1a41928e7c06d00d61bec3515167819a02fc115806922ce53dc50c88ef13d2270c506820d0292419a8b3c06d00d601a48ff916723de431c892816511ce53941bf86a30eda473aa7bc0cd017e08ac0368069096a130485a911b23a603940b285af120223a447388f7207a081c0a587b7806e04bc3db8072a9eb121c75f54f387ae1d92a78c3fd29df0f5421b54ed8c0a1d92a75c06b00d21024a74c3550745539e036806900ce426c78c81652209539648688ef090e23daa71c06b00d20d341cf54e180d2019c84f8f1d02ca4422a6fc06d00d6537632e86a0a9b71cfc3ac54d980d601a41ff8398a9af0bdc42654d585ee22daa69c77b260d534639b873b0491533e5ce85cf1759533611894cb860a4c1aa64c60f0b6521b62b8931f10d9531e02380f1010112662ad8498a98b199436954c38e065306332869aa97f147442ec44309fd1fa63a387708ddf13bc37787e910b952f605680b129770f6c90c54b983c60c1c1fa54b781e606b405654b5817e02f42218057006552ce02b847f0b5e13a244ec68f011608d445b9307113a1fdc19388310ddd52c623e80550d0552be10694ad94621d4aa55c217293d50261ea9408a57301a495c53dda7ba22ca860c5d702923e048628505218152a639f8756a94f1beca52c7450edd528e3a183ad0eb5528640f8364a93f182c32b549d8e8e0ffc3b9549b88b61ad433954998d625256a4a9497912219d2a4ac81b06c94b8e3b092e2a9271d843af81cb0392013c058549189ee14c2a47c65d0cf95236285948b90ce224aa44c353026a0de2a43c46308ea00caa42c05301694d0604980912681520e44788a6a7c74f8c44a5481902e0d92a3fc09301224ceaa3ec74528f71c043b8547988e2139a3dfc7bf00ed51de309863aa5171d14945547587d21dc2a39c5650e2d3de6a398f7f0a063de2a39c5050a0e42baa38c7410eb15176304945ca8df184c3748774a6a31b549a8546d8de61ca27ffc5ff1ffd25ae0a4896aa8bb1b7ca2e546b86c651a640f9467917a1d42a32c5e10b65518e3589216a8c30f7c04680910682514aa2fc12b06c5516e1f0808d011e516a7c6c5e10c593e1e12992169edb3db47c3837f1f195176049808d0b0a14ba7ffc093011e18842fd4f5f81223ffc7af819b033a40227afcfff011a02447af81991f29516e305821f03955166049808f0c02515a7accfe11eb2066c7f15367811a023c9b354578b3a17f2a2ac78f0e2d514e37082eea1a3157c2744fff811a02440478f8921a2067c7ff5451806a4dfe29f937ea6a3024c0489350a89f0e14a26c7510f2622f2a25c47704ed4a5694a8384a89348543a6424780a602c2122c245048e1cf2a23c08905ea1ec2a22d3e507ce02baa21c1030b2d1de603182310ef151062a1843f0d1e123aa1fc10d109150f60458541111150ee18181e3258939fe07080eb1cfd18d631886351e9550e602780f505aa02c2a1bc0ff286b07a406c543381fe07ac06c54318ab61272a17c04b0101350e35a86b11a8534fe35586af0d4e34faa16c6af2857480c8b4868f23e550a6358867924261d3aa13c31301b2023c1e84f638a0a140c7b154258e32508e3c788b8a8431b4c36c84fea83f1a64147534f83b24d3a959c03f2565507696387a4a5df4bbc04d534d81ba00d49a386490b26065c9a6431381220c4c06c541b8db21b32a0cc52901621b842cb54178efa1e5a424c0611091505611a82aea8270164019541184660b1c157540f85ea08cc16182aea5671414164809f25660cb29f5c1ed02320572957c55327d5054e0e992af02a54a5e04c8513252e069a171c2e3281b03d4058540b869220daa04c3f706aa0f2aa02d4050871501e356848723dd50169a1865aa807223433a5401876a1d729ffc26706e94ff63038764a7f7181c2d953f98e861d629fbc7d711014fd639b867ca7e7167494453f18b3a16ca9f7c5e327c14fb607b8596a7d7112424c53e98dba1cba9f3c3b306f54f9607b80b0a7c7207c1b053e18c0216742da53df869e0f429eec88d0ce54f6e2ce85b6a7b3021404493aca7af06340e653d588ee16da9e9c3450e514f4623885b8a79f162432d53cd87ba1d929e5c3dd06ed4f2623b8682a78f0ae492553c58c2617e29e1c65f0d954f0610f84349523180c54853bf8c0a06342fc53bd8c7e166c3a853bb88e249629dcc66300654eae45d8750952f083431f4a7d827216da539c6630cc200ca52fc5cf0ea1288e2af863e940316742fb49498e66) (q (ReplayFast.packedGroup 6 0x46142cc81c30e460a92377c65d0cfd070e25091851dce034405f85930b32092c03580672ade0a9c035806d0d3e1404125877b00ce017401080170dde16bc34285ad0eca0dbc09f833d036a070ca9c942d1e023d5c76a8e930a8e0c14043803f115d50b635786b514f51bbe991806b00da1a7c034806708561bbc2ec942d1ea63b1477f88d513fe151c18281d30462083c45b556f80d6092cab6c067054955ae42a88baa48f25441038a04a30b230c3bd8067230a55247a4518580ce230c2d78f2d094e3d328aec0cd017e01ac889915d2aca089421881bb230a104c0cb92471fa1559e04588aaa9fb0c0c00746ef952a121c52646a38d46230c250877b0dde559cab5925d2a9253f292ec4a101a202fc259925d23f955aeab384a101a202fc2d7956b095249748ee556b80da034405f925d23dd559e250877b099212d42f494fd81a202fc03691eb24bb473c2cc46ef8d46230c25080d1017e01b4377925d09921304a7e956723aa47ac88e85931dce55a6a7a85210ec9559e03685af23a6444477385ad1bb153f6260877b00da01a4ab385af29fa42aaab3c4c90ef601b403490b729fb059448c86af12194976250877b2a9201b48f78ee700d242ec3bd91f30b5a376488f816524ba2462377c4a10ef612a425a84b30dde17a48f046ef896612d435188c30942034405f85af23fa164c77385210dde449c6ecd4f50ec91bbe259877b09421a8c2d784b501a202fc46191fd0b2614947ef80dd0a2a47ec29f808b00d645a4900806909521bbc02e81651bb2121c347815324061db48e84dd9a4ba2a52377d0cb0b5e42ca351d5571186128406880bf00d61a8c25484b50966412c80f90390b32164c77385150a4a14843868501208e3dac045853f087e00d406e91cf1bb24144182868f0ddd37660348ff900d6407c3bd872320461d9417b8dd9251b4a34a7a901aa51b0174a7e81d3251937660358067152a0a943a9824b06da22cca4089ac8d4701b46ec469f8d461cc434f5565819a02fc1155563806a4a32aabc06d2aae40b681284b52059555eaab956180da5562aafc77b2a915566aac84c92abb12cc8d6555ba13205948815559a35212d48df555780da16bcaaad555098212a48d65555a33a12d48d25553838602b2aa8d34b0551551e01a941d0139434e3a988b110e2170a7c7cf8f21a606747cc4f8f833e06647c748c3aa8e131c26288c309421dec03685e923e5553e0b09010aa9b4f743a953d58c1a4f52aa5c4f70d95054e1bf830302a555262ec85cd1499551e4618db580ce01b46da55438942550aaa2c59d0c59550e3bd85e891871dec4615541804a005c36f86dd08fd230e03384ad095e12ac4618f50a39f1d148e7553fa5ce1d4a423c84709dd54f621f84eeaa77033401094bb032954e64be89b704a62a1aa9ac8b32a57205c1b05505819a02fc1159514a7f301b40338f19095a3c8a894c06d00ce3ab42568ea28ef754aca5491292a6a1dea981c3ad27f1418ea9c94a88ef754ec89480cd250a02fc11594a91dba5414074806d00d601a4835906d20ca417429c868d0ef641bc8319306a0df004c0029302a0c70c14181906f0eda418aa9dd53b00d2019c6d7553ba25254aca549535aa6a0524a9cc5e5141954d689494a90e7e1d64a98c3ad0bca270aa82c5e529f144a60669285017e54ac1158edd0e7e1d64a9a9531225254dc0a483ad2a0954de036806900ce3b242568ebeaa6b01b403484c7095e54ce85d8165223d54c603680671dd212b4770552b9dba54c42af95252a564e8aa98d4a92a5f1794477550787b6541aa96c6dd0cf954ae48095250ac61b7c479551580d2019ca8a48458f2a211424543ab8e860eac3ac5529895e12b47aa552780da01a425790b702ca4472a92c9010ad6244aa91c06d00ce13a203ac43d00e954869f18674aa3f01b40338f530d1e3cea196d29f06595476035806900ce3bfc844816521f1546ea8d951d1476176c506551d8ba2175450c551b920223bc2e688f69dbb1cfc76e8756aa333c7c0b38eb8aa2b544ca8a8e9f00d2019ca8bc15f1d715456034951300ce3b6aa89d51302ca05ac7f65513a01a058483055119d86057c753550f81a202fc2c98ee724dd54360b0909eaa17059488654f5819a02fc11583e104493b9e06880bf0b321b7c2c94ec780d2019c7638ee702be3aaa807d5090ec93b762e580cd017e1cfca6d83b3250608ac76e900f120223a4471820711b2183ca7a8636aa13005c01186e30dce09daa7ac0d1019a01ac03388811116205c41e836306c2049412582a5063a105c1f487730c5a0f6ca7a55078c0a53d60c681c8a01f3b7480794db075a1cfc941950529ea083439f80d1017e01b403480670bca28ec50c81491d863afc2cc8487239e29c2a7ac73f29b64a0c1d68edd2a0a403ca8389ff00da01a403385e513e227a40a494f4aa0f536c39f9283075a3b74a8294df239e27ec50180d1017e01a42f289f113d216640a486b3218d54164e8820d13793b7680780cd017e1cfca6d928304560eb4068806d00d6019c76b8ee91dc63b843468edd13b6473c2f285989dbb1cfca6d83ad019a02fc941822b201e019c773950500da3b84774806b1dae1a340348eaf06fe052476e876d0d46290aa82c06700da3b84774806b1dae1a340348eaf11ce24341bf86a30eda3b72a81c81706c5) (ReplayFast.packedGroup 6 0x12d425791fc85a7434c004806d208229b4869800923ae1284036806b00d2190432492db235242dc8b1911d01ca05940e991f309824754291876505a6462c17b800f23921db4394869f23ea1a2c3888a8e85a701b42158299228e00e4036806b22c6033c05f80730f2a1e5c952878b05a60d2c39191f50d165332169c23105820b4c12c91770d524b2617e92c8a5b7002426484bf14da434c8eb86490c8212840368069223e42ec8ec80e503a6148c3b294ff23964b6c310922123d153fe034806d2176074c0b280e500d653f48b252db80d601b48b2876d077247e48bc854325b5148e06880bf0a4655042ca543f95360c9450251d780da47c426491f69e8f01b48204f4383be003a004d0d300da019c004924f1e7e01b40338f07a49e3d440368067249e12ac7a64ed38042005c1b781bd027d1f8e03680671e323c7c2558f1c801329b486991d700da01a4033864900123c6475c8f1f038755c476d400994da1a8c86991d70c9219040e184a101a202fc036806900ce50fc2ca8ed3001212c425e8ebf1dc23ca49f281672a823a2c033806d244e0dbc3248ee10042005c3f18ed1036a04fa3f1c0df00ce01b40348ebf03a6066c10987e30f9e4d3a008c06b2ad900262508641001202fc068859500ce4f94749400980d6019c7808ed300da019c0088f3f094202fc06885952a82489c042864900d2019c02e8ec91dd216fc0b381d301be3c1c3918f57060a151c34780089e0f019c3248ee901be01a476481670b7e1284aa087291e260f647838f09058a25a2783c3c10d8e3d1a008c06d00ce3cfc2528f32801321240048011091d3b4e0338641017e1284068859527ca3a447a886412aee0dbc01080172a8a01ac0338eff00da3cec34686412aee192477280df010a01a476281d31da653fc391869f1ea60a644bb89ad060a151c778824d116d3b4e03580671dfe01b479d868d0ec2037c04280691d8a074c18e82f70e523d0c1628f0707820f6c3798ed30336251a7a1c70d00ba3d0c947557780ce01b479d84a10eca3d44aa084a71e5d4f9605f8017288a4f943708764a87f434c0368067287e55dc79d957d9e5e129c7a85553817e005caa95579a5b24c1aabbd43f289701b4033944b1e5212f479f544b80ce12942588f32a87f29b435190d323ae148c913836f287e008400b8023289604faa1fc6a314da434c8eb85232aee489c1b78585019e02fc0108017287e53fc1a5954587ce04faa7fc06d00ce5512a1fc06b00ce53fa7a3c06b00d2019c2588ec91e023ba47a38ed50b7e0bdc0e9808b0a7e50faabbc641274155167898f0d09623c4293ed27d06c5475e03680671e9e3cf42588f54a1a729b4351806d00ce434c8eb86451e7a3d5425385af1e61475e35190d323ae5514abb84a32af155ee010801706de0f6c09f557980ce16bc79955778d46434c8eb95452aeb019c7a64f43890a25a2747cf430a0e3a3aaa3c18d06aa0f32aa2c067095a129c2d78f2ca3af434c351806d00ce3ce48eb84b90b5e3ca2a75c74729d5475e869806700da3cfa869c5cb14da01b403491d70976130425485e32a8a47b485a86472236059448c90d311ed5516036864523ed475e3518a6d23ae19142d7806d2a8a474c25a91dcaa8b01b42579543898e47628ebc06d2a8616bc8eb5543896a16bc8f24a6daa8629b2827cf23094e3c5a536ca6d0386413c92ec4af096a551492e8a70a09f070c3bd8a7700ce551c53886af209e3d42aa3c77b14ee128406880bf00da019c51d85d31ea2473c2cc924eaa8b121c51d528d898247ca536d54300da019c536904f1e7529b653684a101a2033405f806d209e47c48ea84bb23d6164c30695450b6529b60e186a30ef629dc946806d0b5e11dc53686b523e6413e0e1877b209e29da946c4a101a202fc03680670b2616bcaa3928d20823ce2aa3c4a101a202fc2c985af00da019c8208f3aa51b01b4033889aa083410426284c723e541068f584c923dd1a8e03680670d463a8c820903d20a3131c82150418d46070c8204eab80da400480881c51d563d92827c5d314754106033806d1d46410425080d1017e410c264903f0c8a1dec53b85990d5e473c53846a38386128406880bf00d601a435184af095212d4259904d209640e480f8ff9209e191446985990b263b9c28a85250a42411c7b5853f239e00d406e8a710d1e408e82887230eca408c17b928ca487066caa34eab83362362351c0671d561284351877b2a3617a475446a380ce01a474a92431d3255c43518ea8aae3059caa4c5bf11ed490e323864910973aa42558ea68d4719148948ea68387128406880cd017e019c31788c30d461dec0e18ea71d5616642c9862d0c1a16742db84772a91002642592c324864b140048150aa93019c0358e9b00da3a8c75691cf0d1a50b454a41c3aa9218bc3bd86a3094201b403381c30bd23ceaaafc021002e1d949e683e1027d5526317955e83871decaa481c2aadf1ba4036806b0d121a7c486820d27a627fa0e1c8c30d46070cab784a10ef617a4ab85573894e3cb279acf57094e3cd2ab8c4a101a202fc0338021002e008c7a48ef11ea2164c7738371094e04fc3068f2f0eca512e1f3944aaadf1dec35184a100ce17a478f41c38d46230c3bd81c32a9218f444188b50f8e05e48c2c7511231070e12586a30942034405f806b00ce)))) (q (q (ReplayFast.packedGroup 6 0x240a984a9096a16f431ac5c111ed16f603490b287df12d425784a90012054c0e184a101a202fc03491dd2166164c2e08651222e059447b41538386002425080d1017e01a431a83ef02a616bc2de84af096a3fe482585c10b26194447b8165203516f603384a1004a005c2d785ab08fe034405f806b00d23a5474d91291d5a1704753868d0a46164c2f18a430eca537c32e83d50e9219fc13783b682a7070c2d7850100120fbc2a284a1038601ac02e88f3108e182475585c10fc612d4825901f0a4614542928651208e3dac80d8765011603740b285bd02a6400c1dd90308fc714042a2806b00ce01743f18ea69d57019c0348ea4908f019c1f7800900d2211c2e08ea59d2a12d47fc484791e600241f784a11d4a12d475285010a8a034405f806b00d2412c80f8ff90a46148428a85250b32411c7b5808b087e00d406e8847091e51048114ea580ce14042a2806b00d201747538e950fc73a6c28a8ea5087e1f8c75648f387de019c25784ad1d590fbe036806707de23cc81e90511d4523ce2d781c287df070c00484a11d5616bc325806d00ce148c3b28651017e01a400b8ea31fde40440b283ef288a3d9447983db11b202641ec88dca03b03340108f4787b606521f7c06700da3a8c0348fef03c2140428a85250b0a40ec7b2808b0a8216f4800806700da3a8c07280691fde01ac80e80cf017e01741ea83d907760d2c817902106fe0fba2dec1650b793aae0e184a10012184c06880bf0b2616bc28a85230a42169c2fb85251d55132e3a9956b09953aae03680691fde019c75187652a7653d475588a382ca404242cc5fb146d1f8e346884711451f0e42c84ee8c6b019c0e1806d0b5e40b474f461b8f860b4e437861a8387070c30381c309420b4c06880bf0c1a164a2dec0e524850b4e0e1800900da1f8c30381bf14da18d416991eb223a549c319890085a701b425f84c50b62474a0dfc0cd017e06fc11241c3885601a416985bd096a12cc86584a10012070c1698f47216216f425484b50966445430991e1209a464c2919049000648a40b29126a22b01ac8b445bd85a601b403485bd21a742dc26490ba91a3462c264918c8b7b00240e182d31e8e42c430984a100da16f40b48165207e44748248849245116f6169800903863d1c858861311a216f447b48d1894201b481f90490eca2126291889c8007151402e81e10b82234407382f7111221243ca800300e542c685884a101a202fc2c9850100d601a4033805d0042005c86984b50d4641348c991692196145429280e705ee07848fd8fdf287a00d415287a1013a0dc40cb813ea1a742c425080d1017e164c28085990e1a01b4035806900ba008400b903f231642dc8b1889d01ce078417b85150a4a479c7ec808b0a8250f401a928f0f4202741648197247a451a858c4a12a353d1eab082d380da019c16981c3001212847a3951b0942034405f859300da01ac034806700ba3c4479d8ec51dfe15140f08f51094e1a3479785150a4a3d1474888a301c2535a7a3c00900da019c8698f3b0c263d1c82484a11ea2129c8588f2ea1a700243098f4720921284a2590b18a461d92824ced30ca93d1e03680671e8d3c1e3b2842d0ca9070e036806703863c1c7a3cea31d5212c47564f0783863c1c25a84b320993c1e036903f0992410a3f1c06d0fc63c1c81f84c520793c1e259884b895e41223f1c06d00ce212c75141c38012070c215806d0fc6556430984a101a202fc036806b00d20a6476986550b32164c391869f1e0e12d425991692196480c2e0868f14853c1e036806b00d2227428a8f470992451c88e90b722c647d478391e69e8f01b4035806923f245248b290bb223e47a4783c549060a559a3f1c6130942034405f806d00d2019c3f18ed30caa16643918f071e763afc77085bd0c6228ea783c06b00da1a7c03480671e0e3b1477f951f0b82290a783c0670b7612c451d86311dd11f8e036806705a73c6478f84b11e45070e25080d1017e01b4034806705a61f8cab08f191d723c7c252934b1e2e1664291922903851f8e03687e31e0e12cc25791b69e0f46a426291a694db01b403391d71e0d0b4e1698008913b22748ea84c923b1227625f928c8d4712a425a84b323c10b4e30984a10eca0b4c32a8ee7085518d6309806d00d2019c7708f3b0c6a3afc2de8a3a885701b4033842b11361a8c7a38f388d4712c42598f4c885710ac8bb8f46885701b4033924f1ea10b4e3b280d1019e033405f84310456194c9a4934b0dce0d2a004c6a314da434c00482d3095e12a425a84b3216222748fe84a1095e12a425990b1096a01b48f085230eca53fc2159558a1cb008400b83e32a8910ae06780bf00d601a42158299229a449c8b490cb007203940b280730f2a4a941ec834b0e46480c34794cca16316c48ef864123b5227600482d3096612bc3518a6d21a64b6c44e91b71da6196a44ec6a314da434c00482d325b612cc254806b00d253fc32a889d222a42c48af918701ca05940e982f7001e47143b683bb0772478c87291730a8e1a3c043917d846a22da44ec6a314da434c00482d309664b6ca7f8655096a01ac034912722d2432c8c980e502ca074c17b800f23a218843b683b92442480c8be91fb0a8e2272a08c2fd282153fe3248ed323794b6e8eb84b3096a12a425087650a4647828ebc4b322ef) (ReplayFast.packedGroup 6 0xc0c17e9183078e45aa16ec19900da43aa0e8c0111b6a002403680bf00d601a400b852703a2065c0cc83a10976131c2948f8f21b2438c05780ad0a3a0b7417290e721b6435c045853720ae0bf445543a180da3f5c0db90e883a300441d0862f1b6a0024072803700da01a40e890b505b7074c16d41d19b6a00240b583a10a4e18bc072803700da01a4263852900e61e6c3f3821303a6074482b452980da06dc7ed45279b6a00240b5819f29f5123e2e188772755115e169893c874300441d08db5001205ac072803700da01a403987950f9a115c85a90e903324d3a22bcdb5001205ac072803700e61e543e6806d00d20b4c22b817d20ad115e072803700da074c16d81991bf50e866da806d036e0e847eb84c71fb50e86004819f036e0e840e98db502d6039401b806d00d6115c169916107820eec8ba91c705fa003a22bc1d301ca0b6a1d0c00900da01a485a8f7b05a6115a0dbc0bf002e06dc1d04457833e0f6c49e401180da01a400881d303a2075482b90a7077600440e9806900da075c85c8db5001205ac09284a108ae489c320848f0a52073c46c445780d201b40b580e5006e128406880bf0b26140485d84c1215601cc29287971ef61e8c0df40119b6a002401b84a101a2033405f806d0042115c2c98ee70a02004429387650c22180c29081951f1e230c26088d50f4a06fc7ed48d582d6039401b92c6918701b40348fcf2156438c97b81be8a4f034405f84a11dce164c2938764915f50740df40118022128406880bf08ae164c2808db5001205ac072803700da01cc3cb87a3037e3722008c0d1017e128422b85991dce005c00882e52979004605f801700220cf4a5e44579b6a00240b580e5006e115c96387e488af18bc6da800902d60394036806b00d2084c0cf84571f4e3e3c7bd848f07760f047e6936b1f61123e0668197004201b40048db508ae3e3c0ca85ff033e12843b285231f9e13047ed4457832e02fc00b80af0c12115c2508eaa88af02fc0cb801707430f6405642d38c66230a0e1c2fd282906fe0cf80df0139054e16987b282971cdc2db40418c1a11dc9fa85b68013128406880bf00da01a40338021002e00240e18153029606fc80785931dce140480f848f1e523afc75181e111e63b842d6876506de115c09f8e8b032e06d406f8041013a3b443d0810d0741123e2508ee701a202fc2cc806d00d601a40338545115e3a8477b8ebd1e6623cc0f085c10d1a3b7c2478f0b0e461a7c79a956f14e1123e34682f701d62134247800d00265352457c4a10a8a034405f85930a023b9c2cc806b00d2019c02e8021002e10f42538ead1d92170447981e11dd23c0446a87231e260bdc2d6876506de115c09f8e93036a021402088af1da92356036806b00ce1a7c79a805d060a1a3c538890d11aa123c961820b2589407e0a5815306db01b4033836ca01f054c0a5806d00ce400c8078f28a0073bcc79984a31e9906fe0a58153038601b403381bf20063ca47708651201f3ce425c8f3ea007019c8018edf0ca23bcc799500380ce129c80186511dd1400e25384a32ae906fe0a5815300da019c0df836da09e3c620dfc14b02a601b40338607037e3ca4751836d1e7d3aae294876488af4394aa9436d80ce01b425c8f3909420db4abd876486db1b5406880bf0db216520dfc1c302a6052c303800903f206fc309806d00d60db432b85e31d56115c34685c11486293434f86b70e3e2922294c0d1017e14a49f2859486db00240a9814b06da1d927b5c06900ce3af42518ec29de712b4ab94eab829625a60338db688af01a403383ef9d7a0dce2538ec886db01a4033837306da3b221b9c067094e55ec750436d80ce0dcc1b68ead07b6407a1b9c5c10ec2019c7568ef30d0a0dbc87289691326094c51e41bf8296054c036806b00ce3be477b84a71e01052e036806b037e0fbc260916507de00ec26081bf03860024036814b08ae3aac317864b0ca23dac0eb900f204a1d94801901f06e6490280fc021002e04fa801c06900da426c0729002a01f0394325862f00da01a40108017208642ec3b2836f027e400e0cb82da9ed701b488f4eab82960fbc26081bf00da3aac82188f3223d3aae0a583ef098206fc0a981c3001201b4aaa806d2086184c03680690042005c85d81650b5216b43b2836f027e23e40da85f888af0fbc26084bb037e01b48f742db82ca096e96b807282970fbc26081bf2aae096c0a58235046201b400b802322f2452416d83710dae09da12dc06d2085052e1f7803b098212ec0df81c300121284036806900ba008400b90bb23de07847738ea70c5e447c0728165118e01cc3cb879b0f161f9c1098197027e0d7c1b883a711ee4524473814b04b6115c3be4ea78ca23b9a1f7c1bf02a601b41f787e3aa86474a1f7c06d02a606fc8ce81c3206601a485584a107de3b9c3f1816511e644423f1c06d23b2008400b87e312320ecc09f85ad108f0f6c3b243ef80da054c0df81c300d242ac328911102ca0fbc3f185e312311f8e35786b70d6a243448989070dba523a1f7c153037e01b48ec41bf896a12bc254815323ba070c0df86510fc612d425481530b7a059488b41bf8fc60fbc25a84af0952054c2508069108e40e40df8e9b82ca42ca0dfce9b22ba444c8a18ed3037e0dc48074e9b9dce445c479c1bf1bb1211e03695548fc7)) (q (ReplayFast.packedGroup 6 0x18d416981af001205843bd891885a7003c169925d035d0b4e25080d1017e10ac2c98501001e06bc259800902c212d4257812500d601743a988bb110e1a8c8b4889d036e47ec7ef853f087e053c31f41c7910e18fa0d7c009035e058caa4800e835f003c0d781c7090a23da0e3c1af00ce002409281c71dca01ac77f8011001e128406880bf00ba0b741bf8f2705a63d442538f2f113a06dc7a28e91087e053c0cf850111b2164c9bd83bb03890b4e0338ee51e920b4c48086070cb50b7646381d300ce0424250805d11ce0b7495580ed01be3d241b68e9085bb01ac0338eff05ee0c147888f5308561c8c7a88913075a1adc48c41c7801e29b40d78011001e002425082e505ba10b40e342dd801e033405f8009035e0b9411484a101a2164c16e8ee7108d120e20f863f0743221c41d436d836e55f2172c10900ce18bc3248f4f04f707842a285c10c360b6a0d7c0670022003c00481250942033405f815f1dca06bc79784a31e920b9413d822a85cb049421681c704f7193c2dc41c781a2033405f85931dce486411241af801e128400481250022019c0af8ee514da019c06680bf113a148c0e386070c9248a47a78f070b82088c0d78858838f148c06880bf038d00460048067002209ec172816102c63c7a172c27b001e01a40338eb90966428213dc009024a0044a8a8067001e1284034827b1d7212a4257909905ca543213dc009002205841b68067002200240b081252a2a128413d82e581a202fc7538651038f55a42c9401180ce00440e3827ba7f23c720e3c0670022003c827800900ce01a40088eb9021201ac77a800f0942034405f83a10a0214542908f1b0a7e10fc0e385990f861eec9b8827b1e2a076476783bb2aa109ee008806700ba00240358ef500d23ae425081b71d0e0e84280800f0a2a3c6c29f843f029e3b6c0e3810926e2054478a85c11e4248e42ce93830776543a0a7c03d010a04240e981bf01be1e943d087bd0f02222413d814e838f071c008800f00ce0b921d0c011001e128406880bf00ce164c0e382e58ca2192478f8f210b7623da0e3c06700d2004475c800f1db655c447b8f1f0b82191479041b78a46034405f80170a4a164ca2293fc8023003c25080d1017e01b425784b50022037407295552ab246e47e5910f0a4a19442c94011801200dc039800f096a12bc25080d1017e01b43ca883f2aaa55648dc80110ca2164c2808515236a14fca9e40118f2a1ee43cb8009006e003c259812500d601a402e88c7038e06dc88590a122aa227445081d3021246cc29f843f0021071e0048069118e1e543dc8797001e12bc01b806b00ba442484f91531142074c084815109061214008c0110ef906de004806909421e5c3d1800f095e00dc25980d1017e148c0db85931202140429282e5038e184c76e925b23090b9683081bf1eed06de3cd87e7001201a4317864b0c8a1d940e390612146075c109819f03323ddc0db9054838f002446387950f72003c08481c7221a0b6e0f085c102a1071e00481090f2a1ee43cb8037001e01ac02e889f1142074c24185c1090a1df48ab801184f62222007c06d1b6a0044aaa81c71b6a0024034806d0022426c0b0800f006e128406880bf235a131c8d385230ca2164c28085210a4a3f0c06e80730f2e1e8c04e8197274208b20e3cdb500da5564008c00f1b6a002403682e50022234400887b7001e00246da81c700da128406880bf002e0b6c82083a10b26511491441c78fc604240b080e7024a128406880cd017e01b4035805d208221dc44e8529099245948f482f7038e1e543cb87b90f464dc48e58427269a21248fb452982c2039c06880cd017e01b4035805d22c614a48f382f7038e109c3ca87970f464d3442491f0913b4f8491048779fb613247ec484983c250f23f1c06d00d2434a008c4a1001236d4007853700211f360f0814e80230b9406680bf00da01ac00881610212231c3f184272aca088c32381971092131c8b0918923da071c0f087950f9a05fc47c818d21d121260b0806d00d601748b291ef231a47dc17b80e9038e07849b047e3802201b403587e322ca47bc8c691cb05ee03a47a147e380da01ac26391612312471c17b80e71e850046036806900211ede0078db500da128444e85370a551906192841e8a6f034406680bf1d4e194411285930c223762294c0e700da01ac03490b722c6472417b8f4285cb0b9421884a100da0e8475385290a571f8c25d84c123dd14a606780bf004a005caa0834b0dce1b9423f43a1894201b4424904085cb01b409284a101a202fc012801707420b94820889d0b2611fc32785b50e6e149e14c867e85cb10c4ab2864d05c90e8621882dd05cb10c406680bf108e088a16ec0cd017e184429542dba082149444e41d183be53f2007c00f00da382a008d0b5098e42ea007c01105a636d4263800f0012039401b82db03a10b4e31782d283a301b403490ba8023003c0088db5001201a403690b5021205ac07287b6801f00446da800902d6039405f806d00d601a400b8197033e06640e89161216a3f5c87481d3015a0b0400792cf05aa45148ba87c104620bf497d400f80d201b485a806b22c2462417281c7001e1e548e387f9078e50548ba41d18012065c6da84c705ba067c0368fdb03a202fc00b80af015a1b9c066802124de0652172c06d05ee) (q (ReplayFast.packedGroup 6 0x264436d89951372159422d850f10c6223c33949b9932a28ac4b182532891265635986b1145526460458085143e2a242b286b70a1e1d4c45a8862931b15e43af808b010a022436d86d712e629bc12982cf100a20241a488670a2211544c685b7024a0d9a4c6c59d14a525a62f0865291e718844b748d58e8a1cfc10e897f0d561d3a468c8b50e9d231e10f949e9187063429048af8eb21d5c34e869b0ab24e0414986808af31b5c2bc86d9145d15e645586db0af122ae044808504a62286167889f900a226e1a483608af31b644b2443986aa0e6a189c4390626263436a89b30dae26a422d808b010a15942878863111e1acc3394313862610e636c89908627227c36b89a90daa26cc44d808b010a143c4318865116a221436d8957064a261c18989a50872172ca0089b90b9e265221cc6d51366226c18e87610c7e07e421c83b50af10c4e0458085113e143c43188b50dae26a436a89b30626172c2f38579a74e26e2189c89f11361b544d986db12ae0c944c38501133a0c74465875f0106021c2ce93e127f6049402b845508c24a5c4918133043e4b8c019865b0caa07dc336858b0af2524c91d83130bea1b4a44fc99d0daa26cc04580850db226442b389a5113e2194288845510ed227e45c889b0daa26cc38a855f133a1d7c31086530b96179c3a689b890ef178443b489b91361b544d9489b810a022436d895711360b3244ec7412505226e36c89910dae26a43af808b010a20244058867115a22744dc86b10e3a15942b3898d134a144422a85e1113616ca44ec7fb1072201444786d913221b5c4d4875f113a0874352867308aa116c4c685e50b661ccc3ab489d8e824a0c4c3841707d21c043e4489b8b3a267243bc59d27f521661ff87e890930f5c1e548478e721a823f2c65f0dae19fa3f1d4210d991f0e38e94230ea51ef607387a48f770d3c1eb83cc8f6f03dc05947a5a0de534a3d0c6070b691df635986ad0d6e369a351c4af0a55193e32e869a8c37186c927464b8c363d3444d8f508c37475c82045bd8d4a1acc3588d448a6f350469f8d3c88af00d422b452984620c0c13f45218b3a17e2259c73d088a1216334803288af03749778072885706ac09043ef823205521b9c6d90cd613d436542d3846e0a3a13dc2b905d5096e16a8053015906de043810d03b24a8a0d7c6a700234f743a7400f8d1e532a004c069001e004400481af096612d486541af80d2019c76284b11d91002603480670022003c2508009035e3abc29b842a835f128425a806905a614dc836400984f6096c0348011001e128400484a9095e12d40d781b7218e3b9c3b241b780d206dc29090b2836f01a486341af894212d4257806901a202fc2c990c6801307e413d825b0022003c00481250942034405f806900ce06dc73e819f06e6164c0d78ec308ae16ac0e74373801200440348067036e39f40cf81f904f6096c007812509420b9422b8ec31dce1d9429083ee85cb18440e741b780ce0044034800f0856019c03484a1036e0fba13dc011001e01a4033827b09520dca13dc25b29ea01a40338011001e002425080d1017e0b947578ebd090a3b0c2c981b70a02145473e8ec1007a09ea242c0112a6d0b9603484af096a431c25a8069094214dc2de906d094201a40db80d1017e164c28084b5006e03940b588af1f05096e008800f00120b9424284b50c8a1944034825b0a52075c866452980d241b212dc4b50ca201a483684b509521284034825b216601a40db8f8284b705ac07280370c5e067c12d448580ce00440348dae85cb01a4033801105ca10aea9b8ec285cb003c00882d380d212bc25a90c6835f01a47b584a9095e42ba008c00f05ca12a425784b5002247740d784a10a6e00241728161001e06bc25082d308550b6e30685b685a700241728161001e12d42548037002206bc08484a10c5e191488b80e505b60b4a172c011035e002400782e502be1212291c1ad015d121625080672006157c29b861b094e3b7a172c1af001e1284172842b8a4617a2172c011035e003c033900311ee19142e08f31094e3d52008c2e5094206bc008800f0012049406880bf00d6019c242842b02c2186c29486350c963b5c771868d152a50b423b85930c8a290c2e08ec68c9716ac250806b00ce14dc77e868d152a1adc54795411bb2191c52185c11e9518d6036806b0e8a4ce2294c7550942178c3bd85c10a5228f430d86b30d5229248e78a428c37019c7a685371dd114a606880bf00d6019c23b94df0b26290c7a6868d1df910ae0d7800f0856178c2914525838e22ea242c1af0942121431785e9090a18bc004815f001e148e31a877a890b00240af81af1202178c004815f0857246421582e5035e172c00784a100da01ac23b94e5120e1a7c35a86e90e9a22e43c791cf0e2e244a215c00f0942009400b847f29ca1d14a6f436d8dae11fa172c00f095a12bc4b442dd8bea0652157c2af1002511a169c1d302120b4c3de87e50426067c7e942db81ca06dc94e82d385b6479213dc1bf0a7e10fc3d0883f09dd06be0078a6d035e003c25a84a90966478400782d3001206bc0b0827b0c6a0b7425084b3096a06dc2919227224e04940b082e527c24072172c125038a23640cf81991f2509ee00482d30c9218bc00781af02c2042413d82dd801e12d4259920085a700240d78161001e) (ReplayFast.packedGroup 6 0x734079822aa69f0fa43b9534d864a105a9a4c62d0aba1dc29a3c3cb0d8a1cf299cc3fd0ee54c4636e8764a617159c2b18d30a5f7086c21b52f79172159435b9454a5cf22f490752e38d421a742ad84969fb31b8c7ec51e3855a478a96dc12528d54b5e3718477291d4b3e1f48774a58f0d5420483cca5570d5420483caa53b1b8ca5d5297864a15ac35b87c2a51b1ba438c527b8ace0264287526f8cba1a0292ec7450965495604c8dbea2f302646e64873902e21ca779c3d51de645e2927c32504a64cc2921c5cb28d548f61299428a47706ac0ca5239809e02b2913c47724331b8c33e5203900622ca8fdc2070c7147e610281a2a3eb1b8421151f182923dba8f4c7490cd21cf28f3c6df0c1a4e828f1c3e9079d3d3e1038f4ea3a7130c25e84b123a5477e39c83caa3af14cc1c784e4a3a34b9c3a8488f8692223c1b28db50ced472e09588a9034d4726909874ca38f18042ce85b327c24716221805708fd46de04c938ca36b198c130867ea36748fc34f4dc9804a007c6e44db588aa36d28cec12527c1464e2e585b4a31718042ce918980b2461e02a85b688a31b74228518586aa1d0c39e478d8f1a1d3a8c1c35507a5053e031814ea1b70a3486d517b813206a28bcc3fd145545de0c8840d10be17e28bac2990e5d21fe43f88b0a2e7094c96f51658d0a19fc23d93b8a2c70fa493d5161912222e43a8515f868a10ca8aec24b0cfd455e129914daa6a1d428a3c34701b10cd61a38334a28b081c1018adaa26b160439351318b0a1c9a894c73f0edd44569f18676a227522c33b50eb8bce1d5a874c0510169439e1298360a1cb162439350e38dd21a7a86ec3d506aa0fdc1e650db8e9210e286cd4a11129435e353954ca1ab0bac177872f04d203dc05750d3aa0620d2858c24b06c142be2d281930bf142ae39a8a26a14f1a9c3a7506f88121d1c3b94f2788863c9a515ca2b0ee541469c687d71069413e1118656a093174c3a65047840e080c5975041812648342d985b5088604cc019503d8d621ad4631503ba8d20d925c6c6b10d6a2e326e4c093006604fc6e44f079e0e2df281cd0391a6a177c59750398bb217745825033822604fa818c009145140be00489e8a05b1834235813f0b6d408e1d0841ea04304941b1501fa5e21d4280ec6b10e9d403e146869e9f4f10243a3877688a311447d350038d561d327efc6b70e993f66236948e9fa70e747e7c1ed023206527e6c1010b313e9e221867c9de70ff47794f938d621c6278ac46d1e29192e10381a88c37186c3254f9186c6502c20f4f6b915206a27a7c41f1e8b4bac3a74f438c7e166e2cd87529e6b11ec13a86829e63079406c4f2784d61a0a78dc00913153c5613586849e1709ac33f4f07840a2bd240cc81906cd3c06004892c9dfb081c0d14aa3841a2a8a77bc2070c7e4fdc0d14ef38d8e1dd2773c4d50d3d3b7639f87729dab081c68b4ecf86760bca75ec6a52a4121b6074886c9d571774a574ea782224c2a45fc0e1117d3a86031943a9d2703949884e9183e24de20edc30303b51a8e2af86a284f71b6c13d4e87896a3bca73fc603292139f607b94189a871a9c6a14dfb861a50da6ecc60728c935163028d449187180446142dd83e20b7212dc0f504b506fe01e81be9b97079c0ab4dc181ce39fa69fc6a50ce929b618c941e94c307ac9a34a2787aa4952424c34f1091253636b93c28af307c49ba442b811602144a68dcb129a1b5421586d7150a0c4c2bc808b01121b6c4bd82530a02021c51390dd2262014405a818d14c1289e4a686d508561b5c542831301161b6c4bd8253057e263470d494d810a02243608dc10d821b5421586d7150a0c4c2bc80850116022436d897b04a60b3c40488670a22116c5138761010e253453085f521aa08ec4c6c05104ed253604580850af202244bd82cf1012219c287855f0fba1404536898d129a34fc530494d810e0214044894d016a069402886332269372622185b69a8b06342fd4d3f8ec21d7c0c68a898bf21cec1e84a6d8ebe25a24c8c55d11e70c5406c48d58ab24e02454c81906c521a62b3863688572354189842b0626235454486db10d215e428087610116021404485f5031a38cc6e580b301e603d41e3843688571b5c36d8085011225bc52c8253273a022c04285790a1e157c2888455273e263436d875f010e02244c8865b0b724fec0f588a90b3a10ac7c886c11f1121a62bc8a6d1a7e1b6c6a2898d0ebe022c0428a8910d223cc2884db5824a16da479c45503e24dd43108195022616da434c86910164f644794d45a73e21a43ef880b271e4f6448f4d3f8db629b469f93d9151206344b74d3f8dae15e44028809111e219c9cf898d151206344b78a5904a619d43588991295229a2544c087011602246fe86c11be929b62bc86db0dae34fc4048867273e27dc310898c91ab0c4c53685790ebe022c0428a8911aa143c2af89910ca5235636b86db011602244318869116a202c69f93d911aa1dbc35e86bf1c6534fe042808912be26e44fe4a898dae1b6c38685790a020214044898d0ace4e7c4318869116a202c69f8a890edd34fe35f808b010a022435e870522f64fb47d94a8991aa0b34167832504a627f2536c76107fa1dd43b986bf14571cd41e54a1f863a10da4dcc253059d265636d86d712e926462e58579011602142f085e30dae))))) (q (q (q (ReplayFast.packedGroup 6 0x19c0358eb3143229dc06880cd002e008c48085d7211217a4840893d1fce04940b5908b20ba18b4ab294f50c0216741d784310eca16dc83f84d908e24234152908704ee1c543708a749fcf01a4036806b210a151450c8a771202175c84485e90942019c75988d300ba24f401b816b20ba559421384312106453c0f180e705f24be249ec06b00d2240406680bf1fce58144d183af027627e4115893d04064172b02ca1928d629daa0bd41700ed5136a26838694330024a9e8a18ac071bd44a643418dc20d0439445a98e7a16a41bc538b87b24e2aae1c06d00d61a7aacec9790572477a4bcc6db12f11fd611887f50a5105460af8150a7e31814ace47eb8c1a1faa79ac6e71e694f2637193c884f70f6413d4e7f8db239fa0c5c60503154bf61eb95c29b9718049f848c18222372a140c2f705011dfe043877e915f1d04457433f800a004c29f84b525fa122a007c68f1182003a0a8c1d302a10cc619f833101b1579e2ff95e6ac0309ac37755ff80920202afec5e10ca957ee3d988310de14ffe1f193feabf31d14385877085170a2c34e55f78dba57d6aa9928aa90f19f48da948691a3234445355f38c4e195aaf8c10125b957be1258678abdb28c43a7441b864a106a4d7c12b28d51bf637e89aeabd70c3ca1955e98806100406c55e78c42195a9bac3d526e957968158f1f02c24282af1c08d012614c2af0c08f012617f2078c0f10161577e33084690cf9514606e9450abbb0f84ada55db82d6057c75b4a1b943617642ee88f0943724142ef8a1aabb31ce4398839cabaf183c9884a0f8bae177c50755d58f9e1e5aae9c3e1043e4deaae8c54b0b25573e3a486a0ab834e74ae055cd81fa0aa2ae0c60f2b8200caae5c03303124fd21cac3950e794fb69f68c26aa2f544c76d95171d3d57261ed95b4a2db22f43a6513b88ee14ca899c4690b3e16da80bc08f01220f427dec6dd0cfd3ede04990169f4707dc1e64f279e4e45b47de82c722753c9e79382c305923eda793cfa3058a44ca0c5c18b1e4d571e184830f0d9957160f68156ab870d3c1bb5017888600ca754cee5202e3aa40b28ff482a304240a84ee59dca3b140b590689dcb057c0b08ee4889f113c27f4183830607240f38122830f061c2fc55c1826606249fc53ab8e9256bc39e478385ea1e0a57fcaff275556fe08e873ca3ff47dca9491feab7b12b42638f18826304c401955bb86a20d4c01955af86ae56ba95ec053257956be1ac8032a29f453c2e0907ea6c356bc9b055b9a9120de41a88032ab6f183c9068033026616d2902c565240956d63058764ab67045408b873cab63031406a822aab5f07ac0e455ab8cbe3c2e36d8f0a9e4f16942fc4a8987ce197c36d82b90d9a3c9c0c6860515121db41e74f27ab563c9aad6cc6d0ac6318a68cc56b26163462ad5c6db05720f9c055826b05e156a63b4873c9e4f0ae432f86db0da21b342ab8f2709fd569e0c283cea92b094ca4a55a584a6518aad1c5190ec956866698c9b02922baaacfc6a70d6232524b0c00912c156760c685fcab371ccc2d95599862e0a82acbcc3104a6325aacac24b0541564e329865b0c4a085aac8c4410935563e3548daaab1b1624274558b829242828a3d4a72516451c2059384a28f529c37d928b0c4a1cb42059146ab13555c1ba558787d22912ac2c455035d4a3612990e72662206c1f4878f2519560e31093be9017202c168558187b610340c283ccaaff102c37f8770aafb183c2da557b965e55de2eb8d74aaeb173c2ee8b1eaae7173c63a55718292379a333c88d2935121633384848fd71b7c23587eaaadf06341e6556d8c261dd2ab5c4650b6d55a61d4915eaacf08340a49060aac3173c2ee8b1aaab311842f4555784be09b401944938e920a3433384930d4155563589422aaa71beca53872926861c9aaa8c6130dd21dda157c2f5055d4bae20c92eb241d552622d81aeaa8b153c316487386c621cc2e2554387d249b2a9ec5e5295153fe76e94ff0c590b9605382e4aa77094c75e485590aa224aa9bc3252875549e41a8640aa430c94998480b90162252a8fc20d0905546e19292ada55a1c72a87c32506225436a698416a51b4a343e450d3a1a649d2a81c8170f8953fe3e4855d1db912462488452a9fb155431654578d5219d24e0c60f031a515a1c4c06307122702a7dc18d27f153961d994daa9af113424f54d58aca142a8bac6dd2a5a19fc26c9174a9a71e3c41c54cda886040c06b834a915f197445754cb823a0562a5ec101045652be06a8596a70f4e1c4538716a94350dca4fc0530399524614986a0a8d30c9438c546586120f2a8aed15d24115156a438680a897157c3098636a88f1ba43b75445868610daa20c6fd0af61c9aa1fc6130ee550ee106841ea4b7496c3a854378392073407980b0a85b01341525423864a1e32a10c00911dd507e9ce83caa83b159c2b58c56a817019c03680bf01a2502aa0cd41515b6175c63954158bba173c56b540b8b2e13929fcc3db26c20f340f481c8a7ef317435b8c8aa7eb0f341e7809127394fb656785d118294f960478091079d4f662ae9236a7872cb42e88d7295ff17742e785d915fd4ee605e80c704564d9a9d5d3ab0bae177c69153ab9606174c58e539d86b60d740195379811e02340e650aba1564ce29bac3fd08694dc6a1f897ca6d715ac18853618392) (ReplayFast.packedGroup 6 0x3db42e094e72a623f9ea7583b69edb02fc066822b00d23772790c043267206ec2e880cd017e01a40338021002e08ac754813f1e42083446189f49e4301b403490690b82447251bca371dcb53ac4734a378ef628dc750d4eb13c928de75081bb0ba2010c3a88ee526721dec0dd80cd017e0edc4de822b146d3b964598817019a02fca4e822b204226b2763c43d00713a86a758982936319944bc49ad80d23b1c4d6901902ca3fda4d6c16102d641aa4cdd1bd0b7e46aa4c7c8a91df9010e39f8043135a010c52681bb1243174448c40798e6a1ccc0c693bf07b64e4a021c04300f21cfc526407980f2010c04f81bb019a02fc034873f0e8e279448c822b076e559a465c5c11bcd1f16036806923521704850409f8e7e2812021c079008623a44c2874b0e8e0edc96d95048087010c47c87470376027c3a888bd107a1d2c03c806b00ce083420f831d076e541409295952075010e3e287330c26010c0dd820d040e4efc46c40438f8a027c03c80429193092c152404383761d4445e883d0832107c17c81e30e66184c45987d7119222ec443800900ce017431f853b01de22243ca914d28d6010c03b95651b6123269c788c8813f1f1430981bb0e66017446587471e36260c2508751116622ec45e87d7110e20f44c986170c2a266c75083e907d64efc49082070c7e407c07787ab0f463b940bd938d1dfa00f44c785010ae6190404f498f931e159c97489b09dcb1cd439985f90ec60f32750d3bf24e224826f4c8bd107a22ec443820f0c7a03bc20f4a77a146542c790493d824a51ac4c947c58e8e24f43e24a37841a443249ec1bb00f21d4445d8887017e03341158735127a238c47491fb11b251ac09289df8c0a53ea49ec74b076e1cd401080172a2a04fc72a876b031a21ee1ed83cc801f151c118800e8f8b01e4066874b01a218b43a383b71ca90666035806d21c501e603c87c5127a06ec06880cd135a21ec31687670ed629dc51b8de90e8e1ccc0cc892f89ee4e0a0ccc7511176221c05f8017015e18dc31c855f13be51ac0cc892f0ace1c9c4a54de98bda4e824efc55f138a159c39389de946f06ec49e8079135a1d1c3a888bb110e1b6451b8daf138928de43d81bb127a1f143a289ad0ea201e406680d10c5a29dc45888710e66273451b85c49b5f18dc2b386d513bd29de39a873327e217d4513419980d601a40cc819f1ed926b63a281bb0b9e26b4521487b819a008485583d507fa28ac3ba887b032a183c53ac6bf274121ee3008a7480f31f140dd893d10f601e253ac73314e33bcc2fb48c9a77e23224d6c009141a01b403385cb09ce0024506845508e206bc51e487b8e8e1d14399887b135a273451b88e70fe2249a51bc017004204fc0a48009121a23bc30085b708aa11c40d78906939b23dc3f88930935b1cd40668021032a289a43dc7470c2621ec4e6861310f628dc0a488f890f71ccc9df47f18bba26ba1f8d319002901e60dd893d00f20fc42ee88f687e31d1c4e487451486184c2098751289e22e445883e9112e20843ba83870dd20fc413e81e30a8a18741f9882f10f50fc60048a0d0e6201b403490b721361a4435386ab147a45d452440798e8e1d143e281bb127a173c30b807913b61d44a2788b31162205c410838708260c0c1b083f3046255e441540798376185c49e85cf0f8a104c03480670ea222c445d882110e2221c2e3848707e20e1ca27827d1b5e51ac1f9803710561e6403c807702d603a431f43f18b9e1d4445888710b8e22cc40b841314ea01a43478a7107e114a64ef856713890fc60348de906c20fc43f885288f8b264c0dd893d0b9e1d444588821135a1f143a3838713051f1643885cf0f8a171a4d6c7471306052447147c58e8a26b434687c49433286454d4a7580d601a46f04a718ed237ca533c4550abe138a28cc6d500da019c2728519281528ee25491dc927b1cfc49e49f98c1e49924e8c0d1017e01b403392890b2e13a24d1c9190376033405f80690042005c4a8813f044a08140958fe28683019c1a2806b054a005c01193d306821b7413b493d949a24f41d489e51232052403580690e8a2a544d189f9147627448474a3b80d601a4344868f211928662b38a3293f301b4035806921792746034868f0d1a433a4d1c7330ece299c30085f70d7a4e8249ec93d001228a4526873300d2008400b874713ca268c816860d07c224643b281492a121b9c371953920e5268e3a389e50e8a2a5454d81bb01a202fc036806b00d228cc2cb8567234e454c84f837f0d1e465c3b491ba927b01ac033834505512406238952c837706ec51d47798d6223447c941bb837653ac3bc48d382c2057c7744779920205244e841bb837618d453841bb943206ec2e58a770ea222c443887c5127a1a342e3403980721de49b748c581d203b40bb47c580d237c20ddca1914ee01b403481bb216e175c48041bb94ea002449e8a1914ee01a403389010bae3b140dd90691d5203943e283af06e227e483d920f03fa00e4458807710e21e5443c85c50a8a18623e2c06900ce286453b89010bae24f453a81bb1dca51ac4d141bb80d2019c76289010012234c06880cd017e08ac213822508260ebc21890a91346425418180e703763fd401b807727c21e6431690c90a8a3a820ddc19703f204940dd81731f021f14462948094eb01a46f3493d80d2)) (q (ReplayFast.packedGroup 6 0x1cf2a41c1bb120a57dc5998b1109421594a40c5911cdd51561928f0b158d50fe07c8224915f22bc894540b8bd247f29e9c60d08ee16ca9c1c55d2bd54dbe2508afea6c71c04894532f876e0a8a98fc55d0aaa4df27d1c1f11f454c662f0847ea17b017c85e530581ce03ac0778ee2a17b01840328ebe8f8342f43e052f98d622ed296dd12926861f2295fc5ff0c1606526d7c75f0ec60bba078c60f1b5d011e02380f0a53f015c2d952918dca5802944c6db05720f3c1e58739023e0b7436852778dc61a12932c113022e17e290dc60f0b6d46f61d39362a3771bcc9be431581220c54af851ab85ee1a340065199a57e4b228cbc0dd00ed45560ea80ed0f6515362a6849ca2a757a43b9514f8c1a16e2800c45b0ce53ff632981010ca93d968008f649ebb3ff47ae5001a022066c8004ffd9ffa066c803511591a21c7284aca8b1302094c4dd48bf806a22fa788d51902e205948504ef19de205c40b290949de33c4475b41459de205c40a24f1182ce3c42778cef102ce3ac2886c6d70ec9438e32f86d721c5440ead9813ea1c7571c98250cf87c2072a825d04b095e410a7fcc1651ff14326223847ea17b4a7c19550a988fe00bc09f508f86062222846c4cf265d422e21f853f0919421e06080d50b29421627685f6a1070264567507d803641f27f0c02f00361b641b64e9d83ea056a415c82b2bb63a7274bcfe102ca3a5a234c059006611a480c507f8112021c7c4507d805e11fa83dc08905ea0b0c9485079809a136c04084dd0cb52ace5d78ab3041a2dfa83bcb8b0d662eea45bc1192b89213607c822a8893056c0ac80c100360202009c5530892127a006c84d091a003400988b6a0eb41d41068207155541d6577820516ed41ce36e93d28f8b1b5c3e2507180c2018c1c346958d4e1a52835c5ff0c4217e2196c0e7065a01da834c24b2299418e18c82d2a05b172c8a6501980b209da7fbc6d527a53fd61a7873c9fd70f5c1bc4f718c0e16244b44f6d8d6251221a9d25304de0d4c1a894549dcb155427f4ec78aca116c749c7171cfb520c3394de98cca1a726d7d20d0b6528de19c827a93d313f42fb49d1874a49da4e6c0591f6d266e347868b23591ef617b87bc927b1b64a5d492180be4be2318c63103ae3a4a415c16b02ca3faa3e2c65f0d99148637a872886831bd4366420b8c021482021c31d2b2900ee01d820b149a23dc4c980430376033405f806b00ce0d043e289f10456541410694e7024a443c879868d1486473ca6f82a7149228f412594988f8b0d0401d88f70086034406680bf0f8a5454a7a82250c1e1d9499c83fd0c5a1dc42ce8ff4868303340688341008600ec10581bb149a23dc2ee882b0ee618b43b88993139a0f84302818d14ea0f3a464c46b048d20ae526899300d6019c21288c922991f160dd803b11ee082c52685dd12790d067f3820b80760024831414582ca41ea01dc03b295205140048043037620ac105903111de483c0a488b1289e21c4466420b837620ac0a2803b008601b40338341029224643a888bb110e082c274944b2671082e0dd814502922464415820b00760df406880cd017e01b411583b711d2442c3e2899b040e18b4a3588d911af0494a83486ba2aa0dfc8cc482b8b9e24821a0c14506fa01a401d90a1076e01ac84480671d8a01b485b80430376432c1a0877321920fa42128617212a513c46b886a868300ec0a2837d00d242841db80d1019a18b4036806709d24f84300859d13a20d04aaf420b807605141be8043037601a447185d102924284a5489b710560eda01dc1450076082c0a480430ef6184c3b983e9037600241c28825106e179499c927513d1082e004952e8077172c0a2837d0076238c48c87511166205c10583b706c2092c4d1c06b00ce0a9a105c5cb007624643a888b3111a238c2f488f90c02268c2e5820a934716740218021002e16dc09f83fd27424fc435e8770919b0fa43b986130b89082e22a8471120e19cc8ab86b111ba244c37092488077051402181bb041600ec4db882ba41e22c4438882b26711c7e1f4943e8a3309dc152403b828a082c0a485e900da019c46689a307c2183c3b28daf0076139451b83412436502a01dc1491346183c1f087650e3e034400b806700da139473e851900d601a41a0940b2a1241c4758907d20ee41e47b8803b0d1a03749bf471f80da01a403390752a121394a0583418e3e0d026d7c45508e22a1c88a8a3780d6019c125953906720a92466c1450292172c02181bb241e513c45883e910e21dcc415c61324d1082e0a485cb06fa00240dd80cd017e01ac034806704560edca8a90611d7242042d7820d03fe082c84c8a050076513c18183f3263e20aa0a2c0090376033405f806b00d2019c51b86130ef636bc1158f6d0b963b94a758983119a0edc4de89e52a2a539c106920f024a16bc8308edb21e637a481d9103028a3b1a7b6cee50ba253ac1db89bd041a442a6d7ca370c261dec06680d10c5a00240dd8ff71eda270c47389e50ba2483c45d888724fe249c300859d251236ba7fbcff71eda239a7fbc0cd01a228dc31686130ef6167430085cb008606ec7b689e507fa4e8490787711176221c93f89271feb1af49f84f6d875253626d7c3e1138a36bc3b24a3780864ce477281bb146e0834790d4eb137928de51b80bf019a08ac7728f210012) (q (ReplayFast.packedGroup 6 0x3d9434692c90d7221f43fb48f58e7e1d5c05e80190bca0202246c091011e12320cdc091011e066c246c4092305066e0ed819b11ea1a3453f8a470d1a27740638093004e02440ae8905121e052475a8ec10a7e10fc8cc848c920b1acc9a88a9291eb009c06380c900520a3c47a815d1d6523d60648029051e024c77d843f0a7e023c766810d03b206043ea880f09e123861ef93988eff0244047930c8df7024404786a187aa0f3a338c091011e0f5c9ef420f9d063bac1648f0283b71d143328fd08337066c0ed820f0ebe4d02107c0c9017a083c3a294c10eda1bec9f28a9f0ec24e842118a09069626041928f0c841f023c049956483b71d043ac874101223c1404683b3041e0a5414981db1e1a0ba477782c311c1083e343808f01223c1400c80291df21a8496487390fde4b341078eef249609da107c0911e0a0234a088e8a83b7031c01383ad02ba3afc0488f05011a0a541498f0d05d23bbc161896b12b5066e06480c7017a00ac013801900524f24abc94db0ce223d44e386a9076a0eb40ae828f1d7e3be43458f410336076c770822b28ba559c23f41db82be059c75185af1e75066e0488f05046a0bf4063802702ba3afc0478ed1011a3a2c0498f37017a23c40ed88ed2ace3c9411589050eda3b8479e820f033615043bf49c7945a536a47ad4db018e009c4e394db018e009c35283ad02ba245c4f18ebf0292292a338c08d1d16024c79b8019012200a4794850711ea28b43388eef07660a6413b8daf26ed28b60638027138f0eb4485815d148256544ec48f5818e009c1d6815d11ea271c516959582923afaabcca8b0d4a4d4454f5567805600642c4945d09d24c6427255658bf629aa9e4ca99018e009c98189dd121e057475f8149148d459637191648297183423b814b2791557e1ec82d5061a0f440f780d8aa63197c01782b906ba25e499d924b0aae064c27f552f85720f6413d82f101ea02ba331c66304ca4f22a8cc3e304ce0baa763c6b31d8d543e0948362aa172cd42b38b18aa0b03e4a175213a42634faa7dc6a7167953d6acf8c8f0d563242141c231050553ae289948b0cf14f8e9f18678a9330d4c5985491843e1952a41c2b928115156015849ea7cf2cdc9e6c6ab16714e9e571825316754e963528b3aa6df2ef43528bbea6c74e0c393534f8e920e8a996d49d27062162994c60d262d4b5e36a86f50e4e4b6c394519ba2b242941bf919aa4df07ac0f290aa91ab0f242bc93468cd319941b4c7010d990d4e380868706a62cbc46a8b330cd20da459a926f13622b1a937c6b111fe240c7c38adb074e0ebc5738af3064a1d3c45c88bd0f1e20f432083110e32105c0ea80ed0a7a0facafd525d88124b1c92cc8b707450da61b492590eca1d1433287010d9a0ee43b8525986d21d14380937d26c64c7c3b885eb265148f61f3936c8cd319a491e8adb06d21c049be86650d9a0d4c59788d516661ac43a2925915e61dbc9e685eb164d4966156874f1166200c15c9241158e092c904523d8e0219941b486cd06a62cbc46a8b330d623e1c15c8ac6a2c30a348a5c7010cca1d1434e514387fa10ca334d4db166912ce20b86e928e90da636c83690b3a2c9a1b4c7610ebe23545998353165e24140dd866906d22cd435884b308c211cc8a18adb2b76497409a94890b6a092c2e59448a287115491e914289670da459a866908aa12cc56d8aff06a62cbc92c8353165e235459986b122c219e2259c353165e23545998369166a1ac433484550e8a452c12580590cf211fc448802f11724e943af8905037616d402b834f0965452e3b08b1111aa2ccc58185650b220d4c5978369166a1ac4334914b15fe47f28a5c353165e235459986b108aa1d142e585af06f21ce426584811fa31c0434d43698cd22c443b088d516660d4c597931516061644359856506d2015c02c8fd127ce2b6a7e8c353165e49648a5436986a619a498a8b1111aa16443a2847f0882111c22288d516664c5458185650ec23f44937836904964f9a1b4c8d516660d4c59786b329b60da48a5526f91aa2ccc581856506a62cbc3a28adb24b249bca4894daa4df23545998353165e2c0c359914aa4b3094c8a1c6db158d3f462d794a89e17007499646698e8a24140dd8f0b003a00c433494989e171d141a988d50db61d7c2db81250b66172c5998b2f158e199439e8f0b027604e456d827704a60d9440f88bd1fa24c549d38b349fa32c445998b030b22116c2b291429e172b1c2e58b1116662abc04c8f0b166a1794581859108b615947e89191809e02d2785cf6d04a60d3c56d48d58daa06ec48295f488c7092c90b4353a5ae19741a987450e021b5c34d937d08c648aa1a9c1bb120a57dc5998b0306a61adc59a88af8e0222ba1a9c65d1e162b1c58881bb120a57dc5998b030aca16441a987452322496459a94a929b6227414a829915e61a84937950f11aa4d3a92ccb1103762414afb8b33160615942c8874b0bd22c0c9b791fc86a72c44a4181bb120a57dc59987150cba5154579874525063c2c59a8ac70d6e2c0c1a98b2715b653ac45987510b9611c42ce9258a9d7205c430836104960b2493784550a25520e32e81bb120a57dc599945515e61d14a418b0325062cd41a98adb29bf1d3c45994bb902e521e1b0847584961f92231c65d120a06ec33e948708ea118c2d29499a73a) (ReplayFast.packedGroup 6 0x295625789dc90af0bec962480d90ae2032179c6db05e5291e0eb943c8177040c5234001800202ea527c76f0e621b2a525c53d060e4b121cac359023a0e52523c30f25b928b600f808094371c8c2cc4a0f8d3228262ad849e93e707cc0ae49ef81fe4c224f5c11b2b7d03ee03380fb01b1279e04482ff2589278e222941293bb03a403b47bf8d1a4c1a005c08922f90006000800b0f7d271e3a3840910ff1bd43b84695a14e21fc34a49bf85a60aaa4ddd10b132f3b6c0b4906082e305a40b781711fc524961ec8924830f18140c3496b8c2214b24aad55b1e2d253e7b19036927324e482285071ed124e628485031ecd24ce0c887ba92531bcc6f44925a49607bc1e54917867a242e125827a920b03f4aff46f98daa571c37c872891fb0834811863891eb04ac7c848f1809a020246dc4af09463cca451c4b923d521f613087e48f4b3d2c25a91ec8ec71b54a5493510dea4b5c89487270c2619143bd44cf899e19f228cc28f0549138609d83e50c1e4de21c6c0991ed506f62b3863e8193024c048808f079e0f4c3b1873b0bf900ae371887c804f5164338899f28b223f4015812b0192009ca359459037a032447e85dd14aa172c30393cf141d00ae0de80c90056271c46d85d7126500aea2c81bd011a023c01581c51271032e2f093ce805704941c640278192009c3d29459127226bc47e40278192146435b86b106be009c00c87a5027e00ac48585d7148100ae2e588a30c0e286c3af8471019602f4015887d0b2e523c24f84e09147172c9e88a0f11e121f630684772bc51e960de89c68a33032448b87a5037a0e34046808f024a071428c438da8d603220dec1bd28b251fc064838d14c51e962eb8a4a8a33245c095894e8727181c2f093d0871b1ac452d41bd818e02f40de822b03b30ff437d41bd818e02f428c822307b6024404783cf018e02f428c82230c1619c404783e9037a56d4390934b003251fc0ec838d28ba50dc092831d03f2032448290170e6a1dbc32388a3083a20d441b8817116a0d8c472920f132d0e3604680912689076600c80290f4906f606380bd0a32088ca3f8671003200a40de827707ce07620dec0c7017a1464111867101921d2c1c681bd072624141db4393803202f4155808105db1b54176438da8ba024404682e9018e02f428c82230c1619c400c808f286e21f43b0872f0c920aac064874b076e0a941c9838d0ee51466a3f8671017a009c00c802928c2087c13b813f068a146437d873b084e0aac04088ed8bc21e82451c0c7004e0574049808d13e623b445189be917f109c37d48a3a18227ba3d2c33d04ed1e0e36f91348a330f5480b419b8dce4872064c0c90e02050a064c0c901965152064c6710191050e0498091298903260cd87a50122050c0649409141103269a884130286066c3d2806f019202f454f87830696146454c86a528fe2a2a28cc01900521d2414694dd0a311e0e47a8142867f026428941d9811a0244a29414383361e944dd89e700be01bc0638093011a020c0138019123a057445f8955027e04ac1b188151042249437d81d9084e050c7f690251ec2409c086833e83b30fa4049808d011e544c4ee86b91ebe3d6445184251f3607640b287832015249600c8027027e031c0ae80bd076e088ca8b48bf83361e9445f89c7018e02f4115892507b64f92492c60b1376279c48e83e907b64de4092836312d6293a45fc19703361e944f380c7004e057403780c9011a024401484130df60f849b3842708520aa41478687124a45c48bf8fc305ea0b1445f492583361e94049808d124a4274a288f76924b24740a48a4e8287017c049808d0106023c82a90e11f16437c0a1833f829210fc06e8035096a0cfca0b47a5a50a1e949818925018e009c0ae80bd011a0064047813f044652a44ee88db0d7212d449449dd80de27740b0816b20a5277674b8ffa8f4b1e94492c925138f0f6c9b3496b82924a52492d2852952031c05e85e3045514ae25a852a921f1cfc93147a5a50a031c05e82230032009c09f80cb0192031c05e87a525725164046808f2952179449288db121e23c2492c16102d6271c83247a5a9520064013813f0126023404787a50d723e6c25a892512531794478492593ba12d449285e513d52496064808d0052080c7ad900d01ba00d41d6937f0d0e1a3414790068f4b0064013813f124a4c0c46d80c7004e0244047815d125225ac1b1881510421e941f483d3079e1cec3b195e112711e9603780931146278c072816507023fc47f78ea505fa14fc3d249e3812602348088f5b28a2404a451c383070a1a3445149dd818e009c1d583b502ba544a4e3c4b5142d25ae0488f5f20123fa40b288da92b7080c0959004921f12d435c490586aa405a47ac091011e0d54925477f8e721a0235ccf8f1ec9083e10786b91d020b0c74246b9858a0b1c776419ba8fe032405e80190052066c24688f5151602040ed8a99051e1a9448786b90df619c43bf89048d732a7c0468019012200a433886b904ee1b841ec82ee8d7319c44dd84a1123a009c00c82a3265e109c1ea936712aa04fc09586b8921f23d454581db15321a9454f80c900520a3c14d833d053e19c484a913f0d1a44b2482c277265d211e39a884690fb006405e8081018e023404781c5109a0bb4305876126f11fde0a48fe48d7302340478f5f1eba)))) (q (q (ReplayFast.packedGroup 6 0x102a08d23f129950162369218a807183c2dc53bb8e621ccc2f293ba9e63023c79848a3894e228a251d1e123e6128c8fe53df81de4f7a2f8c5f10aaa113a9efc0ed21fd4f462f086070b7142fe90685b69efb1cf42d2c5a50b4600ca7bcc6650e793da67bc8f691efa142485f4ecd8dce3b32895c0ff08520d2a87dd12b223e1a3c87d53cf8cb607ac32943598ee619541ac86529e1f350c2ab89788e23116ca6a417d82fa5754039470f8e1e3c4c3898f4c8e1f1c3c3888f0ea7931b6c33682b70d9919163228590a78b01dc8cb80371b714aee1ec82b925750b9e17381ce9dd73bac1e953c383261694091499181222642953c087254d166606080d50b314f06930944b15214ebe1fe83d507952fde0eb81e120d92f0e5fb8abf17aa2f0c7fd8b46a733470c4cd9158a6ff1884a5253778cd613f4369536d986230cc3528c2c81cb1dc49c1877280e700dc072816b00e54d8e0818598a6bf2bfc69d85d116154d2e1fe809c9f1f52741ff83a51f1d206640c81a8a68b0ae43e2532f8e76167c2d095571d094c7e57f8b251a52176c6bd530da63e18b2985c55f2bcd4c262ab885ca60f1aa480052fb8e8e18843b952dd8bc237642dc85a1027d20ce41984188563205c38f423384660ac296bc5670e394b36236917ca5931dcc443861323f54ae6380937c8e3f220441a820d24ea1c7c31c52b38cbe1cf27a1c6b71e853a562ab84fe82cf059c74a42e9811a0ba294ac06d09d240ba945c27f237d4a2612e826900653ff67fe82230ca949ae80d88d320d9499e6438b63040e313a929c2072bd948ee5998af9040e2ad276acda31daa2efa90ecaa716ea08345c3520b847e0a3c18c87c4a3db05ec9e24b8d971a2eda8f5cd191ca147a638087e289971adc26550558ad615946a843598202415208cc35902311dfe137877e91b712b446d51c987b24a228dec3e125f546ee0f5935ea2e345c49454a1b8206286a78ac6e71e2916f608185bca3331834ab55197806a465a1a0c6d5068128063008a00a2ff137c4824f5b83563d6a8bec6d726a945de36a91baa0ff021483f438987b6572a030c061071106de03081b6829f057c0a740e181c24aca8b8d1cf2aa545beab093c2a083183c8204ea780363a9a8a1c62b22ed0d5e1ab91e88897110422585b691e71b2c368855b11e517d64df82a88a4703cc291416f8bea05ba89fc13f00ae372a545c54b151510862108764a27b181c2f186529e831cc439c8f409b6b04e409984848ddb1d4c459888d28d636d4339432386461bb438c4483840e120a89bc60d210144d630988c290ab215490545f38e761ccc99c85f3144d3f961d48fe49ddf052477746ef8e821bbc14994dca25b13ac99384e8a1bf182c1f094051d8143263a392c706aa10247e950c1a84a1d3a856c60b24d542763059490a1031b9c21150558aa203aa829c5d72b15411618e901ea06f3ff42ca8652a0533fb411f83caa04f021402f80dd2ac5286e2a88a1a8eef18ac81385fb0bee07bc3998776a047408c813c75f149d408e2fd85f70e661cdc3bb83c70da5404e1ed8605031a50da808c3db29d94036236952ca0134d8c39742b181120ac2802d4e517864c0c5ea812506c620544388abf200a0fa4a548edd0b96184c9338bf6a00b0d8c40a882124da2fda7fdc1491eb13fc615f82489fdf436469f4ef5a1e642040b28ef49fdb0c5c1474feb85221ca2419c83307053fa61fe8fe59f1e4ce27f1c6d70d093f461ea91429f7f1ba438994770eed234646887169f73094ca0147d58bae2832390c7210ec90b6632f880f0dc61a1473f805105b21f52384c7450c4a1c243b74f9b88da49da7c7c43508664e0c3b84f2b9e5a14147954f699ef242b27b3c44d092d3d9607980b29ec71d143b94a558a9613fa422ca550a7221127b0c1cb009e07220e6c05500a207327afc6db24913d7608981949eb7044c0f281949eb304ac0b9950306c53d06226849a9a3334649858d548efb1b441788557297d09fe13f877d1e821ad43578da49e831df47a08da89e9715949564623831a541ca1c90ce830f188c0c34f478db2552a7a0c66f0efa563a33cc6790d6a4722405c80b0ce93cde0fb928a9e4b1b6c15c83d905e13c362b38716873b4afc3b2411987ee437408c83a907393c161f195b88eff1dfc9294f0388f20b6a77dc33b05493be61f381c89ddf1d4c0b9879111753bb61f1826723793bae7a383ca9da300bc00f813e93a327447df8fa505863ee2766c57f24653a7e84f902902c23c720b7c1f129f905a6af281691fda05bc75c416982d2058c74f4ec187c24f02752c2071c1d3a4e3528e9285fb1b544a690c90d95002e17e800a93773c444dd4e9788d6453a745c6e90f893a161f293ae9d030f9439a87330276486c1bc84552bdd37a630785b509b2486a33cc6b50cf136be23585e89a871b6c15c86d0953f39fc2328a99806619b415f880e90af04f48c5807a901f13dc9ad47d5815a03dc93047a781ee02b2277c1e525fa044c91d417f87b64db2075c31b2869038e0758856813b0f8421b40078a76038c282817f0faa1f4440787a709de001c04e49d193a245bc163913c93a30b2416291368b7b0c3c391834a8a6f0f744e8427f8a6e350c2de8d4680f70d3c7f5400580be222496289210f5a1e5496c800500f6052413f4a938dce4922545c5150b29) (ReplayFast.packedGroup 6 0x19c0368003001228a4274855f09ce115448c809f019a02fc011824b20320dc433b8893112a221c41e86411536010c0dd822b0c7e058e034806702e23abc0b18e9893e301b4033947903c252a481841e1800600244fa89f113fe1aac3a788bd107a0784a108a1d0fca0a641358961013e01a403383251de219020f0c09f13ea27c44ff86ab0e9e22e43c7806d00ce13a42af83111406281438b86e903c2175c51e4a0580da019ca3c4a03920e56ac46e49f193ea002450189f128422874a968a050e6e4fea501c9f51406508423889069407027c06680bf00da284c02181bb045617741068a032a39284e00180092a8228149fe860714264f847698655001218845094a058012033405f806d00d606eca7c822b0bba43e4501d11d0d1a449a4ffc00900da019c5129479150527ee2eb82031ddd27d685388b3111a1a9c004867308aa27c46e58a1293e301b403384e6937b173c8e849a38d5629ea4cbc6b10d4a2a524c1c1af1505233e355806d00ce06bc53391148b770fa4974404380da019cac64003808601b403380030bc2139ca6d85bb1232010c22a8471120e06bc31a890c800700ec00187ed82764bf2001d4db0b7624640dd88f714be22ec44385cf013e2364103800323f50e7606780cd017e00841ce8e91045b1afc3ba40038b76027c036806b00d2019c1169061220a43cc76d8003203d0b5616a834a8b7716ec4678043013e01a4033896902d23c4409289830fda414c4c947ed813e01ac03387ec930701a40338169024a3c440358069132e260c4c98399241e0fa4518499786c601ac034881f102e22f441a920f083227241f483988b77233c02185bb12d3178401d45bba9b6293475080bf00d2019c4dd804300da052484d90a10b76428c8dd84e892bb21ac85048cf8086033405f806900ce233c11582230bc204ec0b448cf8086536c04f806b00d2019c4dd951529ce178409d81bb041a41844678a4d029217044f28a7707321daca7148cf80d206ec106906100ce26ec2e594e700d63bd41bf895d0ea222ec44389c9124e170493f4043a9b6027c035806900ce002481888cf08aa010c4d189851e0250841018ef520c2265c4b489c306ff0dfc52249a39e36010ca6d903111d35084474812500d2019c92189ba8087233c22a94db2062002404f80cd017e07e4a108223130a3c6c3ea8042930b04ec1f2921b0e760dda4b4c06b00d22576ac3839892ab092c96f8a1c919f027ca6d88cf12aa07e4818942100d201ac1cc83e900124bac506495591d201a40339421137616bc495c06900ce25523f6c7ed1f2123a603480671255233ea6d9031013e01a40338e4b119e172c2d788e903f224aea8b942091d3010c97e8f1a80871d44459881700d6019c1b08043203d233e0048a0d1386233c0a49420919f536c81880692142175ca1045e78bce00ea1c0c5e30075027e8178381013e536c50247ad8abe445204fc09f1406233c4ff86ab0702033c05f806d00d6019c3d682a904960c741a5826b13f634fc448888d11722294801871d0b964342467c09f14060e0406780bf00da01ac033869f0dd20aa418e834b252227eca6d87791409027e04f91cf13fd1eb61c089a283c301b4035942a813f07841c0806b00ce0a9c154831d067a027c036806b2731027e4ae824b03c2027c35389fb04de26141b0881b0ff60b2c15687c484fb181c4b441e19e4240bc04f838100da01ac03381e10d4e0a9c15489fb04961c8c13784e9205a26120f0d02f09420e04467806d00d601a4033805d11d21db41548723125609f48e091b9235a429479181e10b82151407487ac925701ac8ac48e987021c9603580692335027e5028381013e1d621c0c725205e0e0450191cf13fe01b403389bd09ce281422a81af08e227ea392d02f0e4a1dee2f081ba8e4b40bc1c08a03239e27fc875902f00da019c3bd89fb0e4a561427247258ef627ec1c08a0313e2297c45d888711d2172c03580670abe485c31b824b13ea184c152820b0c021c8c392876507761dd23bdc38114061dec81748e9a05e43ac1c08a03239e27fc81786a713f61dee32f917487031dec81789bd140a23a44f8874f11721e3c036806b00ce0e0431a89ff252a45a48f9855f0d1e1c5a1c0d02f137a28141c085cf037618844fa45bf88e245f21c0d02f21d61dec4f8838111d201b4034920123ee16fc86648e98d5627fc3a2892a8ef70e04817877b140a23a44f8477b8bce1dea474c5cb07021d44458887111d217140a48f20870340bc1c090eb940a26f639f83b321d600ea1c0c38113fe1d14495806d00d6019c34f94dd0dd227ec90b9501218124ae036806b0d6253744fd43818c2640bc355874f11622084a25892b037627c4a2985e10dd21dbc3a389bd0eea0fa44f8806d00d223a40a483810d1e42da495d4350d561d3c45d88871166218449549ed9e8e1cdc548492b8c5e184c474803b13ea18042ce8a01152213b44f68899037a115410285b7027624aaa25c9f12896514e2eb88e8a8971aac3a788b90f1e225ca2981bb289640bc03485e12195514e3098f0d13da27d4a28c59d1521512e2e08690a87b1a9433954358b9e27c2065c6070195509615f83d0a82f015ca4f4fe98db61d9251dc3c90e79236e1ea83fd27ca3fa2351c6a31e9a28ec8f746a38d46236c79f54139d3a4c9476e40418dc6)) (q (ReplayFast.packedGroup 6 0x1a403389bb086a17841f4926d1419148e0048017024a00041d780bf02ce0ce405680cd00d601a403381bb044a26ec77a94e70b5e1dfc495843d0a4608148308f9702f218fc0a480351089148e0b38001068a0c744a589411f261ba434795c3128d0e962eb8eee873b0004034806702d210c475442d584ee0a9a142c26f00020d1416a828506ff268c16ac6a70d622a3a142c001068a09bc5414209a0d20a9a0b3c167007601b4033820900d60a9414284e708e2008c0b3901900020b463038f5e850b059c4b4820982ce01ac03382a5049640c478d8163229905c6125952a82cf00040358067075e0aa20b1c1630bbe174c47b41638faa23ba0a3c3e1259503a64348f0d0c26511a067ca0306f102de48c90c1122502be36d86cc806f00dc1bc409f8726241a04dc09905a101de00083a529b101760a48872808705c40b38162806f1cec3d0400b8276486a002c60127b500060028997027600141ed8635000224342f3834f015e0de2000c39d00861784000400387b6551a000c037013e06ec10680cd017e08ac0008005073a034401d800b1bd2000c03b859d00b900de04f81bb041a033405f822b0002179c00280430b9600ec005800314be22ec44380770b8200dc31e407780da019caa78ee0806f179c0dd809f041a00ec002800b0006297c45e883d0002051c06680bf045600dc00480670a72107c98291ab11a6406a001c0370002179c02185cb0006027c1d3837f1391017631685c1135900de0008005013e033405f806b00ce026c0dd822b041a3b5c0b09007001704ec01d400180d601a4000839d0086033405f800b20ba1784115400b813e0e7407480428003027c1ce804301d2000405b80b9001618d402e85e70e96001402185cb0006002406788bb0f2205cc01b80770f2a4a94142837d076e513c1f2834f07d255bc52e40cf8bce4ed40214001801601742f38009019a02fc03680690002026c0dd822b20ca1ef490f92f1013d026e1ce85e10085000604f85e70086172c004820903fa026c000400b80ba179c31a80430b9601b403480671d7e033c5218751117a22c43e5887102ea171409285450015033e2f380430b9605dc3e59466801701a4033806d1d7e01740028009013e033c05f81f9041a08240fe81bb001a002c305830305ee0c1475a8ebb1d6e3b2c1dc872105aa4dea02ec043073a027c02e80e9841a1dea04dc751117a20f418182f7082d01762f380430b96027c3a888bd107a22ec3c888b90f1e00140cb8009019a02fc036806900ba005c0b98177006e1ae4832822b25aa191c31790b5217203a429d89dd10da1e543cb879f0a021e8c42185750d56190404d83231ef64a9c29190568d731a34021839d019a02fc03485e1045641b22f3c39d0c6a010c001809f019a02fc036806b00d21ae42f389190bc225a40dd822b149a0e9c10694f713c9179e1ce80430bce000a35cc5e7152902be125826f25be241a002c0cd017e088c1ce86350086172c0018009013e01b4035806900ce17942f0896903760e9c00289db121a290c54a8149041a41747579065203e474430a87bc800b010c1ce85e1037625a42f280cd017e088c001806d00d601a41d3800513ca2464526924729ed0016021839d013e17840dd80cd017e088c2e5800901a201b40338021002e1d4445988bb117a1f5c443883d12aa16b43068601015e065431688d9126a4e3c10386b90832407c31f853903c60be46e0800491b3033405f8223013e47ec4d688d892ab010c1ce896907ae25543b2400580da01ac03480671c0a382c6ee80051b612556021839d12d2000c1d3809f0bc206ec06680bf044601a44aa824b04de4b7c51e890713aa05241068ddc92ab010c1ce896912aa1ccc39b873b0b51255602185cb013e0e742f081bb0ea222ec443895511b2081c8fd8a450c260fa447c85f70d7a1dd24aac0430b96027c1ce85e1037601ac033820d12ed0e7602185cb0006002404f9421132e0ecc51489551e02080c52283e907ae21243dd839d0bd125560018009132e0ecc51486351442010c1f289ff1426183c4f887370e764c444aa85a89427010c00486351442265c0018009076628a42e58751144a22cc4468a1303c22872509c13b0c1e34fc0d7824b08aa3a14501c73b0b6d27fe0018009076628a42e587511166223439a89ff144a3a14125826f1a7e28724ffc73313e30f942f4813b243655049fe49978006010c1c08fe68bcf0ecc2f34977a08a0a92021c6350085078613787e48087010c0f0890d29522a544bb85d7148525dea5489f1013e24344bb81f90406251c30586550c4229724bbd4a9152a027c547890d019a02fc4cb82231486483c45e883d0c8225dc4fac6db2479265ea54806d00ce002451084e7151e449c4cb847114f527c654a806700da002451084e909ce2a3c486809f01a2033405f81bb0456165c10685dd08da449c4cb8a7a80870784004809f00da019c8e794a91442243454a84e90086157c0dd820d0bba4ef20f0d4a913e20784004809f019e02fc03480671452246454389ff13ea08340dd804306964dc477849ff80ce01b40018009145213a42af84e708aa1a1c03589ff054a099c7f349ff863a0cf454d89971cfa1c724fac06700da002451484e9019e033405f806b13ea0a941a58723008608ac87d8e130d12382a4faca8712fa) (q (ReplayFast.packedGroup 6 0x34cc3a38cab0e8a34bc69087350c5e28545088a17073a127421a87750c4e036406d84210d560c941cc81450e9e445418383ed0dd622cc45e855f0f662224401883d10861f8420f857103f2117c3af87610dae196c1e58d2d0b9608fc0d78f6d001f399c0078e2888bf140436586cd10ba13fc156802f059a057404c85091bd60524109442180020e7450b84350eea189c210443580020e7416a873112f22fe405b8cd50e7e34cc3a28d2f142e0fa4206839908430364698858f0daa1c9a1cec2d50e6225e45fc80b719aa1cfc69987451a5e18943ba83e9073234c436a857d0e4d0e66355942285ab0e0416a862526ad0e0620587070ee10dfe32094d328d10b5616a92631a650db61018ddc866f0ecc62d42d58002285c16a8d310dea1b5443f876f081a4e1439342d585aa1ac43558d2d1a5e1b5c173c70103b648fc9be42d5800202dc66a8a170e9e22f441e81450dd21dbc3b881f707d2036420b831d064a2fe436d82b9257625e436780a3050b19ac77241458e9e22e43c780b719aa4304a34831d17f21b6c15c827b2a32092c9698c5a816f00041ea83fd0df602dc0a286210c4e18949428d33050a1dc443f86e90e021c1c6988d2f01b21aac8608221143d0a1600080b7028a189431383fd0df60f5439a93af057a03641109444828b05149428d331a5602dc30982850e6a1cc43b38a271a4205bc2e786cb24b61b6436a8d18850b05149428d33016e0ff41ea877110fe1ba4380855d1a6234bc35590c1063a48dc21b4145816e18a414283b502890a1600083fd0df6236c7e893750e6a50cc15e93ae828b05142f481671ce906ee30181998db24e820b3d35f263d058e1568e8a828b0ff4a3e9285000202dc315862907fa1bec1ea8131066e04de36a8520826309fc36b9388816f0ff47b180b701a2033676e8d331a5e4ba43558d30816f033405b83fd07aa28ac3ba80d11a564ba435f93231a3103361fe87750dd202dc06680d19de62802066cedd1a56348469992e90b9e4e1c69840bfa6721ccc2ff8a70816f0ff43ba83d51456181c53a409f8dea41ca03bc6f51fed01b6310865480d73a749f5820a80d30f645fc40678e025292021c6df246500ee0f281ab044500d62328826804b000409b813080474bdc7ef402182064bfa00bc9eb02ad00267958e888003000400483b500121d7400080170012033405f85e325fa04ec1129374802f00241c0875d0013000401080170012261401d821f26e9002600b8009000201b403383af12d2139a00bc0090002059c19c806d00d2019c22a8471002e0ebc21883a9053225a4274855f00462464a9c89e5149a05140a4905a804718d40b38001068a008c4c18a8e8047059c0008345063a0dfc88a4017801211ac238816700020ce40358067002e008c16a816700020ce400b80bf0162008430783e1068a0344036806b00d2019c09d853706f64f2c0e795d3108e10a40dd9443004a3a7c2948a1902ce01ac03482852335009648c80b70e4a239a004c00100420f8405f860f004a087c3b28043006a002409d898505ce0dea004c043006a00040108025043e40c400488e91315010e0b19030806b00041d78f1b001240c40b3833912c2008430783e1004a1d9410f801700690096010860f206200041f081670672005c0dd8025075e10c49ae80092842258478d85dd006b455ca358a1d024a1b8c17181ce804b06ec818816700020d1418e8025122623bca9286b70bb21f0a012c00902ce0344000834526c606ec010860f00d6019c512802508521084a7095150ace04ec5059509054d00960dd90310bba01a40358399138617a4035806912b9008600081670086005c0108035027e01dca8a8429007601a403381690c9a02fc987802512d210bc3b987330db20db42db407780ee00d40b3800106720d1448988dd11c600eca10809f0b962814ad28906808701dc00b8021006a04fc01d816700020ce402188dd013e172c9f088f8813f238ca108017004204fc8ab809e808701dc00081670862005c0108035027e010c01d40ad8bae26ba021c06900ce02b44988993135e04ac02140ad8012175c1ce80ad0bc224b2056c5d7135e25a478d4077802e008401a813f007602fc0b38001067202b4034891912fa254452689b7025636e404c8a330c1201dc0cc83a920623e6c4f295390fed066648c8167000201ac034806702d254542e581f908520e647fd89e480ef059c00082992a1210bca8a403580020ebc97e8077006902de0b38001068a244c1d7806b00ce1ac4153826f120d00d600b8001075e02fc0b38339015a01b40348067001202dc48c897d12a229344f290310292426c75c8f77006a465c04c879714661ed42359099087a117a05bc001075e059c1a2831d086a172c0b185231226281448388cf0d6224340cc80b68a47058c2e5816700020d14035806900ce175c4dd89c9149210a45028a3d0d62466a21ac009002e00041d780bf02ce0ce40568751117222c445d878f10421e44443843511ce270c49389591392148c2f095231f9215fc04c89c48a47033405f80690376089493f88cb29cd10d60048001075e059c1a2831d00da01ac21a89131ca616bc3bf89071c9a388c7258f931eda003e21e800e886b049400083af07ba059c29184350012000403581f9085205cc0a48a0d0bc221aa21ac0010012) (ReplayFast.packedGroup 6 0x11fc497819315310b4e00087450cca1c0439e835b06ba4e747db9377079217f2122c6db0845074e2b38e6e80bb0bd439e4025801e0094098873f024a02dc0e985cb0b5e0914113805d10ae01540278fe31cfe3c9480282fd06ea31145ba8cd719b2334404c820505a50dd61b68b5b18ae02641018dbc86db0d8c40b871f170e34d468d809904060b4e129881880bb02dc00780250262091411381d30b96180439f812528b21674169873d05ea064c09a90af022217f430993c70cbe1b2449783d3200a0fa4204805d05fb2bac5538b0515fa2c0c569809904a6081c40c405d85fa326c622805d19a50bf617e8c3718b22d6c0a4836c85fb434c691805d19590b4e1ae834f027d09160008025001e1cfca2c859d138204cc09c82450e7a13f49ce4245a8b20bd20e9c001001e18042ce85b300ae074c1ed818d11862704820844306b609120e9c00f0c0216742d98057004a1cfca2c81d30bfa064c89f82f51fe9074e00086010b3a16cca2c844309ee4e7495991c682631cfc30085e303a50096092800f0c02167405b8131247e0b4c310958320d6450c83788b71ffa172c01283b71c9a39546f385c11a5251ac62c4025801e18041eb87650c424ec435e80250ee90b4e0008131001e1804a2c859d0bd216cc02b8443273a0b4c1ed818d1186091482042d38002003ca2c86010b3a17a42d980570262110c9ce8167016e089c707921d09ee471c32f873d0e8e201c6f784212b4104c6169800f0c0251642ce8a0127e217f4310933d032617a40b38e65227e16cc73483d7069e215c21f853f09e2216c961908b05ea1cf43a387671e8e1b4c73b82fd026208fc347916885eb000496842d3801e1804a2c859d0e8a019c31085e90b660b4c221844527e20d3c76842d38002015c9ce8f78848b00049fa83d10ed609120e9c0010c423ffc1ac833680c3395450085c1247e3932012c0b7004a0184a728cde80c30fa405b8409004a326c66e806119b61aac3a788b1104256841c24061869e003c3a28665073900961ba874b0816102400780250e8a1da43b59023247e0184125826f05a609fc71492171cce39ec3478d3c80c300943b4800f00f21dac811923f0e662a441ba874b069e0f5c05b924106f24bcc0308aff0bd2089c2c88def1ce639947078e6d0b8218cc6914061800210342058671001e1da403c876b204613ec06c80db247e1d1439983750e960f5c20483e9016e18bc2ff906b1ffa1d941e385cb0dae519c13f883d0f2638dc6f894ad1cf2399c73d841700c2022417a81d30a9217040a9402580020dd4338834f07ae003c1cc80250c4217fc19b876506b21aec2d44025869e0f5c1bc83750e96003c05b839d0ce219ac32f866d0cca009413f82271c224874210c20704062c0a1ccc0010e9619c41a783d7001e092c137825f04da03347be85a5005e064c332892f07a241ac13f847f0d92164473792171cc639ac2818d1c86eb19c41a783d7001e0e6439f83b306ea0ddc136813501990e666a38399063a0c945ff86db057254621cccd4707320d3c1f48417106a20e4446878f08421ba4380871903c209fa210cd47001e0cdc69d839d0cbe19946a0827f0ce61c7422a855f0ace498468f439d8b3a1cf21ccc409195e0fa439887691a5225e45ff8325082e20dc412926d16150dfe38089b0866f18843b742eb8ace3a4a16ac0012b1105163019316819b000412f95570cd63df2034c16f0d95003e0078d310daa033416a8d2b016e335429087270ec60c742af8d331a42173ca33925b107a184c9678416801f02dc66a80cd001e44a4034831d064a2fe436d82b912f2108c95d86cf0cd6147c7724069819a003c3e483e905d61c3416a8d2b016e335420b88390f1e1c7468c86d9028a01a49914145801e1cfc16a8d2b016e335406687c907d2105c41d88872252184c38682eb10721e3c38e8d19127a2e148fd85cb0eb620d40a2865f1a5a3ee419b4145801e033436c87c90d9a0ee4991400f9a660bac72b837f1a5e051406682d51a5602dc66a8a1514220e640348bf90db60ae44bc93c9268a1b3c95587391a5a4abc81481af001e485a1ccce570e9e22f441e88b90f1e0c941888641073239142b781d5041a0a7c52592f51b6d0dfe17580cd016e33548a589b117f20c9414a8e4485d703341758d330d561ac46978d2d2822076a175c0cd06fe0bac5fc437f93624d1469786a51a590baea5485cb019a44a430982d51a5602dc1ce8cd4819b000405b8cd5142e1ba438087070dea1c146978d3106fe34cc06683e9081a036417586a529b634b41d995ab0fca316c5fc824b2a410bae210806917f21b6c15c833b05d656aca8c824b1a5a3af462d4421a8d20c94a86437f8dea34c43808d2f0dd21aac0a240cd819a184c37a8d310e0234bc16a8d2b016e33541bf86a5295234b42e595ab17f20e76580832511f90dfe06686f51a621c1c37482d51a5602dc66a839d018207ac0f8837f057210845fc834b2b020c94703820717090dfe1e783db00d22e14103837e88430ae45fc82ad064a51a445288030596092c1a78c5b1f721f94696439d85aa53fa066c6f51a621c0437480cd1dba051469942d585aa1d1439f8d33073a1ba43b386f50ed203340a28d30873b0b543988735073a034c06b840b057a1f8c0178eea873b000416a873112f22fe405b8cd50e7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49041368eed07ae0d540138749051a0e7c75382d5090a1134ae749e9908a1cf24f2c3d92b39278e2ee820503792776092921a93b720841c1493589c224d24eac13b09c224d43d049cd926a16d24e4c21f013924ae10f945b12564272381c7032986154c9be47bb916e1eea4e2c207138702646de49b784063d6246ac3fd07aa1d1ca4e88d510b101a637a86d510fe4ba439a873100d20f3246ac8d5281126c637a86d525d21c9c9c48fa32a8926b630793b29347529c79b930c929708142e88ffa89df252c2774997863a09ea4c9d1430c423ff24c8c77b0b690d661ac876e931f181c9f086211317499489f427384061902067c3e30b6e033c2d0859f04e6098c019433b865e0cec06c4507818648ba1cbc0c501aa088a150c397054114161fe860f043e086c10a8505035642ac51386a10e6a251c3b845058b6a1ccc4ad4331830a0cc2072c42901c9140e283898b0a0a140c7e0498ba33e14247e2400980123a3c28185091d19141e7e391b10a0e46824c1c6270ee525f61f0856e92f31dcc9ec877092ef471c4e0496989ee27024b0cb090bba34e22bac4f70ae90a8e69b85cf1a4903ee15180fb054d257691a94c726f5244e489821701b203dc9bd4119817e1d1c86e949d0232189c0ca495b87fa4d2499c49338be629c2277c3fd075e13bc7e8937512660d0c11249598df623a61a188e892ab088432d49518af206541ae9346929713bc05fc621017d13be1fe87bb075e13bc9ba485ba94e189c42d494981ea02ca000c001217d251e00089909283000479845a58002169246dc00111b50d660008358926b000499740e580020392498c001251123ce00088f2925b00046da492b8002437a493c00120110cd60008334923300047824913800252aa242c0010909243600092b0920f00044f148fd8002273205dc001017503ae00080ea91f30004aaf48f780024eaa477c00114e523a6000930091cf000499648e38002454a46ec0012bed236600092da919f00048714469800211a2078c00101e10c56000831491970004a0f433180020cc2463c0012bd1222600095f08dfb000437e487380024e0a1c4c001071121b600095c090d70004adb485b8002451a423c0012b75211600095ae904f0004aab47f780024e723f1c00122c91ea600087a88fc30004a1947d58002509a3dec0011bf5085e00082168f6b000484b479f80024d0a06cc00101b11dfe000921080670004019477b80024832142c6f505720a123adc6f512f20ae439c873126a6492c0b7876e8e4b1b848b84285850a1dba390c6d522e11bb630593b28d7f081c32046bb8c42230a35cc2f512f11a3e320831103f24c2a339c6211521193600095928c7b1bd4974876f0e661cc42fc83c7068118d64a483368bcf1bd43108337004a4ba43998341078e41aa2b7c7470add171607a852e8b5313b48bb458f87c2184498b43698db20da22bac6d9257115be00083ff1fc90b9e36c82e68a6f18944634285a6a60a141a0451f87ba147a290c1370a421c9a294c0010daa1bd4393813726a2293c36593430e6221fa291c33d026d148600087470fd24d0c3b7451f80021d1c7c7444f8e66113c2f8935688ff199438086d288f711e417e445f8d4e1bb221ac6012761108615c91df1a850f4e23b82d8879311f4a5885b6877b000454f84791cfd0e6605a9485009e16da1bac3db06db06344e090110d820f3a175c0b5290a01447f142d385a60f1c49742d38db213dc3b686ce829f2a4439b80b6820b02646e8406180021b5c808947f0cbe051403082d8816f180c27b880f078e17ea030c80f08f60afc1de8f7c809b00042d289e9006500962ff86210e6e1cc42fb86c3066d003e007859d0c02018400d814f2286055c0128409230a0eb4aec40258002003c300814f2286167401285b700c21cfc1c0945900a6054c169862901b202dc9f78227009a11e43b1859105d60c7408242eb816e003c012814f27de18042ce85b700c2014c0a9822710ae11f423c918b27c2172c79283c906ea0b4c30982eb06da311447e8c5c86db02dc012800f00c2215c2ce86010b6e11f423c918b00a6054c0a793ef044e4f842e58f2507920dd400d914302ae1cfc0958dd306da56821bacaeb154e2b4c1cc8b0485d72dd447e8b8685a71cfc2ce91291dba082c9c88a0082a70f6c9eb414f801e00949f085e9001e018442b80b72316167430080250b6e11f40298f25009a4f842e586212b0641ac83788b7076e0f246eb8de71c2e36cc0b0842080c30004007859d0c0200942db93e128b202dc169814f0dae197c899939d0e7a56443a3873f0bd218bc310906b0eca28048a188b707ae0f041dd84fb076e1f147178e4d1c92379c72a870701120bfc03281e300c2151406c80db02a5053e007859d28b2180401285b705a611549f085cb016e091417e803108761194221844b088e404ca428a010bfa188445b817b044e17a439f9185070228ec222828f26a61b4c1a785910dd240641ba814f07920f4c21082eb04a604ac66c898f1a690bae1758c5e88432b4c1298b0487a72d6c1298b8887932f8c55f8bc304062d1a0a7cdd51b7e386c70c8e151c3a380c6ef853f0a0a053a175cc5d18ae0bac631439984a6256c6df809915f90dd605b8227001e167430080250b6e52149f085cb19b62c1c5fe8b8b18c204ac1ba42fd8002) (ReplayFast.packedGroup 6 0x11841cd877b11d91c2e3d090528c9b4bb48294357aaea55ea145c0270bc20d5c303869f0e8a1c2c145864c968f19045a7470b8bc2182c013869f0e1619324eac5e113a90b86170940c961712141ce4b079a1e1a9c68947a182b2201c2d087a0960b35fc3538d82960353ec59c4aa7954e1aac97c4aeb87fa3d8a55fcd9b0d4e367a553cbbb0d4e2eda54fc12500092a6e0018cc90d4e333254cc5cf173d2a5663c85d715c12a1e102863e8d3f181c2f080270e8a0d64313877f0e1657e418b8a870d3e1cdc8468dd893d72a5435389eb1b352a566c185cf1b3d2a3e3cf876e950f1a7c773869d211a566a541c47300aa16e253ec2bd01b11fae0c885fc8f9f0edc2fa45818dbe1604306846b0f9e1faa53dc35d2785273609d89cc94ef04ec1f2898506ee29d62398461108d29ce1ed87f72add125624a862c94e305ec9d449558f6e2552533c5df135d29763739322878b18841e2877292a307c44a84a4d8ba617646bc452b8a563a1c79484b91e71285eade8f1d096a469a422d1a9096a3c7a001c02700061d1c32f86d722fa577c23e88450e7a46d43bd41f583ea1dca33dc67b142d292e45b94e89493186c0074a438c4a0362233c467243128f63e28e9526751bfe0288055039d110632e94dd08824b8a207c40f0dfe1fa251dcc630d5e3252519c77b0b651a062f08dd90d02167c2d08a3184e2098401946858c264212340c6810d0a1cdc92b40d78186035c2cb4a29872e195a512c60701aa157482748f3804e44b427480c511e5287e37b885c94332acc10182071661285e2d3873c942b3c7c815816b2215161e2c3857701b128461a293e88a43031406a82288007148400149838e8e10444c14a0b8b1209f406586d5124d27fe5588b1301322b224aad485008e13aa496c6af001d1f3e00991d68a43009c36a86f50a4115ce2ee8751117a20f445d888711661f5c106927f0c7e407c20c853b01de078c17c928f0ae61eac04c91b70f9e06a4085818092570cf413d492988c221aa479c01311e523062e7901e87ef0f541fb95688cb31b54397458d9ec202c4867457b8b6a13642db451f8ef61cf2283c7370bed124e36a86f30e4d101e208840f0809012623984eb009216e2202c57b0b1a03621cfc7610e510e6e09e8a2486af183c39b892d0b690cb636f913085ab4a7c2da41f380b250b20a0c59d141504663a4828d125104460fb80d88007046435886a70e96009c001811104fe360c0a081f30a3e567a0f9c6a70d622cf42eb81f3177604ac1d4903b04a60fdc4708c2e83e70ea42f0892a8283046435386b10222360c3a5827f00062cf42eb81412b3e0e9c2f08e528283046435881110d4e344c6c18b3d241e22f441e88bb0f22175c35a814105aa2eea0a0c1190d62044435380030d76364a08ec77f12aa0362088c1190d6a003c1968141032e0a343a481190d62000c0888a1f190504461a683a707360e7c0f9815702220474476432d93fe05041af81970e92000c08c86b10d6a0cb46938a1f1ae10cb608c86b5001e0464358800302820d7c0cb8749065a175c50f8b2a865b0464358800302820d7c0cb8749143e28a40a081190d621ad43a888bb117a1e4441e8b2b05ab04ac101903b203e10640bc825704a60be4196414193fe04643588141173e0a343a48a108283000c08c86b102822e341ab82d516cd0d5e358874906be287c5d441418006046435a800f0d62009c24981410b96175c1ab8b2a8283124c14686b1004e141c50b8a191a02178401387490ea222c445e8871107a10140fc841907d205049a788c10f41101650a8405080e1dfc3b686588007046435886a7004e45846cf8d830b9e2cf40018197040a26bcacf83a70a3e27c2001c1190d4e1ac48b08b3d1b3e360c0138bbb000625f4689400382321a9c358920f1b2622f441e927507d2000a514c9af15f128761aa83f71fa6437250cc60f0e7621142398a7c942f183c1468749004e403c34e8737125a16d4268921a889b11346bc85d7166511362ee85cf164504662268a1d1432285c08c8d0e942f113450c8d7f14521d2c13f8027142d28a650c844d145252743108d8e945328646bf8b390e9228745db8d0f241e080c45e883d08320fa4a3d4a25826a00ca50cca1d089a046450c4a2196fa313c0568af482831d2439b873b2b9e0e8c24081410b8d287e2f093e1227e1994ad94a1d889a1d2c013916104fe25f450c8d7f1a1e285e6c787470c421dcc1f4840f142e2ce250cd1610d5635f4226874b04fe36343558d0d0e8e009c310877307d2103c59b8a17942e483c0fc8a308a0f178428384611b95285e31095e70ee610443bf45078bc20d5e2ce850706ae04e44354a1586aa496443d4a138c3e13ec2fb4a1186aa0f6c92e48f78812000a283c59d243611cc230866511ed1136283844d07b64b1c0c68d8e941b04cc0194a0ba3164c82502d53514bd141e22686ab22c2141a501c07f1df5141e20480031b1911362268d9b0d56366416a850693ff0fdc1d490da8a0f321c5979577175a26bc597444d889a009c28383a70a3e2edc687820713e3089c7044507889a32442838bb693d7173c6bf42d5874e0b52283c7f1167103363a380cd2191113622686ab22c22ed2226c6ab004e11341d38eed05aa147c6148d0d040e0c947048e3b0a0e48b2226c6ab22c2323c3f88b3685ab)) (q (ReplayFast.packedGroup 6 0x1ac475595ed2aaa14961018b4c84ab09541d2814516550e963589555158e494c5504255828a2ca20dbc147044e0e940db8255064e150c358874f1176221c3b585251cbd1dae5b58ca313c632722a1cb8117e2342467582050bba02649ca81a91b7a04946ea45258d621d3c90b88b1049620841c18279069e0f5c33888572912180417a839d1fe21dac02643279a1e2e346828ce70bba487c190c5670a4909566808cfb16f233f435882051c2106de57c8af3157a2a9457a8ae515da386435885670132485c45988b911624f7488a824b04aa093c3eb88610f1e208422c8327064201ec93d8f0d070a04942a181b7034d386657c901d15e90e960a383d7028a2bc41d2824b1a0233ec67e85dd1ed90e961eb814500f604946808cfb19422de467e82050d620e9467742938526452a70ac20d04062eca6a0cd411bf608345d94e13a0963ab2707c2f507393816a44813d1a620172701c3d11bd63d726fdcafb1a822e0a2bfc057009e15fa6f7c3251c0d061e0c380d886a31d7c3b085b50e760de2004c351001205847b44deb879607bc1e84ddf88c20e6a144c6650511375e30493169bab43a403d434b82064a6ca32834a85130a247f84a7788b6073a4a7c94f1681234e53b8ab687630ec44698eac9ba70f5c994430b803a0c2a6e0c07f09ba136c9e782230cb50aee15d877e9b7f04f457b4a33827a28ca514d33d0a9a28a424e48a39ac62ee46d48c2d1a222cec10183251e951e9607e85f48947241425144b7831a18142d184fd0bf912ae187834a894b1e9426395291e79128e25191d3094a477425591d88947128c45191db095a4752252c4b7094a47ba6dbc4fd08a51fae2d193770d960af43af87eb01b136d637990e486170aac18582a69a3f481c68f4db38bfe42ba2bfc57f0db248ca6a0c2050406342a69dc6a516812d6e3588b0095ef1dec5ad4a77966a081c57d49858d6211324a7cccf0292361249cc6071fd11fce753815881a7034c060834a8a6f4fac3f983cc89df286457b44c59d82100420188c70efe14da1d7c6a51861051e0a383af14ee13ba176c34505d912e625c85031abd130e27a935a897f1aac6c644b99e46443c0b290a487bb14ac2d7861a876349ac0b58ff885c70b8c25c84c9097a130c796437b9b663b221bbd2af093225321a8c939129e40d2171c4b905c612fc25b8f4c85c73ccc26291dc839f445c74d8f32828f13bc0a383b106ee26120a3cd3b09de0f741d785e9043e516c3058147027626140e7837b2bba0d441714d3b939a13ba25ccd411a7612e425d8f509a773d2426091fc9a3f351c68f85671a75234e4698ec896133d6c7ae90870cb52c0e2549532855f3c2479f8f130a8a0aba388cac9159a1c445604afd96122bf42b38b029b67431c25d90b29a631cec2cf839b06f134be69891be95ff1b646d8475d9b662ccc2b28b108eb348fca18894c86ef0f743ac875d0e6a16bc1bb416795fe059a423c8471a5d36ce2b1856b162d2bfe57f8d369b6318342984daf9b5e1a2c34691ae9b5f4544344915a9a731b543938d390d951eee96087ba9b3f1b34367809305e935e6295800e9a8347848ed84c71e5d1bf611086fc9a7b48a495a4d398a2e5742351d381142d14ae29586a29a635574791470f8e1e3d5a68ecd1d1a62131c25c8f169a633c8c25d91a4942f285c69843518b5e11941a84d379a6e176c2e68b249a6f2cd42ea8d7a9a6b11dc2c84d319e4646e425791ac9a5f0e6c1bb4d2da67a50c48944d2b8292332a694d3251d3a1dca690cd212345349e5928d7b040a2e82692c5631ad1165e08085969a4746bc8ad868d2385348678f84a9235134768dc8f1d09824682340c4710d01346e2ef85d3163d344e20492fa99bf1d1c19b4cdda7c236bc0024cdb88aa4f72655ccab27b9336618c8770891f184c2474cd78ace0c4266ac46300f501b62ff806c99a704946554663829611dc331827500010bc6048808d05e133462ec85d31aed32be8fd91ed1df905361f6814d070932b619a872a995711540024c9b8e8a24661e2873c84c7098c48c435186a20dda555caaf0b9e2aaa4e6c60f1399317e1028bea98b3080c61b441d9662159c58a41fd87da07f420e4c5781322bb2477c139026623ba551c56b18090c2e185828e83cf432c0ad88070892079c8268f5102d6449a50aca150892414a50ad05302b6201c0f38a14926b0edc72b400b926a002a0c1d1451545046e0ac815b0236060a627c47724ed30de5c0820d17612ffe902800e97fb08345bc4b8d971a411c7838d0486a31cec1a84a73819229ca3f1c4670fc50f1639a83c494ef138453b40438b0a010a0a9c60502a510861ec842097c70c348954661820246ea233c66108cd2f0e2cf91988efb1df436647f580c61fd2311c6050c4523e604688f8850308c414041dd8dc64d52003c1dd000d0ef6a2c83bc8f831b6ca9740e781ce1f02467d47f119d232e9f288ca971b2df4558820d17592a8e5518b60971731b43208bc48a3f177c28f46e18dc24ff25c4c6e701463b3a1f1c3e314b92e1e8f291f709523d521e2c73b078a41aa242c74509092d6e5ad8dd88a3f174c5774485890a147a5c2c25f04da0dc44c8437b84da015c1bd44b3917a20f445c878f064a12cca3449cd89c227321a8c35107363c0c42343538bb2177c1a94b75881a102c3ea4b5b88e6) (q (ReplayFast.packedGroup 6 0x24ec618410b9a2224ec61640b5844e20ac6b48c33177e3b5404c8f9e800f0784003800527c251642ce86210bc2280442b84fd05f9001e30381e10766051c003802704fe23b49e884730bc22bdc3998737089e37041ac8b850c4e0d4447982bb0da1001e01b83b3165a0e9c05983b3006e051c0038d691a2e253c6198bbf040602647cf92ed1f05001e30383a70166051c338834f00f61eec5c28007053a178451483b1001e194470940b3a1d225241c780b3016a0a94061801d051d001e0f08607028e0f5c1bc93fd04be09b414e82990ce21eec5c2800115ee0ec451493190ca2191c7f0800f088a110c8ff810f0ed21034387819502c23e0c82c90c3218e042c0ce8006927f2efc04c8f6e927738546f747cb8f962fca490c07b069e19c4702482b9a06362c5d58c1f1aae45bc19287d58ace120a3e5cb8319da37ec4e1479f88e60012388c6cd0d9e19ac27f43e3ab6600ca01bc03707c600dc1338711069e01ec9e381b31e491dae27c87050d951c4601b82670e221d763e0804f1e491c4601b85a584ce01ea2b9c82b20163b640b0905e8a871d7457e403783c200da29dd03701aa3ff2292c7671dca1b2a0a1c6f30daa050c8b840458b4a36da01bc0370daa01143a386f526a212ee43f876f0e4e1e7c09b4045806e1d2c36a83d727fa01121e6c20d0a490d36a2c8e0e819b49041eb8671069a0332157c4550abe4982116c7a70a5900de1168003006e395a116c0370fda00dc920826d04be4bf41a78671045a0f342e58607026a36fc5198485055d0f361eb834f006e490412f8147045a19c413681b725fa380c3a58607026a0e6c6df877b0eca121417a86c125160ca630385af1452114a193ccc90d56331a12acb070d621aac686424f88aa004201bc03704aa073e30383d7276100de0a381cf0b96273412a8607051219c41eb834f049e2e1401b8e03057e36fc51982af801e115468d85d30bbe06bc59042898c0e264a12ac3a7045b1d2c02241e389c2002c09d83e508c229d44138378839f0e9c3a5804503c6051c3a586070ce20f5c1a787bb0eca093c0e7813b0d7627544e6800b1d0a003c13f84551e1641f44ae8753120e22cc45c888d10a63a041168d0f19ce34349028cf2845b2ca41d881f90c8e52b41f4810e839f051c127860707ae1d943dd834f0ce2078c3a5822d0c4200946d988572286264c500804d021e02d42f08a2909da13ec360822f04be3fc4785840b0faa003c13f8295052e036c3a989d10a562e1c85e88b30ca221845fb8711055e2c0c0e7422d828e093c116946719fa20f45948d8f174a09cc60c424f869e0f5c33887450cca0a4c1448d310e7908b61d387bb03c61d44459888d069e0f5c338874b045a01ec701813d057e2bdc007827f293637c45878d49029232c2116c74b0496097c136944915ee09fa0f1c3a70e960f5c6eb8044816f18840128673016e217a0dbc6210bfe36cc026410f845a0f2a022c3d70ce2011437a86d500d24ec48b8840b081a043c97e8727080a003c2d685b1120a15340b38d20821f0f5c0228069081a068c03d86710daa1bd4a44813d05ea367c36582bf021e0e6a0d1c299026d043e27c8335026d0116022810f02f301ec136825f0ce2051c4e6800b2ab221b2087c13b008b01140db8147044e374c0878e09247631642a1410f869e0f5c1f483cd25fa374c920824b28c62e343b5832715e901161a783d7036e0fa41e693eb028e089c1e582bf04aa0114087817900f6092c14e829303460ec435386b5154e2afc10e8a8d0ae5068e96f8b3c82f30d3c1eb83e9079a05ec092817918b21134a3393950f96068c0b98b7302922e7a0bccab516663bf42269394821f0d3c1eb83cd27d6051c113817b171a2ce45408d9b176e2a1490f85730bba22cc45d84a10fae221c0d18639024a184c03d8f63053a09fc1d84045869e0f5c0db83e9079a0f2c15f825513c61ac466a86b1069e0f5c1f483cd07960afc0bd8671024a0dc4089813d073634c424282f508761d3c90b88b3117222ec45e93dd0fae1e3c443883d08aa01144ff832913e2043c2ee8178821f2d345b7893b127e2e6c5d7824f28d20fac1f681490dd6043c95141798e9e22f441e83291176221c3c888b30fae3bf4106953f203e19040bc863f03c614ec17c891f097624824ffcaa51dfa2aac4ff4aa5958e2abc5939469034e1ba404c8f47162127fe77e8aa1155a0c449e08567155127c610181a293c709549f58147044e2e343b5807b053a0a641498def159230a435583b08ed705ec0928357272a519c0d1883d168d09569f58147044e09546538af9170234241028ddd029233da12ac14702f64fac3b582270d62278c03d824b053a0ec412a49e382f64fac3b586b107ae19c40928371073634c43a788b3116222ec9ee87d710e2221c22a89e317d62dec67d81a709fa025404c8aff19c9278e4f88aef0b9e278a4f8d1f916f22ddc27e8a010c2649a45b549e3957a2a9457881a72782315a3b5cb8d1a0a2df457a83270bba4e540d181a5024a025467e8a7b07790e965c689f084ab2be457a8e190d6248520dbc14707ae06dc12a83a513c61dac62c89fe93c72e341ab8a44874b278c1d2923b13ff113452249e3844e2ce45c68ac913fe0c946de89491c0d095612a89e30ed6316452281450bba36224f1cb8d148a05142ee8d868ed7) (ReplayFast.packedGroup 6 0x1c5c0ec80fd07ae002c1524425884a23cc313862503b214920f0c9d103c1149621288f3000e17844c78525084e1dc4399873511da3d6c51345258bc2263c30383fd086e14943b848f38eea109c46a41d986860ccc0ec80d8884b23cc1a18333084a1bec3ba8627148523ce3f283fd0c0e001c3ba87710c421ccc4798647086e14963b087310e6614943658031005e372224acad715862c7c8b98b20868b23e41fe83450df61254a7748f9868a0e7c39683fd0eea192421b48f38b6a0b5485485b291df1bcc7fb48d58c0e57f21b4c66506d1130e33584c2806b167c01a48a3a7764a0242bc60725b9211e44a8676905703145124827817e264a3f9c00726411fb62098a188bf7235486e42d38daa268a026c5fb0099053e169814e8fd719948f447d581ea23e23e5c60113164f823ddd307001d1df636d93888ed70ae48e48a2a830f516c3058a13030d0dae15c87c107ba1d7400d801f000a13fc39c836b278d13fe6a18f0f09fd0cc615c84210d4227942ab83308ed30fa437489e48e1f116c00745fb811e024c2fd470992921edc32c46fd88e23f8a155c2a507220aaa369cd4d0b9e356234dc2871fe119c62e98c0c8ca7197c36b86d1143e1f122f8c73711de486a2c6c21f0c160f842c645bb97ae15945ea45ad857e21b22d2c189294114ee84e8627215a153c10f83fd0a6f25649a5452ba042541a275c7090e021d1495c833710b9138637a87c489730f541fe8068894749f409293e1182d125610c86fc890b29344b0428985121d4a227cc7d0bb2316a223c613126511162a8855d0ca510d61fe83d50dae197c9ba8527086d101663389af161d0f961ec82b90ef90f763e080531e490f5e5e88b5328be2b32091c2bf0782048c01943b38daa36d21d3c0c1295d0e6e29584e5001d0e3e0f193ec86f3019c2f8847e86e351fc131436f9eca1edc32d428582de3bca05ac2b9016a0a121b5c92503290d660e6943684c71c1c38280d8819f138409d80cf08e61184131803285c3014417043518e8a52943b8869b03ee12521a6cf0d28de21a21a3c4012bf10cb6103856b0bb218fa190c7450db61c0495c80670ee21554201862c857716740128c9a85130814190426d95561774136426f8efe196a136c5d71735099e303913284bf305404c8d4e83eb07e4213956d0c71078e0f185dd0b9e2b0a0f1cac70bae30320f0cacd0bae304a09ec9490f6e1caa09ad1fb040e184c2dd841880f7040c2c9400780f604ec003874500f604f41a78671000e215c09a8b0a827b001c33883d7069e01ec09e8135090a0afc701407b80f64bf41498006836f332459c81491afd06762f294a2800f374c003415d8dbe1bd49a885871959051e0ae89f303e9033637a832c806f121c85d4007806e001c3f64081817a020203fca17001d011603f9078806f53940a38037000e0d3c9ff924104de4bf487481b703c6089c1eb826d026a033429b825f0ce2211c0ce860127620d3402682f509fa1d9c31487eb04ce377c03f8dcb008a135425c41b7800e4904136825f0ce206dc0cec00729b6078401b8007069e4ffc920826f028e0f5c12f826d0ce22bdc87481e3044e43243f9819d1c2a38220f0c1e10ebe00dc003834f27fe4904137814704be4bf41eb90e904da19c409a88470b62181c2d682f5044e078c864800f0ed61fcc24e84a3137507861a78007248209b4338825f0ef64ffc97e83d7026a0bd439e88471c0609bc01b8147019a4ec43f9826727fa1b040f041e3844e0a220bcca3d08864cea005c23f13a1001e003813b0b4a001c1d9800b02f1073e7f995108017001c1f2860b26f201ec13694370312209c14e826f04be092c3dd834f2b6a0ecc01b81e30016273422a8443120e111c0e7800f04fe0aec087864726f60ec404a8b4116322cec2b294ea85770f1c3b486d284cf09fc2f48167068e253c86540078576001c133875c868f003c2c885e902ce481c8fe42bb8b4a001a085c28f1fda3362003c2bb02160dbc21a8006833b089c5f98b8319520674676432994aa1c9a15dc10b06de0dac7018007026a04f433881cf0dea1b5409b89b127620bd415e8727068e10342028d3885130d4457d419d99f237ec04c91f08217001c0d1807a816b1cc41a04007874e001c40383710166051c1d980370fca0a2411380b528b20ca41a88e150576357c085894f127e30ca085c3b306e21f9413f8135027a0bd40a38037074e201c113836b06de042c0ce82951fe2377a1a8cacf16322adc4e28b348653089c3e542bb9c2a384205ac14707660a241138037000e0dc43f283a7100e0dac1b780b3016a009c6af827f1c060afc6ef819d18662efc76a89c2833b089c0ce827f02160c7414f834b09ca13ac00985cb1ed20aec3528d151b421f545de42bb9a563602144c00706e21f9409e8135074e201c1b580b3028e0ecc01b8607057651640128621051201342d785e114520afc7f8827f001e0a5414b88a313a20f745678c090ca229da15dc00706de4ff43038371027a04d41b581470ce2380c17a82bf0d820e6c3bd8af712420786194853b16124e4a003c00703c20ecc1d382bb000a4f84a2c85e900d6118403d8a7b104d0aee0a383b3044e00dc1d380b3016a357c15d894f18662efc76a80990f763dba15dc147044e0ecc01b807b0532042c0ced3a5167d042e08586a51a2a)))) (q (q (ReplayFast.packedGroup 6 0x159c88a426f891a10243a383550c0e260c3b985e10c4a51f43f4838104de535c131877f01f2138a223c59d004a24621a8cb65192a2f3c35f8c888577081c2b392ac83c712cc3a7401583c6001c15d801506a21ac46ad8c6d172a1fc458b4351802a078c15d800706a23e1c223927d024a004422a845908ba3d3c18e800504f60d4a22ecb95169209ec18e87790ed21e3222cc125000a3542223c00b002249f422a8125000a338a1a8c00b188e31a46368b5d040e1d3c45e883d083e190418e827b1789005600581e30576001c00a86b10d6a003c144844706a211643f8836b15991166358836b16a50d46358915706a22a62223c6b117620d441b58c2486a3455c2e582c112aa189a144c6b12b3e322c5b38c53040e31e4127c5cf137a291404bc61307d23d8a00ac00b03c60aec0038011242e115422e8459002a1d3c458882120e2093c7c3927d04a204941448351012e00141b58b4a812f1d3c45e883d1176221c45c878f1166205c3eb950f1e9e081c9c792710f0e1e143c083ed07d6204c3e88181271a025c9548509258a3c342a4863a86a33e1c002836b182d0a26002836b17d1093e005874b0252089c1db81831c1104a66298c4b189a2d646e585cb05122b4200ac2bb0016078c008845b001e485c22c845d08aa001c223824f1f0e49f409280150946125410381290cca1c040028350825333340db85cf1971005609282511f0e429c45988b9117a1f5c44b883d092a128c1038129271e49c43fa86950d2601942a38787002a20bc42794b9137a122a251c00516d912561b58bda849f001c6208c3d16ae081c12781b6888f30d493e8125000a328215dc00b03c60aec36a8447004e1a9c24a9171026e35645c9831d040e1b4c80f4495a2e233a2223c00b03c60aec00384471f0e1d3c45e883d092a04dc18e833d083e30141038b48892b002c4958be4838f22ec2ec81c6888f311c6348b5d0e9e22ec45e8887107a04d42e78c6485770aec353802700161b540f18345088e45c435386d5092a1bd409b8727063a0cf42af8b511846120c2e78c10892b002c003874b04a60edc70b44478daa002c8b886d516fe111c37a82c1027a189a223c52317dd109604c89b8868b1a9c01386d5000e0d148b8813716ca322418e8207118231da1a2c00722e2314215dc007001609b63a58934849f173c61c41e384da093c0f183450d620aec6aa434583c6001c212860724fa049400884550689109600581e3000e1d3c45987d70022115421241e3849e078c35a800f0d62002c30385e1088e1a7ca3e82bb2296196c1f48d0104f207e441944478d620aec660424f8fca1d2c1278d5f000e002c303874f11661f5c0088455084a49f409283458b7200142e58344884b311c5ae8c670c42082c002817b024a27c456a433b867609ea127c7e50e96078c35886a704fe181c2f088271b25078e00381e3001e109493e8125049e4f42212c1e3001e002c3a7801108aa0dac21285e11bb2372c3998c8309662f22212c877189509b613686b50daa0d1c00744058daa001c63083478dea4392136c92b04da001c1a385e706a73e1c60143478bce319a136c92b04da162438480111ba21424737426d801e078e22d801083b31b54a3640b38bb2166a005c4450fca002c0598357000e01dc46881d929ea2a9c4d793e683b30ff41ea875111721e3ca33881f03b2101413681e3036d09b65c889af1625078e9cb92d6816702cc0f184470b96002c1a9800f06720f7c1a3874507fa2bac9f28771086e49bc3da822501f2280c34c84e883c7002c22380b311de261422380b3001623cc2e58353001e255425185dd0b9e078c1368425161902ce51b8007092a000c35886a7016601dc6178c951aca189c5dd4495888e1f9447c85dd0b9e001c24a48f991f2111c00584a38b963e1c25148f9888e002c479c0072831111e51b80070fca111c03b84450a4b1a9c35894f522ae30ba223c4472892094c93e87510a4a04946554447800e002c03b844511e610163a688b911761e3c44388f915aa2d74202844724fd23e647c890715c23c3443483fd28dd241e93f82050c2606f40688c8291f32d9c5af8869088f180422348f398d22d846448bcb15b6026486b8c7d08aa180400285fb12663a748c88c3d1b760524639432780060c9a468cb2f175a26bc643462784a649522cdc45b2a990d162028b8e836f166c0de400b80160ea40018e568017001c1a287e500160b4431381b70d561114a7a8aa70cab35f40568b36836f1f943a58b3919222edc6b08cc91afe06dc615812b0bae513404c8279229609fc05985e11b72201c7c0462785a21ad400785e112aa1e8422286a70d621d2c6af8aa7160a2d6c54d8c2f0bae052404c8f808b2b2ce40ec8d7f103e175c8b64525969626bc562400b888a002a1ebc8171f720f5a222c3fd28f9109612980991f49002e168800a83c32ce42eb8d7e83b32ce45db945f1921002e72b8345084a1ba430385250b2a172c32d84450caa0dbc2af862703b2002c2c5894711a20782005c00b0e9d16561a284250a4a181c37480070ea622cc45c88170f1e165446a85e10c4e189432d836f03b2157c2c58717128e3c9c1eb4595868a1d4c21285250c0e002caf986570eda18940ec94ee8a4b086411088bf04c5002e05988b90f1e22cc40b86e9000e157c2a890870b2a) (ReplayFast.packedGroup 6 0x2de00380b70d6a04a400786b10d4e01241a883d706fe364a1ebc44707ae012405b81290d6a003c1a886b109d2452c13c859516a6304c0568acc8b2b439c40a88210ae310141c14447809202dc09486b5001e0d443588c8287af012405b81290d6a003c1a886b119810d4636c866f09ee0a2495c85250b964fca094c0b70d6a0124066c507001d02de02480cd016e04a43a792d30496028c1a883d724fa04ac7c38ac487af22e43c7867086a3012405b92d30496028c3a788b3019a0f5a0cccbc30b3a001478182fc82531d3c7c392d3116622e4125888d0f1e028c5a98b4b0db213dc2cd92b908aa50f45a840b7888e0664066874f00920d4405b8c830e9e22f441e88b110e222e43c78501242e092c0518c4b133a26645e4955528d20c4432083eb07da14f4076820722aa210c43788310ae21864378812918e102de45d888711721e3c36c80b709ee4ae42ca867199b6166e27b86030db2498473f95e30abe03dc38b86e913da1ddc367862914f916566298c8b18f2325410385cf035e0abc31f4351833203343a788bd107a22e43c7804916b22d7c5b386d9016e13dc14492b916860d4418882af035d111e2ca8f870092485c125844717b2028e36c83d905723c9405480a3098602343fb88cb1bd62dd413184f30d9d16560668199009230d4620859517820a2461d4595864a30ec5ab80b71e9e30f20aec24b04dd033602480cd07b20ae43b59353081a102c279815c8b070c7413d824b25a5113e792826f01521fda066c049019a113c283874f001e160c2ec86708b070664024814f117a20f445d8887182e2d2c09a8be8889f066402480cd029e1bd43c18f870e9e22ec7a28887089e312c63e813516bd053e37a8f470e6e1cc40a7887e819b03340244509857e232a283c6f50f0513a635386b11b25138e9308e7f0b0648e2202c3e928f90666024860d03310d161ea8dd6851313dc6a184210e6e053a024c66f000e012212ac02f0329012602482550512005412592170d624534226824b242e0a4e01387208513005412592170d6245344f58015049645342e592170d6a003c1b0881b112219dc22a81370a52004c14d84e684ab0054024824b242e1ad4007914d0b96181c54183611036224433b845510ad012612a8413036e01241a28288809306dc35a801504964b7c149959f207a181c34f85e122960dfc024823704ed0a4e00a81d9080909560db86b50d4e1ac400a824b0526138c007825509d234248a685cf19ed13a601386d522e2341c5028cf484ab0d1c653825506c2452c283947c868f1b541a344e3852606dc35884e309d1141e40a827907d2276a274c077002a092c226914c89c706dc03b86a70d62111405f8d9285db0bb40074293836e1ad435386b10526314c6288c4507660d12149c1b7002a01dc149959e83b307641d991770de60a448d944a38b6e015424ad32b027d11766c18c2f1f7222cc3a985d716790e96785901885271d1414988da836f118c00ac007002904a62e99278802b002c3f2801518d6002c3f280151722352c0568b128017001c3f28015001611741d284e3000612543a788bb110e22e43c78f450a0e04a46c382070b9e04d40db8d8e82531f94005801508ba0e9400184e309d23d143a788bb110e22e43c7850724fa04ac09293e10b9604a41038135036e2ce2094c7e50016005422e83a509c613a4001927d024a3d143a788b90f1e141c00281290945141e3a38bad081204a443f8b4f19ae2eda274c00318ea321c93385cf2a7e06dc3098c910dea3e9a271c00316fa33cc68285cf0e9a22cc45d8cfd0e8e21844438355081221fc9c58d0f17da21a4300859d0d0a49ea1d2c7e50016005422e874b076e0e92251cc21290a041224ac7e5002a11746ba8b9d18ea122e3f88b1e88bb00543f2849508ba122c25180ad09c62ca4310806727cd138e24a845d0fca005424580ad16521f9400a874f1172214c24a845d0916128c056927d024a188403380050b3a4f8422a88ed0b9616545ff8b368947125422e848b015a1f9400a85e71651122e3f28015091635fc25186ab1afa019c3108d6c89471f9400a927d02562c7a245c5e71ad911763f280150916128c648845d29ea019c3108c7e88bb1f9400a874f1e8a22e463f878f078a11743478bcc8947179c63f4495891600543f2849509462a9c03386211749128e4a2885b0daa1bd45da90e51259125600a87e50e9e3d1445c8ba50f1e179c1e28bb708ba1a3c5a7448b8fca002c00a8353944233ca0f1c5cf026904a61aa826e802b001c00a80030252078c1b5801124fa1154092800506a5078e005812903c600540018c4716ba31a4103874708123d141b5887f1715111e0088cd324f9078e09480150006002c1b5848b088e000c5e28747081221fc0f18c6c888f1d1c22383528917311c7c38be488bb3c943e093c7271609ec3ea801b03de065495f8f0f0c3e13ec283426fa716458c13d4129800e0054001801108aa116c007812924fa04949e880051f0e10243a3836b10fe2d2c1378c17040e307460582bb8b9e06da137c00b17d104a600580150006004422d800f08aa485c204874706d621fc137845d0252312c63e8c8317920c9415d412988ba11540028dcb025204942e581830ea64e5480f81a911760b2428488870c7e2f2a22ecb5916c22d0c5b3832508b3)) (q (ReplayFast.packedGroup 6 0x1f546d583650f82368468a8a890dae197c61883250a564cec3e284ed0dd224f46b385670e362294456881710c220f444c841708aa0fa4341884904960d8464b452b855a001c64b87d51b562a2461883651a2a197c36b87ed103620e432081f90a5636523f6c7fb22b91f5636a90111b291f0635d8d9486bf0d7c1b28d151862565ca9043658f820ff41b287cd87be1daa1b2c7c1177a30c41b28da10f9a359c04c8007192e2cfc3e8c12b040a3daa3e6c1bb1b290d961b283451acd0d960038c970f822ef41b2812b167d0d963e08c31177a001c64b87cd1b4e565c30380990a020f541b2881b103a1fec3ee89b9034e0ab40bd83d10e760d6c1cc857d0c4d1f366ca85ff0cf11f0e0958db88f830f846ca83fd06d91c263f28da68a9f001c64b454d8a2a488454585911e1641f4a5a93ee8223153c088437b86fa052425087c10e12564424d854d005e05641bd47c1a1764bb44038449223e410c0b58f3e8f77322c3528c868f6b2b7456f86a515c11ea66268c8b064a2f2a265c4cb19251e9e3a58003023a0eda180c08906011b9609c877a8c9f2534915864e8b43168499943dd8dca197c54482b91fc60f9440783dc8f3f0f643bbca890ed51cb610188f48e53227c90446ff88121dc22d0c5a10e6e453c23c80e68de7212c81f4081803202021c5c38b076d1a7e310859d27c236cc9df913e8b0f3a0c7d884af1f6908f608487cc823f1cf411e811f11f9155636e92e90dea15548be87270e52217431588ce89332acc3f682051a0d0a4e61b820518b2342208cc2930231062e1258328811b0234049852e82330464003818a80b30164238879e8653000c90b42bd865214a20a9c3db2bae183c11c8007131a103c0a9879f0096007c80c82bd0b0e0f6c04886ff039a07943bb869f0de612646bc469f84721e7c02580070e5a0a6480c869e8eef001c36a8a5511121b2c39b857c8b0f0f6c04886110eee161c3d38185039a1e7a3d3c3db26211dde36f93a286531b54363832889831b740bf44a78eee129c2608ee08f3f08e4003827680d31bd49a886d50a5204dc9d181030a9601a43cf83410e622a3c43f479f8f5218ac20692e880d314a436a93a30a9604dc08180070dea29543888031003e11443d48277081a00541ed8068830f0f641fe81870ed51e1e91f854d2b2214b2090c3d90512197c9a282b91e6a130c46587f7278e249409095a88f0b094c3c2467784a619da3c2c00718851e0e2f08e968a2f145cad1478183d207ac76e4779a0ea2c723bbd111096a3b7a3b4d5b11f991d2680a8ee302c2419a384c49d09360314516444b8896126a378ca1b11b11b4e99e94310edd059e98185e902ce394a34fcd1d001d1a6e34d85630aca309234dcaa3180d1a663bd800109ba16d22ddc3a90b751a569d38ace803700b400d82768d1f542c5a045f188e217c433e468580261534ac8896a8cf31b5c9d0467184963f8a252c4a523fd077623b81dc8b771d1c46d44418e920a34220917c8b2b0b1c8b5458d8cbe3d1a2c5cf412b2219f22c4c203173515f613b9019230d156e1ec92c688973b4422545478cd6062417a8931014a3c921d7c3af186514ee7688bc28a4b309c567820516a912463078139282e486a1c4c4f909220e2227cc13908e6486a248c4f908c21242284c1390f3d032e2c480cb124e3dc2203c74710fe1b5420393a289d3116c42a9306899732643528c9688df0d549c5405180a21e9a22ec57d10561caa223cd1f1b4634946a3441186aa10249c5422d8c1a08b46d8440f80aa09da1fcc3550d350f5e2438e6686a3024404682ee85473344151434d8e8e103c43f93a30822161a054c0a908de3b32198c6f50cb221fc3b781f70b0d0ba604882e886570294134807d08e604e402d40f1925203c2176c93d016d09b627a8032831709b408ec00700e10136302818b009901c61a882d106a201c435a82ed016e01c435a83510662087c305802707c2003c1a685cb213a42b42a7858b0b1a07c408e83f906550d461a8838f93ea02da1a8c0b706a201c4358844d069b01c4222866f0a490cc62c780b680e302dc2c78070865723a421b42e582720b9217dc77b00b907d62ac855b0ee9061e19892ba81cf0dcca0d82bf006501c603880e7016d01c60c380b700e2172c29d874b1f0e0e3a0c3c0b700e2172c29d941880e302dc03880e78db627e2038c3d70ea622cc2238fb91176221c05b8071180e039c7dc8c0512ce0ff40fa831d21821ba43b880791805039e5eb8753116220845608c0124da0fa44e483430666061c601407187ae1d4c45984471f7222ec44388b90f1e02dc1f0807107fa0db460e834d182d01c61eb80b7088e13a4038800f0bc214ea038c75311663ee4458882111721e3c429888d0826116c983867908ba1594a3984cb222a13342a382fb01ce01c4378880d065511765668c1308ba101493644e9816e087c1eb875311663ee45ef934b0a760c742f085bb0f85111e05b83e1088e0ff41b68c66888f02dc1eb87531176221c45c878f07c2111c27483fd0df60db463e92d7063a07d2274c0b707c20ff41b68c82888f0f5c3a980b7043e111c9a5853b063a17843e18565001d111e459888d07fa14eca3e85e10f7632520fac3fd237a4d2c7e8821504c607d21c4c5090711061e2ce818687af02dc1a8c3e10c1e4ec2094d2130e99) (q (ReplayFast.packedGroup 6 0x2b1c48b921681d3197c4804049809217842e585bf165e52643588b1d0ea222c441088b90f1e22cc48188ff0252092c00380231f722b1c13d84110146045c1b5831d15ce2c4457981971f261e3480f871d0ad205341f586eb254101262e58049000e1d44459881706c2008a024c5cb0ea2092c45d888700921f9400380230b9603a40e9832b1651074e5898015037a51ac0fc88d7165103a60748b370d5611ac26c81d316250126459888d049603a42f086b10092115423584d9287a107473740498b9603a43588007004622cc7dc88b90f1e045c1578049159609ec051831d25ae2c52157cabd04f6028c18e92d715d901263588007004622cc7dc88bd107a22ec4438049055e2b044348613158a230c00a42af86562b12024c411014609bc024873b0c1e117a074c0070b7e03a433285cb0e021d141a682af0d390d363a2870128ea03a40118f870e8a1994380869d04f2172c3a688b110420e0c146837f15750abe13c874d11622084a3e83e907060a3457440e981d2172c00186b10b7e2ba48a581db04f212043a888b110420e0c1f4848f1ec503a62e58745055e2c3407486b10b7e2c7a074c753117222ec3c7888701d10abe2ba8b1a8367001c011404d8496001c9698023804606cc571804d03ba2b720d9c02303660d341c988a3262a2b743da82ae87271cac56f839300462b4c2f38add0dc62b5c2c583d68e572b4c2f388af15b90e4e56985e715ba008c1c981b28bcf008c0d986b3055d008e0118add009a2b8c2f38ae1055e1ed4359931515a5179e0118add009a1caa011c7e504d6008c57085e715c617ec03445e780461d8c57040238e1a008c571873f1146498c4578ad30b22150c56b8d2d280e2b7a266c59d0bf200148c5903287271ab44578ade855f01345719285055e0134571873f0eae2b6c0268ae30e1a2b442e585e7032e0e4c2f28ad50a862b4c26688690c26230c56c44cd88b62204441888510c221443c78513099a4dac22b469f844e38422f3c22715a2060c708439387262b7c0268ae315a24ca430683db0306089ca5485e515a6112c56b84871c150e4e0268ae30e020da499483b90f910abe026890f15c5013608b8ad90726013457081b30bce01a2026cad10e960e4c55c86b1009a0c9456a8011055e44521c9c69f15c210441c9469f95b2179c3ad43938e960474176804d15a90cae73f859d000a044c497404d95c61ac456885010d3e2b7c1c9878525be552456d88b904962b4c2b3878f002a0c447868ab90dd250649e4925b0656013456c469f95c61ac4568869f15b6159c88a837f064a2ae234fc70126fe2b621c9c39315a62b642f0869e87272b54983889111720e4c3c2d0a715c50e4e0988ad8822f16ec08e40238b7e008a02ac4710c0e0e4c2f08055022d008e56a8ad70fca1d2c3868ad30d6e159482485d31172008c3c786e90e3a0c743c28ad107fa53c43ba923123fa191c2f44785864a09ac55c476d9dc2057c75f437b890e0dea37bc007076d17ee2fd85850dba4e8a2fdc5fb026d194e58c9083156d17ee2fd865f0dba19f42aa93fd07721f1432983bb0eda082a2fdd177129a1b7432f87e528fe0a6c391852701961bdc36e865f0cfa4c9c03f43d387f653ba1e5c785199509d640394cb05b5046e40394cb0235090e04c91130a25090611f8319051e00b4121824105ba0f2c3b086d084cb197c6a1826504ea54c427e8032809b184c0264071927a0b6201bc3d300e2005412580370bf6485c64845fb87a601c400a826b00e22d9c1e98c6d17a2026400a90e91ba200de1e98071002a2d9c01b8c8b18da000c05b8c9122fa11c463185910ac609ac5e8948522f101c60388c9109d7183c1ed910c80e326d427583e10ade01c2275cc7918a600dc64585cf0ea222ec4438ae1041a18e489a8c82806f2a542fd87d51906310434f862109d617840358c791402318c570923f02921d3445888212a863d8c01b8c948fab320c64885fb0d7602da2fdcd13190513ae1e9917d09d611c451d43d387a625a464143d387a6320a2bfc5e10afe3a5a1e9c7d518a60f4c64885fb016d13ae36b84eb22f91f565b387d5040606ca3eac7d50e621d1c176922719211f5654a87d519161d4445e883d08320fa43b9862119051f565b3820718f226f4641861328a11bbe10394ad0ea60fa496488ba83670d345704113809e044c0d9813e869b0d34377872b8ec62b8a377c6df05da2b7437a858d274614a4910917c869b1b7c472834c8cbb197433e93810ddd007e018801f04ed132ea7a84ca85df0294177470984963af2339c6ab25a51826304860b00290c6e310833706361dca2aece231336348a256c4ad001d153e2ae80d8896b12d4007452b8a564f3459d452b8d4e34ea08bc13f022e16ca263c4c7001d13be23a914c8933000c7c3422b8f0208aa233c46714621f8a149c29324750ef624c84ee86cb092c003889b192d04f66ca813d06bf1804122413d98620d7c5de83651a2a0ef418e83251b56365437a8601029e179c36a872b027a18f46b38da114c227121dec007192e0ef41af8bbd1862359c04c8d950c0216741cc8dc31b8a0a643138708877b0d9468a835f177a18346ca84f70b3a19cc2fe8da102f6064c10383bd083e0254828435f8a9e1fb46ca852b1b4e1f546d583db06be0fa41b647ed9b2a1f0630282448a57) (ReplayFast.packedGroup 6 0x2dc3a38bcb00b23224353874b036a322c08f874f096631320dac13100e2321c04fc9c7016d01c60da809f02622d8402c8c891796322c3558c7d00e231a43f28105a1d20412038c47700e106d602c8c89036a074c64587a90d561d3c45c878f0e321ba42c68c7c83a7197c64486f509c2271c8068373047e0ddc7de81a30ab906d60988b61179631a43f290e90132374402c8c890d5601a464541638e9e22cc45c88030f1e48240b1946882a70d340a984e0826304c44d68c8a82632f2c0988c87022e3134aaa83db07d20db463e41318cbe24f43f289a718fa181425b818d00f20f6c1ac823b039a0f8a02cc9a70e4201646439161023a31341768c69187a2f2c34389a1134a322c3d486b12aaa445486083eb07da15842b495fa80b304c436b8669036a1f948be805927ed06d622286d70cd20ab45e5813108ea322c626920924061d3a098c9a711b9047e08b8c8c81ef1b6492f80f71cfd03ee13283dc81bb19443b440bf87ce3fa203fc60d0cc501b622d86b500210086310806702620082012c02520ee2ed2012c6a90d5a2eda010c007004201fcaf380dd00da02fc7ff862101f6260c3a392fb01760c6c01280d901fa16741058a01000a0e7408f838b054103ee05f8007004201b403f95e71ffe18841db80fb11aa0c640da80050176136c4df40fb80fe579c036862101f623540dac0c10416280400281ef25d22a2a07dc007017e0edc010807f2bce03747ff80bb01f6573406c40fb8e0e00863108775081618843ba8cdf017e0cdc399906b078e1cc48948007076e17fc2fb8fff00fe579c06e81ef00421b343b080af036a13dc036877f01f6244c1d284cc8043008418b87a5121906d631082ae827f1ab400740eb84be2e8206ec6210bfe152c2a8863480db16742ff80eb0c4217dc35e94f301ba01fcaf38fff228602ec3838d1300da45fc93285af027e133400e851881d717fc31080bf0c7a00941e2807f00da579c8bf912919be0cdc3ba80070e6641ac1e386cd015e1d84205834b0f9d037603c85ff0c420cdc2ce85f720d606d435e95b48187037497793c480ff344c061807f0c421dd43b9873320d607947ff826280ff030c31087730e6617fc2fb80131dba001c05f810101f20edc13e807e8187074c07580c3048503ae0f480bf1ffe188413a830f01d509d60f4840b066e1ccc83580bf1ffe09d406c41d3817e3ffc07f81d303d21ef41b2833700f2088a1b2c1e9017e1884187c5571a8a088a0e9c0ff0c4217fc3b987750e660c3c2fb855703a50abe3ba83370e6641ac1e387c484eb06341cb424381f204c400380bf0f9d074e7ff8621128203ac42f906a8253447c88b84a91dd1036e2f285e11b16012406d820517560834681860f03f23d7c09440db8bca001c64280db1b2e17846c585cb03a6307c1218d57037a220440b83610496094c37e8d90848717946b980490bc2172c49e8007190a362c5d5812b1296330c3a383630b76205c38f8d0283a7179406d8d97009217842e581d308d618345498d73000e104466183b704ea55c20e9c007190a362c6ab81bd1102222c40b883d02ba340c20f831d12160d820aec3d907fa3fa4307876a82530f6c9b385e113f20ff4a78893d0686524c0c2895b11d21ccc398838881df16ec68840e984c61ae206dc9ad0bca178402480071b1635cc6428bab1296271c66140d7990a517c5d5407587962f82026c12b1765012602680490bca01d455b85e1166a1b542e593a3026e01dc2af831d09062bea03ac9ad009b001c2f2804901ae01344fa8b2d00ea14242d7901280eb01242f280d71632178459a8b410b96008c026807513ea2cb44348881102e45f434a8a9f06cd035e2f2846b000e01241958b2c80eb01242f2804d0c26230c596404d809217942f08b350b962adc02680e90b3a180403a8613041605ec00380d70db62a44924868f15f6089c1038ef7024a15ec70640d794022cec34a84f7159e2adc01186010b3a2c64347839904861154266862680eb03a4300859d009217945a0804d1676178455b8b35164a24742e580ef159e04a458c868f0ca60e644348dcf1b9a2204441862b0c52035c26f84d910c221d42e180d91ba236b46e3927b0a7e036c3528074825317842f2846b09c63372077c0e90092179402685e10b962d0459d8b3505120dac58c824b10d22204441888d1a7e0dfc1b240e980921794596404d809217945968471000a04940268881102e06cc3388366809b11c430080490bca178459a8b410b961bf400384cd0c2621a416c8b188093012402685cb01d22ce400384ef004503a60e985bb01d1002e280800a81d3074c1be85cb00920134591812901d21d3445d8887122224542f08af902ba2ad414991fb0c7e407ca5686150c2e03bc17c87ae82bb074c1aa8049009a17840ae813b13be2caa0aec049009a2be40e983550b9603a43a688bd107a008c7c38acd02ba485a0e9c0e90bca074a074c66f009a01242e58b01000e008c8ab837f159901364d6804d0daa009c8b885cb000e008c8a6824b002a24ac2c0404d855e04a42e589ad009a1d4c07488bb117a2bd45588887107a04d2026c9ad23ce013400a434d8dba17c2157c5e5029a074e08e8007126905369a88406825301242f08b3301d22cbc09486a702322cc2094c5cb0bc2012459980e9165e06cc3a888b31f72))))) (q (q (q (ReplayFast.packedGroup 6 0xade15a82e30ea60aac0038605117a20f445d8887056e00dc31e93510c2618ac31486370abe0cd432c42b78c82083401142ab85c61d4c45c878f000e0aac3a580b716be0044194845504960adc00a42e3800e505415ac007023e0ad47c386b1089a455a15ac2c1056a0bb403442b5800e126408f42ab832e02dc001874b1f0e0aac125801500223d1422a8007023e0ad44e385bb055e1afc62542b7829e166c15742b58b3a372c2e587531176221c9e042ab832e0a1e19480b684db1b7c9704265a71e248a12acb9719da081c6ae41cf839e1d22123c6f7044e443c0bb80b71719082620582b5119609541e74017824a04acabe801683ff00c436d866d056e07120f5c09304d907163668e950da1060e08f8023030608145ac41779a82234a0b6d40329925344372409d842a02720afc1eb0a9d04b604c8fc2824f15e416a90330b6903be04c87d08187176c2b58a8680c7018c84740af8c365644171407d8dd202ba037c6a9001d019600785d31ad9005e9f08baa801b04941c98007099604ac00b8391001a0194a838d9680cb04f435295071b2100360928393000e132c09580170722003409e86a51b2201161918004801b0e4c0928007099604ac096800d002e01941c88d85029201146674065872201bc03e80650646365a03ec13d06fa0e4c3528d8100fa367406185d1027a1a9413f845508d6357c0de85671102218428584ed1382364203ed2ed043e1bdc6f3406f84fe01bc665807d1b3a23b42ce8d9080fb01f4061c0051b2101f613f8d81072617446d484a108aa11ac6af81bd0ace2204441888b10c21f1c41e851302ee03bc04a8641018501be1c8813d0d4a333c09e86a5008901960028d96808b23dc6cb4017801a0e4c00384cb025604945538045002e019454d86b1064d0196032806f160a1aac6be406f8c1e019400384cb0726011400185d700fa1aac3a888b1117620843c88887070e05dc13c806f04121bdc216821f262e36640de8d5e80fb09fc0328393008a000c6d2807d0dee109c1ba8d8e80fb175c00192ed04ca1d444588d8f104200141c384d10d1a426a032c00325da0e4c02280070f4e379a022c0650d62011454d406580ca0c9c0a48d7c80cb1a9c3558327008b05245824017824a09fc1c980070996000c0958aa7008a3774006c393000e132c0968127025609fc09281f902da057c0b58017154e000c022800d21424f8412381c4801b09fc0fc8003008a001c1c9800d000a019435386ab1b1d0196002827f0006011430784a10726009c10e81c52a2e426403e84d709be1a6484d909f045e019421e853907e1071600387a71b1900360fc84a109a2136426e8ebf1d86545c29c80ed0f4e0c9c3a888b1289e20840ea83870d1a0c0c00640458c1e071200bc27f03f2005c09e83910c1e011412381ff038b4fac0ad94cb038a3be406088c9243507fe0fc813d072609fc143859d000a37a426884dd1d8642f475f951701da14e4344868d0dee3b2c7598413052a08fc83185731d6a3ac438a907b03fe368a143c0db04fd091eabe940329960a1a022c13d04fe07e400b8393008a091ca0182879d8a428414b8396848f09fc1e2827f027a0edca8b83a9004e134423084731d7e1a34759828710d9011613f860f03f2001c1c98045116e071477c83c5076e169c2358247018203d40ab802d0afa0aaa1e2c4dd076f001406d40458c1e07e474b8045116e071477c804687234dbc5dc4045827a3c7c1d483911a823bfcabe868b0d1a167c7a98a091e75005e01388ed27a211cc2f087330e6e1dec0228003050e04f41cb8983002d0e5e762908909a61a3485b40458bc2181c3d080451d890e4e2958b3d166e0e26358813c86f31e04426437786ee2a8455e8207158d0dde1e68c5f1689038e0eb854901c50db6192928c86d30124078436580061d3a1acc349290d067602485e882cf0eb40ce8166869b1b5c32f86ad064a46b4293918c8697577c4354337a1b219da094c4a702510c8e1ed860f031a24f412294a081f751fc07d42ef87ce0bba18dc6a909d10c6633683f8819f183c067407f8e8e1bfa015c02b00fd0c5e36a93a2861f0da41bc42af806e3262091c7f70245024604885ac8543001c42b410f8ec2043a13ec6db07c909d6a2d84c484cb0df432641fd855a48220e9c5e32801047e0fe81b5191a047c08e81d2823f06d4a41811e84bf0f7c1fe87768487224480041fd8e7e07f2119c591218d07f694181b5836a32241bf811e83d3269c08f81b50e4a32220dac131023e06d464686ab0a46322a0dac131023e56ac39f8c870d524a0462e41318262322c291811e826304c462e811f036a321c0f48c69023e0a2463e41e98aca116c9838ec7112622343748867114a1c7436d82b9063a1b3c95d84ed012a1432098c13103a7321c0dad5ab023d04c608f83d92a7a323462682c11342429c96f88b9117622f4125878f0f2220f419180a3002a183c63980232832104415c827b187a0edc08d831d02923e4c88a81fd21221bac4628232823f0164646930300b2323439f80230262047c6448c3d18e634a40a494db036a0a643f287bb1be106d609881b50f5237920dac059250a3232098c0590ec6323208fc9a70e42016464687010f920fa444e9303189a1ea461e802318e60524939841680e31d0436b87030cb901660988071190e) (ReplayFast.packedGroup 6 0x54ac125826f002a1cec39c836304fa27720d2c36112ad06860d28077034106960d280b3034206e40d281a7000e26cc0e1c7e5049609ac19d897a834f070c0d080b3142241ccad587e5034e000c8be88ef2442488c95e821d20c6090a0d2c0b3034206941b2811d03860bc452c433b810a022445042f1816606943a782e38d6e16fc00741c383860682144c3650165069e0d281a684e729bc90f8908834f1d3c05941a5834206940d3827303860a22167c36113510ade9948014851302cc52c83f7023909ce05981b9822e2a120d3c0071166205c2dd81a72b56205c0dc814f290e26720dcc65f135a1b749d08087010a022417581b908a209cc0e285ef1f1109ce0dc86c720e506e64d682eb0fca197c36e91770d960874831917d04862844267931c834f521c4d941a5834202cc0d3811d034a0b044ca83df01060ff40c382b90ed61a840dc876483a7021404482ce834b06944b788b310c206ec4b2939f004225ca0d2c1d3000e06920e9c0b3023a22cc401808501120b3c12581d304e6200c0448085059e092c059811d10c2205c00a87e507c218145178363031a4e7c09281c9043e29ba139c8b31006022404282cf049602cc08e88170fca0d8c49e8943025624220e9c7e514b10696059811d1166200c0428089034a26a20d3c5bb03430adc0d081d312be02cc001808501123e1c4fe81a71166200c0d241d3882206820d3c0b306ca068615b8085011206844af88ab13fa0d6440281a588ea0b3a0d0c083034227f4544812101f627da0d0c0b3016e1f044fb40b38166074c4758007130e0a2417180b303a623ac0038987010a0a240958087034d02ce05981a50342001c4ab41a1834a0a240598087010a068446f41a586d2001c1448273034a008c481938f0fb20d24455836108ea24220d2c369000e0a240d282f104060cec189811f136609943ef87dd111620eca1d831d29521cbc2e58a2284e70da4144808501124eb440487fb0fba20e49c7827312050da648781a486770a2404380850343080c09581a105c71f641a4945e85130bc400389230166247c04280891142092c12987e5128502ce17880b3126e0a2400380b3010a267452987d111f50a26003842b0c0e108a059c00707b202ca0d2c1d3140e0b8c54e82f112a60214044828912fe4eb440487dd03490a2653482e3153a022c042833b0fb621941448021146a4e6c53c433b83a6281c1788953034b021c04281a50406246a171ca6905e2254c0e98a0705c629e49c7814f146a1f6c432808b010a143c2af8316866b178407842f1800e0f6c30782f086534654883841523010c8e009855c85e310ac3b242b7800e261a0e9c2b703a60adc171c02114d10ade0e182b714d2001c51c899d11f60eac4e7894b126e10ac4fc42b78386294a121c08b010a3f547d441c3800e0f54059c42b271101b61c781c30556033c059806d17f502ce05981c3855602dc176838f0386184c4618c02838702dc15582ed071e033c5fa8c0507b61764307925b27621a6a059c1c30d6a02ca0e1c0cf001d05be12188b8819f0adc067811d02de173c2eb8af282df047406787511162208415b80b702de328c5798149070a0fa41ba8cfa82df02dc067811d05560bbc5f480b7023a0bbc45880cf19422bc405b874b023a0f6c9dc86f70c1e046c15c8821056e033c15582f1029242441c2838707d20bfc0e184210ffe05bc41690a30c2e0fca15bc11d019e02dc1558be70f8233ba09dc0071891033e067811d016e0bbc1ed93b9027632ec1768cb1016e0bb40ff82b90db6183c15b91f5198104ee1558bd8819f047405b82ef055604ec60b832305c602dc0c4813b023a0bbc067811f016e061408e83db27722c9c2eb8547229a3c3c125833a864702dc09d811d05de35aa171c13b023a02dc17783db27720bb4194832305c635aa191c2ab182d0b8e15c81ff05e20da43c992e6827702dc08e83db27720bb415582e306460cd452f88b31162205c41082f1057204ea19ac3db18020ae458683cf0bba0834ac3432385c6047405b82ef05da352405b818905c6047417782ed055619bc3a58a5f116622f46018817107a033c633836306fe1d6c00680f485c7047405b82ef07b64ee417682e314be22f441e832303fe1b6c15c82b706fe1d6c6c986a701e90c8e171811d016e0bbc1ed860f05564ec4191413b85de0f6c3078329286e049409d836317910ca6307813909f21cec9fc42f187b60f44178873b09f10c8e52f88bb110e173c60e8567152e2b12178c3db079e0f441f4835b24da0da2177c3db27720242171c2ab05c60bbc60986b10e9e001c5e3927d27ba049422a800518150bbe4d680b685c702dc08e83db2772183c17686db05721f040ff82b723ea35c215bc6b10ace1d3c88a88bb063a221c17783690bba2a5a07ac0b708c603a615c86db07b609ec792826f05e20c7407a80a506ba1e3407483e92b4d0ad60c580148123142425b818d01221fdc1e842ab8556094c8a68f870582000c176806913090aae00382c10e960aac00186b105da01a415741eb8e2e554431b40a78c221b644b58533014e07aa155c2b505c60aac08b8007056e312c1ed8753117a20f4003874b0c1e4ec40119537055d0ade00382e3002211543a988b30556045c49e82b71312311c25b80790cce003c2ce80050a1204cc02ec7f700b9)) (q (ReplayFast.packedGroup 6 0x38e416382ff1c3e0acc14882351c55018e018808f1ce2040c18482951c56018c0e8853501c607b406c4039806205f4055819f00e61e6c3f381d701be084c3ca87b908ae00f4108805f00720b1418f879d148e18540a880b3019602e470083c71cc1032e7188df507de378a05cc6c71cb60f1c6fe40b39cb238bc3638e4e807302ac0eb819f01be01cc3cd87e7042618cc22b803d0422104c16080391ca238ec2de8e588073075c0cf80df00e61e6c3f3821308ae00f41088417106e21d44128835100605f405586330f2e18c494c879510f24a943dc8413058202cc06580b9007239742de8e608173067c01e8109025d00e601882c1070a4a4c165828326ca02e430e85c7090e122401c810702aa038e6f985bd1bd9032e71e8df726360f1c71640b385820e0c11e80af052a379471e83ef1bed02be7108e270b7a38aa055c03103ae067c06f80730f2a1ee401e82110f32017c2a4830101c6409c1828307082e20dc412817d070608f405580af1c4a4b046f040af815e02cc14a8e2c81670f1c14a8df6815f0a5471e40ab9c9238bc1e38df8814b1dd405d865681170f841fd818507a607240e5893d28721a8201ac0a516761b5c01a9011165900d601a8afb014a2cec045825f086a49bc36b93a101560f5432982eb1a7a16fc30384471b9902ae01a8afb03762cb2052c03515f6001c011866f014a0f541fe876b0d2a226c3ec88052652001c3378695159e00d457d83fd07aa2adc0118b190ca6109404d82ad063a0f3c53894f0814b00d457d866f01162d040038023123a0ff404f86951d7a0286a3e813c813f0ff41f08187057228ac4f280a1079e07c4131408b806a01dc57d4035965a022c01a8b3b004216740ce93d2811700d459d80fb159e1b5c32f8021000e2474300859d079202245a08325013e1fdc1ce819d233a022a04fc601226612dc768408b8042104c003802300f205dc7c84089a7621384b0183b90aa900d601a8021082619bc044819d05de25da044c021033a2adc300803500422cd4003802327c21f2c0938125227e22a43258115278e194a01ac021033a1674301866f123a4fcc6e5803505aa0bf2042c0491d2d020e6378b6901322f4a02cc0af001d013e094800e806302cc01888b306ca00c445980b3009e1d3c35586b7043a0164041837f0b7e258a041c059009e02cc01888b30e9e1aac10e86b106fe25d202cc0b3034200c441a804f064a105c1f488b30e9e1aaca3e821c809f00c445980b30106013c4f086d500b2275c85391710439016602789e1006222cc05985fb13a6297c4e5404f816600c4459874f009e08743578059019a003c09b8347067a01a202cc0b3006222cc027821d214e001c54281c3006d013e0188823229609e42b84031800e013c12580591e4a0f7401880b30e96020c05180150f8202940ff874f0ea2172c1bf80b501e209fa027c8170116021402c86db01660d8402780b71352197c07d95df09fd013e0278058810b02140458059102e02cc0418121016e0b3a042c08b00b20ae40d0841301661d2c042808901561bdc7d6408b80620a2202cc007013e016401888030166022c065897b203a25d2065c1a1010a02249d689b304a62a12045c8030115027e40187e50496001c045c1d3102e069202cc7d7013e00c400380cb0166022c15581190fca092c40b836100b104660d08a6f271e250a065c0b30bf60464065821d0766003c9db8a3e81971b5405980830e9e1abc065800e823302cc1b280b6813f1b5404f95c9006202cc13980b3214e046410e409f8106054c3f2408b834225cc9c7891e8063001c045803110061f5c0d080b3010a02241898957275a26cc02c95c90bf6027c4d4405992ae068405980590556099426089a8811700c43eb81a10826001c04381b5009e0992043c3d91271013e3e0899c8063205c858804f0062069c0598803010a02243f28015010e0f6c0418005031a12dc09c81330fee5094019404f8062069c430880301160214044845502e21f9402789b90a222592027c861011602142888a2e8063205c85881a7006211e47f1804f09ee200c0428089010d013e23c8803010a022457f804f000a021e52c89b912dd00c604188170372183436c81a7010e00c4017859f006a0dcc27a866b08ca114c17d822d0a5a1a5c26a8684810f069c40b880301060d8c092814b010e1cdc3bd82bf06320684059808501120bb44ba93ad06822a12043c817034202cc1b18125010618340d384130e96021c04585b7031e0afc01981ef0a3a088c0f286f7000643b20f2c083057e00cc28e8223034202cc04594b7078e062412d81e50006463c8e684152245088e0d0808701164384a5b83c70312096c19441ef810e02140f78f8b07824ca20f7c083102e02cc0dc808b010a079400187470e7a1b247ee41e58342104c059874b0ded063e306881706c604942db8243127a021404580891f6613cc40b81a106c60494999860d0b6e020c0dc9381029611ac17e922120fe3eb40c782f50066065412481ef03ca0a547d78f95082a3eaa0c7c089010a41fc7e78f730342104c0c7827d1f2a088c07c8587001d09f640b92e511f5090e04580890a3a38ca0dcc73b06c604945e18f030fed069e0d088bd107a205c04182b9034e130c858844e834f205c05981a70f8242c400a41a7834202cc45e883d102e) (q (ReplayFast.packedGroup 6 0x4a141b68af0813f06cc031d285013e017c48780071896002c08f85db00c60c945e48c71226e001c08f800b18ce0c6c1bf8c80813f536c1da890f075a027c02f800b0d661cfc0538d6b19de02a4050816112f20fa486940a78016243c1d6809f00be1acc053800b0ad602a40b2814919424ab41928bd913ea1a7a054c00b0ad61cfc69484a1218e02a43b4906d127a08145fe40a78016243c05383ad0e7e34a402f86b319f632ec0a489b7174624f4054c4a120aa08ca053c5d50bb635aa04fc3ad121e017c00586b3076a027c1bc9413014238446f881491976083465040a1801612846b58cef0ad608349569125064a164489b8c0a813f0ed4487800b00be1acc25094131d9202840a48d6b013e33ba050c4a11976328404fc56b041a3d343b48ee880e717547628f3b0292121c65f405fa952178c0b394a9165635c42f18cc12826001c6418d8912962ea40a4800b094224f4008c5911a3237b2005c00b0022017c0398d9680bf002c008800f0ec61b549a89171027a1bd40668317029a14a409b9441244248ac388823f01b6157414f84e68023017c03b801080bf0044007805f023a16fc6c7405f87aa298c2b7401180be004404f8f15001d027e02f8011001e141c6c7841105d9017e0088007013e003c2838d8f00be01fa04fc011259a003a008c011001e16fc003809f00d2320c60e8d8f00fe0aac12980b725be0a2c6c940698daa1bd48728068813f001c00189c700ff320c60e8f871b1d0046ad5841106fe02d46c98d8f1a021a9c7a280f48017002cad5800b00220574055800f00fe027c35884630c1202fc1ec8015016e02a44c1855b20de08245c48e90813f33f41bf8d8d0d564b4c7a2824b014603a400a407f815601fc6c3809f1aa60dfc6c686ab0b06116204fc0a306fe092c3398d8c80ff003c20880ce8023002c039801114d601f61fe809f0f9900460398d33001602ac6818011049656ac6c883d905720dfc13d92ab014604f418e832f03fe1a94147807f112a223441e88a504de1c6439c807c80ff0dfc09e80a3057229aca1e845501b605b41b5401186c256ac6c8881b112234fc1bf813c801702ac03980b9001634cc68180110142307c03f87c48143340c050865f267645f4a0293088143307c03fc2ad08ea1ca2008c073183e340c0558d91249e54ec1f480a0801702e4055800b2b4a003c03f86e9002233f419280a700064302053d5a519fa32f438084bf012900463f2824b0cbe45f4380940502f20ab4008407f80fe56940538cfd197a0c9404a86ab1b1a452c13c840526b20e0a04ac031064a569452b92d30f1a49f43a790c1222a093418383ed024a22cc45e853d100620f432081f901da1ec43d588010f460acc9d68095033e06fc5d2845907b64dec6c340a78fca197c4a687c50496501491582ad03b600461ac92d3100a1aac9048cfe801702ac5fc800b1832537c355917d183611b43a287010c9d002e05580b917d22fe40398011001601b45ec8c0b0bc21bdc3858ac480171ac43a788b9112e1d1c1aa84090016260c3f486e9014e10e41d18a4b02ae460c3628394814f09e414686931835002e20483550e8e1ac43a788bb110e22e43c780ab242e094412b824b182e458460d81af08aa0c64005887b0312029c7df820d1589029e78687171806157c053400b8062305c3a788bb110e22e444b88b3102e25b40558b4b0016081ca878fbf108210f434840118d6200447a2927d08aa107c20b812500620754358896d21824454183853d01da1ec441783f506fa4f4403640b9815601cc00785bf0172364452d80cb01b20ea44be8a1c81b3037c06580d91651037e35584451b19036665e874f116220844388d6d0bae0524466926c81971ccc3a387451b1a1aac93e812511da32f46b68d870b9e2ca44d78149174a183c2db8de907c2046c23590c70ace354a05cc5bb023a02ce60f82531d7a111409e40ab80e6001c6428c5b016602ac08b8c7e8157001c64292cd0172001c3a788b90f1e1f940558c6701b2032c18e834305324b5c13a811e8197001c63380b90e9e22ec44380cb023e008c2ee81bd03f253c206ccc67179204145af40cb800e267c34040ab800e520cad580aa8167001c0398c8518b602e462580b3064a2f24ad58c7f08220e3a05cc0070d621aac0658c7f19023f643a2864e8167001c0398c850e9e22cc4018c5b222a43043748c4b01b231fc0598bc90db648f405c40b38e9e22f441e855f000e312c1558641016607e430585e10cb503663f295ab0f8a092c0fe8bc88197001c3558701190102e60038c71016620dc45a920f004502ce0038c4b16be02be20f8203004502ae08e8c7e80e754f400740638ad6547a02fc00305d900f616282c9225d00e60b580ab03ae067c06f80730f361f9c10986330f2a20fc41487f9007a0844209879908ae0b0402f817d00724dcc03180b3017203646fb80cb015e1b1c720854109e210ec21f8a0f1c7d032e414830303a20fd40658de481b320a42de8dff052a389c18181d107ea038c065c37d27d502e60eb80df033e115c0398795007a0844209879b0fce084c31980ab02fa00e49b98063058239442de8e3a81670b0405c85bd0166394205cce2d05fe279c1fa82b30a8a0df411782351c7e29b405740b3858216f471a82c705323872031c7f9058239647238e0100c6) (ReplayFast.packedGroup 6 0x2166e282991b85006e042808b004e001c3a287012296076c061875f0db21b6c0338771002a1564206801b003e08dc0a084690fd6103c1e185b91f1a3d9a061c08b25720df40ed8007016e48fc25080c3018e2d8ca67914d0496005427b800a818f001c0638c75091635d2063c007018e0322061c021018648aa064c11f015a5262063c207049d022e1be80b7000e323c32a8bb4810b0df405b874f1166205c04592d324fa092c0928015018e29fc5da945f010a06646c640c786fa4b4c125801524fa04943a587010db24d042d082e70bc2091a045c37d0e9e001c05b8b63191e031c08f95730115031e3a289ab06fe216c5e684b3006d030e235857f054103066d185d11b0902e63528388816b03fc11440b18172047a04ed45f2126030a04bc0b7154e4b4c5b1408b840e52b404b953e80fb073413b407986b6509203ac2710fc9016e0d68f5b109a016a039c56b03d5013603280210e9e56942598cfc808f1b5cae4402f8d6e002a014c00929e100660058c1f1a062eac2b58017864a120a004c44500320ed40328017043e109c00488bf042a098c3b880790a0a036c2f44017801200641d492ed076a019401a813d085a10c421388bf000e005c010821904c61dd432186470c9248949d88fe906de1b5c0148c7b055e310c04181491f0a3dfc3898f74805301946cb80651b2254ec60f4017801249bc112400980320ea497683b500ca00d42168431000e088410d80f3020219640048c7b055e047c6218c6f0ba2159c0a48f7f218a020c2f486db2712036a004c0190862040432c821b04420ea497683b500ca00d409e842d117e07e403e8009002e00a465a8d5d12962e5a014c065006a001c0148065006a174403293890c021b5c49986130c722204017888d199e332c03a8d3e805f05244a58bbf0ace37b200bcba101d602d2004c065003204041da821b044203cc07c80c501820ea49768035084e25e491b87330e6a3bcc08790ab274206547ae802f093e355c00485ab002d00a60148046802f00d40058d73002e34dc3798072808f2ecc1c68c268053013408f401980321f9401485bf2a0900a6a6d8065006a00642dd86d7236a482c8be813d05520d0c21792ed00520dc410c809d0b6205a2014c3231299006603294db027a00641ef948306721b6c1a888e10802100c2fa80f9118e098c9e4828f0aba004c07d40199fa2011ca6d8065000e10a400c9141212a239c07280750e6a00a411f93ae80534bb48cd4019808e001c00f829105c23f2c0458029003209da045c42906660d0c03294db027a038ca6d8065235a1574382887304c627bc8e08215214a1704075404780ca536c09e8077000e09fc7e88429008e007c148829b1c461a3404580d504320e9c24f800d09ca52cc812408b8686009c13188e903ea36ba023c0271fa2239c1a1806500ee536c9b6808b0162011c185408b804e239c21483330686536c032813d011608fc71182a70d1a031c2ae877503ea1f82063c07729b609fc6af802700ca098c363821504320e9c281839109a604b2045c02701ca1cd49d7406580ca56ac032808b07fa1bec99c8771018e0e0421a821b02bd031e03287e501160ff43b893390df60f54064800712a2289c11d835d08d245f2045c0650dae022a052ced104cd022e04583d527f901560038054813b16fc2f4408b80ca022c39a8a27050a25349d787450e9610d493785bf287e0c542f487591491022e03286d707c21d9439a8a27036210d2032c06501ea085404e86110115027603280f50806027419c806501ea085406a80c1018e029447181f1292627e207ac0650b1e0414052c0f5023a02941ab874501921d2c0058d871b1a354c25c84a10ac61abc2c8940a820b0294064895a81f7156452740a580ca087c305808b00ca0ff410f860b28b6272429b8625014903d61b288b90f1e2164374806507fe000c1f080c9075215bc8af8433063a1c64531406581920194068c4a1001501962dd811d01922e942dd811d0192001c0328c7f135e2ca2064c0fb07fa0f542f980f5000e03243b88775028a1cd403c8015275e289c11c85ed0af9032608280fb07fa03241ea80f5000e1c144748263237a03443b38141056d04163158191215503ee1fe80c900f903d63008678806321bc01840f1894a003a076c0ed07b21df46b740ed9642304407880ed19ea001c63b80f51aed03b6942813d01da045c6be40ed827a03b4ad58c1081eb03d41b090e704961f946be40f5841a207c40b88bd106a487c320813d0ec6360a076c74b0112360c07680f1804235ba076c13d000e31dcad28d7d08ea45348be8471054503a635b94de81c707d424f40df8e46040c3b8876f03ee0c3408894590c590226b01845109c245f423b82bd0c02022206cc5bf0881032e06587e4817720bc05d40cf8dc644ea065c24b00064b4a018c0310f6502ee01887b081735074ad640b5806a04ac0cb8d271ed502ae60a8d851ae600846bd80ab1742081c3208835102e0d8412582530fca3602055c3db182a361405a8d81000e31ec1298d73031a02aa05acd8507b630540038c7b1ae6063423a80ab864a4cc48f187288153052463840a7814e08141018cfa814f2bc41038b2681431d8c031409f81762362031c00b00be018c04f890f164e15ac35984a1226e520204fc09f00c6002c02f86b3158a)))) (q (q (ReplayFast.packedGroup 6 0x10c0ee80150496005c2fd801916560b8c96940439652006600c800a805732f40448cc08033005c00f8073012e181c0158d030406010c6c8809d0032029c6ab91f5003e340c6cb86b3132e3d2a053c019013a028a00cc0730056010c6c88097003e340c10180190256005c60f825306ce206c40e881711221f7441a94570c8204f46cb80a70b0a124a053d17b1aad0276039802b0086364404b801f1a06080c00c812b002e092c1b3881b102e224441a809d183e19046cb945703b204f204ec097003204ac12580730056010c6c880170c0e02748fa8d96813b0d9c40d88910d6619d2021c09700e6007c0158d030406006409580170bf6365c021824b06ce205c41a864104d6307a021c01f00e600ac04b8d03040600640958c4f1aae22a40d4809907ba307a015c09714ce00660038073190a177c04b801f1896080c04e8125005631fc00c8003036e005c3a888bd107a181c053402b802e007c0038c4b0ea222f441e85fb190619045e4802b0085029e00f80071896005c8408bc90c82320c2fd801c813b001c04b801f1896080c0398c850bbe1d4445d879102e622cc3eb89f1021a007c0038c4b0ea222f441e841903be407c17c81810fa620bc05483f4812f02740398bab002e025c35a86b7174a2ea40ec87e4812f02740398bab000e177c3a888b316be025c06c8ba51f7210445a5409d80e6128400380170c0e112c5cc8bab174e1abc1eb4097800e2d7ca6f801880e752a42f18016806f30ec0a485d509421d5c0f387410d5a320200bc007002e00dc0448073014231fa039c073002e00dc04480a10e7e002c5d28d871652176c158945e80e7007c01b80170112018e0508cfc806f005c04480371b22005c031875b183d018e01b8007190a094c00b800b06c20b4c40d813d1122515a01bc01f002e007404480168033007c00d80b71979005e00f800700e6005c67d811f1b1200646c380a7164e517c3968817064a20d460b841907d21e7a00cc0630031005e0398019006e001c641801f1896002c031856b18fe52a4ad585cb002e2f2201bc0730032007c005806300be02745788207006e205c1b0824b00ef1f945944037906a220420c83e90016017c76e856b28ed006600f800700e6006403b8cc11b2e362401b801b2b560d6460e886322fa16fc0ee84551aaa346419f4077803e001c03b8c4b1a06328400d82e329bd01de00580771976025c66140ab8ad617647a140778016007c0558077003636446c586b3040e15ac956831d064a307c1bf827b0e1204f2055c007190a047c04bc6b70e9e081c2b581c680ef002c0748077297620d203bcd8b040e56ac3208c1e80e7006400f800716be2de45b68ba3175201cc5d5801b06b2229cad58b4b00161adc9b54073803e2de45d48ba30016018c2b58ba5115e56ac5568ba716960834356951a803301cc00c805f1b2d006603980192606362a00cc07300ee002c204801f000e4c0c642846f00321734055408b8dd21c6a03bc01f2606340a039c41100161d1c204801f000601cc6808d8917521764377407380160d9445d8887003e01cc5f48c17065a2d2a039c00b0e8e0d9445d888711721e3c001803119f61764039403180160d9445e883d11721e3c001837d062251a4320934d26d614f42b6830703aa0fd452880ba803f16ec0058065250a00c46c8801f000e32140598065250a00c46c883df14ba35cc6ab82d11b160c6c190813c8063019494280311aae183437193a08063019494295ab183e2eac0038c85013200c46c587d1006900c694280652b56307c317928500ca2eac04c801f000e32146618a65001615946b9803501ae04ac2ea81491036205440e8f5910ca2084438879103f60804289850f24da0e1c0ba8303095217242a080310c31010e1358014803f4a1400f80771b2e02dc6c7402da9160cfa00fd28500ca02246cb401d938e006c00e8015016e053c65e401d8dea1b5400d80b713b2001c00f860d084600744c690190afa1c9c02187330aee0e0406f8330803f092c00d80b7000e30fc5b88cb3012e2f7487480690132068c00783a5229a4b4c25e8fc08037001c1be801b016e0d4a00ec66d005a0074073401b86fa02dc00d801f01161d3c45e883d1176221c00380ad0dea030c5b18c7503c604c4136831d015d030e05693510dea006c00f808b0db249f4092852909760c5c28a873305b502b61be80b70036007c045874b000e030c5b18c75015a031c09289fb004502b605b8c750c1a1b64343874b001e1e1c05640c386fa02dc00d801f01161d2c969927d0496049406380c31afe29040518199012a303a061c74b06fa007c00d808b24fa049406180c78f06091a061c01f0e960df400d808b24fa04945e18687001e126c056c4870dee46b2045c0070d0e0df405b874b0d561abc06684cb154e2c140568b38803f005400f808b012f1d6c37a86db00421b8416f82d708ba1c42045c01504960df4003801b016e022c9698c6b006e31d463f80210262499c15d408b84961a1c3a586ab099607848a6401f802a092c3a5837d000e006c34380b7003e025c04586ab0d5e132c6af8c2b06c2453404c881d0b961f74005802127c2366c092864a81170054125800706fa02dc3a792d311662f34635803710060c9404d401f802a001c00f801b0d0e1b5437a806903463fac39393690ab9) (q (ReplayFast.packedGroup 6 0x36742e88045000e324c5dc812b0062344445486010b3a0d8c8498cae806300c401a8d63000e324c1fe83d5001210dc18e8339185a01840228bb880c3517c04c881b23961fec0bd82cd055a0ff43504031800e0d1449e85bb00622cea022c00719260f6c4fa8c2d00be344400584b70c0a4ec46d48061106a205c1b18125008901861928605031a0f6c320841703f20fa47b08a7280bf0ff449e800929e2002c0c686230d41012e0f982a50b4e1fca012c025001d010e0218cf70ec6012a026c253066d010e0038c4900be33cc030800f0d6601545f38fb9114a094c0268ce1008611542cd800a80c301340178ce0809b017c679800718920184007804d00aa2f9a030d53d0095017e025805f0e7e0184005405f80be13ac5bb405f8fca001c135804b0e7e065c6248ce10cbe2f9c175809904e22bbc88187c2809733e4577805f009633ca02fc05f000e032c624405f8096016c679404b8e96012a02dc5bf0001012e09d8cf900960aac036841117cd012e67c804b00b61bb467b405b99f2012c30795a5017e2f9a02ac35f00150136129807280972ddc025805519e21774026404b96ee33cc00d8c9f009600bc15a404b801e001c28f804a80ab2ddc02685df0fca0154007404d800e012e4d78c488063324c6658d9d1b02252c5dc402f800e11ac195800a804331ec0958ba0802300140054001803a000432f922700ee01c2000c607009a0004025805b000e007404094c7285e5414052826101fa1dec067865f0dae45f401093fd0cb6071422485af0245000600e80750c0e19e400e800700b601d4052800108fa00c2000c01d009a018ca3f865f0dae01d4008874b0dee00bc00081c500d629ec5184001a8fe197c36b8607000208e43bd899100be056c09193fc80bf003c06a90870d450006000800504720712008c05b0e961bdc00e80070cbe440c01886d7001e16bc008805f0b1501d603a8077805e001c00e800f0bbe1214074802280eb018c038c02f0b22013412580070e96003c8a682af01621adc737406383ba007202fc4970d2e154c4a6405b80b60074a3f804d000e00c423e805f08d204cc04e405f90fa007202dd5ab003901363f2801c808f180c0054037829e002a018d17d003900be044801d8016007405b86bb00d90076032801d19e6019400e8ca5001e007c68285d915ea1d2c37b85e91429007600f802f00ca003c662803117ba00dc66489ad003900de2ec9296806333142ec875113ea22f441e88bb110e33142ec8b71026a081c0558cc8805f007c032801b0e96001c81c87511166205c017812502660d8c0ac86f70bd231d48298022805f006c022800a805746243f9401f8042002a00cc59d0c0200541d284a2802334bc42284b109923c62005c011001600ac0448d01003233fc00f8ca101a2003c57886ad06f633ba00cc019115e00ae00c80110016018a00bc9ad0b21004694280188017001c0058019002231fc017801700e251c200bc00b18e203440078023002e30ec0088c7f011200ac641402f8032002c0088c7f0112320c068800f18e2008c00b80368057011c640401786aa001c005801118fe1b5c32f867d000e002c0088c7f0cbe006436b867f0e8619eca51401181420062005c0190142005c005803113ea3062005c0190142007c00584a10e7e004465e802b115e32fc65b86d3090e0d32008c031005e0064050801f0016128439f80171a5235b40a4804d1b0e24f44d68010809b243c00c40478d5a0dea018c4eb002d00be00c8017005e2b140508b290112017c03b824b22fa1ca4156929d02f100be00c80a12b562ca200fd3030033005c4d68019000e01d400f8d8f005e01fc35a800a805f104400f86db002e0f9c03a8d8f003256d4036401f806200bc00c8007008e002c0268c4b003e2f2419291150e9e15942598c670e8e0bb2026c019006200bc7c3800b002e023402389f512e20f6c026806d06ca0d5418c8747258e22ccac081890cce0bec601847900b60b92026c00b0032375c3a7816f180500c60178075000e31fc0238cfd0032005c4fa8c19012a32f43a3804d006100be0178018811b0064017824b012e092c00c8075000e02a40468365014e22e2054c00700ea31fc00c8c670016116ca1440a7a92e31fa046c01905da4b4c63f4075800e011c00c80751a020234625409d87b60984307877b226600049ea85a51461025e969801880eb006436b807528fe56ac003800b0fca092c13080970d6e058c9698bc8812f005c00c87e50496320c8a685cb06950236074800a808f019400cc019003f27d400b4019801602340038c85003e364460f825306c2206c4328891008e362c00c8d5708b6158c983850b0b5204f2046c007190a007c6c88c1f04a600646ab8d97001601ce22d8042808f005c0038c85003e364460f82530032355c005845b0dda365c021c6b327c5007ead58019003e002421a401f983e007c6cb8d03064a00646ab800b0aca128400b80470dae197c6c5859123d6149c721401f935a005a00cc93d002f006400f8017121e00d200fc043016e0ad400c8043016e000c00f8365116601cc7dc8ac515e2005c3038097242e092c04688bd107a205c0dc826e811b25c417486e7063a1eb40464097808602dc0018365116601cc7dc80170c0e006459591f5158901ce00380190045010e00380190046) (ReplayFast.packedGroup 6 0xdc057809100da0c94025807706c100de02a808d007a00cc2b38049010e00dc026800104a654ec1b08729018e207c156884708fe0c3c03380e30125013619287e504960d84394881b055a1e3c04587c48097092c12980c2809300f402a808d0ace007c01980cf009201a40358003003a012c063807500021b5c32f85bf2bbe0f242c8807d00c9012e00e801b0e8a1994039804b00b5012602a808d007a00cc04c804d0002094c0408049040a04ac40c408d803e033c0164081840e02642b383251016035405c40498002094c04c801f019e02b40018567003a223c1cc88630c4e373419f802b0b221154024959a809b00f404c801f0066015406782eb009a02b42b38dcd0b7e1642026c65f0dae007c019805505d600f404c80cf040e00b46e28dbd0ace0c9429385210b2e390a01ec01f006601540678007013a02a40538097012a023405080d101960c94092804d083e000c00e8061007a20ec2db85cb0092000444380810c7d02360528007014e16ec02580aa80eb159c00e8003012650f40468893112a13b4443881f00ea0d8c3098125232621a2049c56708aa1c3c2db85b3024a172c0249167152d0236a46943c810311dc05b400b81b6002a038c04700fe14b2032c6f7044e0324884402d80660234032809d005a01c2019c4eb006501f63a389e880bf01f408f403380be00cc04f407d816a0aba03cc09301d100ce0bf86d913ea0f6c0199017018100ce1ed80db00f2182c040817f276227d439d834f06ba002c074807d01ca024c3608033079e3d843c4821f042e2f8c04d40c38fca0002060c3db01b60074248860f07b6036c0408079141a50da040c0d9010203a204fc3db2772183c06d801d01d201e4248808110d9026e1c5959880ef1ff404d404d814e04ac04a4045808a446c89284b51dc50116022800f095a3ba2022cee1098e447a018c1cf0762131c256876c804f083c25a8030801b003484681da804b000c03a400d804a007c06780fb01ee000426c80b900ca00340568027011a00d411380c11d49009e00080b901ee01dc01780ad00ca00d437b94bd041a0304885400d804a033c00f80fb000203dc00384cb0abe1154013860f001a013405f80c2804f02e4032802f24a2023401380c3290602cc022804b929600d2016c0ef0069009e0168676804b033c00f80fb01f200941be85910c1a1664013873f2952027c2d384db019a42040254025804a007c067930301f603b466440fb88e234d2076c0ed01f201ba076c0252606033c6664025a9520094386801f0bca04fc075859108ee059c66340258e1a007c013837d01f204fc07585990b2211dc6cc8007191e52a42d380ed09b62cdc4a580250e7e027c0cd80cd009503e626c94a881ef031c0378000800b001472187b71b85003e257800e81eb175400740f3890e003a075c6b3001d002e2fc800a81d317f400540e789f6002a072c61f0015038e2f5800a81bf064c00540db831a002a06cc5a30015035e00f837881a7007c11540b58ace029a002c0cf01a6001c0028083010a081c4a480b5299a3e7206ac7010e8a019c3b8861307d218ec1d0841a81a3029c05080cb06c6033c40b9527013900f6129889b106e033c320809c806300c401e8fb105863eea01ec03d0b29033e18b8137019e103439187750c56002a067c0cf2afe1cc437c40cf826e14a4081890c819b4a1c0854031a25e3e8416291388003000401840c180020302010c0010041020e0008082806b000401a40cb80020952064c00102ed031e000813c818700041d740bb8002149205bc001088d02ce0008d848163000463d40af8002342a056c0011a2d02ae0008cb48153000460440a7800231ba052c0011a9d02860008cec813b00046b440978002357204ac001172d02460008bb2811b00045df408780022d52042c00118a901c60008c3280db0004613406b80022fca034c001130101960008da280b700045f040458002333a01bc0011705006e0008c14802b00045e9400580022da2001c601001500060368001002a00dc0224001800601142fd808500da019402285fb0036001400089d91415000e0228087000600040358068800702148be805b06ca22cc40b824b06c211c4007804500ca001c0f485d900b6000c036874b0bd2089c0c19126808b01b4022807108ee0b640054071808a016c1aa806d002a0984138848d0e8e1dec9594045808a002ca2c806d00e101160368015008a0216043800700161d1c0a0404580da005404390e900ca001400d804516e233245ee8cb3064a02640424087a26e01b41ec86db0572021c19e90d4810f021c15c83d900ca44dc036801504d6006c00292ab06fe1dac0228cc516e20c9c1f49252810313f4005406d80da000403bc8f7001501ce1aa873c80db01cc03283db27720244005406b805e000200ec59d0015001603b801d002a27d4002401d849600740139216803b001412e826900d6062c337801d066a01b203fc4f7001501de89b800480eb17dc00540198416002a002c01900da0d9400193dd242e1154125800b11ee002c00a8e7f01ee48e40024019803201ce35d800a803319bc0059459003201c600380708033167433780152316001c00c849511d901c629d802f0b3a11ec195406b84960a1a031c605001501869f0800a808b02dc00d8ca4806336040058035003e))) (q (ReplayFast.packedGroup 5 0x11402c80570b5e22dc0198091001e03cc00a8017019e00a42a140179bb63ce401c8fd6802b110c00e805300b9003600580e70049002e001801d001603a402480cf006e01ac74e807f0019002e00583d90ec2012400e80030042037c1dd82dd006e019c120805b019e01ac0a38055001a119c01582a5006a1714041400b8092002c06f805b019e00dc03581472652003602a933d000219140228d79006601f404885af001a03cc09f854323dd002e001801d01d2004c3b280490002001c067803700d6015474e82450016191436b80450736020403e8091011a16bc006953b0045002e28b851b0735000600e80150002010430783db005e013402a8071002e12746bc85af0016036c036402f8082183c00e802e808300740018041005f16cc2da802f008501060268050801b003c00683b080630104002400f8062003c0e7402f80c2118400a802f093e488c99f807900e100be000802e805b4adc0164063852e00b202bc0630059011e14f802c80770a74016402f808600bc23085bf2966040403a803b0031010e02b80070086491400a801900ea0162021c1ab2065005602f801500ee0142007c00f095a131c751400f9d5a003c8214027804e274200ac06900ca050c04780430c224c5c36c81c10029010e30780bf010e02f40604033808602140398588802b011c00a400980660022048c0330779000601980d70001023e01980dc811b00cc1bb408b8a9a0002043c0010066034a042c0330ef1020e01984aa810300cc5c6403b806600ea03ec033052501e689e800080ef498c000407580661982039c03320e901c601995b080db00cc9b0406ba9520002034d3150001019e3e4800080cb4c4c00040638eaa000202fc7410001016e39f800080ab179400040438066010a028c033044d01362f18000809700fc16487ef25b21e2c408825901d64aa200dd33700350126019809e807b54f40004037a6060002005c063001500d63788000802357fc0084033a50a000200bc93d002d00b6a6d800080130f641ed8376800b000445180890b21000600095ab00120012010c08f00f1002600086e308ee002200dd23f00490006002802f05ce00d40038005127a00bc30680cf0002031c13f844b005a02c401080b31fde525412580a3003500b601a8005005e03cc07a91f3003e17a2014c07f004b0074012401580fe14ba004c07f0cbe011c34180710a6205fc0284005803e01540678033000a00240148435088a252400080c7002a00b405c953b0176384200ac0cf000e020c2658dd0800b007c0198055019e001c01b8015055e0214041811f00be0c940024037807a007c0198055011a) (q (ReplayFast.packedGroup 3 0x4634164808d00120bca000c005007a00eca63800b093a0004008801321e2440488d8f9d00c6003a009c005007a00eca63800b093a00042568f9921de43fc9ef803f05921c5403190f505020bdc118940f01c2493487e91190d8e4482008c0011c21003e87b82f70462012c3df400d827e01bc03e80890101002e01e8005018a23c40084005807a002c01280130032037c0248003001a003c00a802d00fe0054003800502260004027807b0b221d749d8808d0782009a002c515000a471200ac01d0b6a16dc01880570a2a022c03d93b1073e0efc361873c801f002c01280130032037c024801d00060084000839b01e2) (ReplayFast.packedGroup 2 0x8069003a001400185b70036076c00040058002076c0008069000e0014768923f266a0092002c00100be01dc0244001803e002c01e80050012011c0004009803a241407e84db05b6164a000c005007a00eca63800b093a012400080330122003407991491fb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36201 : (runProg 6 (evenMask 217) (s36201,get4 s36201 0) p36201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s36201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7061,(R u1 Z4 1)⟩,⟨Z769,Z4451,(R Z7849 u116 116),Z769⟩,⟨(R u127 Z1588 127),(R Z5259 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R u61 Z6291 61),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩⟩,⟨⟨(R Z189 u76 76),Z3759,(R Z7217 u28 28),(R Z189 u76 76)⟩,⟨(R Z940 u20 20),Z4681,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,(R Z5392 u45 45),Z1765,Z1765⟩,⟨(R (R Z2610 u116 116) u122 122),Z6717,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4022 u76 76),Z7439,(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R (R Z4841 u45 45) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1924,(R Z5629 u45 45),Z1924,Z1924⟩,⟨(R u127 (R u117 Z2862 117) 127),(R Z6816 u116 116),(R u127 (R u117 Z2862 117) 127),(R u127 (R u117 Z2862 117) 127)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4248,(R Z7691 u28 28),(R (R Z625 u29 29) u45 45)⟩,⟨(R (R Z1362 u25 25) u28 28),Z4988,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2068,(R Z5805 u107 107),Z2068,Z2068⟩,⟨Z3321,Z6913,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,Z7121,(R u65 Z25 65)⟩,⟨Z804,Z4494,Z804,Z804⟩,⟨Z1634,Z5292,Z1634,Z1634⟩,⟨(R u127 Z2430 127),(R u61 Z6407 61),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z287,Z3824,(R Z7253 u28 28),Z287⟩,⟨(R u84 Z1017 84),(R Z4734 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,(R Z5435 u45 45),Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6740,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4058,Z7473,(R u65 Z431 65)⟩,⟨Z1186,(R (R Z4871 u76 76) u107 107),Z1186,Z1186⟩,⟨Z1961,(R (R Z5672 u45 45) u107 107),Z1961,Z1961⟩,⟨Z2908,(R Z6845 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R Z673 u30 30),Z4285,(R Z7743 u28 28),(R Z673 u30 30)⟩,⟨Z1392,(R Z5027 u107 107),Z1392,Z1392⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5845,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3372,Z6952,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7155,(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z4600 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5324,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,(R u61 Z6511 61),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z320 71),Z3868,Z7279,(R u71 Z320 71)⟩,⟨Z1076,(R Z4773 u76 76),Z1076,Z1076⟩,⟨Z1834,(R Z5485 u45 45),Z1834,Z1834⟩,⟨(R u117 Z2755 117),Z6758,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z493,Z4098,(R (R Z7529 u28 28) u116 116),Z493⟩,⟨Z1223,(R Z4901 u76 76),Z1223,Z1223⟩,⟨(R u7 Z1992 7),Z5696,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6868,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z692,Z4321,(R (R Z7766 u28 28) u116 116),Z692⟩,⟨(R u93 Z1481 93),Z5193,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2207,(R u61 Z6055 61),Z2207,Z2207⟩,⟨Z3428,(R Z6993 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3672,(R Z7192 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),(R Z4639 u45 45),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1740 106),Z5358,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2541 121),(R u61 Z6599 61),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3984 u76 76),(R Z7356 u28 28),(R u7 Z337 7)⟩,⟨Z1114,(R Z4796 u76 76),Z1114,Z1114⟩,⟨(R Z1865 u116 116),(R Z5599 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 Z2813 126),Z6786,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z548,Z4206,Z7613,Z548⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z4945,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2033,Z5740,Z2033,Z2033⟩,⟨(R u126 Z3208 126),(R Z6891 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4359,(R Z7813 u116 116),(R u7 Z723 7)⟩,⟨(R u126 Z1542 126),Z5220,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u106 Z2279 106),(R u61 Z6183 61),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3469,Z7037,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3533,Z7070,(R u1 Z12 1)⟩,⟨Z775,Z4464,Z775,Z775⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5266,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u126 Z2388 126),(R u61 (R Z6311 u28 28) 61),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,Z7223,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),Z4687,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1779,Z5398,Z1779,Z1779⟩,⟨Z2619,Z6723,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z389 1),(R Z4027 u76 76),(R Z7448 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z4846 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,Z5635,Z1937,Z1937⟩,⟨(R u127 Z2868 127),(R Z6827 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u93 Z631 93),Z4264,Z7713,(R u93 Z631 93)⟩,⟨(R (R Z1367 u25 25) u59 59),Z4996,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z2073,(R Z5820 u45 45),Z2073,Z2073⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3606,(R Z7132 u28 28),(R u65 Z29 65)⟩,⟨Z808,Z4506,Z808,Z808⟩,⟨Z1640,Z5298,Z1640,Z1640⟩,⟨(R u127 Z2441 127),(R (R u61 Z6443 61) u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z292,Z3829,Z7261,Z292⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4740 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨Z2669,Z6744,Z2669,Z2669⟩⟩,⟨⟨Z446,Z4064,(R Z7486 u116 116),Z446⟩,⟨Z1202,(R (R Z4877 u45 45) u76 76),Z1202,Z1202⟩,⟨Z1966,(R Z5678 u107 107),Z1966,Z1966⟩,⟨(R (R Z2926 u116 116) u128 128),Z6856,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4291,(R Z7750 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),(R Z5033 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u106 Z2166 106),Z5860,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3382,Z6965,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,Z7163,(R u65 Z63 65)⟩,⟨Z859,(R Z4610 u107 107),Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5343 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R u61 (R Z6535 u28 28) 61),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z325 71),Z3899,Z7287,(R u71 Z325 71)⟩,⟨Z1088,(R Z4778 u76 76),Z1088,Z1088⟩,⟨Z1838,Z5496,Z1838,Z1838⟩,⟨(R u117 Z2764 117),(R Z6762 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z503,Z4103,(R Z7550 u116 116),Z503⟩,⟨Z1228,Z4926,Z1228,Z1228⟩,⟨(R u7 Z1997 7),(R (R Z5717 u45 45) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6874,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z701,(R Z4334 u107 107),Z7778,Z701⟩,⟨(R u93 Z1490 93),(R Z5200 u45 45),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2214 u59 59),(R u61 Z6075 61),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3437,(R Z6997 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3679,Z7198,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z4643 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1746 106),Z5366,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2548 121),(R u61 Z6659 61),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3998 u76 76),Z7378,(R u7 Z341 7)⟩,⟨Z1123,(R Z4807 u76 76),Z1123,Z1123⟩,⟨(R Z1869 u116 116),Z5603,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2825,(R Z6791 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z555,(R Z4218 u107 107),(R Z7628 u116 116),Z555⟩,⟨Z1316,Z4950,Z1316,Z1316⟩,⟨Z2046,Z5750,Z2046,Z2046⟩,⟨(R u127 Z3255 127),Z6896,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4422,(R Z7821 u116 116),(R u71 Z739 71)⟩,⟨Z1553,(R Z5239 u45 45),Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u107 107),(R u61 Z6199 61),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3489,Z7041,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,Z7075,(R u1 Z16 1)⟩,⟨Z779,(R Z4481 u45 45),Z779,Z779⟩,⟨(R u127 Z1598 127),(R Z5280 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2394 126),(R (R u61 Z6343 61) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R Z7228 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),Z4699,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1792,Z5405,Z1792,Z1792⟩,⟨(R (R Z2634 u49 49) u59 59),Z6727,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4037 u76 76),Z7461,(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z4852 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5641,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2885,Z6835,Z2885,Z2885⟩⟩,⟨⟨(R u93 Z641 93),Z4271,(R Z7725 u116 116),(R u93 Z641 93)⟩,⟨Z1375,Z5006,Z1375,Z1375⟩,⟨Z2077,(R Z5826 u45 45),Z2077,Z2077⟩,⟨Z3337,Z6926,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7143 u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4535,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,Z5305,Z1649,Z1649⟩,⟨Z2461,(R u61 Z6459 61),Z2461,Z2461⟩⟩,⟨⟨Z296,Z3858,Z7268,Z296⟩,⟨(R Z1046 u53 53),(R Z4745 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1826,(R Z5456 u45 45),Z1826,Z1826⟩,⟨Z2677,Z6750,Z2677,Z2677⟩⟩,⟨⟨Z472,(R Z4086 u107 107),Z7506,Z472⟩,⟨Z1210,(R Z4884 u76 76),Z1210,Z1210⟩,⟨Z1975,(R Z5684 u45 45),Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z6860,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z682,Z4302,(R Z7754 u28 28),Z682⟩,⟨Z1433,Z5039,Z1433,Z1433⟩,⟨(R u106 Z2180 106),(R u61 Z5971 61),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3388,Z6975,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R Z7172 u116 116),(R u65 Z67 65)⟩,⟨Z873,(R Z4621 u45 45),Z873,Z873⟩,⟨(R u65 Z1704 65),Z5347,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,(R u61 (R Z6551 u28 28) 61),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z329 71),(R Z3939 u107 107),Z7295,(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4786 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1846,Z5587,Z1846,Z1846⟩,⟨(R (R u117 Z2770 117) u125 125),Z6772,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z515,Z4114,(R Z7590 u28 28),Z515⟩,⟨(R u121 Z1270 121),Z4932,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),(R Z5725 u45 45),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6879 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4342,(R Z7792 u116 116),(R u7 Z707 7)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5205,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2249,(R (R u61 Z6095 61) u116 116),Z2249,Z2249⟩,⟨Z3446,Z7011,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z159,Z3716,Z7202,Z159⟩,⟨(R u84 Z906 84),Z4654,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1752 106),(R (R Z5382 u45 45) u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2576,(R u61 Z6687 61),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z361 71),(R Z4004 u76 76),Z7406,(R u71 Z361 71)⟩,⟨Z1127,(R (R Z4830 u45 45) u76 76),Z1127,Z1127⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5618 u107 107),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R (R Z2851 u53 53) u63 63),Z6802,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z564,(R Z4224 u45 45),(R Z7645 u28 28),Z564⟩,⟨Z1328,Z4960,Z1328,Z1328⟩,⟨Z2052,(R (R Z5793 u45 45) u107 107),Z2052,Z2052⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6903,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4434 u107 107),Z7827,(R u71 Z746 71)⟩,⟨(R (R Z1576 u29 29) u63 63),Z5244,(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨Z2332,(R (R u61 Z6227 61) u116 116),Z2332,Z2332⟩,⟨Z3501,Z7047,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7079,(R u65 Z20 65)⟩,⟨Z794,Z4486,Z794,Z794⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5286 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2425 u45 45) u63 63),(R u61 Z6375 61),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩⟩,⟨⟨Z267,Z3789,(R Z7249 u28 28),Z267⟩,⟨(R u84 Z1007 84),Z4704,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1814,Z5415,Z1814,Z1814⟩,⟨Z2658,Z6733,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z424 65),(R Z4042 u76 76),Z7468,(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z4857 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1953,(R Z5655 u45 45),Z1953,Z1953⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6841 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z653,(R Z4281 u45 45),(R Z7737 u28 28),Z653⟩,⟨Z1388,(R (R Z5021 u45 45) u107 107),Z1388,Z1388⟩,⟨Z2081,Z5838,Z2081,Z2081⟩,⟨Z3353,Z6939,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7150 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z4591 u45 45) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1658 u128 128),(R Z5318 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),(R u61 Z6491 61),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3862,Z7275,(R u7 Z316 7)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z4768 u76 76),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1830,(R Z5476 u107 107),Z1830,Z1830⟩,⟨(R Z2691 u20 20),(R Z6754 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4092 u45 45),Z7515,(R u106 Z484 106)⟩,⟨(R u84 Z1219 84),(R Z4891 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1984 7),Z5690,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6864,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z687,Z4307,(R (R Z7761 u28 28) u116 116),Z687⟩,⟨(R u93 Z1475 93),Z5045,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R u106 Z2188 106) u122 122),(R u61 Z6031 61),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3422,(R Z6980 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R Z7186 u116 116),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),(R Z4627 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1718,(R Z5354 u107 107),Z1718,Z1718⟩,⟨(R Z2505 u128 128),(R u61 (R Z6567 u28 28) 61),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3974 u76 76),Z7325,(R u71 Z333 71)⟩,⟨Z1108,(R (R Z4791 u45 45) u76 76),Z1108,Z1108⟩,⟨Z1855,Z5592,Z1855,Z1855⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6782,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4194,(R (R Z7595 u28 28) u116 116),(R (R Z543 u76 76) u107 107)⟩,⟨(R u121 Z1277 121),Z4939,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),Z5733,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6884,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4348,(R Z7801 u116 116),(R u7 Z716 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5214 u45 45),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2259,(R u61 Z6143 61),Z2259,Z2259⟩,⟨Z3454,Z7018,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3750,Z7209,(R Z165 u20 20)⟩,⟨Z917,Z4667,Z917,Z917⟩,⟨(R u106 Z1756 106),(R Z5387 u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R u61 Z6703 61) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4018 u45 45) u76 76),Z7419,(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z4835 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1909 117),(R Z5623 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2855 117),Z6811,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z572 u28 28),Z4235,(R Z7671 u116 116),(R Z572 u28 28)⟩,⟨(R Z1339 u122 122),(R Z4983 u45 45),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2061,(R Z5799 u107 107),Z2061,Z2061⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩,⟨⟨Z758,Z4442,(R Z7832 u116 116),Z758⟩,⟨(R u93 Z1581 93),(R Z5250 u45 45),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2344 u125 125),(R u61 (R Z6255 u28 28) 61),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,(R Z7051 u116 116),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R Z7066 u116 116),(R u1 Z5 1)⟩,⟨Z770,Z4458,(R Z7851 u116 116),Z770⟩,⟨(R u127 Z1589 127),(R Z5260 u45 45),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2382 126),(R u61 Z6295 61),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z194,Z3760,Z7218,Z194⟩,⟨(R Z941 u20 20),Z4682,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1767,(R Z5394 u45 45),Z1767,Z1767⟩,⟨(R Z2611 u122 122),Z6719,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4023 u76 76),(R Z7445 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z4842 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,(R Z5630 u45 45),Z1925,Z1925⟩,⟨(R u117 Z2863 117),Z6818,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z626,Z4254,Z7698,Z626⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z4989,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2069,(R Z5808 u107 107),Z2069,Z2069⟩,⟨Z3322,(R Z6915 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R Z7126 u116 116),(R u65 Z26 65)⟩,⟨(R Z805 u76 76),Z4495,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1635,Z5293,Z1635,Z1635⟩,⟨Z2431,(R u61 (R Z6411 u28 28) 61),Z2431,Z2431⟩⟩,⟨⟨Z289,Z3825,(R Z7254 u28 28),Z289⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4735 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1819,Z5436,Z1819,Z1819⟩,⟨(R Z2664 u116 116),Z6741,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z436,Z4059,(R Z7477 u116 116),Z436⟩,⟨Z1191,(R (R Z4873 u76 76) u107 107),Z1191,Z1191⟩,⟨Z1962,(R Z5673 u107 107),Z1962,Z1962⟩,⟨Z2914,(R (R Z6846 u28 28) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4286,(R Z7744 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1393,(R Z5029 u45 45),Z1393,Z1393⟩,⟨(R u121 Z2126 121),Z5850,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z6955,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z7156 u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z4602 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5325,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,(R u61 Z6515 61),Z2484,Z2484⟩⟩,⟨⟨(R u71 Z321 71),Z3875,(R Z7281 u116 116),(R u71 Z321 71)⟩,⟨Z1077,(R (R Z4775 u76 76) u107 107),Z1077,Z1077⟩,⟨Z1835,(R Z5486 u45 45),Z1835,Z1835⟩,⟨(R u117 Z2757 117),Z6759,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z496,Z4099,Z7541,Z496⟩,⟨(R u84 Z1225 84),Z4921,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1993 7),Z5699,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6869,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z695,Z4322,(R (R Z7768 u28 28) u116 116),Z695⟩,⟨(R u93 Z1484 93),Z5196,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2210 u41 41) u59 59),(R u61 Z6059 61),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3430,(R Z6994 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3674,Z7193,(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,(R Z4640 u45 45),Z895,Z895⟩,⟨Z1741,Z5360,Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R (R u61 Z6623 61) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z3986 u76 76),Z7370,(R u7 Z338 7)⟩,⟨Z1118,(R Z4797 u76 76),Z1118,Z1118⟩,⟨Z1866,(R Z5600 u45 45),Z1866,Z1866⟩,⟨(R u126 Z2815 126),Z6788,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z550,Z4207,Z7614,Z550⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z4946,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2041,Z5741,Z2041,Z2041⟩,⟨(R u126 Z3209 126),Z6893,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4360,Z7814,(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),Z5235,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u106 Z2280 106),(R u61 Z6187 61),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3470,Z7038,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,Z7071,(R u1 Z13 1)⟩,⟨Z776,Z4470,Z776,Z776⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5277 u45 45) u107 107),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u126 Z2390 126),(R u61 Z6323 61),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3764,Z7224,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),Z4688,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1787,Z5400,Z1787,Z1787⟩,⟨Z2620,Z6724,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),(R Z4028 u76 76),(R Z7449 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z4847 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5636,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),Z6831,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z632,Z4266,Z7714,Z632⟩,⟨Z1368,Z4997,Z1368,Z1368⟩,⟨Z2074,(R Z5821 u45 45),Z2074,Z2074⟩,⟨Z3327,(R Z6922 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R Z7133 u28 28),(R u65 Z30 65)⟩,⟨(R Z809 u76 76),Z4507,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1643,Z5300,Z1643,Z1643⟩,⟨(R u127 Z2443 127),(R u61 Z6447 61),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z293,Z3830,Z7265,Z293⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4742 u76 76) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1823,(R Z5446 u45 45),Z1823,Z1823⟩,⟨Z2671,Z6745,Z2671,Z2671⟩⟩,⟨⟨Z452,Z4070,(R Z7488 u116 116),Z452⟩,⟨(R Z1203 u20 20),(R (R Z4880 u45 45) u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1969,(R Z5680 u45 45),Z1969,Z1969⟩,⟨(R Z2928 u128 128),Z6857,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z679,Z4292,(R Z7751 u28 28),Z679⟩,⟨Z1427,(R Z5034 u45 45),Z1427,Z1427⟩,⟨(R u106 Z2173 106),Z5866,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3384,Z6971,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R Z7165 u116 116),(R u65 Z64 65)⟩,⟨Z864,(R Z4612 u107 107),Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5344 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,(R u61 (R Z6539 u28 28) 61),Z2491,Z2491⟩⟩,⟨⟨(R u71 Z326 71),Z3911,(R Z7288 u116 116),(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4779 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1839,Z5497,Z1839,Z1839⟩,⟨(R (R u117 Z2766 117) u125 125),Z6763,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z509,Z4110,(R Z7559 u116 116),Z509⟩,⟨Z1232,(R Z4929 u45 45),Z1232,Z1232⟩,⟨(R u71 Z2007 71),(R Z5719 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6875,Z3071,Z3071⟩⟩,⟨⟨Z702,(R Z4335 u107 107),(R Z7780 u116 116),Z702⟩,⟨(R (R u93 Z1495 93) u125 125),Z5201,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2242,(R u61 Z6079 61),Z2242,Z2242⟩,⟨Z3439,(R (R Z6999 u28 28) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,Z7199,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),(R Z4644 u45 45),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 Z1749 106),Z5367,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R u61 Z6667 61) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3999 u76 76),(R Z7381 u116 116),(R u7 Z342 7)⟩,⟨Z1124,(R Z4826 u76 76),Z1124,Z1124⟩,⟨(R Z1870 u116 116),Z5605,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2831,Z6794,Z2831,Z2831⟩⟩,⟨⟨Z557,(R Z4220 u107 107),Z7636,Z557⟩,⟨Z1317,Z4953,Z1317,Z1317⟩,⟨Z2047,(R (R Z5789 u45 45) u107 107),Z2047,Z2047⟩,⟨(R u127 Z3256 127),(R Z6899 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4424,Z7823,(R u71 Z740 71)⟩,⟨Z1558,Z5240,Z1558,Z1558⟩,⟨Z2323,(R u61 Z6203 61),Z2323,Z2323⟩,⟨Z3491,Z7042,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,Z7076,(R u1 Z17 1)⟩,⟨Z780,(R Z4482 u45 45),Z780,Z780⟩,⟨Z1606,(R Z5282 u107 107),Z1606,Z1606⟩,⟨Z2401,(R u61 Z6347 61),Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3782,Z7241,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),Z4700,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1794,Z5406,Z1794,Z1794⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z6729 u116 116),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4038 u76 76),Z7463,(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z4853 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5644,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2888,(R Z6837 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u93 Z644 93),(R Z4278 u107 107),(R Z7728 u116 116),(R u93 Z644 93)⟩,⟨Z1376,Z5007,Z1376,Z1376⟩,⟨Z2078,(R Z5829 u45 45),Z2078,Z2078⟩,⟨Z3339,Z6928,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7145,(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z4546,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1654 u128 128),Z5310,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2463,(R u61 Z6471 61),Z2463,Z2463⟩⟩,⟨⟨Z297,Z3859,(R Z7270 u116 116),Z297⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z4746 u76 76),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1827,Z5458,Z1827,Z1827⟩,⟨Z2678,Z6751,Z2678,Z2678⟩⟩,⟨⟨(R u106 Z473 106),(R Z4088 u107 107),Z7508,(R u106 Z473 106)⟩,⟨(R u84 Z1213 84),(R Z4886 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1976,(R Z5685 u45 45),Z1976,Z1976⟩,⟨(R u121 Z2956 121),(R Z6861 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z683,Z4303,(R Z7755 u28 28),Z683⟩,⟨(R u84 Z1435 84),Z5040,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R u106 Z2183 106) u122 122),(R u61 (R Z5991 u28 28) 61),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,Z7173,(R u65 Z68 65)⟩,⟨Z882,(R Z4623 u45 45),Z882,Z882⟩,⟨Z1706,Z5349,Z1706,Z1706⟩,⟨(R Z2501 u128 128),(R u61 (R Z6555 u28 28) 61),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3947,Z7300,(R u71 Z330 71)⟩,⟨Z1104,(R Z4787 u76 76),Z1104,Z1104⟩,⟨Z1848,(R Z5589 u107 107),Z1848,Z1848⟩,⟨(R (R u117 Z2771 117) u125 125),Z6775,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z518,Z4115,(R Z7592 u28 28),Z518⟩,⟨(R u121 Z1271 121),Z4934,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),(R Z5726 u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6880,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4343,Z7798,(R u7 Z710 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5206,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2250,(R u61 Z6103 61),Z2250,Z2250⟩,⟨Z3447,(R Z7014 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3718,(R Z7205 u28 28),(R Z162 u20 20)⟩,⟨Z907,Z4655,Z907,Z907⟩,⟨(R u106 Z1753 106),(R Z5383 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R u61 Z6691 61),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4006 u76 76),(R Z7413 u28 28),(R u71 Z362 71)⟩,⟨Z1128,(R Z4831 u76 76),Z1128,Z1128⟩,⟨(R u117 Z1900 117),(R Z5619 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2852 117),(R Z6804 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z569 u28 28),Z4227,Z7663,(R Z569 u28 28)⟩,⟨Z1331,Z4963,Z1331,Z1331⟩,⟨Z2053,(R (R Z5794 u45 45) u107 107),Z2053,Z2053⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6905,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4436 u107 107),(R Z7828 u116 116),(R u71 Z748 71)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5245,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2334,(R u61 Z6231 61),Z2334,Z2334⟩,⟨Z3503,Z7048,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R Z7080 u116 116),(R u65 Z21 65)⟩,⟨Z798,Z4488,Z798,Z798⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5287 u45 45),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2426 u63 63),(R u61 Z6379 61),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z268,Z3800,(R Z7250 u28 28),Z268⟩,⟨(R u84 Z1008 84),Z4722,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1815 u107 107),Z5431,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2660 u116 116),Z6735,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4043 u76 76),Z7469,(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z4868 u45 45) u76 76) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1956,Z5656,Z1956,Z1956⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6842 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z654,(R Z4282 u45 45),(R (R Z7739 u28 28) u116 116),Z654⟩,⟨Z1389,(R Z5022 u107 107),Z1389,Z1389⟩,⟨Z2082,Z5840,Z2082,Z2082⟩,⟨Z3355,Z6940,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,Z7152,(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z4594 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z5319 u45 45),Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),(R u61 (R Z6495 u28 28) 61),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3863,(R Z7276 u116 116),(R u7 Z317 7)⟩,⟨(R u117 Z1062 117),(R Z4769 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1831,(R Z5481 u45 45),Z1831,Z1831⟩,⟨(R u117 Z2746 117),Z6755,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u106 Z485 106),Z4093,Z7518,(R u106 Z485 106)⟩,⟨(R u84 Z1220 84),(R Z4892 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1986 7),Z5691,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6865,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z689,Z4308,(R Z7762 u28 28),Z689⟩,⟨(R u93 Z1476 93),Z5048,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2194,(R u61 Z6035 61),Z2194,Z2194⟩,⟨Z3424,Z6985,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z87,Z3665,Z7188,Z87⟩,⟨(R Z888 u20 20),(R Z4628 u45 45),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1724,(R Z5355 u45 45),Z1724,Z1724⟩,⟨(R Z2506 u128 128),(R u61 Z6579 61),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z334,(R Z3976 u76 76),Z7336,Z334⟩,⟨Z1109,(R Z4792 u76 76),Z1109,Z1109⟩,⟨Z1857,Z5593,Z1857,Z1857⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6783 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4196,(R Z7596 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z4940,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u71 Z2022 71),Z5735,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6886,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4350,Z7808,(R u7 Z719 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5215,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2260,(R u61 Z6151 61),Z2260,Z2260⟩,⟨Z3455,(R Z7020 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3755,Z7211,(R Z166 u20 20)⟩,⟨Z928,Z4674,Z928,Z928⟩,⟨Z1757,(R Z5388 u107 107),Z1757,Z1757⟩,⟨Z2596,(R (R u61 Z6711 61) u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4019 u45 45) u76 76),(R Z7421 u116 116),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z4836 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1911 117),(R Z5625 u45 45),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u127 Z2856 127),Z6812,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z599,Z4243,Z7673,Z599⟩,⟨(R Z1340 u122 122),Z4984,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2062,(R Z5800 u107 107),Z2062,Z2062⟩,⟨Z3318,Z6910,Z3318,Z3318⟩⟩,⟨⟨Z759,Z4446,(R Z7838 u116 116),Z759⟩,⟨(R u93 Z1582 93),Z5251,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2345 u125 125),(R u61 Z6267 61),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,Z7053,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,Z7068,(R u1 Z6 1)⟩,⟨Z771,Z4462,Z771,Z771⟩,⟨(R u93 Z1590 93),Z5261,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2384 126),(R u61 Z6299 61),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3761,Z7220,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z4683,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1770,(R Z5395 u45 45),Z1770,Z1770⟩,⟨(R (R Z2612 u116 116) u122 122),Z6720,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z386,(R Z4024 u76 76),(R Z7446 u28 28),Z386⟩,⟨(R u7 Z1148 7),(R Z4843 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨(R u127 (R u117 Z2865 117) 127),Z6822,(R u127 (R u117 Z2865 117) 127),(R u127 (R u117 Z2865 117) 127)⟩⟩,⟨⟨(R u93 Z628 93),Z4262,Z7707,(R u93 Z628 93)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z4994 u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2070,(R Z5814 u107 107),Z2070,Z2070⟩,⟨Z3323,Z6916,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7130 u28 28),(R u65 Z27 65)⟩,⟨(R Z806 u76 76),Z4502,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1637,Z5295,Z1637,Z1637⟩,⟨(R u127 Z2435 127),(R u61 Z6415 61),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z290,Z3827,(R (R Z7255 u28 28) u116 116),Z290⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4738 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1820,Z5437,Z1820,Z1820⟩,⟨Z2667,Z6742,Z2667,Z2667⟩⟩,⟨⟨Z440,Z4060,(R Z7481 u116 116),Z440⟩,⟨Z1197,(R (R Z4874 u76 76) u107 107),Z1197,Z1197⟩,⟨Z1963,(R Z5675 u107 107),Z1963,Z1963⟩,⟨Z2920,Z6849,Z2920,Z2920⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4287,(R (R Z7746 u28 28) u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨Z1421,(R Z5030 u45 45),Z1421,Z1421⟩,⟨(R u121 Z2128 121),Z5854,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z6957 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7158,(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R Z4603 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z5340,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,(R (R u61 Z6527 61) u116 116),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z322 71),Z3881,Z7283,(R u71 Z322 71)⟩,⟨Z1079,(R (R Z4776 u45 45) u76 76),Z1079,Z1079⟩,⟨Z1836,Z5488,Z1836,Z1836⟩,⟨(R u117 Z2758 117),Z6760,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z497,Z4100,Z7547,Z497⟩,⟨(R u84 Z1226 84),Z4924,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1995 7),Z5700,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6870,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z699,Z4326,Z7772,Z699⟩,⟨(R u93 Z1485 93),Z5197,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2212 u41 41) u59 59),(R u61 (R Z6063 u28 28) 61),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3433,(R Z6995 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3675,Z7195,(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R Z4641 u45 45),Z897,Z897⟩,⟨(R u106 Z1743 106),(R Z5364 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R u61 Z6639 61),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3988 u76 76),Z7373,(R u7 Z339 7)⟩,⟨Z1119,(R Z4800 u76 76),Z1119,Z1119⟩,⟨(R Z1867 u116 116),Z5601,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z2816 126),Z6789,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z551,Z4211,(R Z7616 u116 116),Z551⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z4947,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2042,Z5744,Z2042,Z2042⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z6894,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4362,(R Z7815 u116 116),(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),Z5236,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u106 Z2282 106),(R u61 Z6191 61),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3471,Z7039,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R Z7072 u28 28),(R u1 Z14 1)⟩,⟨Z777,(R Z4478 u107 107),Z777,Z777⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5278 u107 107),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R u61 Z6331 61),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R Z7225 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),Z4697,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1788,Z5401,Z1788,Z1788⟩,⟨Z2623,Z6725,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),(R Z4030 u76 76),(R Z7450 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R (R Z4850 u76 76) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1947 u54 54),Z5638,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2878,Z6832,Z2878,Z2878⟩⟩,⟨⟨(R u93 Z635 93),Z4267,(R Z7716 u116 116),(R u93 Z635 93)⟩,⟨Z1372,Z4999,Z1372,Z1372⟩,⟨Z2075,(R Z5823 u45 45),Z2075,Z2075⟩,⟨Z3333,Z6923,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,(R (R Z7135 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R Z4520 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1644,Z5301,Z1644,Z1644⟩,⟨(R Z2449 u107 107),(R u61 Z6451 61),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z294,Z3832,Z7266,Z294⟩,⟨Z1023,(R (R Z4743 u45 45) u76 76),Z1023,Z1023⟩,⟨Z1824,Z5447,Z1824,Z1824⟩,⟨Z2672,(R Z6746 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z454,Z4074,(R Z7491 u28 28),Z454⟩,⟨(R Z1205 u20 20),(R (R Z4881 u45 45) u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1971,(R Z5681 u45 45),Z1971,Z1971⟩,⟨(R (R Z2929 u116 116) u128 128),Z6858,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z680,Z4294,(R (R Z7752 u28 28) u116 116),Z680⟩,⟨(R u84 Z1429 84),Z5036,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u106 Z2175 106),(R u61 Z5955 61),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3385,(R Z6972 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R Z7168 u116 116),(R u65 Z65 65)⟩,⟨Z869,(R Z4614 u107 107),Z869,Z869⟩,⟨(R u65 Z1701 65),Z5345,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2493,(R u61 (R Z6543 u28 28) 61),Z2493,Z2493⟩⟩,⟨⟨(R u71 Z327 71),Z3915,(R Z7290 u116 116),(R u71 Z327 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4781 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1844,Z5500,Z1844,Z1844⟩,⟨(R (R u117 Z2767 117) u125 125),Z6766,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z512,Z4111,(R Z7562 u116 116),Z512⟩,⟨(R u121 Z1265 121),Z4930,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),(R Z5720 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z6876 u116 116),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z703,(R Z4338 u45 45),(R Z7785 u116 116),Z703⟩,⟨(R (R u93 Z1496 93) u125 125),Z5202,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2247,(R u61 Z6083 61),Z2247,Z2247⟩,⟨Z3441,Z7002,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3691,(R Z7200 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z4650,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1750,Z5370,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),(R u61 Z6675 61),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4000 u76 76),(R Z7386 u116 116),(R u7 Z343 7)⟩,⟨Z1125,(R Z4827 u76 76),Z1125,Z1125⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨Z2832,Z6795,Z2832,Z2832⟩⟩,⟨⟨Z559,(R Z4221 u45 45),Z7639,Z559⟩,⟨Z1325,(R Z4958 u45 45),Z1325,Z1325⟩,⟨Z2049,(R (R Z5790 u45 45) u107 107),Z2049,Z2049⟩,⟨(R u127 Z3257 127),Z6901,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4426,Z7824,(R u71 Z742 71)⟩,⟨Z1559,Z5241,Z1559,Z1559⟩,⟨Z2325,(R u61 Z6215 61),Z2325,Z2325⟩,⟨Z3498,(R Z7043 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7077,(R u1 Z18 1)⟩,⟨Z787,(R Z4483 u45 45),Z787,Z787⟩,⟨Z1614,(R Z5283 u107 107),Z1614,Z1614⟩,⟨Z2406,(R u61 Z6351 61),Z2406,Z2406⟩⟩,⟨⟨Z247,Z3783,Z7244,Z247⟩,⟨(R u84 Z1001 84),Z4702,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1797,Z5409,Z1797,Z1797⟩,⟨(R (R Z2637 u49 49) u59 59),Z6731,(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4039 u76 76),Z7464,(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z4854 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1951,Z5645,Z1951,Z1951⟩,⟨Z2897,(R Z6839 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z647,(R Z4279 u107 107),(R Z7735 u28 28),Z647⟩,⟨Z1377,Z5009,Z1377,Z1377⟩,⟨Z2079,(R Z5830 u45 45),Z2079,Z2079⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7146,(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4547,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1655 u128 128),Z5314,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2472,(R u61 Z6475 61),Z2472,Z2472⟩⟩,⟨⟨Z298,Z3860,Z7273,Z298⟩,⟨(R u93 Z1051 93),(R Z4748 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1828,Z5462,Z1828,Z1828⟩,⟨Z2680,Z6752,Z2680,Z2680⟩⟩,⟨⟨(R u106 Z476 106),(R Z4090 u45 45),Z7509,(R u106 Z476 106)⟩,⟨(R u84 Z1215 84),(R Z4887 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1977,Z5687,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6862,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z684,Z4304,(R (R Z7757 u28 28) u116 116),Z684⟩,⟨(R u84 Z1438 84),Z5042,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R u106 Z2185 106) u122 122),(R u61 Z6003 61),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3410,Z6977,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R Z7178 u28 28),(R u65 Z69 65)⟩,⟨Z883,(R Z4624 u45 45),Z883,Z883⟩,⟨Z1712,Z5350,Z1712,Z1712⟩,⟨(R Z2503 u128 128),(R u61 (R Z6559 u28 28) 61),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z3955,Z7308,(R u71 Z331 71)⟩,⟨Z1105,(R Z4788 u76 76),Z1105,Z1105⟩,⟨Z1849,(R Z5590 u45 45),Z1849,Z1849⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6777 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4116,(R Z7593 u28 28),(R Z540 u76 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4935,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u71 Z2018 71),(R Z5729 u45 45),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3107,(R Z6881 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z713 7),Z4346,Z7799,(R u7 Z713 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5210,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2251,(R u61 Z6115 61),Z2251,Z2251⟩,⟨Z3449,Z7016,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z163,Z3719,Z7207,Z163⟩,⟨Z909,Z4662,Z909,Z909⟩,⟨Z1754,(R Z5384 u107 107),Z1754,Z1754⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R u61 Z6695 61) u116 116),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4008 u76 76),Z7416,(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z4832 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1903 117),(R Z5620 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u127 (R u117 Z2853 117) 127),(R Z6808 u28 28),(R u127 (R u117 Z2853 117) 127),(R u127 (R u117 Z2853 117) 127)⟩⟩,⟨⟨(R Z570 u28 28),Z4231,Z7668,(R Z570 u28 28)⟩,⟨(R Z1336 u122 122),Z4979,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2055,(R Z5796 u107 107),Z2055,Z2055⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6906,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4438 u45 45),Z7829,(R u71 Z749 71)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5247,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2336,(R u61 Z6247 61),Z2336,Z2336⟩,⟨Z3505,Z7049,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,Z7100,(R u65 Z22 65)⟩,⟨Z799,Z4490,Z799,Z799⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5289 u45 45),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2427 u45 45) u63 63),(R u61 Z6383 61),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩⟩,⟨⟨Z269,Z3818,(R Z7251 u28 28),Z269⟩,⟨(R u84 Z1010 84),Z4723,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1816 u107 107),Z5432,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2661 u116 116),Z6737,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4044 u76 76),Z7470,(R u65 Z428 65)⟩,⟨Z1182,(R (R Z4869 u76 76) u107 107),Z1182,Z1182⟩,⟨Z1957,Z5657,Z1957,Z1957⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6843 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z657,(R Z4283 u45 45),(R Z7741 u28 28),Z657⟩,⟨Z1390,(R Z5023 u107 107),Z1390,Z1390⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5841,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3357,Z6941,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7153,(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z4598 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z5320,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),(R u61 Z6499 61),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3864,Z7277,(R u71 Z318 71)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R Z4771 u76 76),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1832,(R Z5482 u45 45),Z1832,Z1832⟩,⟨(R u117 Z2748 117),Z6756,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u106 Z486 106),Z4094,(R Z7520 u116 116),(R u106 Z486 106)⟩,⟨(R u84 Z1221 84),(R Z4895 u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1987 7),Z5693,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6866,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z690,Z4318,(R Z7763 u28 28),Z690⟩,⟨(R u93 Z1478 93),Z5049,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2196,(R u61 Z6043 61),Z2196,Z2196⟩,⟨Z3425,Z6988,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z7189,Z88⟩,⟨(R u84 Z891 84),(R Z4630 u45 45),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1731,Z5356,Z1731,Z1731⟩,⟨(R u121 Z2535 121),(R u61 Z6583 61),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3982 u76 76),Z7337,(R u7 Z335 7)⟩,⟨Z1110,(R Z4793 u76 76),Z1110,Z1110⟩,⟨Z1859,Z5595,Z1859,Z1859⟩,⟨(R u126 Z2809 126),Z6784,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4202,Z7607,(R Z545 u107 107)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4941,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u71 Z2023 71),Z5736,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6888,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4352,(R Z7810 u116 116),(R u7 Z720 7)⟩,⟨(R u126 Z1539 126),Z5216,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2261,(R u61 Z6175 61),Z2261,Z2261⟩,⟨Z3456,(R Z7025 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3756,(R Z7213 u116 116),(R u84 Z183 84)⟩,⟨Z935,Z4675,Z935,Z935⟩,⟨(R u106 Z1758 106),(R Z5390 u45 45),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6714,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4020 u45 45) u76 76),Z7427,(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z4838 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1914 117),(R Z5626 u45 45),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u127 Z2859 127),Z6813,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z620 u29 29),Z4246,(R Z7683 u116 116),(R Z620 u29 29)⟩,⟨Z1341,Z4985,Z1341,Z1341⟩,⟨Z2064,(R Z5802 u107 107),Z2064,Z2064⟩,⟨Z3319,Z6911,Z3319,Z3319⟩⟩,⟨⟨Z764,Z4447,(R Z7844 u116 116),Z764⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5253,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2346 u125 125),(R u61 Z6271 61),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,Z7055,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,Z7069,(R u1 Z7 1)⟩,⟨Z774,Z4463,Z774,Z774⟩,⟨(R u93 Z1591 93),Z5265,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R u61 Z6307 61),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,Z7222,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),Z4686,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1773,Z5397,Z1773,Z1773⟩,⟨Z2613,(R Z6721 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z387,(R Z4026 u76 76),(R Z7447 u28 28),Z387⟩,⟨(R u7 Z1149 7),(R Z4844 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R u127 (R u117 Z2866 117) 127),Z6825,(R u127 (R u117 Z2866 117) 127),(R u127 (R u117 Z2866 117) 127)⟩⟩,⟨⟨Z629,Z4263,Z7708,Z629⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z4995,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2072,(R Z5817 u45 45),Z2072,Z2072⟩,⟨Z3325,Z6919,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7131 u28 28),(R u65 Z28 65)⟩,⟨(R Z807 u76 76),Z4503,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1638,Z5296,Z1638,Z1638⟩,⟨(R u127 Z2437 127),(R u61 Z6431 61),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z291,Z3828,Z7258,Z291⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4739 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1821,Z5440,Z1821,Z1821⟩,⟨Z2668,Z6743,Z2668,Z2668⟩⟩,⟨⟨Z443,Z4062,(R Z7484 u116 116),Z443⟩,⟨Z1198,(R (R Z4876 u45 45) u76 76),Z1198,Z1198⟩,⟨Z1965,(R Z5677 u107 107),Z1965,Z1965⟩,⟨(R (R Z2925 u116 116) u128 128),Z6852,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4288,(R Z7749 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),(R Z5031 u45 45),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u106 Z2164 106),Z5855,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3376,Z6964,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R Z7161 u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z4604 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z5341,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,(R u61 Z6531 61),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z324 71),(R Z3895 u76 76),(R Z7285 u116 116),(R u71 Z324 71)⟩,⟨Z1082,(R Z4777 u76 76),Z1082,Z1082⟩,⟨Z1837,Z5494,Z1837,Z1837⟩,⟨(R u117 Z2761 117),Z6761,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z500,Z4102,Z7548,Z500⟩,⟨(R u84 Z1227 84),Z4925,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1996 7),Z5705,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6872 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z700,Z4328,Z7777,Z700⟩,⟨(R u93 Z1487 93),(R Z5199 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2213 u41 41) u59 59),(R u61 Z6071 61),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3434,(R Z6996 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3677,Z7197,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R Z4642 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1744,(R Z5365 u45 45),Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R (R u61 Z6647 61) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3990 u76 76),Z7377,(R u7 Z340 7)⟩,⟨Z1121,(R Z4806 u76 76),Z1121,Z1121⟩,⟨(R Z1868 u116 116),Z5602,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2818 126),Z6790,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z553,Z4212,(R Z7625 u116 116),Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4949,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2044,Z5745,Z2044,Z2044⟩,⟨(R u127 Z3254 127),Z6895,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4364,Z7819,(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),(R Z5238 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2285,(R u61 (R Z6195 u28 28) 61),Z2285,Z2285⟩,⟨Z3472,Z7040,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7073,(R u1 Z15 1)⟩,⟨Z778,(R Z4480 u107 107),Z778,Z778⟩,⟨(R u127 Z1597 127),(R Z5279 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R u61 Z6335 61),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,Z7226,(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z4698,Z969,Z969⟩,⟨Z1791,Z5403,Z1791,Z1791⟩,⟨Z2632,Z6726,Z2632,Z2632⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z4032 u76 76),(R (R Z7451 u28 28) u116 116),(R (R Z410 u25 25) u41 41)⟩,⟨(R u71 Z1165 71),(R (R Z4851 u45 45) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5640,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2884,Z6834,Z2884,Z2884⟩⟩,⟨⟨(R u93 Z637 93),Z4270,(R Z7721 u116 116),(R u93 Z637 93)⟩,⟨Z1373,(R Z5004 u45 45),Z1373,Z1373⟩,⟨Z2076,(R Z5825 u45 45),Z2076,Z2076⟩,⟨Z3335,Z6925,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z7138,(R u65 Z32 65)⟩,⟨Z811,Z4531,Z811,Z811⟩,⟨Z1646,Z5304,Z1646,Z1646⟩,⟨Z2454,(R u61 (R Z6455 u28 28) 61),Z2454,Z2454⟩⟩,⟨⟨Z295,Z3854,Z7267,Z295⟩,⟨(R Z1044 u29 29),(R Z4744 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1825,Z5452,Z1825,Z1825⟩,⟨Z2674,Z6749,Z2674,Z2674⟩⟩,⟨⟨(R Z462 u42 42),Z4078,Z7505,(R Z462 u42 42)⟩,⟨(R u84 Z1209 84),(R Z4883 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1974,(R Z5682 u45 45),Z1974,Z1974⟩,⟨(R (R Z2930 u116 116) u128 128),Z6859,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z681,Z4295,(R Z7753 u28 28),Z681⟩,⟨(R u84 Z1431 84),Z5037,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u106 Z2177 106),(R u61 Z5963 61),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3386,Z6973,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R Z7170 u116 116),(R u65 Z66 65)⟩,⟨Z871,(R Z4616 u107 107),Z871,Z871⟩,⟨(R u65 Z1703 65),Z5346,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,(R u61 (R Z6547 u28 28) 61),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z328 71),Z3923,(R Z7292 u116 116),(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4782 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1845,Z5506,Z1845,Z1845⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6769 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z514,Z4112,Z7581,Z514⟩,⟨(R u121 (R u93 Z1268 93) 121),Z4931,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u71 Z2012 71),(R Z5723 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6878,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z704,(R Z4339 u45 45),(R Z7789 u116 116),Z704⟩,⟨(R (R u93 Z1497 93) u125 125),Z5203,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2248,(R u61 Z6091 61),Z2248,Z2248⟩,⟨Z3443,Z7009,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z7201,Z141⟩,⟨(R u84 Z905 84),Z4651,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1751,Z5371,Z1751,Z1751⟩,⟨Z2560,(R (R u61 Z6683 61) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z344 7),(R Z4002 u76 76),Z7404,(R u7 Z344 7)⟩,⟨Z1126,(R (R Z4829 u76 76) u107 107),Z1126,Z1126⟩,⟨(R Z1893 u45 45),(R (R Z5617 u45 45) u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2848 u53 53),Z6799,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z561,(R Z4223 u45 45),(R Z7641 u116 116),Z561⟩,⟨Z1326,Z4959,Z1326,Z1326⟩,⟨Z2050,(R (R Z5791 u45 45) u107 107),Z2050,Z2050⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6902,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4428,(R Z7825 u116 116),(R u71 Z745 71)⟩,⟨(R Z1574 u29 29),Z5242,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2330,(R u61 Z6219 61),Z2330,Z2330⟩,⟨Z3500,Z7046,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z7078,(R u65 Z19 65)⟩,⟨Z788,(R Z4484 u45 45),Z788,Z788⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5285 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2408,(R u61 (R Z6363 u28 28) 61),Z2408,Z2408⟩⟩,⟨⟨Z262,Z3784,(R Z7246 u116 116),Z262⟩,⟨(R u84 Z1004 84),Z4703,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1813 u107 107),Z5410,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2656,Z6732,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z422 65),(R Z4040 u76 76),(R Z7466 u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z4856 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1952,Z5650,Z1952,Z1952⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6840 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z652,(R Z4280 u107 107),(R Z7736 u28 28),Z652⟩,⟨Z1378,Z5010,Z1378,Z1378⟩,⟨Z2080,(R Z5835 u45 45),Z2080,Z2080⟩,⟨Z3352,(R Z6936 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7147,(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R Z4590 u45 45) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1656 u128 128),Z5315,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R u61 Z6487 61) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3861,Z7274,(R u7 Z306 7)⟩,⟨(R u117 Z1056 117),(R Z4749 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1829,(R (R Z5473 u45 45) u107 107),Z1829,Z1829⟩,⟨Z2683,Z6753,Z2683,Z2683⟩⟩,⟨⟨Z483,(R Z4091 u45 45),(R Z7510 u116 116),Z483⟩,⟨Z1217,(R Z4889 u76 76),Z1217,Z1217⟩,⟨(R u7 Z1981 7),Z5688,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6863,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z686,Z4306,(R Z7759 u28 28),Z686⟩,⟨(R Z1443 u76 76),Z5044,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R u61 Z6023 61) u116 116),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3413,Z6978,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,Z7181,(R u65 Z70 65)⟩,⟨Z884,(R Z4625 u45 45),Z884,Z884⟩,⟨Z1715,Z5352,Z1715,Z1715⟩,⟨(R Z2504 u128 128),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3967,Z7313,(R u71 Z332 71)⟩,⟨Z1107,(R (R Z4790 u76 76) u107 107),Z1107,Z1107⟩,⟨Z1853,Z5591,Z1853,Z1853⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6780,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4191,(R Z7594 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u121 Z1276 121),Z4937,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),(R Z5730 u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6883 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4347,Z7800,(R u7 Z714 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5211,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2252,(R u61 (R Z6131 u28 28) 61),Z2252,Z2252⟩,⟨Z3452,Z7017,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3722,Z7208,(R Z164 u20 20)⟩,⟨Z915,Z4666,Z915,Z915⟩,⟨(R u106 Z1755 106),(R Z5385 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R u61 Z6699 61),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4014 u76 76) u107 107),Z7418,(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z4833 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1905 117),(R Z5622 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2854 117),Z6810,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z571 u28 28),Z4234,Z7669,(R Z571 u28 28)⟩,⟨(R Z1337 u122 122),(R Z4982 u107 107),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2059,(R Z5797 u107 107),Z2059,Z2059⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6907 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4439 u45 45),(R Z7830 u116 116),(R u71 Z751 71)⟩,⟨(R u93 Z1580 93),(R Z5249 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2342 u125 125),(R u61 Z6251 61),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,Z7050,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R Z7105 u116 116),(R u65 Z23 65)⟩,⟨Z800,Z4491,Z800,Z800⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5290 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R u61 Z6399 61),Z2429,Z2429⟩⟩,⟨⟨Z270,Z3823,(R Z7252 u28 28),Z270⟩,⟨(R u84 Z1013 84),Z4724,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1817 u107 107),(R Z5434 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2662 u116 116),(R Z6738 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4055,(R Z7472 u116 116),(R u65 Z430 65)⟩,⟨Z1184,(R (R Z4870 u76 76) u107 107),Z1184,Z1184⟩,⟨Z1959,Z5661,Z1959,Z1959⟩,⟨Z2907,(R Z6844 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z663,(R Z4284 u45 45),(R Z7742 u28 28),Z663⟩,⟨Z1391,(R Z5026 u107 107),Z1391,Z1391⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5844,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3359,(R Z6944 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7154,(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4599 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5321,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R u61 Z6507 61),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3866,Z7278,(R u71 Z319 71)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z4772 u76 76),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1833,(R Z5483 u45 45),Z1833,Z1833⟩,⟨(R u117 Z2749 117),Z6757,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z487 u76 76),Z4095,(R Z7524 u28 28),(R Z487 u76 76)⟩,⟨Z1222,(R Z4896 u76 76),Z1222,Z1222⟩,⟨(R u7 Z1990 7),Z5695,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6867 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z691,Z4320,(R (R Z7764 u28 28) u116 116),Z691⟩,⟨(R u93 Z1479 93),Z5054,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2198,(R u61 Z6047 61),Z2198,Z2198⟩,⟨Z3427,(R Z6990 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,Z7191,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),(R Z4631 u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1734 u42 42),Z5357,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R u61 Z6595 61) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z3983 u76 76),(R Z7355 u28 28),(R u7 Z336 7)⟩,⟨Z1113,(R Z4794 u76 76),Z1113,Z1113⟩,⟨Z1862,Z5596,Z1862,Z1862⟩,⟨(R u126 Z2812 126),Z6785,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z547,Z4203,Z7608,Z547⟩,⟨Z1288,(R Z4944 u45 45),Z1288,Z1288⟩,⟨Z2030,Z5738,Z2030,Z2030⟩,⟨(R u126 Z3207 126),Z6889,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4358,Z7812,(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),Z5219,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2262,(R u61 Z6179 61),Z2262,Z2262⟩,⟨Z3458,(R Z7032 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3757,Z7216,(R u84 Z186 84)⟩,⟨(R Z938 u20 20),Z4676,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1761,(R Z5391 u45 45),Z1761,Z1761⟩,⟨(R (R Z2608 u116 116) u122 122),Z6716,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4021 u76 76),Z7437,(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R Z4840 u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1919,(R Z5627 u45 45),Z1919,Z1919⟩,⟨(R u127 Z2860 127),Z6814,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z621 u45 45),Z4247,(R Z7690 u28 28),(R Z621 u45 45)⟩,⟨Z1358,Z4986,Z1358,Z1358⟩,⟨Z2067,(R Z5804 u107 107),Z2067,Z2067⟩,⟨Z3320,Z6912,Z3320,Z3320⟩⟩,⟨⟨Z765,Z4450,(R Z7846 u116 116),Z765⟩,⟨(R u127 Z1586 127),Z5256,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2377 126),(R u61 Z6275 61),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3522,Z7056,Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36201 ok36201)
