import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 738678309751390228) (lf 90117)) (node (lf 99517413499013) (lf 1116991671687872540) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843529) (lf 1116992771602710582) (lf 15503843529) (lf 15503843529)) (node (lf 9003056068993060733092) (lf 1103512759985618956) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 80999653353768227677749252) (lf 126450682527751) (lf 909831588668850202) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1035951066443415580) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 981890280339488832) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131407076245678) (lf 138002669240400) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29138736029701) (lf 15435874315) (lf 999895880608448560) (lf 29138736029701)) (node (lf 1396180759362289702) (lf 7084369478396991160372) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 121510330671253) (lf 126457528238156) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 1130534360165761072) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590957989897410068490) (lf 7379562404179991855128) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 123157382692916) (lf 21475369008) (lf 21475369008)) (node (lf 53332690034775) (lf 123153758896224) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 104462732165128) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3342697) (lf 855780696156143636) (lf 1335443)) (node (lf 1035927981531652258) (lf 954865381221548060) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333810761) (lf 9150503897146556252218) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911075) (lf 137999447932950) (lf 16040911075) (lf 16040911075))) (node (node (lf 647215) (lf 837768496066019380) (lf 12751994968) (lf 647215)) (node (lf 16040468655) (lf 810742498040643628) (lf 16040468655) (lf 16040468655)) (node (lf 1958095) (lf 7896161336625625464904) (lf 1958095) (lf 1958095)) (node (lf 2056403) (lf 1130514568150859812) (lf 2056403) (lf 2056403))) (node (node (lf 954846693886673028) (lf 954846689523630104) (lf 1044942872669519940) (lf 954846693886673028)) (node (lf 12953510041) (lf 102266661453876) (lf 12953510041) (lf 12953510041)) (node (lf 53332287348821) (lf 8486511196778003169364) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 134703328460868) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 7896125281440327368728) (lf 6375596055) (lf 6375596055)) (node (lf 17248559265) (lf 8264979114614571089974) (lf 17248559265) (lf 17248559265)) (node (lf 1008928926708973774) (lf 16644030584) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309873) (lf 5682263784414951669772) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 104464343285782) (lf 10000343173)) (node (lf 1400875) (lf 1116998268757737500) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 9150611983537613340730) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835915977) (lf 1130531059885998102) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957261) (lf 954865384912748602) (lf 909831589339938852) (lf 5435957261)) (node (lf 11879686289) (lf 112161729380396) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322191048) (lf 9150566955237920948296) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800663) (lf 1103496269055787046) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 94568200896536) (lf 118209782145171) (lf 118209782145171)) (node (lf 172627285393450) (lf 8265042163909842763828) (lf 172627285393450) (lf 172627285393450)) (node (lf 66526963769417) (lf 119861129461846) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 134706147213400) (lf 3244301) (lf 3244301))) (node (node (lf 1008894837821472912) (lf 963853890255241240) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 900819988146356278) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1130500272620437512) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 855768600991186956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 774702708119928856) (lf 909809594007109654) (lf 9740205143286557491204)) (node (lf 26941055131661) (lf 1026937269984591900) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996997) (lf 918839884214009920) (lf 5167996997) (lf 5167996997)) (node (lf 876645) (lf 1130531060154433562) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 13691347020) (lf 909831589742592042) (lf 1543675923)) (node (lf 12550824099) (lf 981879283881033772) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 8265096220299510841420) (lf 14698602707) (lf 14698602707)) (node (lf 17249018103) (lf 1130525563669954602) (lf 17249018103) (lf 17249018103))) (node (node (lf 10268893333) (lf 810731504266543128) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 8486457135990288580660) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 125358956118106) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 675614716802023432) (lf 3326231) (lf 3326231))) (node (node (lf 15235080355) (lf 126454038577176) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 117659958689846) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 1130488178260787212) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 7453367388276404027404) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286727) (lf 3342687) (lf 909815095591780372) (lf 286727)) (node (lf 1368103) (lf 918834384642424860) (lf 1368103) (lf 1368103)) (node (lf 117661570236610) (lf 105565599039546) (lf 117661570236610) (lf 117661570236610)) (node (lf 61029942616163) (lf 1103472078591655956) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 112711552835717) (lf 136348770959388) (lf 909817295420342308) (lf 112711552835717)) (node (lf 846771849111306380) (lf 1035953265466703900) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747535) (lf 9150593972437638709312) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 138003608764510) (lf 679987) (lf 679987))) (node (node (lf 46732801122309) (lf 1138794) (lf 936859785918808138) (lf 46732801122309)) (node (lf 12282388631) (lf 8264961099116549947444) (lf 12282388631) (lf 12282388631)) (node (lf 9003002017000365523092) (lf 112158642618444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 138002669486160) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590588432522) (lf 8486367048604578218008) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 21475369008) (lf 125356405981236) (lf 21475369008) (lf 21475369008)) (node (lf 69825498701855) (lf 126459138850916) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 882780299661443080) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3309935) (lf 104463537471508) (lf 1089541)) (node (lf 11879637129) (lf 12482723868) (lf 11879637129) (lf 11879637129)) (node (lf 12101532535098593320968) (lf 116560715481146) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16577781927) (lf 1130494776001740822) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433745) (lf 98965375500340) (lf 107762877661252) (lf 1433745)) (node (lf 12819226791) (lf 837764095804915756) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 116561655005256) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 1130531060825522212) (lf 1728691) (lf 1728691))) (node (node (lf 954862087250813060) (lf 1026904284635299864) (lf 1071967769371279434) (lf 954862087250813060)) (node (lf 16711606425) (lf 7527136372163099492404) (lf 16711606425) (lf 16711606425)) (node (lf 53332287348809) (lf 1026937270387376212) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 134703731114058) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 9150503878454858579992) (lf 14966595743) (lf 14966595743)) (node (lf 5570650179) (lf 9150422830154240180278) (lf 5570650179) (lf 5570650179)) (node (lf 1008928926440472734) (lf 1130485978969063432) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473717) (lf 6272559594774731063308) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 7453223278585886048278) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 1008916274136809500) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 1116994970223198266) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712016101) (lf 1130493676758532122) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731940489) (lf 1026922978950807610) (lf 8560199067492894195748) (lf 9731940489)) (node (lf 3691421747) (lf 8265096202707324796972) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 123158724870216) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 1130531060959739942) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870386017198226) (lf 6862999526919656341528) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105016045559987) (lf 900818889976905780) (lf 105016045559987) (lf 105016045559987)) (node (lf 103971162662587912732344344) (lf 123159664394326) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211535) (lf 1130534363252768862) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453030032) (lf 8265123213309972791320) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55530505183301) (lf 8265060179407863906358) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564941984) (lf 1103492968507588616) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506497) (lf 909815095054909452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900803498022609028) (lf 954846693215076376) (lf 738678310154043418) (lf 900803498022609028)) (node (lf 3020251149) (lf 1117009263874179100) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082885) (lf 8412670166292385923136) (lf 114912724082885) (lf 114912724082885)) (node (lf 827437) (lf 134701315784742) (lf 827437) (lf 827437))) (node (node (lf 10403094675) (lf 14362001419) (lf 909820589123387434) (lf 10403094675)) (node (lf 29140480991253) (lf 9150593961442522431532) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569875) (lf 8265105227498765598796) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 138001461411888) (lf 2056411) (lf 2056411))) (node (node (lf 88520954912905) (lf 8486322012608304431128) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691405487) (lf 8265105214304626065460) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956933029675162) (lf 14630600794) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 909815094786473992) (lf 3162395) (lf 3162395))) (node (node (lf 1351717) (lf 11543085084) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 981884782781349942) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264581) (lf 1103473177566429196) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391829) (lf 999876089399148556) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1071944682177413140) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1026920777309929500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126458200178882) (lf 8265042167208377647162) (lf 126458200178882) (lf 126458200178882)) (node (lf 108203214782563847118798886) (lf 134702926299156) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891648401546) (lf 954857688331354156) (lf 936839992696242214) (lf 918828891648401546)) (node (lf 3288719399) (lf 15435874332) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 126456722931776) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 1103473179177041956) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190675) (lf 1032203) (lf 1071967774740168778) (lf 99516071190675)) (node (lf 12282290327) (lf 819754096684089396) (lf 12282290327) (lf 12282290327)) (node (lf 12618104422856315822162) (lf 8412679184486756958292) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3162371) (lf 138003609010270) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 7896107267041817853976) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575601) (lf 136351522422836) (lf 12953575601) (lf 12953575601)) (node (lf 105784551419033653416149022) (lf 136354743648356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 909801897425715208) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 7674755343157132083220) (lf 4630585349)) (node (lf 1450149) (lf 918839882200645660) (lf 1450149) (lf 1450149)) (node (lf 15638077641) (lf 8265123232001670463546) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498697) (lf 134702926315542) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695883) (lf 1116991672963498036) (lf 114359947427920) (lf 1695883)) (node (lf 11215908654132681342992) (lf 7527172396562072010796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632368042000) (lf 8265105225299742343240) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007253) (lf 1130496976098770982) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 1116976278524887064) (lf 8560289163674697580624) (lf 84022336846697872777953286)) (node (lf 2039989) (lf 864790091615698996) (lf 2039989) (lf 2039989)) (node (lf 48934106505241) (lf 126458065109076) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 1130534361910591562) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 8412670144302153367576) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 7896071254737473241142) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 137999447818248) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 7453151215494289850380) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 7453250300183650320406) (lf 13221798021)) (node (lf 102815948431523) (lf 981896874993221660) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 7527172407557188288576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960547) (lf 138001461231642) (lf 7449960547) (lf 7449960547))) (node (node (lf 10805715081) (lf 1116994971498381370) (lf 909831589474156582) (lf 10805715081)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 125357748158536) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 1130500274902138922) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 7822230218754297856024) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 918833287144243252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909840411) (lf 126458199326806) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7453115184498247565320) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 8412724187497681911832) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 8043735279319965663286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 137997836812296) (lf 6913040483) (lf 6913040483)) (node (lf 3490115) (lf 7453223273088327909388) (lf 3490115) (lf 3490115)))) (node (node (node (lf 352267) (lf 94567328481308) (lf 909815095994433562) (lf 352267)) (node (lf 3020201997) (lf 14362001436) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301381) (lf 954868682575216704) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324303) (lf 134701986873392) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 14630469643) (lf 999892582073565226) (lf 12013723795)) (node (lf 169328347742228) (lf 1026915281496997932) (lf 169328347742228) (lf 169328347742228)) (node (lf 48933972254741) (lf 1008918473831350348) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 1103496269726875696) (lf 2056381) (lf 2056381))) (node (node (lf 720660063086346376) (lf 7379535382582227583000) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911309471) (lf 8265123228703135580212) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305051) (lf 8486529217773582450784) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 7453223270889304653832) (lf 3391773) (lf 3391773))) (node (node (lf 11611185315) (lf 900818886352863260) (lf 11611185315) (lf 11611185315)) (node (lf 7822338331541218279556) (lf 1026920777712959542) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1130500272888872972) (lf 6778560549) (lf 6778560549)) (node (lf 3359063) (lf 855766402504769556) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 747678907909849108) (lf 1597573)) (node (lf 15503515811) (lf 100064014286876) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 900822188511789114) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1103509461987557396) (lf 16040927463) (lf 16040927463))) (node (node (lf 647185) (lf 1026915282369413164) (lf 909823892490108976) (lf 647185)) (node (lf 7449468967) (lf 16643981340) (lf 7449468967) (lf 7449468967)) (node (lf 1695947) (lf 1116998269160849472) (lf 1695947) (lf 1695947)) (node (lf 2023651) (lf 1103478676735262756) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235077) (lf 819738698689249304) (lf 936856480538820676) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 7822257255745224917044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134423) (lf 119860995244116) (lf 14430134423) (lf 14430134423)) (node (lf 3227907) (lf 138004682752110) (lf 3227907) (lf 3227907))) (node (node (lf 156132597465100) (lf 109961363914776) (lf 156132597465100) (lf 156132597465100)) (node (lf 141300197744817) (lf 7379535399074901999670) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162959) (lf 136354877866086) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178801) (lf 8560226073697495678984) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3539315) (lf 1044916484390453268) (lf 2483200005)) (node (lf 1450121) (lf 1008911876090232860) (lf 1450121) (lf 1450121)) (node (lf 114912455598217) (lf 123157785346106) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598311496) (lf 1103496267982045206) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 927837191354318986) (lf 1116992772475125814) (lf 7453232293481722200100) (lf 927837191354318986)) (node (lf 11879702701) (lf 9150485875051465343020) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 9150548940839411433544) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 138001461329958) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615582834835) (lf 7895981166252251250712) (lf 100615582834835) (lf 100615582834835)) (node (lf 2039961) (lf 7527172400960118521908) (lf 2039961) (lf 2039961)) (node (lf 53332287332377) (lf 14228111444) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 1103512764549021776) (lf 3293449) (lf 3293449))) (node (node (lf 123705863905425) (lf 9150539907251877609496) (lf 123705863905425) (lf 123705863905425)) (node (lf 1728707) (lf 9150449851752004452406) (lf 1728707) (lf 1728707)) (node (lf 123710025212065) (lf 1130494775062216712) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391803) (lf 8559955859918876213260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3506559) (lf 909831588400414742) (lf 1122313)) (node (lf 837764100167843978) (lf 112158642372636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 109964048269376) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 1130517866014703642) (lf 7181262891) (lf 7181262891))) (node (node (lf 14027071633) (lf 12885426187) (lf 8191264187117543702566) (lf 14027071633)) (node (lf 12148170899) (lf 8486466138791496826924) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1117002666804592712) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264484952) (lf 1103492970789290026) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1261056275853262868) (lf 8412526029114077249560) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9224227823600260169882) (lf 7896161325630509187124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558295504352788506) (lf 1117010363788755030) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 7453151213295266594824) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 9150593950447406153752) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 954863185017077814) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 1103512759717183496) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 855780695619272716) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1400971) (lf 116557561364508) (lf 855777398023864346) (lf 1400971)) (node (lf 95119232770189) (lf 14630469660) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769924) (lf 8412697187890150195264) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040902830) (lf 134703329050692) (lf 16040902830) (lf 16040902830))) (node (node (lf 7748434236364146507923) (lf 15033524320) (lf 7674755358550294872112) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 94566456573996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531270608053633044) (lf 125358016593996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 1130525564072607792) (lf 2007261) (lf 2007261))) (node (node (lf 32437673615379) (lf 8412553050711841521688) (lf 32437673615379) (lf 32437673615379)) (node (lf 864796144299262110) (lf 9150566944242804670516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305037) (lf 1026943868799320160) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 765686709349597192) (lf 3178789) (lf 3178789))) (node (node (lf 11611185285) (lf 1008905279020367900) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167501956) (lf 1035927978309894198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909316706469) (lf 1103496267310956556) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 6051225691885624573972) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 747685509006147604) (lf 155653)) (node (lf 125906229502117) (lf 98964502642716) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909065) (lf 7379562422871689527354) (lf 15503909065) (lf 15503909065)) (node (lf 1099004218327990436) (lf 1130534357749841932) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000833945388945089052676) (lf 7113768967) (lf 104463940124698) (lf 81000833945388945089052676)) (node (lf 846773498580123812) (lf 15033171996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 8412724209487914467392) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 16442982488) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 15436177510) (lf 1071953475720118320) (lf 46732801155093)) (node (lf 1396180759362289686) (lf 7527091336166825705524) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1098999269653364932) (lf 1035940072937799756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 210015244697710) (lf 134703329296452) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 120409073901723) (lf 7822284261949826400280) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475369008) (lf 9150593965840568942644) (lf 21475369008) (lf 21475369008)) (node (lf 53332690034767) (lf 136354475212896) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 1071961174046523400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3441003) (lf 7453277320681902964756) (lf 1597587)) (node (lf 11879637157) (lf 981886979388424220) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852041) (lf 8043735281518988918842) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007335) (lf 1103472078725873686) (lf 15504007335) (lf 15504007335))) (node (node (lf 81605370723245044590002182) (lf 864790093830291508) (lf 122058542678110) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 98967589650476) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8265096218100487585864) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1103496268921569316) (lf 2056371) (lf 2056371))) (node (node (lf 954862087250813074) (lf 963853888912588824) (lf 936859779073704010) (lf 954862087250813074)) (node (lf 16711688375) (lf 9150422829054728552500) (lf 16711688375) (lf 16711688375)) (node (lf 48934106603593) (lf 123159530176596) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 1103509465208782916) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 8265060162915189489688) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 8412553067204515938358) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8265145767599913156766) (lf 1103458883646619656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375413) (lf 720657313635139596) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 909815095725998102) (lf 11074084997)) (node (lf 58827831877675) (lf 105561572507676) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1026922978078392378) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016103) (lf 1130534358420930582) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 963872584167505978) (lf 104464611213348) (lf 3288473609)) (node (lf 12953460881) (lf 9150503889449974857772) (lf 12953460881) (lf 12953460881)) (node (lf 8265082710607389065360) (lf 981894678385999944) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800631) (lf 134701315194918) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782210711) (lf 9150359763266782461976) (lf 118209782210711) (lf 118209782210711)) (node (lf 172627285393434) (lf 8412616116499787612212) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332287234073) (lf 9150566962934502342742) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 138004682096728) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453079192) (lf 117657945423896) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734143692867) (lf 109963377180726) (lf 46734143692867) (lf 46734143692867)) (node (lf 141302345375905) (lf 134702926200840) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375425) (lf 7453178237092054122508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143287027277830) (lf 810731505138958360) (lf 936831191771381782) (lf 9740205143287027277830)) (node (lf 3288703019) (lf 1035944469373550620) (lf 3288703019) (lf 3288703019)) (node (lf 42336231399437) (lf 112163071557696) (lf 42336231399437) (lf 42336231399437)) (node (lf 876621) (lf 1130534358689366042) (lf 876621) (lf 876621))) (node (node (lf 1812111379) (lf 981901276328181844) (lf 104465013866538) (lf 1812111379)) (node (lf 12550824083) (lf 119858310889516) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 116561923440716) (lf 14430134467) (lf 14430134467)) (node (lf 16712130793) (lf 1103509463463952426) (lf 16712130793) (lf 16712130793))) (node (node (lf 88520954929289) (lf 7379517368183718068248) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685058221) (lf 116560312827956) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1026940570264436826) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 855768600722751496) (lf 3408153) (lf 3408153))) (node (node (lf 12013887651) (lf 10201415704) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 963870384271835190) (lf 117111478853765) (lf 117111478853765)) (node (lf 1035953273856082082) (lf 134700912967692) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 7674755338759085572108) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 936836693356052500) (lf 286731)) (node (lf 56628540203047) (lf 954863182198259740) (lf 56628540203047) (lf 56628540203047)) (node (lf 126457663258818) (lf 9150449853951027707962) (lf 126457663258818) (lf 126457663258818)) (node (lf 61029942616103) (lf 1103473178103300116) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774698310208405636) (lf 8455946247) (lf 936838893184614436) (lf 774698310208405636)) (node (lf 846773498580074636) (lf 125351439925276) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 1026926275271098432) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 134705744969832) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83417800140907063963435012) (lf 136348770959466) (lf 111063425810506) (lf 83417800140907063963435012)) (node (lf 12819292327) (lf 819754095341912116) (lf 12819292327) (lf 12819292327)) (node (lf 1098999269653250196) (lf 136353133035596) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249018049) (lf 16443228248) (lf 17249018049) (lf 17249018049))) (node (node (lf 981886983952621706) (lf 105563317338136) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953575613) (lf 1026919679543509044) (lf 12953575613) (lf 12953575613)) (node (lf 69825364451415) (lf 15301689444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 8191237149027105013768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3342703) (lf 999903580813770772) (lf 872488965)) (node (lf 15637815463) (lf 1116994970222805020) (lf 15637815463) (lf 15637815463)) (node (lf 14027399365) (lf 9150539925943575281722) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 1130496975025029142) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 12080021515) (lf 936859783905542218) (lf 1695889)) (node (lf 16040452263) (lf 7822284272944942678060) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 9150539933640156676168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 1103512761596231716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 1035911484024258584) (lf 8781650089261079969866) (lf 1237015)) (node (lf 1581237) (lf 7822284277342989189172) (lf 1581237) (lf 1581237)) (node (lf 66526963769431) (lf 125358553464916) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 1130525565817438282) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 7896161310237346398232) (lf 10671579287) (lf 10671579287)) (node (lf 6644392003) (lf 837769594705231926) (lf 6644392003) (lf 6644392003)) (node (lf 1004422578034032798) (lf 1103466580228128776) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506485) (lf 6493920523659648335884) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 738672808166719510) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1026930672914726940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 136351925076026) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241481) (lf 1130494776270176282) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805715085) (lf 102263910383674) (lf 7453250308979743342630) (lf 10805715085)) (node (lf 3959857203) (lf 8412670155297269645356) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 9150593976835685220424) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130775) (lf 1103512761730449446) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386419859607) (lf 7084360455804573614104) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105016045559979) (lf 8043699249423435006004) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048106303450790821912) (lf 9150593984532266614870) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244303) (lf 1103512766159634536) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 981868288764755992) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 8412634131997808754742) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564843680) (lf 1130514566271811592) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522881) (lf 936836692819181580) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 981868290979348504) (lf 765699907918315546) (lf 1138699)) (node (lf 26941055082509) (lf 116556688949276) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 954868681233039424) (lf 114912724082829) (lf 114912724082829)) (node (lf 630829) (lf 137999850668070) (lf 630829) (lf 630829))) (node (node (lf 12013707411) (lf 1117010364661170262) (lf 8191264189316566958122) (lf 12013707411)) (node (lf 169328347856932) (lf 1026915280154820652) (lf 169328347856932) (lf 169328347856932)) (node (lf 8043744303020015894674) (lf 117661435084876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056379) (lf 1103489672657010736) (lf 2056379) (lf 2056379))) (node (node (lf 10805780629) (lf 819738702179123224) (lf 10805780629) (lf 10805780629)) (node (lf 106115691405471) (lf 8412679166894570913844) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956933029609626) (lf 136354072559706) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 936836692550746120) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 819754091852234780) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 8412724203990356328502) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806309) (lf 1103475376589717516) (lf 6778806309) (lf 6778806309)) (node (lf 3424597) (lf 5682272796012252938260) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 7453223277486374420500) (lf 1138821)) (node (lf 10847144912193109417990) (lf 100062672109596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 8412616119798322495546) (lf 1646665) (lf 1646665)) (node (lf 13208400238713586335782) (lf 1103489670777962516) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 139275) (lf 963864887586111532) (lf 91270203244582) (lf 139275)) (node (lf 7449485359) (lf 126452293746716) (lf 7449485359) (lf 7449485359)) (node (lf 1712335) (lf 12885770304) (lf 1712335) (lf 1712335)) (node (lf 2007251) (lf 1130494776941264932) (lf 2007251) (lf 2007251))) (node (node (lf 117108257235091) (lf 1138814) (lf 114361960693840) (lf 117108257235091)) (node (lf 16577388695) (lf 7084387492795500675124) (lf 16577388695) (lf 16577388695)) (node (lf 103367511432038939215151126) (lf 117661971955796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 134705745215592) (lf 3187075) (lf 3187075))) (node (node (lf 1279038238836817932) (lf 8265042148516679974936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575585) (lf 12080627764) (lf 12953575585) (lf 12953575585)) (node (lf 105785658228184424395685918) (lf 15301853284) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260715) (lf 8191264170624869285896) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3424627) (lf 909808494495481876) (lf 1409392645)) (node (lf 1351817) (lf 954868679756480540) (lf 1351817) (lf 1351817)) (node (lf 14027399305) (lf 119859250413626) (lf 14027399305) (lf 14027399305)) (node (lf 66527500755017) (lf 138001461198870) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433759) (lf 837769595577647158) (lf 1044949473497514064) (lf 1433759)) (node (lf 1369129474381430828) (lf 7822320301741961707564) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912858317001) (lf 8412679177889687191624) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007221) (lf 1103478676869480486) (lf 2007221) (lf 2007221))) (node (node (lf 84023517438318590189256710) (lf 83571339657240) (lf 1044957166320730200) (lf 84023517438318590189256710)) (node (lf 1581209) (lf 105565196386356) (lf 1581209) (lf 1581209)) (node (lf 66526426882073) (lf 1035944470984310868) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 134704133767248) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 8486457120597125791768) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 8043645207327418089526) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818520) (lf 1103472077786349576) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424567) (lf 7674512144379207122956) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3383707) (lf 765694405930991638) (lf 73735)) (node (lf 6862972516324592599178) (lf 1008918473160097820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 7822320312737077985344) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960523) (lf 1103489671180615706) (lf 7449960523) (lf 7449960523))) (node (node (lf 11879456905) (lf 954868683447631936) (lf 7453367402570055188518) (lf 11879456905)) (node (lf 12282405043) (lf 954857687458938924) (lf 12282405043) (lf 12282405043)) (node (lf 5704933443) (lf 9150611991234194735176) (lf 5704933443) (lf 5704933443)) (node (lf 16577650871) (lf 134702926479402) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346069) (lf 7896017195049270280216) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029082) (lf 112162266251316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154224275530) (lf 14362165334) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 630578720528236552) (lf 3195157) (lf 3195157))) (node (node (lf 6644097059) (lf 8486511163792654336024) (lf 6644097059) (lf 6644097059)) (node (lf 117111478853827) (lf 8486457137089800208438) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 1130525561388253192) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 7453232280287582666764) (lf 3195205) (lf 3195205)))) (node (node (node (lf 614411) (lf 98965375057948) (lf 87971265708058) (lf 614411)) (node (lf 97318390292645) (lf 1117010363385823260) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 8412679173491640680512) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 138000521756720) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 14630871130) (lf 909831590145245232) (lf 14161207443)) (node (lf 12148170901) (lf 126455380754476) (lf 12148170901) (lf 12148170901)) (node (lf 1531272257522516036) (lf 123158993305676) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2105589) (lf 1130517867491098672) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 7527109335172172431384) (lf 1269787) (lf 1269787)) (node (lf 7084410014100092207262) (lf 8412697181293080428596) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832853205) (lf 1026943867457142880) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 738665111585325064) (lf 3440925) (lf 3440925))) (node (node (lf 15369281699) (lf 918833285130780700) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 125356540198966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134550210374361710628) (lf 138001461116940) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178841) (lf 7453160227091591118868) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 855777397621211156) (lf 1204363)) (node (lf 15503581351) (lf 864793387331960860) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745221) (lf 8412634134196832010298) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407277777063) (lf 1130531059751780372) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253963) (lf 94567328989228) (lf 96767761383472) (lf 253963)) (node (lf 11879702699) (lf 1032220) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 918844282260521032) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 1130500274499485732) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 837753097467166744) (lf 8191291225207982391364) (lf 117110136316053)) (node (lf 1499317) (lf 8043618184630142189620) (lf 1499317) (lf 1499317)) (node (lf 16577716439) (lf 9150566961834990714964) (lf 16577716439) (lf 16577716439)) (node (lf 3252619) (lf 1103492972534120516) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 9150485864056349065240) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 7527109351664846848054) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025162911) (lf 15436071014) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211569) (lf 999873890375893000) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 1071938082557329428) (lf 4630683653)) (node (lf 1908913) (lf 1026926274868150300) (lf 1908913) (lf 1908913)) (node (lf 128106595131529) (lf 9150593969139103825978) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835916005) (lf 134700241453078) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 864793392365174842) (lf 855777398694952996) (lf 1187857)) (node (lf 106114751783085) (lf 8265060173910305767468) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 963880279876485192) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147479) (lf 1103489671985922086) (lf 8121147479) (lf 8121147479))) (node (node (lf 118207768879251) (lf 8264916047727113371672) (lf 118207768879251) (lf 118207768879251)) (node (lf 1116998272919437464) (lf 7822320306140008218676) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 66526426865737) (lf 1117009264277127252) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 1130534362313244752) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454617) (lf 954846692342661144) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 864791192469504054) (lf 1859779) (lf 1859779)) (node (lf 141302345490641) (lf 1103475376321282056) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440955) (lf 8781316788803793485836) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 104463671689238) (lf 9739988966106397196292)) (node (lf 837765199679471754) (lf 963886874261880860) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921925) (lf 7822338327135587500096) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076801067) (lf 137999044771866) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14027202705) (lf 105562445430848) (lf 8560199068592405823526) (lf 14027202705)) (node (lf 12550856883) (lf 117659287601196) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 136352864600136) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 1130514568553513002) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261056275853246472) (lf 8486313005409049673752) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953559227) (lf 8043735278220454035508) (lf 12953559227) (lf 12953559227)) (node (lf 12765570287405265141786) (lf 8412724223781565628506) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 666607517547266056) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 1008889887871205400) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 8412679167994082541622) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 1130534357481406472) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 7453277316283856453644) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1663115) (lf 117657073008668) (lf 7453250302382673575962) (lf 1663115)) (node (lf 103915460059277) (lf 1117012562409111580) (lf 103915460059277) (lf 103915460059277)) (node (lf 936861435992506508) (lf 981890278997311552) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407076245678) (lf 134703731703882) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 909823887658270768) (lf 1220629)) (node (lf 1499191) (lf 136350985551916) (lf 1499191) (lf 1499191)) (node (lf 1531272257522401300) (lf 9150611993433217990732) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007229) (lf 1103509463866605616) (lf 2007229) (lf 2007229))) (node (node (lf 50031738740763) (lf 102264782405656) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144030826654) (lf 981883683269722164) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 126458870415456) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 855780695350837256) (lf 3195173) (lf 3195173))) (node (node (lf 15369347237) (lf 1026919677798285340) (lf 15369347237) (lf 15369347237)) (node (lf 14430052547) (lf 12214681654) (lf 14430052547) (lf 14430052547)) (node (lf 128108474179749) (lf 1130517865075179532) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 6272586620770541846548) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 765699907515662356) (lf 286725)) (node (lf 125905692565637) (lf 837769590141796380) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909059) (lf 7822284280641524072506) (lf 15503909059) (lf 15503909059)) (node (lf 1099005867796758692) (lf 1103464382010146836) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 81000834017446539126980612) (lf 9329000476) (lf 999903581216423962) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 1117015860944044060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 1008911876761583680) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 16845635672) (lf 974899) (lf 974899))) (node (node (lf 46731190509573) (lf 868359) (lf 909834889619652676) (lf 46731190509573)) (node (lf 11437512780695877238806) (lf 7822239241346715402292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364884) (lf 13691076684) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 210015244697694) (lf 138001864179780) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 120409073868947) (lf 8043645190834743672856) (lf 120409073868947) (lf 120409073868947)) (node (lf 2621505) (lf 8486529193584326639668) (lf 2621505) (lf 2621505)) (node (lf 69825498701915) (lf 15033417824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 7453367386077380771848) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3244399) (lf 792714904183635988) (lf 1597603)) (node (lf 1368229) (lf 1008908577555300380) (lf 1368229) (lf 1368229)) (node (lf 57729796874249) (lf 8265096210403906191418) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1130493676490096662) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187979) (lf 954862086377865268) (lf 127556100817000) (lf 1187979)) (node (lf 12819226795) (lf 810742499382820908) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 8412670170690432434248) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 134701180977188) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 981868287690506264) (lf 999910174259609674) (lf 7822230218758660702340)) (node (lf 1499289) (lf 837768495193604148) (lf 1499289) (lf 1499289)) (node (lf 66526426882133) (lf 9150593983432754987092) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 1103512763743715396) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 8412634115505134338072) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 837769593363054646) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973726) (lf 1103463281693196296) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391797) (lf 6051198665889813790732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 87970997272598) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 954873077803057180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 126456320278586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257865) (lf 134700913082394) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957257) (lf 981886982677020730) (lf 7674755351953225105444) (lf 5435957257)) (node (lf 864788446912544912) (lf 918828890439909420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 8412724213885960978504) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798647) (lf 1130525563401519142) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003801809042) (lf 774702707247513624) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 172627285327898) (lf 109963242962996) (lf 172627285327898) (lf 172627285327898)) (node (lf 66526963769369) (lf 8412724221582542372950) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 1103509466953613406) (lf 3326221) (lf 3326221))) (node (node (lf 1008911880453079184) (lf 9150548914451132366872) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412128323) (lf 900819989488533558) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153045214564942032) (lf 138001461084168) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408193) (lf 765699906978791436) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490069641) (lf 837753102903230488) (lf 999881586957287446) (lf 13490069641)) (node (lf 24741897609229) (lf 116555346771996) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996941) (lf 9150503900445091135552) (lf 5167996941) (lf 5167996941)) (node (lf 876589) (lf 134701181567012) (lf 876589) (lf 876589))) (node (node (lf 1812127763) (lf 14227767307) (lf 7453367404769078444074) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 1008900881645305900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 9150539935839179931724) (lf 14430134419) (lf 14430134419)) (node (lf 17249018089) (lf 1130534359763107882) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805780631) (lf 7527091320773662916632) (lf 10805780631) (lf 10805780631)) (node (lf 864795044787683500) (lf 9150539922645040398388) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 122610245001371) (lf 1035947768177016922) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 7453178234893030866952) (lf 3490073) (lf 3490073))) (node (node (lf 15235113123) (lf 136349643374616) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 119858981978166) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 137999447851020) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 909804096448970764) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 87970863054868) (lf 286739)) (node (lf 10846928735012479320070) (lf 981884780365135900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126458200129730) (lf 864793391492759610) (lf 126458200129730) (lf 126458200129730)) (node (lf 61029808365607) (lf 1103475377126588436) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918813498284261508) (lf 810742500255236140) (lf 90170691616804) (lf 918813498284261508)) (node (lf 1433647) (lf 15301640220) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 125357211287616) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 138004279853160) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 16643981323) (lf 999910180702109770) (lf 83418980732527781374738436)) (node (lf 12819292311) (lf 100067638165556) (lf 12819292311) (lf 12819292311)) (node (lf 1761367) (lf 13691240524) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 16845881432) (lf 17248821441) (lf 17248821441))) (node (node (lf 981886983751221386) (lf 7527172385566955733016) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691421873) (lf 126455917625396) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364451407) (lf 1117018059967381604) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 8560172030501967134728) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7453367392674450538516) (lf 1409359877)) (node (lf 1368201) (lf 102263037575196) (lf 1368201) (lf 1368201)) (node (lf 15638012101) (lf 954865384040333370) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 1103478675795738646) (lf 1908841) (lf 1908841))) (node (node (lf 1302667) (lf 12080734260) (lf 111061412544586) (lf 1302667)) (node (lf 16040583343) (lf 105564659515436) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 954873080621727816) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040053) (lf 1130534359360454692) (lf 2040053) (lf 2040053))) (node (node (lf 30238650343447) (lf 83569997479960) (lf 999913472794493008) (lf 30238650343447)) (node (lf 12953493657) (lf 8043645206227906461748) (lf 12953493657) (lf 12953493657)) (node (lf 53332287348761) (lf 9150611997831264501844) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 1103509465611436106) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 8043735262827291246616) (lf 12819095707) (lf 12819095707)) (node (lf 11880144581317376901187) (lf 7527136373262611120182) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 855765302456254476) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 7453232285785140805654) (lf 11074183301)) (node (lf 96218878664867) (lf 13422362652) (lf 96218878664867) (lf 96218878664867)) (node (lf 120410416455883) (lf 12483280954) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016073) (lf 1130496975293464602) (lf 16712016073) (lf 16712016073))) (node (node (lf 11879456909) (lf 12482723851) (lf 765703202024013862) (lf 11879456909)) (node (lf 3557187619) (lf 8486457131592242069548) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 1008916276150272072) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 1130534359494672422) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870386419851410) (lf 7379508360984463310872) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015911276715) (lf 8265060178308352278580) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 125358687682646) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 5460866824533992112136) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 918834386655871030) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430625952) (lf 1103496267042521096) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3547567) (lf 87970326183948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106507) (lf 10200743947) (lf 792721505682587674) (lf 106507)) (node (lf 3288703013) (lf 1008923970718318620) (lf 3288703013) (lf 3288703013)) (node (lf 121509793849541) (lf 116561118134336) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 134701584220202) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1008926172627337306) (lf 8560199070791429079082) (lf 14161191059)) (node (lf 169328347856916) (lf 125355869110316) (lf 169328347856916) (lf 169328347856916)) (node (lf 1744981) (lf 119860458373196) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 1103492971191943216) (lf 2105595) (lf 2105595))) (node (node (lf 10268876937) (lf 100065759117336) (lf 10268876937) (lf 10268876937)) (node (lf 106115691372719) (lf 117659824472116) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224362949183415074970) (lf 14630764634) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 87970057748488) (lf 3277083) (lf 3277083))) (node (node (lf 10773132750418740527108) (lf 837768490630152220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182341) (lf 1008906379203444790) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258149) (lf 1130496974353940492) (lf 7047258149) (lf 7047258149)) (node (lf 3490133) (lf 720658413683654676) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 738671708655091732) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 12214255644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 900822187169611834) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257891) (lf 1103492969312894996) (lf 15638257891) (lf 15638257891))) (node (node (lf 253969) (lf 981879286095626284) (lf 909820593955225642) (lf 253969)) (node (lf 3154468903) (lf 868380) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 136352327729216) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 1103475378200330276) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 136348771008632) (lf 122058542137432) (lf 117110136283283)) (node (lf 105015642841255) (lf 7379535397975390371892) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419557713788950) (lf 9150548947436481200212) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195139) (lf 138004280098920) (lf 3195139) (lf 3195139))) (node (node (lf 156132597514260) (lf 8412616101106624823320) (lf 156132597514260) (lf 156132597514260)) (node (lf 17248559295) (lf 1116991672091082804) (lf 17248559295) (lf 17248559295)) (node (lf 123710025195735) (lf 1117018060370149476) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 936823495189987336) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3473779) (lf 936830092259754004) (lf 2483134469)) (node (lf 1908901) (lf 963875879145439260) (lf 1908901) (lf 1908901)) (node (lf 15638012041) (lf 9150566947541339553850) (lf 15638012041) (lf 15638012041)) (node (lf 66527500738633) (lf 1103489670912180246) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 981884783653765174) (lf 127554087092312) (lf 1695903)) (node (lf 1369121227842879504) (lf 900814490588217388) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573325) (lf 963880278534307912) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 1130500274633703462) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 7379472332187444281368) (lf 1071978764487606360) (lf 84023517546404981246148614)) (node (lf 2040001) (lf 9150449850652492824628) (lf 2040001) (lf 2040001)) (node (lf 53332287332425) (lf 14227947604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 1130525566220091472) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 954846691000483864) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 864791191127326774) (lf 15235326147) (lf 15235326147)) (node (lf 193520556818512) (lf 1130493675550572552) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522871) (lf 666609716570521612) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3408255) (lf 7453277321781414592534) (lf 188423)) (node (lf 783720904639398026) (lf 13690830876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300426) (lf 8043681241621995257920) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960491) (lf 1130511268944838682) (lf 7449960491) (lf 7449960491))) (node (node (lf 14026940553) (lf 963875882702389312) (lf 7674755353052736733222) (lf 14026940553)) (node (lf 12550840499) (lf 8265105209906579554348) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 126457259802696) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 138001461362730) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48929945346057) (lf 8043591147639215128600) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150619963546) (lf 9150503893848021368884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558297154224275482) (lf 136353804124246) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277077) (lf 720657313366704136) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 1008889886529028120) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 954863183674900534) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181492323) (lf 1103509461182251016) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 855777397084340236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155211) (lf 100064886702108) (lf 7453223280784909303834) (lf 1155211)) (node (lf 97318390292621) (lf 1008926169741606940) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 963875880487796800) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503584176538181550126) (lf 16443228320) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013756563) (lf 1117012563684425818) (lf 104465416519728) (lf 12013756563)) (node (lf 99517816152213) (lf 11543593004) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522515988) (lf 1008918475173527628) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2105565) (lf 134701986283568) (lf 2105565) (lf 2105565))) (node (node (lf 32437673631771) (lf 7822257240352062128152) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144299327662) (lf 8486484157588052852788) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832853197) (lf 125359358771296) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 7453232278088559411208) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565667) (lf 954862082686615580) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 1026920779055136822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425541) (lf 1103489670241091596) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227993) (lf 675621313871790100) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 7453250299084138692628) (lf 1335435)) (node (lf 15503646887) (lf 900822184887795740) (lf 15503646887) (lf 15503646887)) (node (lf 48933166948361) (lf 918836585679126586) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 1103512760522489876) (lf 16577798375) (lf 16577798375))) (node (node (lf 385055) (lf 11543863340) (lf 111063426400330) (lf 385055)) (node (lf 11879702695) (lf 136347898544156) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 112163608428616) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 138001461313572) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283269) (lf 864774695634042904) (lf 8560226106682844512324) (lf 117110136283269)) (node (lf 16711606453) (lf 8264979113515059462196) (lf 16711606453) (lf 16711606453)) (node (lf 14967038103) (lf 981901275455766612) (lf 14967038103) (lf 14967038103)) (node (lf 3260675) (lf 1130514570298343492) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 900803496814116888) (lf 2080595991) (lf 2080595991)) (node (lf 12953559201) (lf 7822257256844736544822) (lf 12953559201) (lf 12953559201)) (node (lf 122610245099727) (lf 16643981418) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 1044909887320686600) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 855768601662275606) (lf 4630814725)) (node (lf 1908873) (lf 1035933474257109020) (lf 1908873) (lf 1908873)) (node (lf 1044949476249731208) (lf 1026922976736215098) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608659657) (lf 1130525562327777302) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1140957193) (lf 900822189384204346) (lf 7453250307880231714852) (lf 1140957193)) (node (lf 12953460911) (lf 8412634126500250615852) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556881) (lf 8265123239698251857992) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 1103492970520854566) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171548823) (lf 8486276976612030644248) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 7896107282434980642868) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 8412697199984778100822) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178765) (lf 134705073340504) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454609) (lf 8265105198911463276568) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 7527172402059630149686) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 1130496974085505032) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506491) (lf 7453160222693544607756) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760533807327459983364) (lf 105562444922887) (lf 999903580947988502) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 981901273039798300) (lf 1417261) (lf 1417261)) (node (lf 5436448843) (lf 8412634137495366893632) (lf 5436448843) (lf 5436448843)) (node (lf 61030076604459) (lf 1130525562596212762) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7674638256168252833928) (lf 13422911560) (lf 855780697632538666) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 9150548925446248644652) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 13422805064) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 1130517867088445482) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88520954929301) (lf 98966247473176) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685107381) (lf 8265096207105371308084) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350219) (lf 123159932829786) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 720658412878348296) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 8486466144289054965814) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 1103463281961631756) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 909831587729326092) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155085) (lf 119856096296988) (lf 7453277323980437848090) (lf 1155085)) (node (lf 97318390243469) (lf 119855223881756) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 119859653066816) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040706222) (lf 138002266587210) (lf 16040706222) (lf 16040706222))) (node (node (lf 29139004497941) (lf 15301640203) (lf 8191264192615101841456) (lf 29139004497941)) (node (lf 30239992635415) (lf 11543756844) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 1026932873683042380) (lf 121510330785989) (lf 121510330785989)) (node (lf 1810621) (lf 1130531061630828592) (lf 1810621) (lf 1810621))) (node (node (lf 85231410240267290920763402) (lf 9150422813661565763608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 8412724202890844700724) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008927827197329612) (lf 1035951068054077536) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227941) (lf 7453277314084833198088) (lf 3227941) (lf 3227941))) (node (node (lf 15369412773) (lf 1035926877187244060) (lf 15369412773) (lf 15369412773)) (node (lf 15503794371) (lf 136351656640566) (lf 15503794371) (lf 15503794371)) (node (lf 1099005867797004484) (lf 134699570364428) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3440987) (lf 6493947549655459119124) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 104464343269396) (lf 548869)) (node (lf 8412526040113556504708) (lf 864791188308672540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909071) (lf 8043645209526441345082) (lf 15503909071) (lf 15503909071)) (node (lf 1892455) (lf 134700913033236) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 229387) (lf 7674755346455666966554) (lf 112711552868493)) (node (lf 846773498580123788) (lf 123153758814236) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376005711) (lf 123158187999296) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 134705073881182) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 868363) (lf 107764890927172) (lf 46732801187861)) (node (lf 12819292339) (lf 8043600170231632674868) (lf 12819292339) (lf 12819292339)) (node (lf 1098995421161226388) (lf 1117004865827848268) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 210015244632158) (lf 138002266832970) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 837756402512576650) (lf 8412580072309605793816) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 21475369008) (lf 1026919678201331764) (lf 21475369008) (lf 21475369008)) (node (lf 69825498701911) (lf 1117015861346893920) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 7674728314962298044424) (lf 3260711) (lf 3260711)))) (node (node (node (lf 873787397950750852) (lf 3285391) (lf 909831588266197012) (lf 873787397950750852)) (node (lf 1450151) (lf 1026922976333217820) (lf 1450151) (lf 1450151)) (node (lf 57730333745161) (lf 8412670162993851039802) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 1103473178237517846) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302673) (lf 981883684142137396) (lf 909834887606386756) (lf 1302673)) (node (lf 16040452267) (lf 100067101294636) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 954873079279550536) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 1103509463061299236) (lf 1859763) (lf 1859763))) (node (node (lf 954862087049461892) (lf 1008889885857382424) (lf 1044946171204403274) (lf 954862087049461892)) (node (lf 2039991) (lf 7379562419573154644020) (lf 2039991) (lf 2039991)) (node (lf 48934106603545) (lf 1008922873220038740) (lf 48934106603545) (lf 48934106603545)) (node (lf 3416479) (lf 1130517869235929162) (lf 3416479) (lf 3416479))) (node (node (lf 12819112095) (lf 112160387203096) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 102266795671606) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 1103464381204840456) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424565) (lf 6124985642184786214924) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 1044923084547358742) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 963880277192015900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 12483117114) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899593) (lf 137999447965722) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219409) (lf 1008908580441292858) (lf 909817290588504100) (lf 5436219409)) (node (lf 1466419) (lf 7896161321232462676012) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 1008916274808094792) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986667575) (lf 1103509463195516966) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191877664914) (lf 6715425574329711493144) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1414162721943142426) (lf 9150485879449511854132) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426767385) (lf 1008923971389489238) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 1103512765488545886) (lf 3162383) (lf 3162383))) (node (node (lf 8265006124671624741008) (lf 963853891597418520) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 46734412161093) (lf 7822338321638029361206) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714698912) (lf 1103489669972656136) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440961) (lf 104464343203852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490135177) (lf 864774700667502616) (lf 1044917583902081046) (lf 13490135177)) (node (lf 3020251173) (lf 14227767324) (lf 3020251173) (lf 3020251173)) (node (lf 5436448781) (lf 8043735284817523802176) (lf 5436448781) (lf 5436448781)) (node (lf 827469) (lf 137999716450340) (lf 827469) (lf 827469))) (node (node (lf 10134659219) (lf 1117009265149542484) (lf 7674755355251759988778) (lf 10134659219)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 954875279644983372) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284712) (lf 134702926528560) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893321) (lf 8412535036313332006936) (lf 10268893321) (lf 10268893321)) (node (lf 106115691405495) (lf 954862085505450036) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956933029675210) (lf 126458467762266) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 104464343171080) (lf 3522841) (lf 3522841))) (node (node (lf 8338730055520019054755) (lf 10201579544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 9150566945342316298294) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258211) (lf 1103472078054785036) (lf 7047258211) (lf 7047258211)) (node (lf 3375445) (lf 8560199054298754662412) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 1044923084413141012) (lf 548899)) (node (lf 10847144907794593103878) (lf 1008906378532012060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126458200178888) (lf 8043681238323460374586) (lf 126458200178888) (lf 126458200178888)) (node (lf 13208400242012188368994) (lf 1103478675661520916) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 7527046280383705464964) (lf 819749699509993516) (lf 909818394931970086) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 125352782102556) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 9150611986836148224064) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 138004682506350) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840614172431630340) (lf 16644137080) (lf 1044946176975896650) (lf 83418980840614172431630340)) (node (lf 16577454263) (lf 9150404814656219037748) (lf 16577454263) (lf 16577454263)) (node (lf 52232775720983) (lf 8265105231896812109908) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303889002688) (lf 134705074126942) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8043618172539877081226) (lf 7822320290746845429784) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421857) (lf 12080463924) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364451359) (lf 125352782151780) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 7674755336560062316552) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 882786896731209748) (lf 2483101701)) (node (lf 1908903) (lf 900825483422728220) (lf 1908903) (lf 1908903)) (node (lf 13490495625) (lf 8412679170193105797178) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755045) (lf 1130500273559961622) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433739) (lf 1116991671687872519) (lf 1044946174962630730) (lf 1433739)) (node (lf 1450033) (lf 9150449846254446313516) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 8043744296414825070664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007269) (lf 1103475378334548006) (lf 2007269) (lf 2007269))) (node (node (lf 47832447000599) (lf 10200776728) (lf 1044949469739286608) (lf 47832447000599)) (node (lf 1482905) (lf 8265006135112823734324) (lf 1482905) (lf 1482905)) (node (lf 66526426882121) (lf 1026937271729553492) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 1130531063375659082) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 8265096191712208519192) (lf 14966579355) (lf 14966579355)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 53332690018385) (lf 134700912934920) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 7231790286609372577804) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 747680007421476886) (lf 13221666949)) (node (lf 102816082665643) (lf 109959619084316) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 1116994970625966138) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 1130500273828397082) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14026940557) (lf 12483387450) (lf 7453277330577507614758) (lf 14026940557)) (node (lf 3557187603) (lf 116559775957036) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 8486529204579442917448) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 1103478677137915946) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 7527082313574408159256) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 8412634130898297126964) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 1026938371241181270) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 720652915320127496) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 981868290106933272) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 112162400469046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 134699301928968) (lf 1859683) (lf 1859683)) (node (lf 3457347) (lf 855774098549407756) (lf 3457347) (lf 3457347)))) (node (node (node (lf 221195) (lf 1116976279800709144) (lf 104464343318554) (lf 221195)) (node (lf 3288702989) (lf 1026938369496236060) (lf 3288702989) (lf 3288702989)) (node (lf 112713566560397) (lf 9150539929242110165056) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 138000119103530) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 119856096428122) (lf 8781559999676346351658) (lf 10403111059)) (node (lf 1387137825643986964) (lf 9150611975841031946284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972369429) (lf 8412724216084984234060) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056413) (lf 1130514568956166192) (lf 2056413) (lf 2056413))) (node (node (lf 10805780617) (lf 7084387477402337886232) (lf 10805780617) (lf 10805780617)) (node (lf 105015911309487) (lf 9150548929844295155764) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956382669815962) (lf 1117012562812010586) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375389) (lf 1044923083607834632) (lf 3375389) (lf 3375389))) (node (node (lf 10773348923200854310916) (lf 864790088797028380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167502018) (lf 123157516910646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139018789) (lf 1103478675124649996) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539285) (lf 6272568606372032331796) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 7453232284685629177876) (lf 1335429)) (node (lf 12282290339) (lf 1116992771199516700) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874309) (lf 9150485882748046737466) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643239) (lf 134700107235348) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385041) (lf 1008900883859898412) (lf 93469226500138) (lf 385041)) (node (lf 7449468971) (lf 136347495776284) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 12885934144) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190661) (lf 810731499300290584) (lf 127556100358232) (lf 99516071190661)) (node (lf 105015642742935) (lf 7527109350565335220276) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038163) (lf 8265123246295321624660) (lf 14967038163) (lf 14967038163)) (node (lf 3219847) (lf 134706147868782) (lf 3219847) (lf 3219847))) (node (node (lf 1279038238836817932) (lf 900803495471939608) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 7084387493895012302902) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 15435907174) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326251) (lf 8191291192222633558024) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3506547) (lf 999880487445659668) (lf 4630618117)) (node (lf 15637717129) (lf 981890277923356700) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035269) (lf 981886981804605498) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760200) (lf 1130514567211335702) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1695919) (lf 12214255627) (lf 130852622024792) (lf 1695919)) (node (lf 1369129474381430800) (lf 109962706092076) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085573321) (lf 117661166649416) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 134702926446630) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279781031942) (lf 7822194189957278826520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688345) (lf 864790092957876276) (lf 16711688345) (lf 16711688345)) (node (lf 66526963769429) (lf 136353669906516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 1103509466014089296) (lf 3260681) (lf 3260681))) (node (node (lf 123705863954585) (lf 116558433779736) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 193520556769360) (lf 1103473177297993736) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359035) (lf 8191020978444014092300) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3441023) (lf 792716003695263766) (lf 319495)) (node (lf 837765199746654346) (lf 1117004865827602460) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982089117834) (lf 900825485704495168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181459499) (lf 1130514567479771162) (lf 7181459499) (lf 7181459499))) (node (node (lf 11879587985) (lf 981890281211904064) (lf 909818390100131878) (lf 11879587985)) (node (lf 12148170915) (lf 8412679162496524402732) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 13422641224) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 1103489672254357546) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 8264952076524132401176) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224218816401005428890) (lf 918833288486420532) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558297154224209946) (lf 14362329174) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 855765302187819016) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 123155503644696) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 116560447045686) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 1130531058946473992) (lf 6913024067) (lf 6913024067)) (node (lf 3424585) (lf 7453250294686092181516) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1269899) (lf 102263909990428) (lf 7453232287984164061210) (lf 1269899)) (node (lf 103915460059301) (lf 1026940568519524380) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 117660629778496) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902862) (lf 16845881504) (lf 16040902862) (lf 16040902862))) (node (node (lf 14161240211) (lf 119856096591962) (lf 7453367408067613327408) (lf 14161240211)) (node (lf 12148056213) (lf 1116987273641803820) (lf 12148056213) (lf 12148056213)) (node (lf 12544182333624451366932) (lf 1026932872340865100) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105533) (lf 138000521166896) (lf 2105533) (lf 2105533))) (node (node (lf 50031738724379) (lf 8264979098121896673304) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299327646) (lf 119858847760436) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305045) (lf 9150612004428334268512) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 7453250292487068925960) (lf 3522845) (lf 3522845))) (node (node (lf 12148121765) (lf 981883680853491740) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 126456051843126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425509) (lf 1130514566540247052) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277145) (lf 720660612706942996) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 765693306419363860) (lf 1597579)) (node (lf 127005875298467) (lf 918836583665713180) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 112162668904506) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1130488178931875862) (lf 15638257831) (lf 15638257831))) (node (node (lf 647199) (lf 1116987274916986924) (lf 114361961283664) (lf 647199)) (node (lf 12819243183) (lf 7527082324569524437036) (lf 12819243183) (lf 12819243183)) (node (lf 1827023) (lf 9150503904843137646664) (lf 1827023) (lf 1827023)) (node (lf 2056419) (lf 1103489671851704356) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 900803493189877784) (lf 999906875724726340) (lf 810731505810817156)) (node (lf 1581239) (lf 8412553066105004310580) (lf 1581239) (lf 1581239)) (node (lf 1108007568553951382) (lf 8412724220483030745172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3285391) (lf 1103496271069052996) (lf 3285391) (lf 3285391))) (node (node (lf 6375596059) (lf 7822338305145354944536) (lf 6375596059) (lf 6375596059)) (node (lf 12953460897) (lf 8043618185729653817398) (lf 12953460897) (lf 12953460897)) (node (lf 122610245099679) (lf 1032298) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260721) (lf 5534689831825006821388) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 765699907649880086) (lf 9463472261)) (node (lf 1044931881714614408) (lf 12885426204) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 125356808634426) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 1103509462121775126) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473613) (lf 918836587893719098) (lf 855780697229885476) (lf 3288473613)) (node (lf 12953460909) (lf 918828889097732140) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 119860189937736) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800679) (lf 1130514568285077542) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782161559) (lf 774702705905336344) (lf 118209782161559) (lf 118209782161559)) (node (lf 32439015923739) (lf 8043681235024925491252) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 981902373625217110) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 134705744511064) (lf 3195149) (lf 3195149))) (node (node (lf 864779649745617040) (lf 8412679151501408124952) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15235375299) (lf 8412616117599299239990) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 1103478674856214536) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522875) (lf 720660612170072076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 83572212072472) (lf 7674755344256643710998) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1008922871206674460) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 8486421113790339317824) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 1103509462390210586) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1204243) (lf 13690830859) (lf 7453277332776530870314) (lf 1204243)) (node (lf 12282388627) (lf 8412697176895033917484) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8043735291414593568844) (lf 14295916691) (lf 14295916691)) (node (lf 206716307046488) (lf 134701583630378) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 84122774184073) (lf 9150395792063801491480) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107373) (lf 8412670159695316156468) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 9150593986731289870426) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293463) (lf 7453160220494521352200) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 1026904286380720152) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 963870382929657910) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 1130484879725854732) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 104463000600588) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42334217805837) (lf 123154631229468) (lf 882809990904578074) (lf 42334217805837)) (node (lf 103915728511117) (lf 1026943867054456860) (lf 103915728511117) (lf 103915728511117)) (node (lf 990904631520952460) (lf 9150566950839874437184) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407076245678) (lf 134704134357072) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46731190542357) (lf 15301959780) (lf 8781560002974881234992) (lf 46731190542357)) (node (lf 65424633159703) (lf 6863008549512073887796) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 1035940071595622476) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058959936684220) (lf 1103512762401538096) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 85232590831888008332066826) (lf 837753102030815256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 8486511179185817124916) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 15033253984) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 909831587460890632) (lf 3309861) (lf 3309861))) (node (node (lf 15369281669) (lf 12080021532) (lf 15369281669) (lf 15369281669)) (node (lf 14430101705) (lf 12214845494) (lf 14430101705) (lf 14430101705)) (node (lf 1099005867797004452) (lf 1103509461450686476) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490139) (lf 855768601528057876) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p33512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4c37482b1241e1e6400480550e2638ac3c6919d048e197471b4ee580de01c47264e6785521bac7338ee4a4a7393c0ce8e2ea46339340ce8e2aa41301d4904475790961d5a733c1a71cce069c9188e72a47f016c906c0a3241a1cc2918ce03055201d4918924f039e0a5c03881a7035a06d405a86f105061bac374825f247e0c2c1ba837f05621e648ce87130f1a091c928c65d1cf948fe03a86e9018e48fc74092291cf9493e0d38e6ea4930dd41bf82b6a47f1ba432e8ae11c8e154474452318dd6077412d51fd88560fca8cbc6eb072247f2780c2fb06fe4922721d1970561380e701923f1e01380e7218e030de20abc14182a52461492e14880570dd6028c907874b06fe1c6c1ba878505f60832721ce43034e3a3a920d21106fe0bec1ba51fd86160dd27a1c2a91dcb0c2c1be4e43a42a398c9208e0304f23b943748e8f1d9a0e4c90d80b71c8606748fe8f430a1a143c925521fa43e1e02926c19d0261492e2d58f48a4930ac48cb820ca48f212c3c052458dd6490e1be831f06f149067019237247f48d4747523d853e1bac91dc39106f148e6426876aa46f1bc43758287051601e415281d704b548d60d386eb053e48ce1cb83789c07380c918ce8f1d9b1bac0d3839306f13ab60d691fa9c073b3479d8ee5015202bc14f8f0104be09847568e03245f0124045522d81ce0512915c75d104e1e1a913c13100b6488e3ab921f90961cc23a9c84d0ea5487621980689d9b3b343748ae29d9b3cec7668ee4a42f124c05c4f3b8dd601e490e4ecda43e0dfc9139223242e1ba40388f3b1e9248ac14682a9053e3b347808057245948ae375920a9e7701c490f837f244e488c90b86eb1e76482e186837c9e77481c37480af016e0a34154829f031e3b347808e6300ae483c2a8920b017e3cec798522988d6115290fd21f244d3cee22a8f3b08d6380a913d223242e1bac3748e4324563d249148379016e0a942d58ee50a1a47f691380df01ca47f2914d22b1e92390c02a92170dd20dfc914828d053e0a947808ee500e248b69058e8f22c63cea914d2230dd648a2915d223240a154490a8e62a4530c7c1be522780aa1bac1ba837905f60a3415481371d9a1d7c0e8820d244b1c8c3c452058dd24812911c6e9036a06b47a48e630aa24812910c78901461c8c3a7521f8dd60c341ba418f8dd61ba40c7521d854a095a90bce8f242e398c0ce8e4324371bac186921987260dd290bc19b242b1bac374921380ee062a908c1d10419063e077818ea41f0ac40518799241b212c3a3520b8dd2031c15887990e261d1c051848524094826023808aa40f1ba42459205a33a3cc2901c6eb2403029c054837ca3ff1adc381914b0db147f673191fb8dd61ba48e1c077031d453e24f85aa8e5f20f439788190c1d0dde35b914e86eb0ddc05983748f6b1ac41ee857b0a051cb639687b483c3470c3db41df83be078435551f98d5a190437351f789ea47d63f686dd0e571cac42351f3a39e47768ee88508ff3472c39787b70ff247c61a186890aa947be1e08480a3db1ae431986d8a3d705dc0ca51e98fda0b2c39587ab05d9479e35b8704a3cb0bb48f1c83f23c3213c3d251df907e1b72394c8410e521f1c1c151dd8e5e20f436e51db8d120bb28ecc6b70db9475e0ed8026a3ab1cbc3e151d38b66133c40687eb09e947462688554a39f1b0c38251cd8e5e472e3e18384a3930e1418187c30f5f214c3d751c78fd2213c40547a78f4e0e1439487c6a38b21448e1c8530f45470616482eca37f04bc181483390661a2a8dec7730fd7210c3f547658e561d928ddc8530ff146e639487b30605144628891b78fce1fc642987f0a36b1dcc8d9c8430f4d46c601080230bc546be1528252a35b0a8c12a51ab8af60f9c23c45b18b62132e42088431019130626080ab099517f635785fca3531b0c18051a7899e13ca8d2c1d903ae168a13bc1d704ee094a8d1c51d0a2e03e28d0c2f501d6047a8cfc3b70b85467603d8499076e115a8cdcd0b0c5e34028ccc2b5232f1e04425879886af1bac1af83568b471bac1ab41b3893e06cc28e85a2a32b0d8437f5193815602d40e0519188161b3c204518f81a205a4034518d904e1d728c5c4992313102c30ec6150c3a1aaa8c3c0b1004d076e0ec81db0d55461636784990815460e24c84089ba701ec6e9849b08ad46060b582f7023d45fe37386c90d9610428becafb06be312a8bdc0d1034a058c0df5179894602e2275c0ed09d545de2bc847ca2eb1a64352851e981716142da41c98af212020e1c1c9014e070a557caaf06be302a8b9c5bd22e31254264516f81ae0b128b6c2a10cfd170e03d849908a117062e185c10dfd45ae35981fd0c0945a60d481bf03821c342dcc5b90dfd459e28f86cf22c9457e03d83b122bd4596249842b0b4b0ebc20545a18b4a02d42d0515b8926456a8b1c1a90b7a12542d35161892610cc205443981aa10e4034515f88d21244228515d892610cc204515b886613228acc6bd0a8a1b7240ac84f1029455e350869322ab15e437f51538c4e44e28a8c4b7097e02e28a7c6db229b1c0c8a5c83d2293214c42851478d7614cc36e514581ee06228a1d1431a4614946a451438a5614dc68951418d7a1b7289fc4dd09be009a89ed13d0cca07f45c7513d83f607f4551513b85a20d0289cc1dd0546088289bc4d50aa5) (ReplayFast.packedGroup 6 0x1bac199832506e91f7e34f86970c561f7c746471b80ae0a4c37580a30e8e1d2c389871b0f321e1441292109c4b0bac6f6d1e30db501fe03f8f3b1cde1bac0d38ecd072602a41ba8dbd864a06fa622c1ad242901fe11b80571c061234039807f06da0a4c378825d188a0a0c1198dbd0186497c0cd92152461311691b807504ba24fc11b8e03091a01cc1b68e3d0dd61a7c34b82a504b63b3401081cb1d5a36a492580c31c8e36c411e862b1d1a182c6224da9833a391a49fc2371c0601fc1b68e3d127e38ac1528d3f9d9a388249fc073052619740e8893f047a08d46d48e2501862be612f8ae1848e2aa63c79255056924fe34f86970c5639043efc60b1b2d1e962878d3e8ed701048c74727805a016a11bce031c7a0db403f82371d62197471486f10dd639ac1c98375064a0c9c18d87270c5a08f411a8db905063a4c12f8af915ee2aa449f8aa10d6e0544165873fa3ca1b6a393c6eb0d3e1a5c347862b1d92365c6238d9d171e38dc31782cb070a362c3e285ff0e4e07a43d282ea846f0a947668e6a80ff3ad471e86e9046e01fc392d19d1d7d0246426873e80ff380c71e807f046e02441b686e90c1646749338f2f04be08d475042b385f6484211bc0910362063c772807f0c0e0db471e8e030dde1bb4374848d0cba1dac72580570c1639849328e5d0566097412f82611c92378411b80491b5a030c3928d691b3e16142e28d7e8e4b01d421880cf09264594205808f1caa0e9422c80311cb6111c20e87df00be1c9439d42b383a2015c159476b9c06024432e81b11c7a1dac57092651d892b8637492188ed7380c04881b1031e3b941b6826303a2015c32e82b385261bac123878d0f1e1c4c38b87990f06484417d837506fe0aca048c1b1031e3b9403f8e0306da0a4c71e86eb0dd23ac47268057233a49940488edb1dc212340cf855101461d1c3a4874b0e261c5c38d87990fb21e143b5820d104b0bec924476b8dd2467476d848d001e112c3378d6c80ff06c40c78e0306da0a4c71e86e9233a49944128eb51d623b847268edb091e01cc04880570362499477086eb033e01fc051920f0e960dfc38d83750f0a0bec10940918176031c06180bf1cde3b746de925d1bd901fe0d892651dc215440cf807300ae097403f80a30176030c05f8dbd22c237b203fc25d00e6015c37587490e961c5c38d876b0fb21e14109820f05f60034007920306fa05fc22280af08b201fc0488dec904b06c4932818f1c060db41498e3d104a499c32e8ad91c962b847624ad980e2015c0e88ad9048e1e0c6b2c84d0f1d2b867018e3d06da06c441292670cba090437886e90d3e1a5c2a88d6515c218ac11a8282a4cf01c40d892650dd246740c78e571d7e3cac0cf81d1091e492c05d80c7018602fc73e8f271b9637dc92ec163120b00fc90e4825a4ca063c149925d091a197433988250e361e144828ec524c7015c56c49058dd224146b48ad90aa2392a92ec26104be097403892650dd246740c782931bee395c75f8ea11e56015c56c8049091e067c3c2871b0e96028c0638f2724a701d4067808a9def1bac77b8d96a4533afc6e58ad90186466290dc74710961cf2905c0bf04d60ad28b0c075007e022a622c6eb0dd2359c622817715211c7e248871e8ea3028c39287509da31d2c0514eb583621bac152920a9d371e0456c4e2f8396096a56cc1d1041d0db61b6921b1ce51c7e03a86e924510db61b680bb012a380c71e8eb50532015c7178ad922c23b440e88e73242a3a6c727820d01ca1e1c38f875d02623bf60a78ef9872606fa77bc24318890db656c836d00ea38f475a8e031dfa45847689245016e3be49298ef69df31ba40c78e4f233a3bbc32e92631df248662a88d68a2c31bac15292429dfb1bac03780711c9e3b448fd82a50042096a77bd1610532015c051874b0e361e1477b8e9b1ce53bde02b86eb041a48440e58ed1054a096a74dc6eb05f648621b6c36d0dd60dd41c98e7286db38f475a92371e763b440e88df100da380c8b0829900ae1ba434f869705f608343c187850e2e1c6c3c7874b24ce3bcc56c925d06da028c31580bd233a370477782370cba3a6c132824695b3069c739436da4ce3bcc75a92371e763b440e8829900ae0bec10687850e361d2c6f8806d22c21ba4350869724ba028c05e8e731b82458c1b68ef91c5e08cc11e8e9b1dfa09943058ef70a3e143c56c51618dd212348ce8eee86db37c403686e922c6036477c848f014602f46e0849322f60db405c801f22c14976374925d031e393c0cf8ef922c639ca933ceb5246e3cec76881d10532015c17d820d0f0a1c6c3a58df100da030424480a3033649740c78e4f033e499c77c418f80ee063a933c05700da122414c87850e361d2c06080a30336499624f92638dd2498628e85aaa4bb066c929d21524a538f637582a91c7a066c921524f95e6498457a4e3d9c06493c71e82a91d9a4972930c66f15f9497e05187470e261e6415a525da46e3cec15486eb06160dd41be837f036249747398de5001301c413080bf00114976374848d24b7467473e524f9c7a48dc79d82a90dd60c2c927837ca4b3016c0018130a4af1cfc92ac84d0f35399e03d8491017138f61128e668eb720ec3ad4e37992e324c3378c908f431d6c41d874a8e471c8c3d04e1f9c6e39740d08e1e9c6f06740cf8e3c8013)) (q (ReplayFast.packedGroup 6 0xeaa1c0c65d0701002600481a5036239da3a7d221041d002600480b31a7e38ca1c0c2470cd61122004c75d1cee39ac09580b3075238841c080090e9e38bc78c474fa2c2394403791e5033602cc02986e90532123c7478ee91e2a083c3c488070e9e028c38b80bd1e0e37cc2a8926918f647ee32e8ed49e2b182c11d8f149d1f0a6402980c30e2500268b08e5100de066c05380b3015a014c375839f1dd2030c1488e2f1e32123c907825d04ae3b54004825f1be648bc74e4e2f816a02cc33e475d816645847668e470eba02d405983911d1e1a06336807e8703458405983a9070239447668e46875306a40da8e76870302cc710837f1cd602d43ae8e2f23ca0394037819b016a014c37483811e12031424380a30e8e1d243a5884b109a20ec39887150fb21e141078607233a3c1c2a883a9074a001c1d5c40b0826017a1d4c0a7015a014c0088445005200ac22c808d1be50e068fd82ff05fa4794072812b00a60ea41078789100e1c5c783848b07010ea605a80b30d2e1a8430386811e32182c78a84310a3e103a1c0c06f0336014c3a787210146030c93c838100221f141d483ab1063213c418868aa3f747940cd805323f608343c488070ebe492c0aa8f0ca3f702d40598e2f853247ea3aece6b016a02cc3758ecd06ea0bec3ae82991d1d1d76029812b033601643ae4e219e223b34744475d9c42492c3ae88270f0e38ba735c0b31cd63b3475c527f8c0e103a938c05324e149f6392879ca4f748340315279814e02b4014802b006237cc93b8f04a3cb02cc05686eb039607448f2527788e6023293ac3af081149ce0298062a4e300bc02d526f80a648fa936c28f1dd13d267a48f2ba33a3caa7a4c0b50166123492c8f48a4d7014c018841f00b9496631386809c5f02cc05686eb242208347178e6ea44f014c92c88070f1208340068005244d496602987390ebe4962903c48f240d3a3e33e8e8ea2c306b48b04795900e1e523eac83b0fa939060738e40a4d301d4375827504ad499e150867ca437486c051525d8e92028a742c07914c938867108e84a49f1c943a0524b81ca04c2924c4d50b021552921c5811af1490614f8378848b01c412252378536096a532c6eb14c91ee642787b88f27209c3c95231848e02043ca88070e8548a603a80cd04fa48ba90cd2351c9d480e42087c68ea31d443f24a6583ba0a8c12d492d925a03f40818a64925b26d4083892ca3ab1e5400888070e41388671081551b614736268853f23ed1cae39587ec8997132c2d94c458d6e1b6a3fdc84f0ff51ede8e687b69083210c42047e98e9e028a12cc84f0fd1063e16582ec831709640c78c4523aa062c73b51fb8cfa3c6244dc23d1e29062e44d86e90dd6062a8f2c25b1da947566228e5091371bc403c8075050e226a8c7c0cb037d3b1605d81be988b063c6228e5d1c9d063e12c86eb031e3ac476281ad231e0de2762c259031e48d4723418f9ca21a7c3478231047617fc0c786a30d2e089c18c8e9d1e2a479476285ed17e13b1676282af05a247541a151e5a31e324a8eac38323aa1eda8c7c2bf15e9096612c8ec49dbb478c1754ec58dd6311a5dac6070ced2c2e36085870e09096612c8eb1248a3b340d68e4684b32ed476e87b710a61f0c12c8ee904623a741c18b0a84b32ed4728825d04b23b5476e87b710a61e8c12f8ec51dc30b2c1754bb5976a0bec7708ec8a2c3068c73b4f2f89163c7638b8f069def3c1c2468f1884b301dc37582589dc31bac7588eb5835a0df25dac2fb0dd639447588eb506f9096612c8257004202cc8fd4b3183960962585c68f0d3e08ec2ff8b31176a2fc40f58b0a96630c7c18d8b3103d6322a0c5c1a303153b761a182d105963b167628e511d9339dc0d19214831f06ac0c74ec58dd63ac46228b0b06f23ad60d38e4696170c7c1958b0a9d630ab414f807e9d5b0b441a14ea981964822428c85310a2479a74bc2cb06861edc429883d0db53a4e726865d1cad3a36251867c9cbb0abc03f8e5b855a128433e4e55892e02e2724c0c922c139060d8830d028938de0b7839301a206fa0f0c2cb03c136a66d48e209c57212c3c64e2980f20a94375825704b609740e5924a8e4f20ec3c2472590761cd238dc0570e4d0db602a80a30f4204da03fce3d0dd201fc1b687248e27028c3a387130f320ada1b6c05700fe380c1b682931c7a1a7c34b871b046a08cc31587171e5e182c73e8ecd054a3b6c77b922883c30bac0f08342904b214c3db4781815206fa38dc07f06da38f470186f10d3e1a5c3c0862b0e363a847548e290c160a0c74b8ef7249d1c6e34f868f0bfe08fc412871a9c5301ec37586e9054a096c0128457016a490a38dc6e9233a3cbc38d860b249e362491b85ef019200fc78e87df885e01a23c0c07f1c060db414986e9047a46747508dcb039a030c38d82b500ae1bac3cc87130f02083417d8375072639f238dc25d04be3cec76d47178dd2467211bc0c31b6101fe1b68e3d1c0608dc03f865d0e36030c38b83930fbe08f46d84717846e01fc0e88e030cba015c039836d05261bac1ba82fb24221e0c38b878f127f098c123471b9c0601fc32e893f046e1234039836d052638f438d819b033a38a412f8e2b046a48547244e2b8d3e1a5c3158d970c1648547304e2983a2015c37582470f1a1e3c38987170f321e0c92082b0904b) (ReplayFast.packedGroup 6 0x359c3ec875d11ee0eac03780530dd637dc75c8e3d08aa01e4303925f0e9e097459842578fb20eac12b8e6f9d0a38f63748df71daa46743384257893e396437483ab0fb223dc8ce875d016e02c403780530dd637dc7838d6924be197412e82571da91f6672d87d91c07128477747d980121ba425087d91acf067473947d991ee12840378eb907520a443ec8ed491ef001c77447d983a23a4a338cf070cba35a222ac6e91ada35a43378d66800f0eac00486e9000e0a7422a84830fb219f49038df7091a380c06d80b911ee19c44774e038dd23cd479391610b4d1f662418489090a475222ac7d9000e0a7474283ab00121ba422a92351c7a19f47018e6f1d02036c73e80b924a223ba71ec4931d0111563ec8007053a0eac00484550cfa3c246fb80db1cfa38f405c47d9800e0a7400486e91d1a1f640ce923d246a39ce72c92611c651f663ec9197000d38f671e8f068fb301bc0298e8d000e0a747a480a30e9221343ec8e8507561ba47398e8d1e62001a746c007232e3a3424f8e589d1b001c74284a11d1e0eac03780530dd2028c3a4884d0fb239ce76a8df7233a3c1c32e845d089139660cf8f10800f00243758ea1000d0e0614a9210800f1ba4003848324ce4882003c007070237969258f108703001c78480db1d720eac037800900a61ba40cf8de524ce1d746fb80a30e9221343c787d9233a3c1c71e80b905363b540e883809c7b1ba403c91fb11dd3796003845589263c22003c455000e01bc00480530dd2127c2d592670a1a1d747864747909a1f6222ac483091212149339204801f01ec22a4007875601bc02986e9000e39647888eb9033e467478392670eba37dc05187470e92212c42687310fb237941d2800f1e32104c71e4e598dd2121c2428f2a9c7b39642054e2180a6028c3a3884b0e62017c002874e800f0eac03780530dd202c405b84831e22067c8ce84a11e0e1d746fb80a30e8e1d24425884d0e7a1e3c3ec8de5000e003c71083811da938863758e2104ae37cc12e845f0109379622584451daa117c7108df28d0337cc7108ed4875700241d586810176030c05e80c5249639cc6f2829f246a01d47408de1892a02e2340c3ab0d02483c6f082a91d1a38f2907c681232e483c340829d0cfa002437483ab0b4e458477b926c8d03496c93486811db649a692d866d0dd2488493b525ba41e37dc7318de0a48b37dc1568009248937861d5924b241e37847778df7091249a471e8ee90526496a934d20f07561ba400485a71bc2129437786ed053a49a49078de11dde37dc244926d9e92496a6f0c4a5075600249078de11bee122493b926d00fd49de3ae925aa4db1ba42d386ef0dda49a691a85cca4b70eac3748009241e16ac286806f00a63c369328e331e1a03940ce81550f43028c3d081329bc3483c6f0920f0dd2398c92d919d090a3c1a92dc3ab001201bc02992651c663c340ce8155084649ea925c6e91e12458c73b523d82e61bac6d48e77062e0df291dc6e908af01ec22b520f893e0eaa8f2c29d017137963748dfb22c63792739c6e91ce6458c77951d59dde48128b0c07b0dd2115c1d88455053a39f405c80cd03913cc614e867c9e33014c003805e9e2b12542d54eef855619f2772c4590955388614d926887570eac7888e2100fe3b6e004923c9d430a7c91d4e7d80f6124406d80b887571ba48ce83aa9bef380c78c4a65805602121d5c5511d4238842a88f3107563b6c14b9207033e01bc0298a650146030c73e8eef246a3c1a532ce210aa23cc41d58edb052e0024375874b10761e14783837d05f63c5475f8a651c790eae71085511e62481c0cf806f1bee3b941d54df7818602f477792691bed3a867588f0694cb48d473e43ab80a61bac03c8a6504b63afc01281cb03ae0a6475080a3005e0eaa78ac05324213b960588e210aa23cc4903819f00de002402986eb14ca096c75f81cb0532028c3a5883b0f0a083417d837d1e0d3b3639287909d27014c5da4df1818602f46f847e18fc212aa5dacbb50e9d38867498e21055a3c42749cecd055a3a4a766ce890aa23c1c1568ecd1cf93a2624e867c9cc70ab433e4e598c0e1d3a6f0c28d0cf91e9624b83a9854e19f2004c0b3016a45841d480bd018a00246f08e590e3e19f473140099dca069c0d48f11001202cc05a867d1e2a1c5c77281a9034e069437486970d4238cc78c8f070cba147c3d28f0c8013002477281a71d113c568f28ee58752030c004920f1ce51e26029802f039e475412543a9801202d405986e90752467492c8e62875345840048e851dca066c05a80b300a60ea43c481a703523d2478a80a30e9221343c787d924b21ba48ce8ed51e323c1c32e844b0892003c3358246a443467477b478980121e24907d1971ced0ea61d491e5834e06a47494f499d120a5c92c8f189d133a1476a43a987523a24374855124b53c5605a80b30dd219f49038f489d271ba4788919d0aa23c1a747ced5052e3c62735c0a30e8e212c398805e9cc7002474291610317062c7498e62889719742254d3f814e02b493b4789801202d405987891dd2496471e4789816a02cc33e80091d0a38f43c4916100a63a14772819b0752394478c8ed51e223cbc0518749109a1e3c3ec8f1d0cba1544225800f127d31ee3a380a28f1349b476a475d9e320a6475c43ab8e9e1d1c303884b0e62))) (q (q (ReplayFast.packedGroup 6 0x11160398444889301cc224408380da020a125c071049509260388248904f1ab46d8481d908620ca3ebc8430fad1ece42187b28ee3213c3b8471990761c62408c83b10391fd641d87f48efb20ec3be47cd909631ea388c84b0e211f2e3e687ca8f7f1f343df47ad8f9a1eb23bbc7cd0eed1d9e3e687668e432044390480f9022203a3ffc8110ffd1fb640887ec8eeb20443ba43ad905a0eb240dc82d1035205e41688168f9f214c3e7481990a620623e0c7c1105520863e0882090131f0440447e58f821f92403c8071051207e403881e8eff201c3bf4805904e20123fbc8270fed1c5642687148fa721343e9477b909a1dea345c8390d1520be41b868a8fa320d434547cf905e1a2a1d6c7cf07591c863e883ac80231c84008471d8e3a004238cc71900211c5638a80108e231c44008438180ae0e02726c0e500aa493269fc04b1a7d38de0d38e369c971b248fc4e4780f246b2720c079235d38f602691a084ef01e413b4e3381aa456a714c0d922e5114603d8450811f01d404745ff8d5e17fa17cc6b305f1114e03d845284b701e412d425380f2094a12ac07904a90d4e37583528dcf1ab437345058d6214122b4c6e90ad115ae374856a8adb1ba42b645678dd2159a046c0750119022e03a808a8c0b1abc30246018d5e1802301c6af0c05142e358850a8a0f1ac428345038d62140a284c6b10a110d66375835886ab1bac1aa43518dd60d426edc0772289062603b8188830f01dc0c3418d80ee06322b7c6e90add0ace03c82b29baf05847204dd1876e460a6e5c0071bb537060038dd09b73001c6e54db5800e37026d6c0071b712b860038db48e37001c6d64169800e375a0b1c03f02d23792051c0a321a2427487081d1210201bc879829102ba409c0b18fdd017e098401981912461058e0ae90272102058c7bf90f321c21c6c3c6c15722151c6e06181d100de0a443c6871a82c7032c03790e121e6058c01f8ae09c3f06940b281449bf73d640c88f5082bb06940ae922c9bef055c87447358e6a20ec3ce82b69be7030c38d4de5819601d404581bf1bca0d841414df182ae435a6f2c0cb00ea023404581c1037e0a0438691549b8b0d8c14143a187421bfa6d8c6cb0dcd36a6063843321552be6130825f1fa11e3e92a878e8147028c49fd0d121e64384840909d00de2be47ee829100de074413082470f1e21343cd893e95f3034401f816f15c32b8403480c708664422570c1d1052208cc57c90c0927f02fc15a40a395c24344879908121c23dfc05190588f1b1cc4425878d127d028e051909c80c7015c03184110e62181c4258e9a80c7016c0318031082649d488240a381461d260aa910a8147067406181d100de0a4402b8da915b2091c30387910f1e20ec42687350e921c6c938805b00c6028c81390c10052104c24191810046102a6d4c0cb00ea097412f922f21812ed60378bb49acf055486b4ae1a1a243cc84090e11efe3f74148806f03a2030c1308ae0976b06043b6824a95bf055487447938b4e16a4270856c8edb1e4c3b6476990961da244dc06d017e09ac01a808083173b240c547a580460fda159c6eb246d062e0c5800705650c46188814488ab00941fb42b3845a371209cc13901f1062e728818b00de3c1c75c8ee91cee1e946fb8ef708aa06a492580c70566001c6e282331d3a073414880570e9e182c44d445588aa1e9675c8ee9000e37143d281a924962b7c1198e9c95bf128c0378adf056706741594adf839a031c242829100ae2ed23d2ceb900de3964788848b0aa2001c6e2868f0d3e05bc1198d6708723c1430187a51d3a3ba40038dc50de21ba476a828304be2b7c2f7889a8873011421c4d679dd2001c6e282331d3a073414880571e12031c3a786071ace0a9c33c4d679dd2031c74e8ed504be497a22ac0071b8a3c442a8823d1bee1a7c34b862b08a91e163378bfa841f015c107475d807e03640b7921c8e9b1d340514755800e36c23a5c66f17fd1c7e06d92168757036c6f042bda4360212159d2651c65062e00382391b89002615e80b8800f1bac004871f0566001c154837d062e062c91a83ab1b51062e3a583ab0e3e001c00486eb05520df418b8e850566387c3ae818a800f359c003874b8e3e01fc38f82ad1d11001e1d580068e2f209c3aa40079ace0acc04a809d0e3e001c00480530dd6392c727871700f23cec152825b04ba0de41be81cb1e011c5e38f8e5b03150ace38b871f056600243758f4285670acc1d580c30e3e001c90c8e468567002415992150dd61c7c004828d06f2001c72582910722393a159c3ab1ace1c7c0038e4f1cae392c159848d24890ace0038e5700e61c7c00480530dd6028c714874b0316393441d82ad0f0a0acc1be4d679db61c7a3aec4a31ddd1c7e00383ab1ca119c616080b88317001c0c543ab80124852003c009000e02ec06180c5075619c46f88ef300ea01fc340c2ad1ca919c676d83ab8d020eac00380bd018a1d7478486e91be637dc38f86708d03001c0618ee9000e02f43404b31847618aa3aec00701861d7424b92671dd123de0b281be8ebb001c06280bd018602ec0048ef31bf60a8403a8257894202e2003c0070eba01fc3ae82570906398a3aec2570eba3cbc6f247d9837e17223aec2570906122424292051cc6121478e4257800e1f6403f87d9075639bc12b80090dd2) (ReplayFast.packedGroup 6 0x1f343f04edb8906122405c82ad21dd3b260e68291056a1e743be842f21ca00f42f781ee9553004483b908703a2031c1198aa920e93a2601082068f1b06d44274743875e1042047c16b037d00460b181d10022030c0478743011e00440b180a30f1a02a406c8edb1dd2030c0e88dd71d123b22774c1d11dd23ec40ab8fe49dd3030c7444edb834e030c14783931daa1cc402d927300563f8c2118fe49dab07449238e2b1d9b083412582fb067a0dca3c6c0a30f1a05ac7374ec99f7a05547f24ec5884e3f923c6c08f0022058c3c6814f0186074402b828f00e2059474d82611f623ef4071802d1be6067475fc7310f9a1d5c9238711090604cc9318e97874a3a5a74dc1d1051e20ac12386070f221c9474d478d9cde028a047c08f014600443c6884b20123a866eb904302aa42b2425c15721591e36047801102c6028c7508e772112012406181d1051e375c821819d01ca396417d90ad0f1a097404580cf2156108c93987311c56212c125478d83a2015c038882b048e181c3c88d650e4a1d6c92e92730266120c209878c9d7305f43b6824a9d43023c0088e77211201240b181d1051e028c8048df30e62491c715820d048e092c17d825d10970cf4900808a811f00440b180a31096023a74ec1db040d3a4e90f83809ca31c9402f4a6589421692047c08f14c92b66061842315b124160858e510219023e48280490196030c0e8828f02d63a743c192251aca1ce41238df324e63a4c12e90330846023c23990309d3b032c0e8828f24c6181c74d87311c563a3c1234e9b818637cc9398e932066108c8b29030920b39dc06580c300ae0a3c038816b02ca2414809904904ba038c6f9819d01161cc43e680190eae491c241813324c63a5e286860708213a4e0618df300b600c48164e7781860a3c12f883a9cdf069c77c4e578d661ab419d4e519dc2134c57cc7cf0f45241606181d1051e20ec12390130f221c946f9401182c607440518011120a2be47e48e4f84c202fc7274af9829e394406380bf1ea23f8c21c8fe103a20a3c1198af91fa2091c01e87910efa07bc2f7823d1fcd39460e88e371d123d426d4c2ad0cfd2416008814f02c624147b480c9007e01a46d48e50920b0044051884b8196069c77e4011802202fc4258fc91ea208cc1428af902de2502425c011018e025405d816310963da48558e6f03a20a3c038825f048e1e443ad8057120a05b40b390092086038c01c81330e3214341d2915c909702ec0b180a3109639dc0248e571d1f09740454e578146058c4258e77018e3e3c04a80bb03a20a3c12387910eb637246dc81a7072621347ac80e31cae05947af8f910266143c7c98e8d8b7a071272bce570b82071a73bcdc91b72069c0e880571ee2097c4158e77109a3d6273bc28f1ee2097c12387910eb6181c0638f8f012a01c407180390e320e9473b81651ebe04cc2868e7d8926104273bc393034e3b12425ce37014500460b181d1109600443a1ce891f9100460e88057051e01c473e8f5104c220ac12386070f221e543ad87270e86083417d8e7702ba3d7c0ce80e502661fa4286848308220e941d78011006e3e1273bcf511bf639dc7ac4e7d846639f2744c2611c9d3a0615682569cfb074457c8e4e9cef00cc0404e7381da1ed2425c16310963da4728ce511cdf08cc8444e5183a22aa6147825f1551212e0b1884b1ca1396e1d7842d07e9395e02480cb0502022a728c0cb1ca2097412f8f710092022a425c84b1cad39661c0922b1c99395e0b18e5183a2393e1478aa89c930cf41bf837282c7058c8474de5875e0fca6b3c3af07e920ee0e7802f048e3b3402d426384c60ad20b1c0a302c63f4c05f82611bca42e46b39017032200cc04087410e4a08cc41d8f749acf3f4c6f290b9017e09840d3828f0726375c0b58233209a3dd401581bf0152036486a8e4905f6359c63d4e49846a436c1b9833d084a09246f8cecd00bd379605f82611ba70a3c0e78aa99552091a6d8c7cb07090ed61da83b30d5531ee02d92231c992b6624484aa909f0ab41bd416382c63dd406180a3034e3afc75e884f15b2405c426c16b10992b6685c80490726032c0d38ebf1d7a038c0168a65029e059402d904d21ae1cc40ce87570266022c04681c50a1e0a042bc90d90b7e1bfa532c393019624fe0d381be909f030c75f8ebd051e00bc12f81cf048e1e44392805b029e21346f8901682c7028c0d38ebf1d7a058c427901690a71df43c8484f851e05bc119823d2172436c12f81cf0072091c3c88d650efa1e6c0f782b50bde031c869843921a9028e87980a321c1210e9068df28f1b143420740a3a1a21e3405182fb03a20a44421824704c23f723c6d0f30f1a4382426c0471bc91e36868893f014642740e8829105f63dfc1c08783244a359439c824704ba3aa4813878d1be5212e12e8e4890871e44393820c907737c402d42bd80da0af23a7c0570e9d20e635e8e968f1301c43c44837a30a147a41ac3b72315112e039844a90671ab48bf482d80da2992415c29515b120a63748dd280bf014c02f405b80a6016a030c05300c10176029805c82fb01bc0be420d80ae0832042c06d0109091e038824682ff01bc0bf418180de0602040c06d0101111e03984468423015c108421580ae0852109c057042504de02a813682670154099413580aa04d2098c0550261)) (q (ReplayFast.packedGroup 6 0xe611c8f59012e02540498f6915f23dc401c81a701c639bc7af8f9103a2015c72c8ef305fe0bf419e824b176a1e443ad87270e3204cc93185d709ae143c40e87fd0aa5018e0088063011e0f140be901d0722425406b8df282fb0e4414f907b075a3f5c0c8876902fa41423b4c391053e06c4186837a875b0eb483d417d805a016c398876901c6067463d817d05f60cf41b981a721290eb60168391053e0eb4828909518f6069c48243c580c643821d6c0cd021a4252047c063002208e47bb406384d200440478063078a1fa47e1802b052a074402d87311c560eb23f4c3c5019a0e441189075053e0a54777883a8ea7127c20844d395f243121e2c4d303360a7c14a83911daa1cc41e245a5885a102a269c4d303a20a542d2824b067a1d4c11881d1052a1694123908904ca3f223a9c7e907220a7c14a81a71daa0dcc118873105f649c472c90488d1706c405c44d3878a1cc414a81d11c56091c12e80cd053e0e4416243c5a4e249cc118823b2192109c863406380c642021d6c24704ca08c483a40638022018c06b909c82f3013407382f702eb058408f410d834a0e7c47b4063811e09a414a81d100e2015c0088adf0256018c84e83c51fba00ac02d87310e66491c71580910ea60e04931824b05f61b1419f817502f205740418711204e175c08684d307590f1684e829503a201c402b8eed1d52409c071802d00b61cc439992471c561c443a9838124c6092c2eb86c5067e05d408684d30d161cb41814063802209a40478adf052a0744038805700c61694125833f1fba00ac02d87310e66491c04887530702498c17d86c5078a409c0ae909c878b1da41e245a5852a01c402b87911aca1c94393925d00b649cc9318483006200ac20986070b4a3f82031c01104d2023c0318ade9d7f0a841624063852a3bb484e8075052a07440388057034a3aa481380e3005a016c39887cd0e22120c1d280b90542018c888851d091e44321e2c0e303221c440bf8083021a175c26b83ad878a0eb256fd05915be039475f8ef78462430275fc29503a201c402b802f1d7e49c2776c25d04fa20ec860408f84d2004471b8ee91dda023a779c29f1cb20bec1c88372811f08e40478ecd9ebe06c41c888f71ed1023e7668f690722069c75c808f1bf53b361c88ecd1ed13bbe12e82c49d9b067414f81a70f2a069c03a829f090602e23f4c1b1053e0e4418683728f2b0a540e8807100ae3b443f487270f2a3b3275cc1a7072e0a7c14a81d1033a039475c833d06e60bec72c4eed81a6035c7b44ee984723d9276cc8431ed138de4218f7e95bf067482c4269802241dc86588431eea2b7c7e990d11c6e02f4015805b0e66024413480809c9f02f4015805a9c6f0644847901701ae37de1cb8df3834e023a56fcadf211d36e62bd86fe95f30e5c14f80cd04fa0b1256fc01120ee210c8688397034e0a7c7ba9229217200bc03a8e6f209a2b7c062871f21a92b7e63d890585f60dea429c37b05b6168a1b5c36b0171074e0da81d2909f073c123885303dd213626c87b4908708e4008468183621a02415c2951056498c12e922501161ce401480608fa30ed41fa475d8522182c33943ad875a1f420e9c2ad22f1028e24f8408809344a424791248023028c0248011219e426486f907d1fb638dc7be80bd0056074c8118dd720aa0674426815521f5074e0e9815721f5074e0c880e3005602f40e8806f052a015c02d87310e66491c71587110ea60e04931824704961b142eb8265067e24120b1c2cb0681042e2bd85048023058c024801120f63f0c0e88e4e8023058c02480a300223f5c84a8e371eee042c56f90511bae37dc80e410b9c6e3ddc05f8291021641440b289e2821700ac02d87330ea61cc43ab8393034e01bc02b819d01ca31ec09987cd05f60bfc17e875d21ce03646f981d3039a042c80e816b038e16f4874850f21d5042e0c8810b021a0bac2678af88ebb122442790ee82c741dc0b190ca8093028c3ae8db90092433c7be884321313b262498408909b01bc072884c9d2f181c3a1484d852a074402b8ebf00b5210e83e90df1dda39bc426905520460544016806f033a210c0728393034e0a540e880571d9201843988757248e3b54388813324c602dc74b4ec99db2012c7644ed9819602342398ec9a1f6107487b44c38926130a421c0cb00ea43e4062829500ae016c3988ec90f9901263ae8db9014601248658ed91eee210c80e884d212937ce2868483248e015c1078607082245941d290e500621c42426c1a71099210e84a884321ce033c016907b018601bc1488057034e0e4c7379051033a054463d8df305f61cc43e6884f21de123c74690ea9087210c84a4edb8152029c1bc4843818641ec037829100ae01d40658edb1cde41440ce8151108539be1c980cb034e23da1cac3950dfd012602480cb1cdd3a6e01283f29cdf00448384049809239ba747c42724e539de21192728093053c777875d00223d948388e7702d641d474d80491d1d39be05180111cde41c23aec0a31dd2028c3ae8e3721292aa6148860b2332083a3aecaa900221d748384eef82c641da554c0a315523ba671b90989d93121c76481b521f93b26241848901720ab487f4aa99552432c8738ec902de425276dc4871db53b26063803f019201a411e823321da42f47478ec89db73b6c0da90ea8fc3) (q (ReplayFast.packedGroup 6 0xa1a46dc6651109235e4848665113922d615f828690fb23fc330890890bb07dc144430582c201ae03a80770f1241ba019c0ad0036053484380af211e00cc43e806b06fa02b400d814d210e3be40a28075060a1e240dd88ed0f7740a40c88fde8f13401c0c88fc6860b01dc84188ed037641ba035c8cf116a04ac83e88d6806702b400d814d211e3be446780af00ee42741b9803310ea05dc70f906e8067006c0568145029e426409590ab02ee1af4168807b00ea01ac03c80770f120d0c7ff90791f821eec3de80330f661ffc83e906f060a234c42e917b052a134429d8f630aaa236c05e805d0916163c90650ab8d7a0b4443c84d106061ec43dc88312276195c44250998d7a0b440959098a14f46e442b472d8e5a0c0a84ec0ad00360ccc0a2509986061b74396c72d10914256264847ca11f006c0568161028942262c28554a10f01ec03b908589c215b2476c8e30a6e23b283ec6bd05a24722464c1911f9922fe45f8667119109c68f0827105e1078e0f181e50d5541ee2c090778ff6202c2d9507580ae073438845a5875e1692838c0e50f41417e039848b0f99337e278845b19bd41760e681eca0b306b41a78186a0ab1afc381505181ae41360d380b8a093035c0d480b8a0871284207503d89261312129c29b04e6075c129433f867e20c2021c04300d140ce31a8cd4a06319a46c9502d8c6618bc66850239b2219a457d485190a220f280ed139047d405e22f845b1f5d404e6fd91409fcf3ed40aa8f9e9fcb03640658fb2812f197404b47978f821e5a7f1c04d02493f86313822086930bec1a487809fbb1c2437f47818726069c3c0837a9fb719742234081a49e02027ebc079054a02e27e9c0c300b53f0e07080e51f4116e614f837a86930bec7e1839306ea0d2434e86a902ca147c1c981a70d2a1a8c0e285bf0b713f461d38fc98e2a1cca7e1c393034e0bec054837a8f4301543d04fbd8bbe3e4e36886aa9f1f02ac054867c8f1f0a3c158878f04893e1614781cf04be091a7c1c1ab01de053279dc4991e753dfe0d6834f054a0dca7bec34f1c813dee8d987c69eef0d9c16d83509eeb133c29084f49ee315dc2814f6989c215a2094c0e9030d048e094801502453d961e084f29ebf140c7acc6a50bf93d4626d87b49e930a941bd4f4389b6140a79dc3b708150fe632486e687df0fbc00c83f89e6b1a9c3014f318b0a16ca797c57309b61412795c2d50b45156e2c5855a9e4f133c12c84f29e3b136c2844f1984060be2788c3e70a113c361f08f0989b2141a783c5870a5616ca782c3e10a153c0638685c49dfb0b241814ef989b2141277bc3e70c053bce3dd8eefa366063a776c57f0ad13ba629291f69db3176c2fe4ed58da604fc28f4ecd87c217f2762c5dd004d3ae6033843c9d6b0a941bc4ea18aea3962406c80b101a096442084f50d061b72737ce6f05d93a362ee85db004d39be34286dc9cb31abc37f4e3786be1bfa6fdd2030709065e08381969bef20943b74df385960d1a6e9c1d704a934fe2688558976b0a941a78eb495f301d406580b895bf1bf423c49058aea15b247bc04b0119003e007845707620722421c8f7033a210a47bd03d03424212425c0d91d19210e0cf905c9077068c2b147918f223dea415c1a901b2378239ec7570e791fa601880c3083e017a01bc0bf08c600dc042479185263e0a3c4d081204e06447ee4769807e02323adc59d09c2159a2e5c1ab01de061a2b1c5631bb5171e2e586f50b8d1d26192814c8e3313842b885950acd170607481a3030d0eb61d7851d0145025e12f8dd28073069c0e340118022025c01c83ad1d42004484e44d7805e017a269c6210c4a1aaa1d6c84b2011004600880d70072053c1cf893f002200e404b839f075a06943a49058875b035c1d643c58bc61aaa1d6c14f037d0e5e05981be812f3b6401c814f0022035c421839f012e06fa134c29f0589025e0d38f7e80c70eec1dc86aa80730044031803910863ddc06280bd212a439c7eb8075012e4382049d21f041d00e603180110072031405e809320e2421c7e180752102025e14f81a70e3d024e0318039017a025c05d82690022024c7e483971bee3f721cbcfb11fba069c1cb829f005a3b54398806104763b147f3409380c600e40628093012a025c05d826900220eb41e28df72156375c11890432112039401784d2878b0eb40318039018a001c1348097002242740e88ea904ba09fc12387910e4e0e0417d9109073e05ac0e18e570b810eb6031803904d200441d680c50126025404b80bb078a4024855802d01c6134e14f8391047642bc26b806109a61cc482181b11da9135e03a841f214e34fc38f44d383a2015c030882b0e62181c3ab87111daa04cc1d280b50a1a10421e2c0c5012a025c1cb829f034e3b543988075078a038c01680610e3e104c73781a7072e0a7c0e884d320be396417d8373067a092c3c48791074a1d6c393813324c61434303840c878b069c14f871f20610eb684e8063007209a400880bb021a0314884902701c600b482c8ef7012a025c11d910f075a00640259105083e01843988757248e04cc931850d0c0e39f21d6c0970176022c046825d08e6213c2f7910482fb124c205403980223ba40318269002200e471b408f89b2140a01cc039047202ec1c88df31ed100e605d8039047237ec7b48eb91d99) (ReplayFast.packedGroup 6 0x2d422b81ad031509de152827691830d8c4604563835e158a90ec4a3054e02e2395c72b228d486e31d86e6a433040c196410f89e2043a90bc0e7002a008c1fa90eb07e548561cf81c4a4231274153867aa41f06d42d3421583a20852906c04d024d481e9028d8b0cce3412902c6630cc233e2900c525099e14523ddc7bb2105453e490891f0a7624c2464c8c920e540b62bb850494972d0c65281071495333e669902d199d020601580808ed3145c8a740c981921da20afc04101ce057c09051fb89b615a28fbc1af0251477635583b523ab178401351c9875e3b228dfc619215d391e0ee8e46810302f4040805a9fa7126c2b285a68cf300b47e946778cee02dc33c51b98cd612aa8dbc5270a5a14cc69251af83823f140df51ad8ba218bc879d0f30db546862bd8508a33f13442795185a30a211a380d1dd0e01465e3c1820ea32b1ca436f434b8aca062213bc34b04ed462e17d8f7ea30b203c2db518380e2074438a51818bfa45fe3528508a2f715ec26c8508a2e709ac04251618b2220243b047518ea212b28aec1cd0419456e43584c8a2b31aec36e400381860a443e687a10e62000c02d51458d4a180a888c70d0dfe0e742e4510f83a21d3a886c29524c544264288c448f371dec3cd51058e4e083a87fc6bd1bda4702450c8a1031d43f641f90f9a3c2470287bc25909f543ce3e7883ca1df17642ff50eda3c20bc2875c57b1df13c4626c857b1e21439e35b8700a1cb07348655071833a41c2870d1e105d5437e3d3818ea1b7040c27d50d9a4e21cc410587cca1ab49f415a50d3870643463e5885aa19f478417650cb85221d3a864c19d2391431e35286a903cd431616d90c186be0d4a85fc1cd0532083a254c4a91ca339443f1403f807e032403450bd8032007c012913f0a0d1f563ea87daa173461c20550af8942102a403c3b108a11f762238673100e1f7284ec551030104de0ce80e5026d425605283b1009e009a843c565233d085614a8214a0f30a7413a81dd04a941b62ba844d0eb541a61f6804d0c0540fe6fd86dea037198c5e74ffd9a0a19ac57a4d018cc634027fdc0d90b913fe63318ce29fe7198c4d34fef8cc629527f5cfeb0f793dde1ad8f768bd31e8c3d687cf109217a436c4a619fde3fcc494810314c13fce07e810713613fbe4ac89fb01fe2d7a7f5c7ff0aa93f66375835b0dfd3f3e26c8fc78da61aaa7e2c70d232939f673e843c9f7f1b4c28f4f758d061a1484e4915834e3f5a47dc6b70db122ce2ec88b291b70b6408a82f8918f009c89f8505022606fa1eac3d507ca009a3d2c0150f49230e05e802b0579230603a807904060a22049c09300bd22d607f832c916718f42fe456f8162029403d80752129144e05880ad00f601dc34d85a90add0e8625c85cc860b20bc3f684f2806700cc19a83050742233c45a888f06562234199886105a21af42898891112714fc438c1031161144e434889506562234199886105a201dc438851301fa05dc1768feb0f5a04bc424889322b221ac44b48b185da22863d6886590921b723c4c2c901fa0bb2289c01b00260ccc195811e87430cd41828033074222cc35e807b0036004c03c83330656219445082c9023e21dc07e82ed0f461eac3d687f10fda21248ac88c70f12230443488c510d6230c299812f09aa144c7f78ff30aa223ea435c5771df11e2603d853f09ea0cb426888c30e3223121d0c32b066622c405680a50036004c08f8789073e0e4c1ce81c111b6245443588fb10c61ac42bb83a090d7006c009811f00ea05dc4358fad04c2408248ac3930036004c08f807900ee41e40bb901b10d7218c434886b01fa229a3c4c333065600cc3c489150486221248ac01b0026047c03c900510be01e481f8153212d1e2600d833300260cac08f807500ee22e43c489151f7d1e26199832b0036004c08f80af015a01d43c4491584c20994836823120d123ee03a80771f4209841328ffd04623fe247ac26504be3f62475c83f23c23b82473cfcf04c242fa45cc0791f8e22e40c89004917301d403c8fc4916302bc056807b06fa062a452c62d0bfd222629c886f89a213d2434c07b00ee15cc7fd486390de2224431810710d1222607f80fd114921be42f8873020621e219bc6c7237d0cb6267852709e90c1646888b9060a22240bb88f5065a15c42b988fb11ce0cdc168807b00ee041c17687a30f5645243f68f7511d6138448a906b0add0cb64688305111205dc47a88b905a202bc056807b00ea01dc843856b0ada23ac2bf84cd09b6239c85790b910de0cb4458810705da1eac3f68f7511f606ec3c4c37d0f1142e6363812f0a4e03fc28991b709e942be00d8013024e0cb409050ab89a214e4081909d89ea4266176908f8f5a1fba182c305111141be03a8079050d3fee26d856c91db01d403c8288860b0c1447680750036004c03c807706660cac437811f116203f47d08ff904ca3fea476c0750036004c03c8077066608c4195886f023e22c407e8fa11ffa09847fd4305913e01d403c8305113e0d8403a807911d90cde19588b080670cdc0194305857e0a12019c033003602b40a280af06e60c1419c888890bb0d8c42e506b8afe473a182c16506090cde056801b028a00cc19b890e916b0d8403a8079116900ce01988d69f8f01e403b906a806700cc03c80750dfa3d8e14488ed8462))))) (q (q (q (ReplayFast.packedGroup 6 0x7f4300539389c61aaa9c8d1bb0aa93d262d18f4906a54dce24d84529113040c444508983ae4dca550c53f264916c62d886dc953f2a7c5504f938d5e17647c94ae589a2422255dcabb15c94e3e0ff8604a70f4e1c95a538d8a6e14ec29f8992a71734d43328ace97a71af435c8bd2a70f14e429e8cca9a4f349c2a289baa70b0b2435e8300a45305748b34b3b96762d1c5c1853516c92cee9c292290a822cea9c2cb410a762d7295ac9d9133614d44dc5255a70e495495a9384a7130b8c1a85387a7164e249c3538b9a1e34942978ca2a713149429d8cb0a70f332c2918d4aa70b34542948caa97f31adc35e86b917f14e0e2ee81f30c054e062958b3ca6ff4dfc4ab853316d14dfe2a2852b12a544ae2c2866f088244aa9bec35306aa01e4171537b8a8a14ac2a08990a6f34de4299854719614de64c9852f13794dde85185af213d0b8e17082e3004d2ec635e86bb17614bb6976847ea6eb033c2645373853609529b8c1ff0c014dbe1d88452a6db1adc4584ffd9b3e199457e4ac19ffa198c3328ac0a3b7476c2aa536b9ad219945714af79b3a199457d4abf957e2bda9b4c66319d94d9e3328aa68c7f1b4410e85d90c7e18aa9b2c69b0dcd434e8698702a6c717742ec90b8957719943318abaa6c318b47af535f8c5612842044e2583d238929aec66515cd4d6636b9358a6b71f141c45359952a4d5e98c8d9ca023070c80851d38a42474a9aac6eb004e0b848ee4f438ae63d0a9a9c3b10b854d466c5863519ad4d3e6c5866915e933c6424914095cb33c43358ae4996b14ac2a08cb4a68b1bac9a24d3d8b0a34f29a6c0fd25914d2e36885e10d554d262c585851a954d1e2d18353054a09529a2c2db1f9d4d0e2c58d44a683132c36e533f8a5e351299ec57309b6140c79783b1009e0fca99dc0fb23814ce62ee81f30bfd4cde36e81e92565340e35b86b91a054cd636786aaa6670b6c1b783509797198c5e553318da24772997c57309b64cb6028804d0a114cae16d8358a653040c27a44f38a6a0f2c279532780a20fd28efc2c91062477a992c103259d4c8e07f896090a706244298354a64320fc07e90eca63f426427d472f8c6614bc39786dc9033206441e531d85921b143e74b7f8a6e2dfa98dc5d50cde183a762c6050bfe0fac7624edd9dba4502983c7750329341e03e819899ef1ae49834ac385920baa55fc6630cca2b0a54fc6650cc62a7a55ecabd157d2bae1ad82db06ce0d4a55fcaeb0cd2199c55f4aeb95d619ac67b4af795ee19ac6834abd8cc619843328abc96a319a45724aa1954219ac5a853198a6e4c5e08392cea62b0abc14153138a6e4b3a988c66719154b3e7ba92cea61f33bc6b9866719e133be331866119dd4c363308c5ca61713a40c28568a61301f414553078c5e1b6a5c3cb4f0cc62e1a982d1db09f1474e2c391d2a6071bac16d8fbca6030edc24c8452a5ff19846a250558cde415297ecdb110b54bee0fd828290a706244294a6d8a4a29b276ec2c91db94be62bd84690922140c26e84db08ad38de3758e36a5ef02ac22b52f5831e0bb41648ba2a5330d8494c52f3a5661b7295bd2b723fd4bc631a8b44a5df18d452652ed88ae12442404139822604e2975d2e9198a151c4e852e98a8215144ca52e7816a0dea972c6830e094b8e6638545132d34f62c38d3ca5c303a408f45c18b8217226a3c5410a5e351a949d2931b394b7e011801902494b763308d92897712ec05c51cd8d6e47327eec6ad1fb94b6e27180268e531ca436e51cd8206473296cc6c30e054a361df8456a1e7175435c90f2a3c7063c8f18c4490af4a3442b52d78a6e14ec66452d587be22ca969c1ab25a303bc0c452cf8dba48be41f91e104b248ba966c68909e94b2e1e08602a5931e9c8e052c7878213e2962c64925014b0e3f692c2a4ef0afc93b52c38a6a13d2960c23905154afe3378cd4a57b19bc6bd52bb8cde34c295cc107020624ca95bc66f17194ad6295854119414ace876883ea563009c17192af89ca1aaa956c10702062472955d1c11ef60e22954c63522114a9e06387e09dd3133c77452a58cc231a2951c0ff23994a863308b7ca3eb47d427d529f90a21b7232fc5d50cde197a94ec5870b654a6e315864108114a6615f828aa52f12e42e24ee9820e3ba294ac63f0bfd4a4e3308d909dd31aec77450fda1fa4502948c3eb251f0814301528d90823112945ca99020e34da944c1a301714a1e8d991c0a50b040c0838926a50707ec301528183f6181293dc5350a6e334a93cc1fb0bfd49de0fd828aa4db019c0b85269a48a2a52933c64b0c0949969268c92a4c70774151825aa4c3041c806525b8cc2353292ac5350a6e148465c52518a5626aa926c6611919492e160828aa48b1984546523d8cc235d291bce830b5e3a1a91ac6611a5548c65c6866f172548be8ed84f4a45314d429b8b4692bf14dc29c895ea42b2e248f9c661171d12a606284a88fbb12343ee48f58d8647ca087c03b021d239e47a88e6a403035c90a51738d76480201ac03522e5460e02b9182a13b067c84e4fcf8d623f3a82ec02f20b940ce3179032a07b036c81e5051853e41422adc4d50ab5112e246844a9fa706bc7e9434b835e0d2a289c6cb0a253f861558fe09097033c046482d8352212a086c0d7021920a605e882c800f001c41452218dd21bac0c680232426) (ReplayFast.packedGroup 6 0x140a957d2af004d128e2519422859b0b34176474d80a6030c147874c85630ac4938413989b60b6c0c281388fab161487343d1874e111c3ea83d0a94f48ec1d8818aa94b136477c8503009e05d2a51c4d91da952864358577293f013c2814511a34e133c288549d8946398aa4dc26b017e4662a4cc79d0569525e07480ed0ad150be03c82a7285d525605e805ea9270a9c12d54918926103aa47c57b0a15145634485149ff73fec2e241919c8a06446f1548d8042047aa45c01f07e552260728132900f126c403527d8a9a0622158d27d0561521e24884c48e37488438d5485885647220bac0e702e9520e05380b509894dbe248936ea9031c3490c547d802a51f2a3fc1af030d1c4e14987128f1f073c12f878ea3070a548c1547d80460fcaa3dc02500460b941da547988d213129bbd377214106ae07781aaa8ef12641db8410a52b182c85f878b104218da8cbc5d92529460e8c19196a8eb18bc30954558cae5152a39c0e7029151c60d8814aa8df030c86a805e88ab014422a8206a8db12142555337a66e1812a35c54525e551a60288206a8cf1c244135465843602e2a31c35d05f14f6607f84fa95931a942b4856d077e4dca49dc6a90d3a147a49bcac9127614dc49b4ae995a22ba429c89429593151429f8ac895bb4f6456e48038b2205fc91c8802a8c315ec240545f8e121b9a793c5251e4e4762634cc83268231a2853c6c3214e473aa2ec0c709551c761d3803d0e3948ce0d39232a8b7146c28b81e29cd7014c73554598342143c9fa4de1836a37821cdc19d02650e3e1cd838f0dfd1146067849108d6023400c8450a89f513c3e251fb8ae647eaa2bc0c300bd51562f5884ea1f343e442a5453a38a063aa28d2fd239d513e3dc944aa89b041c8e0544b85960d0aa24c545284d511e3dc8340a88b15ec28153418a6e4d02a21c1511edd510616587ce9f933f2402f543f85a20c02a01c08d05153c9e793883ea4ef0d8493b52978af24a5a01ac0bf006940f6218903ca6b715c4a0150d980ae436290dc6c9243541c620c803100b91e1e3c3873700b60014107427180de41c2137c26f04e24d6a90cc5770b99426690c82cb213150f60fd90eea877010403454398c861b9aa1bc21b0c5550d62fe933907a950ce083818ea8630d8c37f43f1809e0fc2a17c0d91ca950b68f591b5031d50ae6fd86daa8530b2ca13c0fd1161509626880ff09ea46f48f55423854241229b8c2df05ba17641fe83d526e24e62a10cd9d0cc6342aa0fc85111f5507603a807b08fd506e03b807b0ad9506679d817d08f1505e0a09415a7da147aa09c22506314abe9cc92ae861f0c3c355541187ce17f2a07c5d9281b1b4410e935ea817176c1ed85fca81317740f9821705ba079aa03c227063150160da8378a69317740fa85fe9a874d246a18d5ea7271b4c9c94ce18a8a338260ccc190a8e25faa01c5951ed1477626c91dc9cbb39746da540187b64ffe26e8508a1bb1a1438250bb84be058a7eac07700f2168a473c8e721ba3f5413590baa7fb1ba49cc8fc6a7f712542d44fc789c23f1a2b5c7930ad506ae0d58146a7f306ac0778144a7ef170c2ed83b10c054fce9f9900ca7eb038409953f3a08a4fc60a88f6ca7df0a9412d523ba476062a3d3c7a705d54f0e05393c28a9f1ee4418854f06854fb624f840a9dfb1b0c77e53eb889e11e29f4d3730ad91cb635b872d23b14f9e36893990d550a7614e862aa7cb0ebc85c537b875e4f8a9bcd37b26f103ce07986aaa55f1b4c95753e385ae0b64013539985ba4e6255ccab915d214d456853e1816a102a9ccc2df004d264e4c9898f0a8a328a4c9c53f0a6e264a8a6c6b722991c0635b87008007015c0015387894e16da6a1c5871a854ad69c392b5273234929efc8db05f20b5c01353dd8da6139416f86aa938f16044e34c8998fe161464453d381d603b435551d38206474a653c1a90b512e8616582c91741215e4758c4486d7215c873436986d20daa559c533136d26e64dc93d30a7a149c65c49b59a6e27942938d54926b26d429d853f126926d65598547126d265e4da853b0a7e265a4dacca70a8e26d29edc53b0a8e26aa9ecd3d90a4a14fc49c53d9958e14cc49b53d785d213e29eac6cf0c5526e668a89b90a6232aa9e9c99b0a46271256ecad115ba149c4a153d18d6e4f3e35d8d56a79b1adc35e8bfea79718bc5c653c98152029c1bd53c1875e1032318c6311b314ece36093b2879b0f349e053c795f607ac5c850d1a1a21c0a9e2d2fd25b147e6364870923f14f0e05585aaa7830f2c64f53bf897a12d405c53bd93a214cc6a253bb8a5615144df4b4b8cce2d2a9dcc6a5276f13749af53b58d9e1aac8eac5df23a90c1635e8304a76745242c58704a763162c42853af87ae14228eec6cf23b94eb6594884d164d4a7e35b929e95eb19a43308af48bd3031c149925e860b0b243e783050bd220f417585ef0db1477e35e91dea75714fc29289bca7234e443d153a9879a0f2c64e52bda57a36129a7c2c902060bb2744c04d1d112bb69a786650cc22bb29d3c5850b0e35027bdc3851ef60bb225dc4b309754e9607d84faa747193441353a18b0216ca9cfc51f093e169a84cc10321314e7616490aaa737040c98f514da29a1b729ccc54319554b1e26882f90c0603ec96353978c8e209a9cac0f30291131e05a84c68c03)) (q (ReplayFast.packedGroup 6 0x47943154211839a0842254c6bd1bda2b0a1d6c46b019e521a070c661132d00ee358803b075a038407e8a6681c31ac43598b62807700ec07084a885d31a34349859f0286147a070ca4b0076038417486b1020e26da174c6b10d661abc53086ad124224c48a7891709e213bc201892b0ba21ae436d91ad107e0ba440a85f289531acc4ae43ad8d5a1acc29f810301fe2802070c6b10d66248c5b7853f14b603f45ac403b866600ea04ecf2300a252d201dc03b149608f40b78e8a810710742118f1e807702740708083029e292c35786ad00761074791864f0c3e186411a823b0c0e3aec7928e9f1dd642fc90f867880770274070808314961ac401d84a91e4500ee0a780e1013a00ec0308731248e020c35786ad0d62193c30f8619046a08ec30383ad09523aea1d6c6b1075a083c0e68e9f095313c465443ad85320a4477f439b839a0bfe148820e810700ec346869305fe020c0b28e290a3e4722041c6b10d5e0fbc23980fb0df205c42348459029e1bcc349849323920eb4a5b85c90ace132496880bb0322016c39980910106378a17fc6b10d5e0fbc22c803b01f61be437986ad0d6652d400b80130096014423e8dd11e760bfc0b885cd075a2cec0d9839b084639fa1cdcca3020e292217fc325029e292c346869302ca147c17f842300c21cc4399873b0eae491c04887e50736388c75393f50476027ca2e8e98873712a4113861f1fc20e6c77d44a98d221a34254823f094618aa254c6070c3208ec1cd8eb3217e3bfa1cdc03515b2380217fc6071e6e3a8c6fc861f0c3208ec7608f391de20a64a4d90be81c3027417f839b1b8e13c46d986af0d5a292c6ea864f0c0e00ec37d86b1064a08bc11d8db71b7e015c14881cd041e1e0c04894c5082a37340708da3051609ac01a83c91595038624986f90de6033c26484c508d6372403983a70e2a03840718da71b560594a5e8f8287370bfc6d9809d0d5e1ab45258dd50c9e181c35883ef08b208bc11d8db71b7e0a440e6820f0f06024401a8da30096396a17fca4b046a375201dca4b0d5e1ac4014802d0076375472d8dc685d7348c0d9d2371cfd0276033809d05d6191419280fb02e2104c37c86f3085a10c42e681b305fe11647438e791b5e39fc01d9237090e12a20d9c6f90d2614740d98f8328ee15b217fc6f90d264c042b392d30df21a4c2b386b11d0e39e473d8e451cfe154466f42eb94963a2a131c47311ed043e21594d6813b1fcc3d2832500ce104c0a78a4b093e147408784f109de0bac01680610e621ce43ab872305fe38fc07093f50736027404a8e5f1e2601dc7bf90511dc6098c77d42ff882600b40308731248e1d5c7158053085a10c41178235047638d478f8ebb1d3e3bac07093f5073604d406282fd039a0a4404d8e5305fe3c0c7e4820f1efe1e342eb8ed71e4a20bc7c2865d0e410bae6ea842d1b8d043e087802d0d621acc5b1806701f61e943f9851d0d62100c1928413029e043c03087370fee152c5e9854914961b6c42487cb107e478439887570afe52dc38b80e105d604d238bc6af0d6238fc21682351c6a388c2f88d2a85d70b2435786fb0d620e140e2920105d631a406581e903d60a2c555410f80ce1e943f9851d064a104c0a78a4b1baa369c2168431045e08d411d80e11b8e37346db8db31b7e031c3cf8717231a1fdc087839b026a152c6e188391b5649ec7bf878f1b751e7e06382910d5e1ac4359879f1a562d8c0f582b48fe71e94346869302ca147a3d2d4ab0a93104c0a785ad29aa16f43d294b30a921fcc3fa87f70eae1f8c39b94b100ce104c0a7851d29b238d471c8da720e3031483854d9a7ea025404f9273095e3732a59c06729aa16f43d285ad0826053c2788dc71e3e00b406280610e621cec3ab87e52962147471a93f5013e12ba3d2d4d50b7a06dc2d680670826053c52586af0d6210b46ea8f37005a018439887370eae1fdc2a494b30b2a147471f80e127ea0e6c04f8e5f0952062422c87a496df1ab43598b6ea9ab1be437985c508561be437985c51496535427894d788623c8aa6ac6f90de617142d680670826053c52585490fee1cdc2188f231baa00ec03054d38df21bcca68c1b7299f166c2e454cd8df21bcc0db81b50b91532e9688f4896df2dbc35686b11a2a041c539527b8d7a50aa55cc6b30d5a1ac459d86af157207ac6bbcd2d24f635da662c53b29952a26662927b1949292e5448a4aa997150468f54c9808a359aa5ac6af0d62359a525d4b50d5e1ac452594c5298f18d46954a4b8d5e1ac4359853b14961acc9788107149953163588ca8a9871ab43588d36a9831a3434981a9034a147aa5dc6af297214fc4ee94b90c5e52eaa5fc5370a7e275aa5dc53f13c12a26a5884030d5a52ec6cc86af0d6652e4a5f8b85020e2a22a5fd4b90d664f2c0838a90a97752d431794b929761abc54654bd8a3a1722a5dc6af0d66041c5c454b98d5e1ac4695862f1a6152de3468693027a147c0d48170a96b1ab454c86ad0d621acc69b8107172152c6a5894b38d662db40838a70a9631ac468954af8a7e26faa56c10313c926ae37c86f3097e06e42e649238d621acc4a98923020e26aaa55c6ad0d62450c6aa4713818e1c4a98ac6d10631115e89d838304824c521dec3bd0ac2115a8fbd1f70acd3a6e00b8e9aa4e3030c93854a981f63be2a11c57b07ce) (q (ReplayFast.packedGroup 6 0x1f7e01784a2808708b43ef8fb30866010a3efc7df19be08f47dc806b01a212846518fa9111a02e40d38fac911b337c7d3823d1f720a847d580c70466074414a8faf1f4a244c01e825f0ce61e6e3cd81ee80873e9c66f8ca31f52074411e8fb90fbe03440b7804300d23e944898019005242bc303910d0f061dec0f782391119337e66f87df82de011406887de99bf08f47dc8fa71f763ebc7da841b04663e9448992949947128406889151f5931ee035860b1d023eea634cfbb01521224247848d1f663edc7d88403233a16548b843179f3e0c5c7d64bd3851e19ca079c0f101e52dbe90f805e95d30e443c64aa9828a3e7a158c28f04be0ac4724824483cb127c03c8017004a0794a2d93e70821128e1128fa48693026404f8485090e12247d88fb71f7601eca3b84a306923eaa44ec02f1057031402f4797818e12ba339c25f05690a5e14b82470f2e19ca24dc49b07791da605582a504e60b122b0c071221d15767bf8fa0869b11a49b742778aca4672049c0950c1644343c587c104ee19740498fb084ef01ac3ae8489091e3ecc7db827703a23ea4152882b1f4509de30582911552083c3c5882115d1015e14880570e9e439492f81cb03a23e9412e8fa904ee3df4720834d268d000630580011139024e0cd8093094a03bc1c7cfe51f4503be24c860b1fae3ea40e8910d1552491c12f87311f4a4c042348faf0fd208cc7a64093a33a3eb47d983b70c16027c0cd806b0522377c6ee80931f4206740cf8fa31f3e3edc28e85610aba51dc0b281470296005417d93e704261e2c56487e508b25172049c60b013e15947db81a11f3e03bc82c8fa9221a1e2c3f287c1095e162433a40018002002c04943498c0e06a424f86270c323e9c7dc829100d6188441580b91f6603447a684250c4a3ec41c783488c4b01cc2428e20871f034430c838f08790d2624f81a90c323ee40358621017203447a686271f4e0a446ef8ddd1ba2147428b8f9f1fce134c91383491f5918861568fac88db1164980438f88da18843128ddf1bba3eb40d482ad071e0dec1bc82db0d5615843b44ae98cd218da4fecfa302ca1e047d649939de6512a49bc42d237d243e95a890993264e342a38541135d240e49089270a6e24c247cc9df151e34bc62194251ac5238629f85451a3d206667b881911c123be28b851b03bd239e8a08bf491c31744a3a48d582aa055c7f6488f86be223a469c537165e14dc0838a38919731bc52081071669232649b8ae8918b21dc4dd48bb82863efa22dc0c51ca2116a45cc0c302aa31ea454c05107ed228e023812688b7116ca36489d85323882235c46b2601225e02594b4911f0d5c0d6835090ff06dc2e448799256298c08189fc8abf06bc2af921290ef4ae49918a02824b169c09280b890eb03d40c3480781aa50ea236c46d0aba201a439c4d92669218e21585fc80d701ac43e47498e9205c2035c8d70c5a01ac0fd860507be217a035c8dd00d618b4319943d120521860fe919690bf2384331890890bb133c29284f486ab01ec03c807706aa0d6437e86a90ad91e4e03a807910b91c2e464900c8ad70f847ac8f708a2715ec1f3941c863b0f8404741c78aee3c12035c06b121d049637480b1015a01ec03b856a80d7239c05880ad00f6007c00d8013003a01dc31681252172104441386ed0dea144c3c981c7067201aa0e3c84d11f101ae316801f024a02c420888270e161bb428986f711ce0cc41938079015a006c057885300ea3d8c009801b0242218c0e380ad014a0714430806b118a217c43c887f10ea4e744394125867202c400f812508121b2447380ad003618b443b886909b21b9c9cf86f5294a0c740a24877824a0cd447380ad014a071405884c90662004c00d8121014a01a44318f552016109446e486780ea01e437b8288838f02b405281c500f24012092c33506620492035c0af015a0de40354125912e100c36480b1003e006c00981251c961bd437b8b6f0672047c2828f050a161a9494d8227015e02b41bc807500f20074143889d28d2223a092c339112e100c47380ad014a071c009801b024a218c03d886711de22a416588771172232a433c8a311aa219c4699099117523be009801b024a218c7bd88a890f71f141c2487790be21ec43c909910ed22a603d8873115222e645c86592011225e31688970162007c37b8832912f02bc056801f002601dc44b837b26f9239e058801f0c5a243ca33840923f21042462c8c5048623ba44bc2db1fa9225603c807705b60d5a448c0af014a0b12447c07500f2239a446c25f1f552186447889510c22234448939d112d244e7d285ef1f5d144e05880ad00f601dc289945f0dce1bd42b5451380f601dc34d85130ae215b247cc6771206238403d891311f2242489588f296df02c4057867c96b31bd44134b3b80f201dc1af835495b301e403b835d1e552b2e79d817d08f92aae2bd83e722fe3bda482c02309ce2414a3f856694970d7c4cb82512711265e013818526f9165e22685970acd248e1f6928e90730a24066808c905f17740fa8ef6902b0d8c0fb82828fef43441c247f5a89e0e123f9c6f90de617323d2d24f10511e7e35686b10d661e3e5c894ad1a6d027620c809c80673f5401947218c5e278238bd22302691c569e58b888cf3205487086870be5175e1c9878c8a9703140618ef08a93) (ReplayFast.packedGroup 6 0x3ea41a78253039a3e9212bc06b12260776150825683ab3eac66f84a109323eec7d8831703aa07747d280971f510c5e24c8fb1093e3edc2508fbb19be015c11083170fbe0dce2128372862f068418b437380a601cc1498483254e39ac80b8029075e461a188c2271f6a108c24f89131bbe37747d58373082214744778f9f1fce1e2c398875706da39547d08077062202e21b9c3af1f5e00c41db8fb11f6a108c22d431186e6015c4898fab06fa053c1888fe686fb1cc47158fad015208947d280bb12260c2c110913903960ac47d44373894600bc05d805e86930a4466f805712261c9439392730e2e053c7f382fb02890c4e66f84ae82673ebc0188423094a016422d8fb1026610f479d41338e761f9439887570846015c24c8f3b28ee16942868faf0f2e3edc28e8f9f1fce0c4c099834b1f850c4e04f819d0f423e82155c41d1f5e124c2d242778776180a021cfb9026a3eac7d18fb519be125c1a480431f521cc41b98fa7055609da021c0431e9a036424b80571226377c6ee837d24e6017c0a78fe7005200c40178e1f028e3ebc7d28313061210dc2fd915b0fa10df620e8faf0c3216921b9d247221a181c6d48fac8693244ca1742778c3619ea10dc3af126d04d611d8fb8826301ac66f8fab1bc63ecc489871f19be394204cd0591f4102568e18fa080c3036c714401d80ae0074009801f00d63ee430c84312171015e7d687c11f3e015404c8ddd1bbe018402b8fa7012a3e840ce867d00de04d492e9239043618a4311813105f6037c011801500360084489837d067a0b8c958875d09d2060473d919d0b5627f209ac06100ae3e9c10d801b12261e0204ac0f501ee1d7202bcdab1e9a0184303813105f61f047cf80231bbe377402b8fad012a06840ce812d1f6e3e8c7d0849f072603d407b8f7f1f52443492387311c8a49ca02bc023003600543e081311f5a19f40308607013236ac7a6813505f6244c02b8fab07220dcc171871f1f66378c2b08fa91efe3e8407c806f09ca1d3c71081cd08263e943b4840880af19f466f809900c2181c2b08fa902623eb417d805704ee01bc1bf855c84ef337c02b82b7001644143ce4135853e0a947d58fa919be158204ccca30f823f9c09a8099013e120c03086070f823e7c33e80df004649cc20984090a1a04cc8c687871f4e187c63d413580b2027c241813105f61f047cf80df0e621d5c92381330a1a12fc7d984850912121c1a48fb11f763edc13b8fa7026a3eb457480dc897f008c24180df013e1f047cf87310eae04cc286840912263ed42878fb71b4e12fc2d44da78e62491c241801b122602e409a8fa706db0aa47d6413580c2181c489910d01df3eb47eb8fa880c31f047cf80df004603bc208840b0a1a04d47d984331e9a3f9c030809f013204cc91183bc80c3008c077840b026a3ecc2198f4d08563ebc01887c11fce104c208850d1f3e037c1b68fb7034204cc8c6873700c10db601180ef081604d47d984331e9a10c47dc801b12263e8c7d68fe503a6024c7dd4135804603bc20587c10cfa006c6d58f4d1fce04d404f8fa31f5a41441b68faa8f4300c46f1845b09563ec422c908686db3d346f1841324e61ce439d87230fca46e415a4135804603bc20887c11b563d347f38de30816104c2868f9f01be369c09940ef8f823e7c33e80df0906127c24c84931f6e3ec47d981a100e6378c0778d1f0f4103be3e08f9f093e03bc7db41318f823e7c33e80df0262120c24f849909263edc7d88fb3034201cc6f180ef06d904c66518e411f56337c01181310816181c20487c10cfa3ed47f38135231a1cdc3c38fa70c3e3a3c7dc41318f82104c098918d0e6e36ac7a68e411f563f9c3c5ccdf24e50ef6218842b1fce3ee49358fae84ef1f040108489090e3eec7db8fe105be09dc1de80f88e2f515c002820c8263104c3e08f9f0046244c6ef8ddd1f5a04c404a809f034206747db8fa31f42010c07a80f71e9a1c5c7d3813508221e2c2698fb31fca3eec21880931f7104d63e08f9f01be14347f381348f1719f401189130822181c109878b0fca12bc2d685a88e2f025438b41318f823e7c06f81311a3f36ac68f4e419c92006c4898e408e2f1f047cf80df0046377c6ee81a1033a3edc7d18fa1008620ec07a8f4d0eba1044205850d08263f9c38b92729d03089c7d34e7b893e12647db85511f613956110841105f6143409b4e519f56392614f8fac9c8b104c8c48c7b98f63ee2000ce211cd6000430380311f7216947d747818176378c05c84931f65095612d90c104a91d7631186290d5519f633e87811f760a4c3ae49fd9f6e42747d84781894219f414692588cfb0a347d382991f7619f47d3829909423eea186c14f1fce3e8c18687808f8327f41868fac8f2f104c2d784870fca1e5a2c4c60b0532083c3c587e50f821622720c0b91c73035c7d14e2985423952711c4231f69380600c80689bc703146514dab80863e8a6d3d22324e5000614c80009227244c7d64d1f9fce3d3266fc0c319473e8c0218f4c98f7109c7da4913834e3e8a3efc22d1e991d761138faa8ceb1f7c93740ef8a1e3ed2049c06b01723f5c14682a9053e3ea47d38fab00e2074463d820f0186432c3c580930f8210943ae8fb30cba03bc7d845898532120c24f8493093219d47db8fb31f62109406286250b1212ba446c1b10299)))) (q (q (ReplayFast.packedGroup 6 0x2b5204cd13b1d5a091c3b6817e812b0b4409785330e59024e1e08f2680b7080408e82f880af07ec8cb4043855a413200ec46f26a50036074818880170e9c7ed4003999e40cc66d40019f46000406b8fab00063eb41478fa905263eec1488fa70616454a001c0010006002c7d18fe5090e12247db8fbb0bae3eb2005c00305f6002c7d3809f0f823e7c00080bb1b563d347f39226801700041c78dab1e9a121c2448fb71f76189c188400585aa518a001c00d1f46002c7d680031f4e001418a80011fca1f047cf81a11f6e06747d08dab1e9a377c6ee831110761d72002c001001600143988e2b0f823e7c0ce8fa11f5a000c7d3801d1f5602ec0548dab1e9a015c48990591f52128c0e782b080173eb40018fa70016000405d8dab0cea3d32005c05700e201bc04c8fa880073eb400183931f45000e6d58f4d1226000c7d281cd000202ec0548fad00b61cc4923820d05f6002c715801d1f560ac47d4820f0f823e7c0218f7f21b206747d0400b80063e940e6805b0e62491c1068fad000202ec6d58f4d00a604b47d187cd0726002a02dc0031f4a36ac7a6802f0f82000405d8fe700b5000e3e08dab1e9a3f9c001400b80e201bc0058fa91f42462c1064003800202ec00e8fab00060dfc39a800480073eb40218003000a1cc439d92470fca00043e08f9f1f463f940d08fb7033a3e8405580a51b563d3402b8ddf1bba20ec04980950f423eba04ac051075e009c0e581db041e146c74b409380023e8c7f28dab1c463d32002c0011f463f9405d8dab1e9a388c9394003803a3eac3e08f9f000202ec0558dab1e9a014c3e68ed1247e000c3988727000a1434939820f082649fa021c7c11f3e000405d8dab1e9a01c4037809b1f523e848c59226803b38e4000400d8f82347a000c00d0002127c18b8fb6800336ac7a680011fce36ac7a6813103aa3e9c00680011f3e3eb400e8913033a3e8403b81a11f6e074c7dd80931f723f5c7d4829119be010c39c87230ce608d47d24001812a00047d9813103aa3e9c1488dab1e9a015c489814d028e0bec0a780430e62491c1068213000a181ca3b87431f62094c7d74043812a00047d98dab1e9a04c466f804324e63ebc2099274812b00047d98dab1e9a04c40ea8fa719be244c7d68fd71f520254303910d248e1cc47da830d1ced02567d6800d00023ecc00e8dab1e9a04c466f8913012a3e7c0ce81a11f423edc03b81d31f6a3f9c7dd8423012649cc7dc85a5026502560008fb3003a07547d381311b563d3428e8fb51f6e108c2d783490fc60c4a006c0951f52007409881d51f4e0a446d58f4d19be014c489800d1da201cc7d8849901dd003604a8fa912260034077cfd71f5900363938dab1e9a014c0988cdf003a07547d3829109323ec4039925d2472127c7db905f0f320adc1bf80b7012a3ea44898fad06f63ad417d833d069e08347d0800d1cf6060204ac0011f66007409881d51f4e0a446d58f4d19be014c48980710ac23b44303872500863ebc1d780951e7642bc2058fb11f7602dc32e871306fe1e547d640959b563d3409881d51f4e104c1a440438062106441540018002124c489804300d6188405c4001892636ac7a6813103aa3e9c66f891300023eb47eb8fa9012a181c8b28faf006203bc3ed87250e4e016c096838081df0dcc24980950c0e102c1d281351f623eec48980011f5a3f5c7d4865d003a015c22584470a9a116426180ef1f6e067c0c48fa081df16f47d14095826a3ec47dd849312260dcc0008fad1fae3ea432e81d51f4e074400e81310522015c88687831aca1d1c125833d098a1164224854d02f60252000c493003a04c40ea8fa70522337c48980010ac203ba000c13103aa3e9c1488cdf026a3ec40398dab1e9a00747dd849300020db47dc860705563ed21b6cfbb092600746d58f4d12260db21b9cfbb092600746d58f4d122610c47dc836d81263eb209acfbb1f5a124c00e8dab1e9a04c40ea8fa712263f5c0498fa91f7210c479d8607026a44347d7924700621cc4a2b841d1f69007609881d51f4e36ac7a68cdf1226120c1b68fe71f5a3f5c7d483731f6600741be8fbb22ca12347d78fb100623cec02d84310e623ee492383bd8c1644321b9c3731f6e3eb424484851f763ec403d81d286fb244c00e8fbb091a3ec47338483026207547d38cdf1b563d341b68fad1fae3ea43038c69221a37449238731077900761b98fb71f5a00740e943739f5a244c243848f09163ecc7dd8fb1055a399a1b6cdab1e9a04c40ea8fa700ae244c6ef8ddd06da05140a382fb0a3214747da8fb7090e123c2458fb31f763ec4021801d076e399c21382a71f520e04923873128ae1fa40148faf27324cc48b2436d82ca3e8a096c2fb00ae244c0a7812d155107561b681d484af0ebc01341d583aa3ecc48984930172007c0358fb90c3e10c40be41d582620abc489822f1f7201ac05c81d51b563d347dc813119be015c4898627093e12642038fbb1f6e3ec410e8219029a095c1b943178f82095e0d08f9e826304c47d54135886e51e2098c1310269094e20c845a83bb0734017882b03de1dfc39c41319d0204c403589130c1607747dd4211842200bc5b741319d02095c7dd806b122604c472480b882630a640358dab1e9a244c05b81310e3e127c24c8fb31f6e3ec421286250b12067c0e88fa11f5a) (ReplayFast.packedGroup 6 0x2e9c5868bf717fa041c68f45c1a5fa17022f9d44b1de517068e784c397e619845fd424d89c21bf41af86f7183a21341268ef9104e130c3218f3a849b307412690ea88df19844f1424d983a13841af86fd0986093419280fb0da639ec8368905109a0d8c1b086fb0de21bdc28185c11a1e529478c83c108de3cec07593dd0b3e08742e7812506323ad490a828503d20bc43d487ad102e212467f871f1d9a36749a885f28e3f198491e8d910e3e364a67fc9e3106f19844ee424d983a41b437e835f120a2134270941b06c60d8437b833b1df23cd428185c1294a130c0b6816b03e211bc23488370b3e049406e8285049a02e262ec089023d084e6ce8d9f0d6e084a60ecf631e5e03ec37b8f4d104e39ec735836306be0d846328c5d1836198460e4c5d9cd63df41b08cff21be317267fc18f0f5a2124735866119ee100c67f4f7d86c647cc5a74f639cf60d7c37e933d09c2130c722947d0a113d3673d835f0dfa13842818f2f098610b499e4c6596aa308486f8c649cf7138437e835f063a3d0c1ed83e71cf63be2092c2b90582049279ac4e128363c9e7148ef89cf73c9c2614e6b9cf63cbc270835f0dfa130c7358e7b08b20c7428183db1e4f4dcc78cc4e11ed2172c41b4e7b9cd63c6473d4307860e0dd278cc6f707f31b2c1fc4e7b8cc60d7c78c8c471e4e198c22c83611cf62a6469b8e97192939ee69a85371cf615fc2ca8a831b0a041ca2991e69e4f3c9c79a86631a6a4c5c54a4f358cc63672795c3c103013c9e3318f1986c62e3a779cead16193bb65468b891a564c5c6c84ecd987a322c86f8b8e9cd70d841af83630cce39ac758ca8d187e32345c48d2b1d2f0b2c0838f7a9bef06546fb944a9d1f2a3461f8b891a563a06a258107260e1ef273dc4e10dfa4c042b345c1a6b616542e04e7782e63bb2735c6671e5e03ec1b18361191a2e241af90df187d39569778a8c9ca33ab41a08ce924564432724ce29205939160d7856c81eb03d40c64e41a4b6354a5f1c6bd0d6e2f8a71ccd431add38a60898119004d244e2bb8912892f036424b46118d7e1842439c6b110e5241622789048e9b01c43a64e23818649ca44ec4251139016e1b1805a9c4315ec9d745978ae2165a70fd4b92985379601594949bc70a7c9194ddf82a651626eec4d92941374e25086e9233a398c0c54263819e098a6d5c6b123b917a62bb850a891312242f4472f8d761cba6d4c15327e1369e2ba93ea93731ba47e3478b8f1626e21d0c5790741363e2ed93629b0f0b749a54cc3875e4ffa657ccaf1986161c65e4d45a2c24fd223ecdd1239211f268fc62f23c523de06588f69a2b01348eb4d0f823e048c0278f4299d30674a44480782da201a1d8c04b076211bc1f94491892251e21ccc1ad1fad0e361c683990dfd337e1538dd2999f15dc38485c4994b15e425c83df08f1328e1d791fc99430e14901871e871f04bc1c74c7b8f723ab2265c4cb22b131a63a1843c96df087c0f34ae985a20cda224c64b08912b561e9850295530f7c4fec64b250126ce325861a935307ec4d1cef70d4a508a4cfd2d500ae2a7a4c8c6af22a9263e2bc8e3692b7190c41349378aee171224bc4970085244ea5188ef90d61364475c7871ee11cae07f872b10b921e66fd914690770d8415f92fa90573fec26285c48fc71dfc89c83508fbf041c0ca47db9ada05dc54d47cd9ade05dc54e47c19b3219bc6ce47a18aea113c1ec847e8f33125c26446118baa19bc308479798e2041c521479580323b223c5c78b0a5e4f6a3c5c78b0a6614fc650478b931e14944c8434d864a0c6c091415d89b621a437486b110d616549ad8719294203a41d8834d106e171c0ae85cb05b64cc479d47878b8a48a42e447818bb24cd2177c2cb05dd1dfe15482208edb07448c1476982ee47ac6fb8eac8e9f013c6f2473584b24f5c418472d8d6e51aa38fc54523b11c4e47591d88cfb31bc19489828cf715048ec46758caa511a339cca50a7e2652318d3a919520f24671462981fa040c519462586e6178c8d88017023d188e357929127f9188638687090675186e1ef86048baf479c42a87b90ff647c20d7c187031a06bc2b3400b891a002a2e1c063081116be00b802102410e5e05483968b570bdc7f1458990f2162407f810712b516264d980fd16c115863868fd88abb03b496d45198cce198c6c744c3a3ee421225fce8d0406180a257c36304064f7a251c0471095023606580470119120e031840c829b080c37e814d1e6a0be222dc58520ee1552225cd431b0d000e001844b0c6a18cc6c4444b8c6236421dfc3bf0b851126a1a93391d1a0f549c7444787d2468221bc6f509010e3e36f81590eca211a1c0c6f70dfa53421bec6b71ad90dee1b18f1886e7008c00c811e86db03fc08189f886930d2407f810313fd0d2653380fd16c50cf619e8a5d01fa2d6a19ec0ff020627da189d1b7062614fc2a28d0e862f2a6407e8b90862746dc1898d4a862b12e40e44313a36e14e468a431199da199c6b0430d8b0a3522158c5811aad0aae6ae93a71ad9094e4f28253275626ba129c53724a1092e4cf89a30a6e26a2109cc47152a2e3ca148d9c841b0b24a1341d589b2508a0c0c10723d213ea0a6c3db07da14049ef41358d6650c2099c6eb1d620de2098c3dd291d04b634c8ecc81df33a43338d44813f47148e7409b8cca)) (q (ReplayFast.packedGroup 6 0x6743eb88c283c30cf44d6810712a905461af809f10ea166c9098363024605441b086fd0dee1eec76d83791d6a06fc15685cd0e16114480681e120e605dc19e89cb212e42dc32e90ac8f770d7c04f88750b36484c1b1812302a21bf437d86f10dee27542e691af01961eea0f0c83503c225224eac09f22c6428243ac3630246054404f850d06be0d8437e86f7034617142e48429034a069c43a908300de416c3dd805501ca33a4228827b0502098c8c6910b21c6430c88381cf0e3921d637e86f70b9210a40d390830dfa1bdc2e48429034e048c43a8177067a40a243ad029106b03f407f8b188fb313647b847d78df61bc424690b709a645923d8c467090a0af235ac1950ee61dbc8d991bb23b518a60bb80fd1bed0c0e1cb8379210505ee0bb908282a3027c1b1835f06c205ec50186f713de1bf437d86f114122804365946702a2048c26c8f711bba529443a415193de27dc43589f502a217142e6859b0b320e5c57c8379070a3f7c88987c508ce09644f991ef233d05460a8812b10d627dca338327060510a67fd87d8860727b41ba89eb20520b443618303214e192411a87b10a9e29842f590c282a3245c21483752052416c0a88629067510a64f786d3085216f406c8a09127606fc500849300c6069ca3383190862187c20544298b9215fc94f8327140105ee37e86f708520d841af86f10df60d8c04f86b50afe4a7c1b0835f02f60dd41938a9882f705ec8504629a8ce08f47c0417b86be027c214859b0afe1bdc37886fb0dfa0d841b186b5125e09742de91af01a2035c3eb812313aa18a41c287f521be1f0c8898f8121ea01bc19e914900a605ec24487068faf166426c8f711bba21ac07d811f01d6136437d86f10dee146c3558a59104e28a416590df26da2902214c6f70de21bec37e836106be0d8c04f86b5125e17147fd85c9235e06940d38a39024627542148629946e28cc314862288531294504838521be20d43e3905b0206519c3eb81510c5a10c42148a4493ab078481446b594fa28b41658a570b32275453584d91ee2377443580fb023e0bb407587ad10921ad43558a59104e2a748a086df1162286435c8a9308063e4c5278635151d296630a85a48d6b1ad436586dd1539295e2e28ffb0b9206fc0d289d514d628e626c91671ee1275643b862290eb147c1b9842d023e127c0759188906b29ec3c78a690c4628aa3e8c3850f8a1f1c8f088411cdd1cf65bd942512c1188e8f4886e8b9728dc5198a4113de473448e41a38dfa1bec37886f71ff617240d191ae8b3b2c4c7568b00876f46cc1db4565a1ba0d0a1dbc8cb031e2cd218bc31713c9021639e808486974bc45c842e5945e14d451c424da01e510c8234125802a0b9204fc09f064e04942e585950afe0d7c04f824d1cd60d8c1b083250696092c5e3853f19c10d2e1a58b5516ae4a7c5d64125824a172c2ca835f049a0d8c1b08aa90fa1061e6c185391a6d04962e5859d0b2a15fc1af809f049a138437e941b06c60d840928329027e061c84283b70aca1a9c22986230fa348547588661152a34d49ab8d7e8acb3cec19484e10de23e4c75885f30cc2335c9548d9c830f167c2ce85950da6138437d86f10aca21d40c389b900c600549f685d917361f4476d84c915be481a109c9d10cc22752092c363013e172c2ca824d1cd6049419382128697296494f8a568427243c594412586c2172c2ca81c306c60934091835f013e138437e941b0df61bc44828c1d00ae361c193890f024a084c1fa9399004e11fc7e991a284270c9c02b836306be1bf400a8e4506961c2c67f92450425049604f8c1d043a138437d86f100ae1bf41af89050b9616542cf859d024a0934a0d8281007e021c044823f09920fd49cc883515bd307637e835f120a172c2ce840a83030f2c0c04b57a53e2d5a600c6611a112f1e52b8b5599ca2d540838c64975b33d452c931919cd2e6e37d86f10eba0c62594c9a716a60d2467192cf1a15172e04f84e106be1bf47b485cb1f7d2c0e3308c469463123c6a24a099bf6476240bc10712391ea6324927887f328b46169319189d07860f08a210206246a0f0c10701fa25d204fc24d06c60d7c1b083f9013e30240f085c1985228a40838b2083c34b24590409f87f217041af83610dfa093473583630f52325c40b8c5b165228c40f081070afe027c0c748178b822aa41af86fd0b82015c836890508151ea637e835f0b820fe43d481e10afe0934a288d391536041c96441e189c23da42b381730b96078428f917503d20edc24c91910c0610b42ff47a987f21bf473583630f522d5ca28857f070a3da43e2817318f51ea61af83630b820fe437e84e1120a1ea42bf856715523c623d4d45117250fe61b18b0d06c20d7c1b18e6b049a17043d486f7102e2e74502931907f22ea240bc36106be0d8c735824d0b821ea437b881717b2286498c83f91801205e1b08bb7049a0b2c27086fd21be285408387f5070a05cc3e287c30ad21ee48a4857f17aa0d0432a87068f531ea45d68bc71606282474b8b9a8f531bf437b8bef120a1c642ca85c509723c622e0c24d06c60d7c1b086fd0b811c7e613944d144d17062e085f3a5ba367a2e0d26509c217042bf8f6902e6172c28f86cf0d961c7c7478661171e19842f987a3107a2b0c2f68c451b3917ce41285f3188d1c7e5eb8bf3142a) (q (ReplayFast.packedGroup 6 0x17141b183610df61bc41468429034a069c49d9175088a1144124c4b90491114619d86d327260c6410e817c888b1b2ca33837980c610c4321817c851b0ce41b0835f06c6027c0078c7d04ba0de41468445155e2cd446591eb0ee646cca1944458a76300c593844382ee3a021bcc19d0dfa1bdc2e4929702ca0de21cbc43110c50de637b86fd0b8a45d4124c431085617f4903419d801e027c1b1835f06c21bdc12e857f033a09244c28c670a7e14f463f8303a7463152124c249180a2cac519898304f705dc07e86b484931bdc124891d148614f42e593a3145d092637b824912de14fc29e8aaf04e34e8c601424989a209c20cec361192e0d8404f8c7d033a15fc1b0827b0d12134451981770606155c1b08249065231bc0ce857f060e0d1c3df885b21ce194c63543078cb231aa181c36306c22cac124832918de06742bf88010ffe1efc42c8df321ce1954635427b833a0d8c12483290afe0d8413d8c6f165628cc35b82cb02ee15543fe8801103a1efc6f9865718d509ee0ce836306c215fc13d428d948214ec517427b947e09c6599817704f5092604f835f0afe0d8c1b08249067209c2140c17709a24e440c7427f82ee134410a427186be0d8c1b0819d147e09fc5d98271175d09fe13f8c6f02fe319a13fc6c304e22cb4382810721f109ee2aa81071dde1ff2138c4d102ee155440087bf28961672124cbbb1486303459b8c8118e21e5c26881770aaa4a1c3fe42159fd63ab20cfcb97289a2c4a0cec35f06c230220bfc1770bad05ee0bb86b482a31dd48f58c7c824b07ec90340118cfa2cd463f88cb0c45003e0088325001d02060838c2a80bb0d8c1af85c08023003c37e86f7002217342e2859906be027c1c09213029e0d8c1b086fb0de209741ba808128ce05ac0b2816f10d60172075caff140a041c5ce405d8a1a40a4841911320b63e0467480c5005a463439b805d20e2104c88385170b4a0ebc31d918907ea005c09240e5962228640838bd8817701442fd8e5a81031bdc1c083750dfa17342e2857f2426020405d8aaf253e303205dcba728a2404c6274081810202ec809908328a21f3205dc0bb17d205ec50c40bba53e285c0bd8be6810302045dd929f177102060b5886b009223d446590288093320459b8c710f2e188a008c00f064a003c1af809f0702484c008836106ea420a008c00f0dfa1bdc04085c902ca0394008800f0dee1bf4040887f1ff605cc05d814f0b5a027c28683631086467402482b90926053c2d6850d0172004c00d806b024e08ec899903920ce449c2a8848b1a890396008800f0dee1bf404085c9029e16b404f850d06be0d84075919d1bc6012688090fb04fe415a008c00f0dee1bf4040887f0b923fec0b980bb029e16b404f850d06be0d840a880eb01ca124c8ce912520c224540cf8ce921d21d7c3b0922510120dd417d837905520ab486b8011009244a410a866f0b2503ae09f837481cb053c2868493122a0a040729065033e122c07588050e9a09ea072c50d029e124c48a8281051e027c1b1825d033a33a43ac8761231a359440480eb01ca05fc3a6816f1f3505fe2468443226a092424b817711090396674875924720674072817f04e2123489a84970026006c47188a7024e041c81b427199d21d643a3918d033a0a3c138874d017e3e6c7f480c904c6116488f83a708890a06878905304ff067c2a8848b22c233a213dc16f1ec1054600786f70dfa02042e4814f0b5a027c2869115033e059482d8ce9233a1d84885880901d71544245859081bf07c40fc8026810302042de806f0176003c0a7809f06c603ac02981511f9a4034228827b050209fc4518263215a425c846909b01be42a40e7802f1fa249c20a8c05901f614740b840eb8b7a003c0a7850d01d64634674828c81d7003c2de808101d60544146cf6d02ce41120a8c0e3010216f4037800f013e01540a88fcd08a20a0413190ad211a1c7485441519f9a03ec095817104f60a04116908d039e073486640eb829e027c28680eb19d246340a8828d02da3d4c13d82811ef2073c7b9428d800209ec140901f039e40520a8c0eb01ca0154037815102da40320a8cf5308a20a041318f911ee61c747c44081801e097404040eb81d605840b68f6081d73fd40b38f5a810316f4286807d02e6053c0758ce9208a059c0b08f6d0e160202075c07d02e6053c3ac80eb012205b411c82330e16426c44d908c8177003c1af83610fb21bdc48985bd10d6377437d86f1017503ae8c687371c9e3db205dc11309b2459407593b5017601ac85a40eb860e4282007c09f06c60d7c1b086fd0dee05446ee886b023e039c074800f01d6146c83940eb8b8a17342cd830281771854439400f86c209741b1809f02a221ac14683970dee1bf46ee811f01ce146c2e285990b362be41af83790f6200841b9801b118e0344824806f01d613642d680bb09a6003c24440bb81763e3c7ef848501421e44889845f10521d143f284ac891343ec7c891292246014c24444858f621d44242867e8f63067482d467fa0c63e540ce87b089a71bec37884d30cfd1d4603787b11f2a3d8422f80550ea11ec6029802b0f62444a28dd16314710a364358ddd023e03ac073801b0fb2136437e86fb0de21bdc2e485cd0b36457c21c82630a3645949e985d9194611649df828d208a42b47b68fcd00aa) (ReplayFast.packedGroup 6 0x544014827b01ca092416880cb01f621ac05f86bd04fe068c43d91e10f722b0c89d8ead039e038c8648105034e51444018a5d014213bc27887350cae02620d3c87b0f724784561913b039e1af416894510a9e195c35e87f724f651442478609052d068e37b86fd01f621ac05f8375034e29f40d18a6b10ee1344278838124261f6c10a907f0afe10ac2e241a78a1a03ec43581a704ff09fc5018b7b057b05dc146c7b71d5909fe35e85ad10f61ee489d8ead020a27d44fb84d1067e195c5c7410585a21af48648177067a1fdca288a3120f902fe07d886b0dee1bf41ba878f0702484c1468b9516f228044578b650d8604140bb827f09e23ab42bf858f0b1a41fc3df87b90b8a457c131885b0f8a42047e08703070e119405f829305790a361468d3b020e2a72146c2d10d860e143fa87f728a21f141408a7b0a9e194454b40cb81ca0544124827b013e0d8c14690df16f228040bb8ead0f7a1dd4065428d81ca054412482d1013e1bdc37e827b06c61af4964927b051a2e4c1c287f70b2641f43e3857f02561ecc2e291750602100c1cb860b27962e12146c50d001e0544072824925920a3435e82d106f2151c1c2907d0f8a1f1c3dc87b31ca20c021bcc15101ca4b241b18b44851b0d8c3198b44849303941af86f70dfa00a41b18379049221ac26c87d90f0e15fc146424982a2039437b86fd06be0d8c13d837909c6092409183a70afe05ac2e443a781ca0de41d344e3a5922c8a124c37901ca09242bf83a786c60d7c146cc4d164243e48e7424986c209ec1b1802906be1bdc37e800f06ea0de40a880e506760e9c04f85c50b920a340b7917524f63d5c8ce8427204e09243298c14874f09ec1b1835f06f203941d38c4f164643e496c43a786c60d7c04f837902a2039435e93c5186e2c9461682c92382134439f87a30f9e18b42e785e724f2310a1bcc35f06c603ec43585c081032c8c0408a2a81cb05441b18029013e09ec072835f174d0396072837901f621ac5868a15020e2f440bb87f486f3437c58389eb161e05dc8f586b70ede45244128703068a19545c7427b8052027c1b1835f074e09ec5d580e597d2286458881771bee03ec43580e484f70e9c0a8809f06c60d8437e86fb0de21bdc271833906f215fc13d8a9b034f069c43d427b92c2280c5bd876901fe03ec13d41a785a247843dc82ed1d5a03ec0bb886b034d138e1d3835f18990e9e1b086fd0df61bc437b83a70afe0de21d3c02928ce1bf437b83a70fb223bc2cc86430b490e9e0a8945106be00a404f836309c60e9c19c812289c703ac2718b0713d62c140bb84d10aaa20043ff87bf10b21592271c2cb09c6282c5e8817706861ef43df87ff10b64b942aa44e3820e040c19c8918874f0d7c0148151013e0e9c5cf8b9d09a2472c8a491bb0e0e154c3298ba4874f0544014809f06c6138c50689eb031e1e8c3d591e1229246ec3f687c50e0e1c141c186bf14160a4c268855309f2194c1d384610fb9138e1af802906c20dd404f902b0b36484c7ff815106c605dc86f8b06895b166c45d427b90d609ec5b3428182ee346c0838b78842f0e149018c44834f34740838b7a834729ac29d8a4e82f7198c5a94029864a00a2065cb7923d62802014c0cb0da60544007809f06c60d8437e86f7064e12b401481a302f617142e48429016a050c0d388bb127645d418c84e3282608bc10e85ff090a102a0bdc57f02f624cc535853f153905ee0bd89cf13760a044b0417b82f614fc6b78443172905ee5b3817b1a39068e1b1817f90ee231453580fd16cd00a61b1809f02a2032c19384ad00521e3c35b817f0afe15420bfc3630f1e1b4c1b086fd0dee17242148143034e24ec8ba8319041208bc10e92790b1220645304029819605441b18361013e003c19384ad02461b4c17d86fd0dee05fc2bf85c9034610a40568143034e22ec49d8fff1fe20c6427284e3045a089c10b80271eae408401488b882ff437c28d817f0a7e16444fa451b96f2146c50044ad8da613646ee886b01f6047c073851f0afe12b42c9d0df0b2505fe48b817f12a9164e4ff85918a362de42a8d2fd23cd146e0bb91eb0ede45244128564895b2e4c43580fb031e2a6c3d58775091747ac6b644898036047a13dcd1d04f629aa065c32701950de61bc85c4888b311c3318c1e81970d7c4678325019510e60118019024d06e6746844481970d841af800f0912122c37e86f7019617342cc857f0da60d8c37881b909b2377443587d9294a03ec1b9844508724e6452c842b22ca3e4c10e8b9b248208fc0f484511832479c884885526a2478433082f1163d11466208661189106e61af800f04ba146a065c361091620b4007809f06c60d7c12e84ad1db606e406584510a3730a44bd853f22f9134e0a080f888a3166436986fd0de213646ee886b0fb252941b98445251a4e648bb8b9b08a2307c3338c3e895b12241b08dbc839302240e4448b89120d8437e86f7064a10a2244c6d30dfa1bdc2cd81430b8a17247df893b22ea069c27284e30632037c117821d0bfe05f4242c4b9240d11167e783af273106763338c6282a30674222836106be027c43580fb1812063c3d58151147d117e1be873e88a31a6426c831d1d1a039ca0a444586c60d8459943798d96519c146893b06f10a362e48165034a10a20cec36118da067437e86f70b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20459180f7013e2de40bb83610ff22cd2065cc89193102061b0805d034e325402e81a706be020414080cb02a34b245d440cb813e0d7c0d3805d050230d407b800f1876234406580810de205444be8c4f050a1eac3ba880f03323cc4605854308ce305c4268c20850b136417682c71f261142140c08121bd09fea168d5e8493134443791d11a7e13e429a85830cb211842f8803d07a1032e040800f00ba027c0d3835f21be30ec61a8c2b10f613448f0825905e221bc27c8535078217c460b88b31881020602e809f034e03dc1b1835f0196020414087f483cb3be4692419da94a147a07bc05d013e1bdc07b895b14f503de02e8a99064e03da0a9c5390a6a247a0a8c6fd0df61bc426c8d8702a103de1b189ff0dee0d841af800f00ba054c0ce86fd01ee069c5158a1712620b2c9ce8f7b295229a20d3c6f712b5067636794391509054e02e8339153103de4ad8a4081eb13642818137294501760ce80f501ee0b2c02e800f013e063c3d191bb104a054c0d381e523c61cfc341837d02ee37cc2ac86591b01079604f805d01ea03dc0ce8153034e003c37e862d00d618cc31a81e50a76151c1248d711a42274c9a481508493015c6ba41e5813e017407a80f702a6063c3d1882511420df40bb944a834f063c3d688490f561dd433d848a82a703d402e80f7033a003c0d3815323c62a1a0d3c0f500ba03dc0c787ad1092067420985410cf61b7c8f681a71525074618e818c833b03d402e80f721be074407a805d06c207949898c5918da03d402e80f7013e21340c787ab0eea0d840ce8a3b23d631e20f2c09f06c2074407a80f700ba1bf40f2831d18b10796989818f0f4620948dd82cb18ce28cc0bb824883a303d402e80f7031e1e8c412800f013e2a0ca2581771ab9068e01a9257241503de1af800f1872068c1af80f700ba03d43e885371851068e07b835f01ea01741b09313180904de1d793ec810b056c0ac8195033216dc062802f026e119c04240f786c20d7c07b8c0882a3136477c8e29075e140a07bc09f06be03d402e86fd01ee05442a08a1d109a0c7450f8667144d05460a88a22831b2134903415182a222c435b8a2c82a31a1436e8847101e3cc451640f781ea017407b87d0820b1a1486740f78a8203dc37e8ef906be15142a081050226136428180f500ba1bc40a882af25560e243e287c723c2210417682f10d0a1b6c2f6818d063a30fa0c6c04f0319054637e8ef906be15142a0810502261364281804f01ea017437d86f1070a1f143e3877123c221040cc91c105da0bc403e868503d21b6c14285ed02a206365cc81b91825054626c831d07a64bd471481e5294504164b8884d063a25cc333897881ef0d7c37e88bd109a0c7445f40f580ba003c04f836306be0d8437e815101ea2c745898b1b01ee2c640828541162a213418e8b170cce2c7a082c38520261f2457f880f294615fc2d940f78a6e203408240f586c6003c5c08151013e0d8c1b086d700ba03d459680f7031a15fc2c98b7a831b1364a518b0720fa49ec8098385025618b42a087c70a3e2cfc42086cf025a2dd467b8b7281ef027c1b1836101ea2cb4007829714122dea07ac0f506c60d8402e817723d61dcc3b787770eea1fac8dd88130f9203dc1c28b2b031a161459b418d8b66155c2da854108ba4eb20a8c0f5013e0d8c1b0805d06be05444a489550346252a0a8c15101ea003c04f836306c201740c68b2f16e2068e8f587750f920e120c6c0f5013e0d8c1b0805d031a2cb46508b7a831b15140bb91eb0ee61dbc42088250dba1a141a1409981323fda07bc53710dd03d600783630dfa27e407a85410a6e27c44fa884d063a09fa07ac36306c227bc5048a028133063407b802301e9017606581d1013e0d8c04c81a300ba07844fb41a386c6003c0e880cb01320c041b08b2b12a232845b3405d86c6003c0e880cb01320c0404f805d0dae257c183891703461cf2183c1d106c61b5c00780cb01320c044af80ff0346280a180cb5d06da255a04cc32501310a5e5b8853716b502660e8809906c627ac0658b05013e2c1c0078b0900ba05dc29b84d108b62c4207ac6d301ea484c96980b5035a2e6c20542958cc62d3a13fc9fb0cce27ca13dc013291509261a383070aae161463841d183a202641b08249020e040c503832512390926065836118da07460e880fb01321bf477c810717ae074407d86fd1df2041c07e8325136d091e31e90ee842b3fe469a41d183a203ec37e8ef90132085429b854514160c944904215801e03ec37e8ef90132283c52f83252509074600781d114122a1a0e8c09f03a2068c54d41d1941229f20e7c5d90c05069e02b8e548347161494f41538c6a18cc53f80571501017607d86fd1df201720a8c35f06c62c82082cf311649026637e80fb1df20d7c1b180990b81039607d8a1b1626041c77c8c048133003c1b0809901f60d8c37e80e51df2234c63640e5813e0d8404c86bd06c603940828a3713de134476e91df0dba07a42f585cf107e28ec12c8f650c0504160838b3281cb0d8404c8c6d01971bf4a5440bf947e2ccc07e898a8133404c16886bd01f6143437e825d1df221ec3dc913b1d5a0e1483e87c70f86054c67487b30eb20c046b2829503a2091c32b87cf09de027c53381771a3100a614782b4801f027c286836306be0d8412e85ad001e) (ReplayFast.packedGroup 6 0x4c645c4458d8aba4cd22c4c2c91c49160e26c857711d621aa2b2c59501ed15662bc85cc8aaf32bc2c2858b1961155624e8cd08aa313649da4535a27e141228dc447004d13d615c8670837f02ac05a81be89e72d1c4a68533167913ae66989950a6632ca274c9990a8a3322271c219218d0b0e2d782f880130b0c004449d8cc2335a245ccd10cd22ada066c0cd05890f3607d8004810b32ac1e68cd280bb021402e446780ea228c013913f08cb0f5ca22408d811a047c739812288c30d3c90940f381e6051a1c7c533071d116e101828a87a30f4417c445188a20be2229c0fd0e7d1146354902c888715cc78e43f9a48e1cc4a2b43d18d5214221dbc4db1bb50e9e1f3857b23010e5e32383e10dce1bd47af438781fe21721c0c6b127a613fc68a4379a6a236721b6c07725110d1e37986f90b890cfe6c192d71a450cf619f90eb06790d0e007828a867f43bc1fa433da1de0fca18bd3ed1da90c4e1af8350861f1aec5f14307a7264aba129c31304a50c0e7148506860313a4273802685df3fbc54a42e58b9a06a42e242bd89fe13aa14bc5470a5e270a146c3171896325486f8b90850b450c6c18d550a4234da140cd751a9a161c6c9427fa57a35fa138c5251565092624e8452841713a407c41e580f248720f0c50f19d1074606190d50fd1069e05380b50991067e9a18d78833b16142c08cba83031ac46dc4153a282452c96c4151a7da45d2080c59f1ed103de270851e81cb0d24497810712b9032e1ba82e31e91027e9cc830e8133036c26440858a1a4de4665852d133502063e08da080bb4de44e28cb90a86352a024cf710a163ae4008c4df023d003e024805d1532003c02e809f009203dc1af801118761bf4040827f01f60792040c4431abd004604f804900ba35ac024805d06be00440bb8c4a802303dc008810709da017404f804906be1f7c3b9876f23661fac8dd882501022b941fc82ef049237ca040d4331869004602e809f00920d7c0408d1b185605dc1af805d0092004461587f501ed020600880f70dfa020477c80fb21bd020604f835f0092017461a801101ee143437e825d010225f406582c9010a150c04c8c16810b03f407282f1070a1f243b28775101e0212072c7ab101e3cc462740cb81fa3dea04cc31d109a31043338c2081031bf477c80fb06be012402e801101ee02040a881d101e9012600880f70102003c04f836306be0d8437e86fb0de21bdc0ce80490196039419c81c30246026419381010c524d345ce41018246070c29c926081331bdc19c93a302020424083815312e2258c0bb809882a7134429a84f50fde1ddc8f5897a82130ce44db41018592040415e897482031344083844305da25c496187aa81cb032c02486f70de21bec37e835f06c602040ce801101ee09749d1833901ca0404490891b1256247c26881530d8a188c08481810fce1fbc3d78825263a1eb4a1f913b0ba21754561820b109d0606268919f09e60f04962892882030b248558a4514c628842a186c510f60e147bd87a70f721f1c3e4810122761ecc407943f0b66082ca2a854e81cb299c49790ab05960c9c50240cb8022027c37b86f10df61bf41af83630102067407b80cb14460b2c52e8339124a040c7bd40cb8dee1bc437d86fd06be0d8c040819d002203dc04f80cb18460ce40f090de819703dc08380110dee0d7c04f93a30196437c60740cb86c61bdc37886fb0dfa0d7c040819d0672048c07b810700920d8400781c30a6a4032024c09f001e1bdc37886fb0dfa0d7c1b18081033a03dc0658a751a2e30c49d18cbd00920ce44e440498a7a06040248d5a81971bdc37886fb0dfa06740658339144a3094083897727460c9c6088ba10a7a0a0417640cb8d961bdc0658a5f01ca1b9c19c89270c4614f43268a4881cb0ce494240cb82ee110c6fb80fd067226ba008c00f06c2321c04f836101ee020402e836306be1bf437d86f10dee004463f8a37180e067463380cb18f20c0c29a81808197004404f83610dee1bc437d86fd06be0d8c040805d18fe06746338c07146e03dc9cb8c550a6a012679592c4802301741b08c950dee1bc437d86fd06c20d7c1b18081002206746364011801e0d8407b835f0dee004429a80490d961b9c13884430c9a0b92024c4ed00ba003c04f836306c209745578a4102ee032c8e883b70ff9004607b805d013e0d8c1af836104ba00440248aaf02ee2902024c25d06c20d7c1b180f70dfa012419c92ad0c45012628680e510de1fbc12c8767101601244b7939d05090126194819e802313b428686fd00921d8c40581a705f60a140a7832900222aba142c2850fde1ddc3d692ad031e0bc450d808512dd0a16444881710dd069e276819f0596188c85581a71195067e50d80e5033e0a06847886e834f041c19c891c809313b412c87fb10de2b9402480e481ef0204007809f06c60d7c1b086fd0df61bc437b80f7033a069c5958b2d13de2cbc58982810672252a0d3c6f70de21bec37e835f06c6020407b819d001e027c0d38b2117022ddc5b18177050a0a044ae428586520a34586419d904e067414242818a7250920cec3290d96023c0ce947b05010a1677c808f033a0dcc140c42d27d9069e1b189fe833b1b2c26c819c81ef0d8c02e8b9081030174007809f06c6069c0408b8316f203dc2c28b9481ef0d8c02e81a706be)) (q (ReplayFast.packedGroup 6 0xd2c6cb8cd50a8e161c0f985111b361adc1a5862d06072a4407e933683e714441738093069601ac316830303e60f840ff89e713c627844e1866f0b22275c7b8860509ba0c5e26f87b683ff0f840338ed91cf907ce1738511060614449e083170c66337466b866f196e024c1a5806b0f0e07fc0f9913f0b223dc466443178a22024c1a58d97062e161e1f38d00862f14441a5878703f61dba181c093069618b436984d9062e0f8478686050bfa3dc435383030ea21da4a09431781260d2c316831713c218cc4cc4317a8160c5a288c093069618b42ec87b10b0e502ca06409386360d2c3de80930a222e343198b45171e1e443edc3df02f51e465c789fd0ebf1994551411182223a32288c62d0bb214442c3c63f0c5a08746e9806b26e20c943c845118ebe5032079c66b1a19024e07980930f7a344c18f887918d903ce550809381e61ef41a58511012634c43198ca90fb60852049c0931aae3ba454d40938b0e024c316834b0fb618cc56081fb064a1f7a3edd4771949024e3198cb70126335a389c6631939024e1a5862d0cca024c55b45879aa20d2c316876f012707ec04986048a2303cc3de85111a4634e469a92bb0fb51446079834b0c5a161c28883250c661f5c0fd87de8b0f366c6cf863319ba3ff43318aa91a1914463de914327a20d2c3168d511af6161c3b781fb0c0a0f0428840f38f7a0d2c35785d9043a18fc02b8dd309420c9407989c313ce250416d831f12f6262c3898525136d1f6e2c88d128f7b0d2c3de87db0f621fd431987f70fba0c6c3ac47f786362d123fac31b17191f76369806b0f2e11240a085648fb70d2c3ee81fb0fb51fbe98087188fbb0d2c19287b10c5a18141e087dd0c661fd43ef853f0fdd1fd635c87df0dba20fc12c90db0fdf32a43f5c61b04291f7e4f189990cc6186c4d347dd9a622a844f047db864a1f6c9c5853f0fad1ef61a587bd227a0d2c19287bd03f61f343edd38b264a1f5e4f1866512811ef619287cd06360d2c31687bd0c361f5c3acc75916a51f5e3de834b0c5a186c1928215259e040c3e7c9a70cc6278a3e6d4bf1a4615144db47bd86960c943d8806b0f7a1a942ed87611d1a1edc18d862d0c0a1b5c4878677009e1f344cc8ca9168a337466b8103257e40ea3e6c6331af62e3469887c9a6322a423dec34b0c5a49e43d8876f0c661eee66b8665156d1ec635785d90c7e10146e993dd0f611ede0ff81f3004d1ec6035862d232e4ce40ff80268f2f467465247918bb21b44357862b080203ca3c3c62d0c091dd62ed85dd0b811dbe6cb866515e503ce3688e2f1cc603cc98a43958bb222921c5c38b07290cfe2a0833e8e9b170425746158e9a18b4a0586af00d617f4352869f0d3218523b4c08f0ae6147c0da939e8ecb29b452f47618da6505a3afc3af0bf91d663318b8e862f136418b475181ce047c026874c860718b4a05806b0bfa1a942ee83028e9b01ac31686050bfe0fb4746474587ce3d64a11473d87b217f239bc06b0c5a1cb630283d91d891c762ed8150838b02ac05a81c4892f125c0b84713a3b221243e5883f0f721c4c85d83828b5f16bca578d108e17198c4d247078a8a1b166fd86dc8d87274429b89b08ae315c437f419f833e356a35accb5198d15b626d85731c8a03a42b646838d621aac37785048cff1ac437484db0d55177e035862d0c561a942f085df08560c0a33ec629004d19ee358913f27cd19c61f1843d0082142a32cc3c1234d195e2b386f90d5519461b783710171170608e85c08c7b15ec26e913f1c520fa42854629a93e1412311c53f0a76253230acd150a1118265a486351715175e65686351a5d17464ef8635133916764e08661137d164e24985c286971b5c2c9834b0b3a000c31786d70ba218bc19289e11542188a2e8cd31109a18a22cec34b0b26100c31a849c8997198469a434b863e164c1a5862f19223544192887913c10d2e2eb863d0bae164c36b834b0c2a0c942eb86d10996174418d859d228e2ddc328883c8ba30c942eb86090ba1185619285d7063625721a5c31b0695175e18f85d10b26175c63b8325138603f41c287c50bda43b22ebc3250bae14cc67f45d78b26174419293d10c2a175c4c545d194e2132c2c983251caa24bc8a3883d0ba20c6c4ff45d1925e14cc36882e70ba2299c2ce8a7927662a6a328d3b31725174626781030d76456441f82590ba24bca314c6672335188e18d93ca8baf03f431144cb864a132c6a4831f13ae21e464344cb8b260c942eb84cb138618a431ec31b16d918a607e85ed0e5a355a265c31f0b260c942e586290636132c2c38b928c531aec1738615017e188e2f692f28c2b37ec8ac460986362d8c395895c8bcf04cc91d45d795360c942e58a8314e2161c26545d18bde13da2e5c5cb1a9214cc4eb45cb8a8a14ac4e145998cc2354a2c9c6d70b32172c2e88003064a175c2bb808f1df237741e9859301f6179c01081151712437c61f85e32689179e18d811e8baf2774695853f0bad17462e88cd1064a27742a38d93063e282464645d78dae0c6c77645d18806172e18f832513ba323443c8d4c8b83045401345b5a27e39222d7c5330a4a26c22cec5710dd21ac47a88f2f1a1e03a456493d2835706ac18c45999aea0c6c5468b89063e0c9464689dd0a8a03f43e84593863e32322c8c5870a561c022c7ca8d1a56) (ReplayFast.packedGroup 6 0x7cc0918b8f171a2d8c4ae80e50a7e2e4c33b866f20750ea602484d101c21c545c783a90c5a1f6c75c44d181c21344024899e89a3012490a4305a33a11e2024c58f01c20c1431683a90aee19c40f9804907ba481a0f3c25103cd0f7e271913e860b0c1407083df1a6218bc695938b155208521efc3df01c2134427c80e521fa14fc43c8aa90fad13e60498aa112d913461ef809310e214fc3e743df8b1e038418283a90c5a3ae42e984f909a22a5442d83df1fdd13e631680e107523ae41828d310c5e34ac1ef821489a30b241e080e1020e513498f87a30f5645243d787ed09f2134438c83df0d8618bc404c6611b2d1b0e6c486c30be51c6698088170e3233b43318d688ba718b407083a91d72024c1828bfb105a0f7c80d430581c20c1496a8858860b024c070880914ce285454a8a8d0ba60c142018a70860b1494267830490f7100c13848798a7e33fa404c0e10806202440c86611a6a3ba46a941bb8e1a06ec1d048098dae2024776427184e2344c29f89c290ef0f7c75c485980ae2b022c7c0e10752163c42c8877109a4b54a3b91aa90ef163c070885907c221d63b480e090b3163c070862d10b221d489e861a90eb1d6442cc58f01c221d4554885890eb21d441ac2150a6e20d243ac09310e3203487e821510c7041c177480d979e198c5fd458fa42a0ea4070858f240e21341ee886301262024406486381c218b475c85ca90b72a443178a8c90b3024c42d482d81262fcc3178bf6875320b442c862d0e8a20b407088590c5a186c25c83a9012644f442dc85b1a6a4d646bf485b90b619944f4485ba7164d7433281070a6e43f4553485987522b02416c3a915d92036406882c909f2f6c299896690872f84299896c906b33cc3318d7e905b2e245f990fd240e03ec098480981262022406cd750a5635322c7c80d0b1e198469a85371afd206669585251a991ef65c0853716c5164635d86bd17b50ea61d4881901c212e42c883dd109a18b43de87b509ba39f23dec0670bbd16460708aa9101a16443de862f0b1d20961f089fc903b13747b8481987520384903916513f9205e10a8525090b33ac3318d528753121407088050752177e1ee857b0f6a04c47a884dd09be317497643a9896601ac09887b50226137406f869b00d638a410c90c70752177a271c25109c5121602b80e1090a038420180572286203604986d7242a3bb4404c5ed0cc23b745fd480580ae481a3fbc29128dd1f262f792948edf141456a8e28833f34f40cf45918b2218bc5be853716bd080600b81f12805045e1008117000915ae35c856a8e6f34bc29f89de8d874b64337860b270a2e3a319cd330a6e35f22c8cb7f16c1144647086c285870b5c16140e18dae01ac31680e10a22000c2c887c90d7a1fdc9a4927922d60cbc35385db078226641bd80fb0b8232a429f91f48b23038436b80030a22024c035862d0c662fdc3b7934924f245ac19786a70bb60f044f0837b0a8e450407d85c1107e43dc698456b8d761af45ee451181c218b4288856b0aaa1cdc0fd85910c091ffe2ca85828e6f1eec2b5c0e10c6618d46c485110c5a1dbc0fd860507ce161a288c0e10c5a1fdc3ff85550ad632a40fd92790c0a0f0452680e10f920b242aa87f90a4a14fc4cc85110e6e32dc401c13b0e391ffe3fb80e1012618b431a86331b122e345fb8d3103f60b2429d860507822a443fcc107263d1fde3dd876f8c6603843b747c981262f0a3decd310f9235ea3cac663167103863de805701c11e463318bbc81c303842aa456d8ada3cba304c6091562198c55a46098cca19ac64d40e181c218d43ca87bd0f2214bc2a3805701262fcc6a689dd10d60cbc30480fb17124b2464647918f7a015c31a80930f221fd6646901317e51ef6560862d01c22bb42ec94108f2b1e5402b862d0f2a03842ec941115811ede2a3854113ad1ec61ed82d70b811e5631a809317e635d43ca8c8d0a82404a3cac6350a821e460498bf30d7a0ccc4ee832b1712083454645518d6215421cac4d90af6119479340e181c2015c1ca938a8ea3048c0004395872a14ec3dd4395872a07a40708093227a3b749b38bfa872b0e540704673a33e2dda304c33313b9175e3ca806881c31e443d880e101262fcc19587bc8ba318d46c940e18f6e03842eb86090ba21d44049867317e91d460498635178a19ce35e82c9112503863db875101c219ca3a8c6b70f6e024c3d887508fbb0f1c67c47b78f6e1e463d887910aa91ede3d883330f6e1ef68098c8c8f6f024c5f9458f8b1e35d23d8c6350aa91e4629d8d2a8ce719cc3c3c5470a7626c23a8cb8917e634ac4ee82c910e11c4e05582c48c2b009c746939286170c2c11f459187ce144628885879a02365a1a5c4e50ec107ce1f0857726c1024e1a580930b0e0f8418181f307c21e422c3c1f301260d2c316831b0ad61ec4a05940e8ad72d143198b8c860707f43c341f386060d2c04981f30ea20f844fe862d27a2053c560861b074e15ac0f480fb0b964bca181c09306960c0c1f385870a2318cc38943038ea207cc049834b060618cc66b8cb719ba19bc29985910e0233242bf858b0aee32fc22194970c290c0e3a893d103e614441a5862d19aa151c181475181260d2c3a883e1109a1da64fe8ac08ea3161c319875119ad1c4e3898cd68ea3024c1a581d50e25161e0f985110126))) (q (q (ReplayFast.packedGroup 6 0x1b6441f91e1166602fc8e043039a720ea469842f98cca4e2c3eb934f15450b6618192d917250af63328aac825f01fc0c540f1857a03c40978bd512d62f7c3958a12825f03c46a982bd01e204bc090856b1a6a278c02486d9107a1fc427c412f81e22e3c15e812f17aa2a844b5412f809203c436f883f23c22e3c15e892d238103c6024812f024215ac36c883f04b203c416c82bd17862f5c5f082f912d20e1c50a42f98baa1d2c39742558cc22efa097c0f1057a2f845eb8a1505f23ba44a340f184aa03c409742fd899e1af417e412fa28220f43f886650fae13e456d40f18b360c140fe82550b3a450441f825901e245ac2ff83c10d4e1b0a078d14110921f2c1b181fd107e1ee422b82590d7a08f411d822f01e204bc1ae89c2825f04bc42e83cd12f50c162c7859a84ab0af4024859b1a2626dc097838f046a08f411d822f271603c6173825d102a0c140a4814b1f0651c4078802101660952182d04b20ae413c7b0829120ba030c3be949885b3166c16c901b0986192c0fe861a85f31cac50a42d985f20b6433186610cca26844df8aa912710b6617c859d057a0c1468986590c9607f430d8ac1228220fc12c88c113fa0b641e086c3a74a0dea32cc6bd15da0d8c0fb835d94e203fc0f9430585f2450441f91e1060a4d3c5b6430585f20af468942f9a28220fc12c82bd0b360be44db8cff0c96196217cc59b02420c143958a91060a1cac8a0883d0f5e2ba42cd835d060a133c2cd9141107e096402490f30b1e0b1c0fe82f901f60cb21aec35d1451163e09086610b1d196632c916a860b166c15e92350c960c122cecbb70dae1674090833a8b3b31dc15e8bb100921b6441e87f1108a206c2ce89831312133c17ec5d521e6184c17e91728b3b0af45d880490db220f43f8812f22e631b21c7d0670296069485a42bd857a167426182bd071e167636b83e113fa214c19d438f95da1b5c024859d057a1b0c1c7833a87a32dac5378789137d0e3e92681f706c615ac92d8661071e24a433189a50af60f741e880fb03e50e3e36c883d0f5e2ba41c780fb000a30fa361c71d0d8521d689f887184a2431a434c66118e50af615e859a8feb198c62847759dee144c3ba42bd857a1fd4429c1fd11ae2b0477b87758eea2aaa3fac2bd15d91b563308966857b1b5c15e833a897f2fec4f1820d15290af63fa81fb0bca09742ce86d7105a0af40e189a309821b5202dc36311b612fc30186a700b51b5684690b1045e08f48498f6d03ba10649e090a8857b07ec41688c10d6215dc36a885307b60fb42fa84af27c619fc15e86ab047a3702429c36311b612fc08e83d0905b2304a0593490c0a0fb43a647f589861c743fa4805881a0ee61dc85028e3b19848098c928d87012493d8c8a8c8f192c36142d98c960b62230c5d90e390276209809c876706b4230412d8c8e04b215ec3b305791f6e2ba89048e7b176c39e47cf89ba3882159c6f105160acc14447658522526a257c8c1095d083635e820c8e2f0a4438b409d884a02721aac355132d0536460814c897f230425f46cf9676292a2cec1210b371b5c19d44d192ce03f450843df80f2006c05680af10d2214a161c7650a6e14ac52d4219843214fc29d89808433260c2a38c5282430cbc09041e7810e492a090c7cf06c607dc0f382c30fb60864002832b0636015c36b83df024215e42ce8403121d048636782d515b21bac1b186b3026a1c3c26881210b1b0064044804f25d9048637581210b1a165607480e70b35134637584e10b2a4d6c35593f922e90f7e1b1827109a1079e3e787db03ee086400282d515b20d8c46d811d07be47540f384650b81086619582188fdb02243f5c28b05120ae412d459d86c6134210cc7cf00ae08643228555009233fc2a3903f24c90866195859d0806086418d82710fd9167610c87cf00ae0c6c2aa804906ea1e8c88b421986561f3c3f587db0b3a1e4c2bd836303ee015c2aa88db0d6608641e8811d05e6475441684d9100a4ed2416d4450d364eda2cec1f724c6089c6e242198f260d8c0fb88db0636015c1eb83e927c6009c8ea82190b3a36ac402cdd327a916763f685470a5e16723f6c3750092445a3f5c32b0f9e1b5c3ed87df0e1e15ec09a86a10f691f7e1ee857b09723dc423c84db23391f6e40287cf90c22bb21f8c6ab076a13fc1f847ab8dae144433488c8867f1b5c19f47a38a76151c4db4515825e145419b459ba2ea166c7a441e78432079a394d3bb277903860fd8ac08093038402447218dee0a0a38cc66318c51c1e08d886a8d8712e443b40e1865e0382300cd930c5e366a2c7cd8b1b12364c1d4c66f02a50c160fe87ea860748c45c742d98d4e0b5c16c83d50c010386182804901c218b40fe861b07520c0c17743a981262032181c3050c5a038402481fd0c360c0c1d4858f0a7e0852181c3e10605163e182862d01c2186c8a0883f04b221d410a83c127b10ea60708049060a18b40fe84130fbd0c161d480e10b1e15dc90384b907ba3d44182458f8126130c35e858f19fe1b0c91e8d7e8d871c1c93246718e4227722e9c181240d0ea61d4858f8656012227cc12f22e50ea6024809315da33fc1b181f709a214fc1d444e397ae14fc4b644d199fe499493484c30d7a07cc07f83a9a46a34d20f9c6dd0e5220fc15787711a0e0a2a024c3a900921344070858f0e2a) (ReplayFast.packedGroup 6 0x44496342fd8d7a012436d883f23c207cc02d82fd0d7a012436d883f23c20e1c43542fd8cc60bf40bd405b95820dec04d838f106a016c902438f86f620d43318cf300921af436d883f23c20dec0f986630a82481c64e8f0d070f03ec8e0817a86f7404c38c43638cc220621aec3e7291d016e08d805a860b198c60d42fd842a513452a42f9890a14bc64e42e19a2614bc654424781c61db210cc5b31cee06520f9c2f903e5084e1af8fd5024238a20f9c219249a012412381f300ae0af20f9c6bd0db620f43f88845103620fc8f0821303e62cca12ac513105e18f4a114247848e0af2125c51307ce508c9c1863c848f49340fd89a30e3105361af812080b70534460820300b60deca0083ed27c50866197809a842728d451982fd1479080659986bd0db620fc8f08a3f03e75134636412185c209442d1888f001902fe26d93e923f5026e05f809b024225ac29985470a7e15145ef8bc117aa2fb44268577179a0c743338bf08243026c4f1809b017e012429f812124f631aa090c121017e15142a386bd009250ac04d8c57190a21342bb8c61063a4c42090c0bf0a66026c35e8049285631d204dc0bf0136138c04d812103e608040ea866312c9080604d8843017d07ce04d86d50243026c05f84e3017e15142a3809b0242210c0ea81f30aee0c743c841f383aa198c5e44121817e151c04d812104aa213409ac66117950486330884e813704d404d81210d7a02fc02486db107a45240f98665126a251496c866f080624f20f9c09b024202fc36b866515b904d604d81210d7a02fc024853f0db620f48a481350cca07ca09ac53f026907ce49a8ad325b219bc2018acc826b14cc3328ac6813704843eb8121017e14cc2a38545026a026c2bb81f303aa0c7430441f3817e0484299866515b5026e04d81d5157504d605f8547024204d405f853324b504d6245884d1579048635e80bf009204d41b18219024207cc101820104261b6c41f88490f721f2c22b824704960c0e3d1899884970c144bd4247817e1b5c3c586631552269a109c2191315080610186d71212198c4d9824a8243086409a83630d7a012409081f3040623043ba882d08a2016c08e83db0e9a08ec36d845b050620fc41e88f70946090412887b92292171c2bf8705227625fa0f9c219106d048609a83630d661b5c0f9820311821dd4416805b07b60fb4257874d0a02048411d870f0cee080437f807f0156529a0f9c219017e091c0f9866125d2084a0f9c84d03e5091e3308728843304d41818247017e14fc024927b04310c1610188c106c60b54002864b0892165493c4219840602fc10c86631366316a181c04924f6091c05f853f2549091e12382f98d7a0a56024942a848f02fc2a38135052a080c3ba82470fe90a5605f85470aaa198c14a884d26190a5605f853310d1091e10183e100b504d605f8049026a0a5417c824712a2198c3308623129e2aa44ac42478d7a1b6c41f91e1059212a48e081e90cc22984123944d136d091e36b914f1242091c27790f312550be617c8663129e177c4a6852f12a6075418142f98d7a012436d883f0aee0b2439f80fb10d6142c33082f9038e0f9c33189a10a5e263217cd1e10dae0f44297866309d6177c4d24295826a1b5c35e80bf00921b6c41f91e1052a240c4db944d06090a5617c857b1fe507ce330870a826b02fc024813524f614fc35e8b2b06ba28ca09ac135017e151c29986bd00921b5c2bb86db107e47840f9829510d60c740ea80fb23821e5214ac82509e61e2452341f38d7a012436d883f23c207cc43580fb0cc247045a185df052907ce35e86db107e478433083d0826b02fc2a2853f0d7a012409a8a5f06ba2d7209ac0bf0a8a1af402486db107e47840f981350af6198c5a6878914a507ce2a281f30af633ba1aec2c908a50c1629b895685f30be44ab937f0a8213644a6850307c20c0e330895885f31af436d883f23c2470407d850b1df24de433083e10e5107f60fa8602826b15142a3853303fa2d0409a8cb083fb0c74782933b26fd07ce2a286bd0db620fc8f081f31df207de07d91c1254107ce2a2853325fd03fe1ec8da681e3176443940bf817e2fec05f9367017e03c4007859b03ee07f45db866312da28549e68bcf0eea07cc07f8bd684c72fdc82a8bfe83fb130c05fc0bf009240fa09ad4a9238102fe6499013057a03c418280bf0242012435e86d9107e096409a800f05f2098c0fe927922d61a9c1e0837b01f613ec0f98a6684c71abc32582630d4a1a7c35385db08c20dec91680b52311098e0fe860304c60c0a17cc13501e20c1402486bd017e1b6441f825905f245ac1e08a3f13164f6463642f9801e07f43258c6d04c6180c11d86a708c2116c1bd804701ce363a131c793001e0f0427d80fb06f608ec22d804b26f504d618280bf0f2603c400780490d7a1b6442487cb107a452441f87b903fa1b5c3ba805b105a0fb41ed93df0e9a140411d823d1b8204d422d88150e1e23dc13182510b8e15fc38c8457239e313205fc30501e202fc02486bd0db220fc8f082f900921af436c883f23c21994331835d154502fe05f80490d7a1b6441f91e1060a03c40fd800f070e1af407291c103e627fa072c0e5069226da1c3c0490d7a0c1436c80f100ae20f48a4883f23c20b64331835da38203ec7888a5501fa269a05fc0490d7a)) (q (ReplayFast.packedGroup 6 0x16e17780f90f9a0bbc07c86d7063604bc2748ac100b6012400786db107e07dc10a85370b0e1d64422881b04b2478438786af041203dc2be84611cb21a7c30140f7827e003c36986e901ee39642af89fd07820f942169305079217fc07d80790d4e082c74642098b0e0b6c71b857d1372173c13f860e81f30bbc18d80490e9a11141778ac10e9a0c0c4fe8ac1025e225416d86eb00920c6c177874d0606048c3f7800f0da61abc1f283c904a21b0c1ea83070d6e311427281410b9e211407c881b0412184c2c3474d864a04ba230c0490d721b6c41f825923c20c6c3ac83c110c64c12177c31b009208543ac84a705dd111610a87590a7e039422291e313cd06e61f681b887a3528c09f93ed08c20f423a5c2dd16dd19ce26c8ef90c5219ca395c86b1bba1364339c3730ec2047a274c31f025d12fe3398b62894f041c7ba922f0db104be002837f0636179436b8ac104ba4a6441d8057057e032489c823f0666192c0978123094e130448780e51eb640d480c9025202a031401781cd05221e6c15b44a7825e0014560929901920afc02b883b227208fc325833306c20c6c02486af09f2039418193cd0db220fc8f08259094e470417692cd17ad129e5b1886f16ed04be0028ac12532032415f8057107644e411f864b06660c6c024812f094e1edc27444a7894e0ccc9e684bf2036198c1648a55284e269a253cb5317022d1436f84a7230904be15f805706c21abc19f84f927ee19dc09747138e2615049c04297852e32dc29989988e3b1e9472747198dfa0a2a389cb690a5e2d02385c66b15f91c1e64e854119e51b56676866b15c5116e29b845a8d87279c29f8d3886070c0c3d1853f195113e638684f88c6714ec8cf45958a5a4a722acc5331aad131e05384c6878b0ed40ed4331a046165419885371a550ece9df863315f2156207cc319076603e20c4c88f0311076e0ed83c48ce32a9c3358bce8cb345442e64521950a29a42908a72838307041d1463580961faa319d3bf22ed18c615793088c47127c63440a5814a01a2256c4ad22a10f1e1f09266810b0f1c04243f19d360ed42f142f385e60fc22aec0270aba039c28f42ab855626622d1d2ed008e494c045847901564a32214c82b016a10a2170c2e10a4a14ec65b458fa4a611e2198c58f0cd214dc567431b86360cc2006c5a306a2003230dc3dd28c10cc630d83310656001464a8da117fa02049e2444199b2327c2208cc08c372184195800506624a4a304c04f008e0c52300cf6702aa41021a8c351035a168a2efc2711369171e1358afa8b3b14f469b459b8a0a3be434d93b88b2b35d42c7c66915cd15c60028abe879b18c41e6456b816e4b9a2b2cd39257634d22abca89198a35da1e4c83905050f1e1e48d2d078e0f2c67d43c987920f2c6724243913e090c468445188a225022aac6011b41061e3e681868a8b19c44f244f389e627921bcc65d06f114c64d3866713b913ee2bc8fdc89f31ba42b844f38c6a2772277c6a70f62180a275c0b70e25034e069828a89c702cc05382c4899f490c6b144af880202e2251c66917e5122e040913488b714fc4ed4187830e279222bcd0b0cce3642229c6691b21112e6a1844b1c7216046ac44518cd22772224c1b50a3d0f7e5fc86da87a30f6c30143cd8fba34aa1a5c02306950e3e1c7851e865f0f341978427083610847c343cd865e0f3420e84151f310f367c6842322390ea649a8ad10a7a250a1c7c0b524590e1e2308602865f0cbc1c3841708323e721c3cf95083e44ba107d0bf041e0a448814095987e364c4ee8bf3012a3532155c38713ad0176155805c870f129c4d342aba6f20aaa1bdc57b08fd0cfe2bb8fc4865f448488c84251f110bf602783f4838302a405981c084e709cc8444099892602620cec557195e067466642d9892a172216ac49f24e90ac6112935e85570aac2a1852913890aae4ec85311a950a561f384c0843307343b282fe8407080c10c4263894e342a10ccd491b0a162c1554203a74e0ac415541f7a5ae07da100c6d3027e15920fbc33f195107ce74693991f9d05769e185c682434c6c62f411785ca463a088c5470a5e26fa04dcfbd23aa4f9a02dc6b90d6e18ca002c00517f6026c197800500b604440248121142a2f5c58681171785048680d92d517f21b6c41e914904c5045e29d93168227144c5558ef702260464746405b800a04449b3809b04aa016a088c0050985016e80d80058d7a0a54649809b03e6016c0888117000a0754197804927161af436d883f23c20484a26875e824304844ff411795da044604d832f009207cc02d8111000a075435e86db107a452408b812100ae0b62090c6bd0db620fc8f0944d042e2a6a08bc2171a71044635e80490db620f48a4883f0f72045c33085f3022230fa08bc09b022e0cbc35e80490db620fc8f09245289a485208bc09b065e00140f980490136045c91a8579001e136442685050c521f641ef83d702ba0b8c10941178d7a1b6c41f91e1246a13642bd850503ee003c35e86db108e203c41f91e10ee21364426857b0a0a15bc2aa80fb072a15048e08661024208644fd4111a276195496c405b81360cbc0f98005009249340ea8200800b2b040f9809b00b61af4024800f0e321b6c41f88490f7209643e5920705fa1c1c46082030fde115c331821519da307c16a8117000a) (q (ReplayFast.packedGroup 6 0x22b43d145dd81262c32103c04725c100960128019040d152638a8b908917030c7c2802f1be111de0bb8eac88eb3a4c6f242a181520a842a4434f869e4fba238c433060510862108302870f277431789e481db048c08f80ed0a050bbe18d811e8443386c70c86fe83bb012425441c183f607da089c113038207ec55480570eee18120e0c6af003a07ec089860503820fac93c86a70e0e4d24554805704ba179437f899103ce23b423884770e5a1fac110806903ba0d2c9e041dd8636048c0e187e301ca400480590031eaa403c21281dc844307ec08986050d5e007437f857511da26440e0825b0672088212dc325000908860fd870700ae1cb493c8aa90c1107061b082bf0c61044e55481fb00ae0c6c00e86af0c92180c0e0811306c249dc37f8991030223b404485751d1a122c17782208227015c30185f50bb62aa408985752831044e02b86030bea176c5548475070e07ec12d81130382180c2ee86491552015c00e899111da17dc304c2ef0917495424543878d5e38dc2ba801d06be26440fd825b0226015c32481c10c0617d43538aa90c120e1c92a460989160e1e1c38325027a532a12dc0570c0617d42ed8aa904b615e4a0c425b80ae180c2fa85db1552096c23ac6fd2831096e0e086491552015c18d801d03020886091878f121e18220e0c6030bba2aa40fd8057003a1edc007899111da08842fb81c1069600120e0c5dd057e20ec9f7825b06660702110c1fb0f6e003c00e818113221abc37f86030bea17743248aa900ae0c6c12e85e50f7649dc41d8475049e08f418f82210666048c48780e5203240547ad9035205e10640ee47bb8f6e003c0fd88ed0c062aa402b800504760a2c044834b1d191ede02b8aa90c06176c2064603955207ec02b801d0d5e180c11d86310eef003c9e046f1a5162e42318c6ff08ee0a2a00ec69f0dd21bc402b81fb24f219dc301807f031600742e7c23b051501fe11d807e8b2f07ec3f543898f961ddc1c48631033114b607e85cf0f111246296859688d311a48af84911d360fbca3e90951e5d1ed653083d10f1d1ec600b948c8f4b024c1e8479597fa1e461e88bf28cd715342d0461580920dda24ec6af0c290c0e52687910f2a336c18183c7193a199c3358cd103f62ada181c79519b6127465481070f4a129c18190ff064a2f0a3d2c7950092336a24ec49d19a223743dd87a3905e18f4a1147958f2a1e8c1938bc28f47293419c8999269a1e423cdc64327d91e5619a8c588563176431d86c905611df68f082590ef91e4e97e8b0a8f230c6c5a2478b84b247841f2477d85da1a24994412f864a04ba052c0130149148610281f5004d0b0e16185208eeb0a448ae476f8dfa4b0210fc6eb1b0e087c438463580a218d23b2c05107c21d92267c44b07a2067e267819f1a9d1da60aa8f6e82fb05f4197476583ae0c6c10347619ba252449e084788eb30dd40c5474d8c32410a3a5c1571c9d133e0cf84ce8e5f4fcc46a872f1b523d72397c8d51ea9180630090a085e71acc179440f881e10340558e008e57163c206470b8af62af202dc9b300b51c1e1f386048d8f2aac02d46c39bda0bc235ac021002a081a121c2431215122e2d0848a8caf07f431e8f70872f09441cb45f79d1a17dc3f6448b8896122a0fec5dd03f918f63528923227d18ce1b990bc8c273cc48e3886e8b6b15dc2da913f07b6140a269c2df09a5182604086772075139e22784e6862f0e444d1831728450af615e8c928bd32a3c5c581071a5d139e2738da70aea4fec2b345cfa36a06622cbd07b2491163e1b98cc28b130dcc3e74587857e408a0dec1bd2901122e33b848a8afb04c430480108abf042c1f9850688fb374423e847e84c7360c1318cda83c7078c1e445598af6163c1bd451b8d621ba426d851b0ab24c0c6c38e288ab31ac437484db0a36111c16d809a89a7139426943f58026007c1fa941c8a371ba435884db0fb6361c714851a8a6f179493245158af2506c2cb80b880231ed4008813088b7116c69344e9a7f2147a24dc57b0c7a1dba1e8c00500920f4223dc4b90af20f7449b8f710bd2173424d8ea908f50f461e884d58bca17ca1e8c66106362e3c622883f23c20ccc1e8446796ee2d8c5c085371e6111961e5863288c31af42c483c686cb003c1b24445843a178a1f2c10705e217c498243d596fa274453f878917d50f464f18a950f122fea1e3c1f7240d02fe2b980be872f17843a5439189ba1192096c12d072d0a7e374919d03161bac14f839128090c763638514860f0c6c74e42f9808e119a177c5d9100507fe32581fe85b31ba432b408d808e023213fc53b094d082e3338b52841315644f341f790b2016a0d5c70b158904be16d81ab06a503e616c85cc80b7016c07c812f078e082a097c05b03ee03e41e3805b025e0f443db87070cc64b8a0fbc0f900b604bc18d81f70412082e17c8663090a14bc66b41f78aee0c7407a40f980b603e41f0876881f313a402481f71a1a340c36f88490f96211440d80f883ef07dc02486df108e203c3318cd7270e35fa0fbc05b03ee08261f091451ee107de0fb8d0d03ee0c6c097805b01ea161c68285d50cde12143978c9c83ef13a402486df10921f2c3318385192504866a386b481f304841c280f882430e1463040f98cc6048207ac57701ea1caa02dc2ef00b6205a07bc4d52881) (ReplayFast.packedGroup 6 0x3c26c81fb03060fb46ee81f31cb2142402382d083e70c9c37a857b06aa50820c1c00f03f623b40bd801d1f9e176c26c8183069607ca169c31b03c7004408f41b98bc6076c00b81e282f71a9c0dc928302f50a1e1e3845682f70b4c16d82dd05be06e4903857b283a05ec1ca811f22f506e614382dd05be0c1c03a802707ae1a8c0dc9206860f0a1c16f82d3060e21ac192811e860f0b7416f8307240e0b7416d800f0b2d0c1e26c884d0af615bc09f428785ba0b6c007863482f7003c26c8089088e01343f540d3807e034c03440dd81860a448cc877480431cbc29840118022050436983ff09ca100c28f832505be008c010831b02461ac41f09413036a0c7c2f381da80430044192831b02460f741f083c7064e115a008c01104620c7c369802300360054010855d00220d2ca5a817b064a0c6c09184e505be03743b581c31cba16fc0c1830728fa003c0c0417b82820b7c369941281bb0c9400881410da60d2c00a94b50636006c01184e50042157424f80e905be06d406e803f046a179c1938183060e51f4043827902f633fc16380930519037600883250246005400d80230da600842ae949d01ba0054011834b0c7e0fca06ec6d30046006c00a80210aba06d424f83e728d2179c193800f03020a1c1198fd701ba16ec3874011864a0c6c09185010ce6465c1b1823900220d0c576436385be0c6c09186b10ce6050436984e500460c7c00d80150042157424f821d063206d42f3861d232e08fc27a8aec85c313cc18142c7a16a1da482341d9835245e20c4c1d903ae06248d24145828a028a14bc5630c524b842824145893e1d4c3208832826f04dca3e8e9b028a4f9209bc4d91e1204dc28f4271873a45a212ac3730246102c9f684d9071d051600a801927c20512109d3c1065d08262c78408838f05f418141218412071c0908e4104961212090c52f0242082418187df240e217c1d48ac08413084c2928d350cc2084c292820906c634a2109c20906c6354a104c2e10242071c32388168243450c18d81c7009209c407d812104122e3c6a9852b0d76095439f81e9058e0b2c1ec83c7187235cc1c88f5104262d42104c66104123534295923c8413071c13880fb063601241ec81e904aa199410442558a561aec3618b808413121412a8ada824309c407d831b00920484389866104120f640f482f10f5a212436d86bb196e15046a44271852e10dc987813104e10a5e21b83d9052e07ec55d44378a8214ac65b813109090a5e098835d04e30484330843684130c0c2a08436838f172c104827108ce0f640f480490dae311441f91e1052e071c07d82f1089d119e23389dd0a663532233c66108de14cc6a9444f86360e3221bd33f0605063e0c78c38818b0c6c5c040c18a8a0c6c2a480fd10b62a6205ec0bd018a03047a740bd9ed602f47e540118192011c0918011007d0fe602680ec86770c6c19d43eb81261b6a076c0ed0a150f664d181f687530f8432b433f8d620cfa02dd19700b50c5e2898316871b03fc5c8420f839a083a17ac2f509dd0e2620983a8870f2d6477c436f85e207a41c44369805e0fe43ba436783d203ec8cb86c686ab07ec08981f68643024c622431384fe348a0aec3dd109a12e47b8847b086e136c9048ea902b909be049854904de3664081838684df024c69b419984de0662180c459078d0b4694c870e857712a44ae421f81da1a94834421789b615a4221932f25c1082e18f83d084030f842bb81c7009a03b20e4c3690ca200120e0c2f724190656192857083071abc3c0417b8ca24caa09fc3910cf904063c7875081ff04045c7865301fd040630a8b9281ff2e4c35b80ff164204045bb81c116c627fc0bb8d3f0ffa200442087bf0db63ab42ee40ff971e03fc0e087bd00921b7c423880f0202119c5c940ff80921bac0e08b6302022ddc90a86af115a060c00282db0ebe2e4c35b8c45107e4ec4428825916da15fc369817b13fe4a8c4ae813f22ea467403193dd01fe148496584be8307485435786eb06b61c348aa817a82034854054820b03ed03fe90a81c116c614ec3de8ca5060502a60e08b63015214ec3de853f0a4a0c0c4ae8b6d0376080400240a980922e3c2ba92150d5e22b40ca81c90ac22e045c988fb107a19948a48aa3043e2c3407f8b6d0152060c08040a98aea02a48358f6881ff23ec423880f253902a62ba86af1fb215840c28217015202dc12782bb0e4214841ec80ff09ce0fec2644217830a087c1ad86af0aea1584374821705a21b3c290838d176a0a0a168c57507b203fc22784e70f4212ec3ad9374843f1abc2ba85610dd20b6c5758f7706ce06140c18251042e1b3c24e83d909cd085e10280892531072690a8195171e15d435786d7115a00143af8e370e1e2e4c0e4818306e243120e4c35f05b6085c1898251049e4efc07f835507d6072210bc2db00922e3c2ba86e90d5e0dbca0f92b7277e15fc2ec8f9301fe4c2c94883010a42087a0cacb21032a2c341688049171e2e4c47d883f0cea47fa0cacb93042e2e040e080490dbe20fc4ff88490f96211c40787710aea2d8c35b838516664d0494e857f16da3da4190817301ca065210bcb8f00921d7c2ba92150dd21abc7e28b33042e2e4a105c1fb153d07062fa8a9f04162e242fa81c08417082c2fac5f5242917de976808b25ee15622facb8f0ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x8de35788091b11085e35880490cee3d2c2b280491dc619543578d8b0d662e3c1e88aa1064a278a109c6af10f9082e79b8dd504160c0a108c6af0d5a323c8698d948417299420c8f2283f31bec476889083e712a41b390fe83e30f446ba41e397020c4c53f41df863603fc07292ce83b708cc11e85fe81d71c7c07540a38636028c54f41bd959e19a4695418b8a76062a0dcc31b01fd06ae1e886d701fe1e54546820d13b906763c392eb10d6044209ac049078e07a4254813517e1065e3328a94832b03cc1ef419382ee12420c7c3db04ed062631e81f5072d03ce0498c4501e64f3c1f540f38312001c0498c4515fa03cc0498c45206103ce0c481d50312001c0498c450356024c62280f283171504691418987d61ae40498c451b36024c36f8c451a7214ec2018cdc80db01b483a418380da1f820bec06d0e2105ee0368ed0828f49d405a814682f3199c528416986362d2a0a8c10708bd05060fd805a8267041c178837d1bd9042e081877c81eb03d4132826b1d9d03d674a82611d3103c62d586b11a29034e37986fb0746395a05fc5ab05ee3a2205ec049252502a618d80e4814b1e3c04987b481473b7433840718a7a0c0a008c1fb00220ccc0ca4011846a004202ec35b268d004611982f706e605e4008807102461d142fe8f4300ba176473e8063158101761df85d9046605f40a8805d033a1684899912500921102038c2f700e2048a04fc213060501c60fd83e71581004617b8123040208cc11a80a3013e0f9c00880710151027e17b81230aee0fe2008c23500220bdc0918201046615dc026811f01d21ec4052913f0d6238f41b983e70bf201c405e9111067610a4049809f0dee0d4c14640bd809a0bdc08f812306e60804119823507ce028c07480bd0426520c05f8f14817b0bdc09182010605028e17b812306e60804119823500e238f40788ec905ee048c11a8373046601c402685d90f62029433d833b0c4206f417b81230aee1ac449b82710b9901c6112807080230bdc0918201002215dc3d880a5009a44fc3588e3d06e602f40788f930676028c88840bd85ee048c10080110aee1d1439580a985ee048c2bb86b101ea0cec7e28ac080e7060409140718d2e1a7c0b48dd3009218ac0408dca80df0f9c30285fd0e7a085c2d1406d80da1984483406d920e02f4036837f000a01bc4118841026501be06980bd00da0dfc002807112021b44037807311fa24442ec8321107e1ee43fd810b0dd60b6c7c980a911e234fc2ad88e501e223a2054c0bd09c219fc474888711ca0c6c77480a880e301cc038865f122101b605e806d028231144884141809202f2099c321122101b646c806d017a082c47e406d863620fc8f08771063e02f4037806d115622dc56191c103d203ec0fb8aab110e065c47240bd921a02f419c886c817b02f4443890d00de01b407e81930ee646cc3c48327116d042e0378071068a2332069c66311bd02f618d88aa814b004c244409b831e2e0204cc6eb0eb101fe178838c80c7018c42689fd240d018e42683e1240d006e0c48026800f1364369817b003a001c192800f00360144031869f05a61a0a031c00f02f60074003832500361b4c26c86b108060f1200dc08f1e121bbc7e7840300c5003e0078325000e00740bd86d309b21ac418f801b1f9e0eec0ed401b863603d40e182330ea900461198168801f001c0fc821d02f6026403f809b0036029400886b10da605ec0a083190af60e2c3ec800f03020c9c38740a582f6026435886d300fe003c0c0809b043a050418c857b07160c9c435870e8137026403f857b02f60c942a8856f05de21aa04cc6ef09b210142038503064a003c04c806b014a41bc11d816881330c6c91d86e90132483c26c80070dde4cb434f817b0da61a0c0f8855c8133136400386ef265a0c940f1886a800f0c94003884d00ff0074903406386361892003c31f000e018c193917b078e5082031c07f00c6181c0bd800710d60c9c17d84d90d620264377857b1f7a070c1e3833d0096011410e84c104c602f485890b31ed6422c84884270421026626c80070a0901fe003801d001e136404c86ef0a12173c17d809b0762062c0998e2f00fd026e12e837f057e0a0c1458e85007e0ec46d68ae11b6a062c3ba8291072608dc7214099801e026411d82828133003c476806302f63f3c30b84d90d62361c00e8327000e02642a88447050d0266369814109a60d3c18c4063803a0c9c327806309b2001c0854063800e136404c85090dde018a04cc007003a0c9c0bd809b0006026204dc6d30d620fc47e74099801e136437781690a1201140694063803a05ec369800f09b21ac47e780630371001e00e817b0da6003c26c86b111da060c00380170032011c14587eb05664d142f1875d080e0c641608650800f00740bd86d309b21ac404d8fcf03e6001c0ef8444800f07cc04d8183001e034c003829f02f63f3c00e85e309b21ac430e87d901320cbc1814099813208fa14fc18302f6026c7e781f30bc205420f9c17b01361b4c35880628137060c00780d3000e13640f94007801e23b400e817b09b23efc1d7857f093e4fb41f980110dda1ba414f923b000e0a0c152920f036a0eca008c4d90d62004404d41838306013c16941f38dde140a0c1c01d064e3d0c0c182870af616320c1c14105dd0076412801d064e) (ReplayFast.packedGroup 6 0x1abc014806b01161be434686f30d621a4c2e4803707f6147c09d816101be0cc470b4037814a00c4192862d01161ac43598e7d0046223421c817080530294018808b00120ff4112803702d639c4052808b00620ff4112803702d636bc052808b082600c41fe8225006e05ac02686910d1a18b43158403029e01ac34a86fb0186388c39c8723016600a473681d7004e0ccc19280e91d06036c3c683532925036e37c86f30d5a1ac42e482848053097401440b38d5e1ac435986b5038100de348868d0c5a18ac303814f001236947078e131c161fa43988733248e02448868e0d19be0024707825d04f2000438e803708b2092470a40a5816600c435886b3014a048c70b40a58d5e1ab435886b3014902ce018808b0d5e1ab435886b3016608dc0528da48167036c20980090d5e1ac40aa80e3044a16ac05f80e704ba38b471382910165038e06d815702aa381470381a501c61abc35686b1030e12e422b40e3812652ec201814a81b71abc35686b10a8a21ec4f240b381661e743928e230fd2055471a40b381860ad2018c08b082607a400486f90df61bcc35686b10d6610c40878dd51df63cfc01880b30442515c398875701b616ac07380e91c7e397c0aa8e4d0576279206dc16b1d1502ce059808b08623cfc01d850d01f6124c06d8e3f02e2143c7a285bd194d036e0b28e8a8167022c2188f3f0076143435686b10bbd022e11a83030116036c6ea408b81160c0c053c41f0219022e11a83031b8e03e4790408580a200ce35786b10856359a004c0330012022c11c8303014e02142509275021a371a053c08b0165021611c80850116012411d8dd4810b029c01980090df21d8404240a784761a4434680a70c55021604580330d5e1ab43588084814f0024019808b0df21abc35686b10452088c6ec8dd51b660124053847d010b0fbc0428dc6814f01240458009006637446e486af0d5a225c83c8dc71b7617bc32e8d8c811700cc00486f90d221a3409e87610116089c598408b80660c0c071841f0012374437c813d08fa225c23c8ec900461a4c04580a7092613d434a8275111e06bc13e80d70d6200643598127074a1d8430386fb0de61d343138ec70442397c1238ee281c700cc0048dd10df204f423e889708f23b2401186930116029c24984f50d2a09d444781af04fa035c35880190d66049c1d287610c0e050c76b8e131ca6189c071876d1d75022e01980091ba21be409e847d112e022c23c414380661be4004813d08fa225c6e88f1b0d5e1ab47928143045641e479183791dad050e01986f9001204f43b086910d1a2cc209ec23b0d5e1ac401983ef01b60c0a086c41b1b9d022e0198009290a0c0c04580db81b603e6213841d1e45036e790841f1e7d022e00480331d92006406d86f9207a022c23e40d7806200bc74f40cd883e105c6e640b3847608e46ea40a7801202c4019801f081100ce01980790df61a547ea806b00ea104c35786ad044e08e411d82311d8e37547718dff1d4e23b4121826508ea085c44c4033847600ca030c6b10d660392019c6af0d5a1ac4359803300c23a2c09180a51c0d018601982270d5a0e7c19d80d70d1a1a54086893f063100ce00480670066018424f86f90d5a1a4c20084990942159c053844b01023d1a053c12100923cfa030c0b5015602dc25b84af0c460d1a019c33304b600cc4d583330d5e1bcc356806109ea06dc1d0845680c31a4434686ad09c60b141348ebf0542020478b4033806613d43578aec80670c9400486f90d26018482881b5035a15a401981b51d0d01860308f0f035239d2030c0a70166002437c86930afe00cc2b4836d1ce900ce35786ad099d0026030831f019a101c03086950df603e4019800881f3018419980cd080603e410886ad0d62243c10940f98472033435686b108060c0c10881a7121e3ccc2128dce815f00ec70440618476033420180f9019a2244271813d22de01840578691044e4f543f9866d0d5a1abc0a183d12045050e35786ad0d6236442ab8bf302a6364a09ec6910d1a02dc150406189c62244348868d01b6018414e82c481f30ae405780cd0d1a1a4c11d82310472395c202840303f2101c27a94d3034e04f428f8303019a101c35786b120920cbc17e8170815f02bc0a180cd0d1a1a54349821d08924c52057c0cd0d221a3407c80af016e08ec15040f981f2035c6de421384763cfa07cc0cd064a100c37c86af0de61ac410980f90b92173406d84c507ea0eaa109c6ad0d62243c74140cd84760332108c6f90de65304a6741eb8d5e1ac43d540cd8d5e1ab40668587019a07ac356867701023d2a0f5c2610d5a03346cc8213055e1abc34686930006098c11382311cae0ffc8b681eb09ea04f428f859f241e3adc3058f1683d71ab46cc86af0aaa1afc359854915f608443058e9103d63642108ceab03d60842131c26305720b0413082130d1a1a5434982710172050c17488bb241e501a138c6af0d5a0ffc00142638d5e1ab4066902284c31ab40668d990d5e09842aa86bf055e1f048698c9484c3098419294d30b723c4a130c50d0df21bec3798237044200ec79f42378d621acc091421785f60f42066c6af0d66012433b8f4b042e09cc14d8ea7046e09841e882fb0cce19845c781eb044e0c7c11c8ec71baa0a648ae8783012220a46ff8275019909866c5866f1b25)) (q (ReplayFast.packedGroup 6 0x13e356804915f5010e0048efb1d4e013c33b8f4a80630894011822f1baa012435686af0012364435986fb1b664f1c14191390616370a011c0310046002c021861f0c4e3cdc7a58053044a3a9a029c2930d5e1ac4027841308323c8c1f7889708b2068c6ff404f805e0a4c136946e8087008c05940318046002430f8efa8047089400480231b7e002c77884250c0e3a6444e8739043a207c02140238046181c005821d0062104c0278293044a010c004854b10421cec26b86271d55013e3038023001600c410e8033882600242a586ad0066010e31c83d10c6d00ce40888210f3a1cec15b8e2306fe053c19d40318d5e1ac418180cd084a3c7c6b3862707de225c0288f3908b237e40148ea28047002c35786b100460c0c0668dc707de225c6b3862708b2368c0288dd91b6600a614981a28047373c035800b0df21bcc35686b1080610042ef828505ca26aca32400b8046002c027802900861abc35680308053002c027802300121abc35680291d323bac2f7803180923642014c00b0c5a008c004823f0066104c011804f0052030c005805f0e72207c0188607082618e431b821d07a100c601984130046013c014800b0d5e1ab402480310526114ca374031801601243568031006601ac01186b10d26014c1519139064a061c25685de80a71ab43578d9100121bec3598283278e380c75540318066104c011804f0052030c005805f0e72207c3918ea51e4217bc01880530d5e1ab46c88bd3012644e476f40538826181c31b404f885600ce005862d00460024181823f009e029c02984730065014e6e384271e41013e005862d0046002411f8493098a033c019c0090df60a2c35680491c8e00cc57d40439b6617bc6e34033801203d46f78de704be37aa018c00b0c5a008c021400b8062002c35784b3240d00c6005803108623cfa018c04f0066002c209803100460024218842b1df63a9c01480c300be1cc43998757248e02441cd8ec700ea3b8c2458e0300a63d2c32e8f2c80eb0aa403a80d91d1501d603c8de10d1624541cc8f451c7e0b1c0f08e5e80a700242188efb260211ac22c80351bfd013e019800b0826008c00486f90df61bcc30384310856043c77d80290186017c39987d3009e51dc2088f2d00320e94029822109e20f3c22c8463109637fa029c6b10d6610e2027c00b0826008c2158029006610c40048efb0186017c399877b0e621d5c71586070062143437c86fb0de600ec1108ea700123bec185823f22721dfc6eb8ee3039638fc12f828f048a0554674899303d900ce6ea8431001700c401180090df21abc37986ad010a193c30380331b7e36cc0278dc70926186430f8dd91b6e0e6c04682190f06368c3a38075019e0eb42628dc908b2002c6dd82a5122a37842e4404f9b66373c0048dbf06061be435786fb0d5a1ac41f7847308b20fd41458da3011609ac01a84b5097a0e243a094cd0e4e02e41cd82a91b6d00ce01183030926014c752841d1d3e49d4019850d009e02ba029c6af0d5a0214004864f0c0e187c30c84930062014c05292750066225c286804f0076036c70740a5860600c435786ad010a193c30386190c3e014c20e80df1d760e6c92387310149014e249805300123bd47a08ec301860a4c10782190f061c9c6fe8747019e0eb444b84c51e523c8422c800b091a3b7c0bd819b1fad02166ea80851e7d02ce1178dd48063008c35786b109263c4c2188303006236cc752841d1d3e49d41d782fd0a1a02ba018c0311e261abc21883030c3e186424986070d623c2c05984c507de033c06b80df801236fc20e8eea81670c0c018860700121abc35880b31b7e3bfc759841d217e3bac9238473075e0bf43988def0e96383a059c0310606181c37c86af0d6202cc23e850d080a00ec06d82fd01af035c20e8db70432368a06dce0b0432000206bcebb043237d2059c303112e02cc75d841d1b6d02ce30381cd05fe491c3988dc3014b1ab435892710a8e1672046c0090df6132426081e7019e022c77a8ec3043237f2045c3030d62062c55c408589261be437d86f3060603e493a80330a1a013c01d8220806300c47894043801208fa01bc16b011900c635786ad0862193a014c0d71b8e00f46d94023810a089401480a5006201ac316808b006e05940218e1f064a02cc011850d00763a0a011ce7d00462232059c0df1e05010e0b286910d1a100c31583251cea3e0c37c86f30d5a1ac40d882ad0d0219640678e8303220b0a01bc029014a00c401b80fb00d618b475d8eb70086387c2788ec280871a4434680b2806f00a407d80a5006201ac31686910d1a010c71880b3006e38c2021c029014a053c018806b0c5a022c209800900863b9c6e18f031c461cc43ab924701b6387c06fc4f11e15036e07d86910d1a181c315910d1da63c2c0b882a71bbe03640ec8f0e808700a407d80a5006201ac31686910d1a010c059c4970c55010e01480a5006200de70f80fb00d61ab40b8849301b2010c0248d990c163d042788f24805302940a7803100d6022c2098009044a00a406c816b1b4a383c70584931c461cc470892470086245470e83bd1c1900a673a8031005202940458037036a02cc31686b11cfa008c0e0874881670294018808b07f614740b8804d036a0c94199806b0df602cc07480ca816701ac35780df15d900de05286ad0062) (q (ReplayFast.packedGroup 6 0x530c016830300463a0a000c0091c12383c1358000805f00a400580090df61ab435886b3046600fc145878f009e040470485c71c1d00b6014800b0d5a1ac435980d102de08cc3b58069007e011411e878f00121bec14586f90d5e1bcc35682211c12383c70980010bde09ac57740298016002437c86fb0de61ac4359802902de08cc018802f0066010c3b5803f047a0a2c6ff8efb1d4e0884135802c80671ac400580590d5e1acc04987a5006634bc4ef8b8b17ea040c0ad876719e1010e005802902de00bc11e803100863cfc35886f90de6171422d40438866002a017c66d229a00c4005802902de1be437d86f30066014c1a38043100e0c0c11e802f0441014e0058029046605bc00486fb0d5a1ac412981eb29820a2c14184a1054e2be2021c00b08660d1a019c00b0df21abc35880930f4a395c288878708e23c02018c66d0afe00c4024836a8063002437d800b005208cc06881a903ca0a0c0b786b10d5e00c439b87a5006608f40214033928a14fc569403180121bec0058029046603440d481e505061abc77a8ea51dbe097c11e8af10f4a3cfa016c94515a6040c55240298d6219b435980290afe00b4019836b02fe00ac0184033806200a4005800900d6024c03281d300ce034a018c02d005215fc33686af060600bc01887010ba100c60168303005e002c11e8f3e805f14bc01d402d80161be437d86f3005a0c0c017816d1c2e14ec018823d044100c635786b1298d00be0058009007e08cc180804f1c1e0004704822d1c160a440d1402d805e013c70b86af0d6200b4a5d87a5080616ba017c04f005e002a016c04f00161be437d86f3006100a60058029086600b2017c16724d900b60278029005a00bc0198e830d6213c41754033809e002c0338e1700161be435786fb0de61ac428887a5006310d4110402f8d6200bc0d98d23006600c4709404f80161ac4359816d024500ce217800a805f002c3578f331e4248dc21d8f3f012607c2014c02d0d62002c3578303031600a401794c91e4100be358818b0d5e1acc7999237082e348c1e581e2805300a4005402d8df21bcc2e4402b80ce002a014c0d50f31009600586af0d625322011c5230075002e01286b30012002c029854b0052013c01186b11cd20a44015837f06660adc3ce872500be00b40918e068057013c011802900a6009473482910056395c17d83690d5e1bec34786f30d621acc73282351d16024c3cf8e0725be02fc12e807303a222a473c402b8016009473f804f0016008c0148053004a39a414880090a96053c93987390e460ad439d87e50056121c8dc402b864a00242a58291029e49cc39c8723056a00ac004854b0522053c93987390e460ad415b86af28a240c2015c6af09450096004800b00a6152c014804f004600941bf833307263adc14882b70f3a1c9402f802d046e3842012c0090016014c2a580290606013c0118025047e18b432280330056017c3fb946f0e763b040508293051e1f942558ecb1d5e484422e8ebc80571acc016802b005e382401b8de6806701d435781950cd221246d88c8c804b008c35786b1046a0094763803304ba018472b80bf01261e7c70540618016008c76082350012014c2a5802906061abc35686b10d66053c0b592731c163b0c21e873b007611543f2850d08b20a142d684b0806708d401180251d8e002c760800900a6152c0148303009e1abc3588033029e05ac9398e0b087a1cec0168051075e1f94a3783f701423b92019c6b10d66395c049879f0246382a012c0090016014c2a58029009e0a4401282b50f3a1c9439392730e2e053c0304025809e1ab402980290606002c357802508a60a44357809300660f443058c8d1b264f145f940258d5e1acc12e86b5004a1ab41c6823503d21be434686fb0d1e1bcc358869300ea12a43348d2b11fe2fcc19280f113ba040c11040758d5a1abc229405380a6369403a816b1b5d01d602982371b49018617d8e5680a7014c6e386ad0d62373c278803b1a6e1434090405380a608d435786ad017a3752029c02300520c0c004842d047d00d628685de8053013c01180090d5e1ab420980291b6e00d46e38053047e36cc32786070432225c6d1405388261abc3588029006a371c1d79326806b002c0148dcd082a373a014c00b005200d40418f32806b00a420986af0d620fbc00580231d82013c37c83af112e4c9c5658df91d46181c10c40298826013c01186af0d62106421280351d8e3aec1f788970176086c22c8de91d2200a47654035806a08d404e4035809e108c209802300121abc356823f0c9e3a9430384230832104c1cd878301223c8435786b107de116401a88971bf9013e02786b10d66048c004816b1ce1013e0048e0f0d5a1ac4359804f0de20c941e886af0d5a1ac4359838d1a56041c546404f8012018470740318a4a00ea011c00900460894117803104ba013c89c830b064a3c4c35786ad0d621acc024826f0d5e1ab435886b31b224f1c0918e08809f097411786af0d5a010c02490228087002477d8ea704be3b8a018c22f044a002401186af0d5a1ac4359803122720c2c1928f13009209bc021834d1c11010e35786ad0bda3642018c22f044a002400580310a96008c37d8283009e3bec7538ee30086104c1058f3b1e96025c7964043845e002401186fb044a0a0c02780430061) (ReplayFast.packedGroup 6 0x1409880231ee20e4418a814d09be013417c40059ea201541ee857b283a001402e8047067604c424d814d2045011e18d8046809b04742bd941d0b8205342fb40478af6017400283dd00c204c4076804d008e4a6481140618af60f74a0e8f510262126c0a68af680bb3d4442685a1063601741ee89fc80bb4b542bd884d03fe192c03783a6800b00042bd805500ba3f64002405d80aa213418783d11ea20094387812100921b6402e819f108e203c0908d4d276216cc6bc405d9ea2092c18d835d0af60f74a0e87b10b124bb4023820705c627f402e405f8e520f542d884a508f210fc2a991370d122dac5379449137d0156192831b00a70f742bd8053002a03b2029c31b026215ec1ee811f008e186c97c847e809f040c08292f2807707ec018402d80760c5c016404388fa124c9ba403b806203840164031805a0f640168049232e00c40ca8845103615945fc8d351a6217543074031805a465c02483030a760c6c5fc86d9108a206c36b838d094e2a54548931b153500b61e8802d00062fca016c303007600c4199802d08a20f443c383d100a620fc08581bc805b0ccc01d83d10dae0c0c0168547033a259c07d82e121fd00b6199803b005a0f4401a402d8002013c2bb8043004a0f4419980310076476441f91e10f72015487e8ac301f621ac2b0802d0b1623d2016cad7005a30ba02ad1e107a200042bb856109a24bd2027c3d10666010c01292eb1aea0f440298847101e3cc46c9404386560f44199804f0085014e8ec88e6809f1c343ff804f07a20ccc04a404f800215cc2b0403187a200c4195833300874bac0d5403597ea2a3c10689de80631c341b0803b07a20cac024803517ea0b2435e84a90e7e07a407d85e900620f1a01ac00100921c341b0803b07a20cac021804f006a455c27c802500a6311487f883f23c21ee423b80fb205a03aa029c0010076010c1b0804f09f200942bc8fc524421c3401a83d100922e8c0bb871b047a3982027c3d10269010e02483d114222a2c1648c45107e20f48a4846100021ee435b870d06c200d427c8a27004a0ddc8e7913b0cb6153a01dc3d106562e2201bc543060500be10e86d1025d00b6133913a804b00946b58339008500ae1e58302804b00ec4e68025005a03cc0158a79005e20fc6b0878b1a3100be0168a79005634640498025006e4c5c099853b03d20c0c3cb83c6805b00dc0178025005634640168a79262e14ec3238302808700ec4e6402b80860f44079802b1bf631f2021c043009e26a4027803700760f1c10281f511e616d44e6404f8daa00ec12589cc808700bc0798849005636c463c403b806e0c6c0a7803b0606010c02780530afa0f1c0f48201005e29dc5b9932101e5014e021802515423462027c04300760c0c18d814f006e014c02a857d16b614fc027405582d2014e01d83030636053c01b805300aa15f40bc40558086014c5508a5c80a7010c1e8803b01e620fc8f083030636053c01b8aa101fa0bc40f483c70afa346201dc03b0087010c6b5403b94f2009407e85470fa200ea027c02b06362cb41be86c4808729e401d8025064e4d345f24037806e357418d8b7718660b2c0158c7d14f235b41c2879321be1f143d38d4101f6041c3dc81e906ca34641a08f090482099c8758ae306220fb41e44037806e35a201dc02b18f900de53c803706362ddc0158c7d070a198433187c51ac233b48f08789289a27341258d18806f2f9401b83271ad500de6ae8a790dae0c6c9b5802b0e1e1bac1af838d263235a468c818126d100d6000898e80570c7c01540338216202a018d157205900ae19a802b1ad600be1e88d6080570cd40158d6a805b0f1c0f481dd17c900ae0128be514f2012416481f302a23462012c31b16ed008e0ae8130801714646008cfc80130c6c5c5400385f60012000c0030016019c35886b30246002c00180670d5a1ac400480350016000c01184130012000437c86fb0de600ec70e8e13046608b411e8e091c161f241104023801610bc001c00100161abc348868d0d5a008c001800b004a201c00480010df21a4434686fb0de6088401d850d00565242012c00100161a44346802300560092004c0230012000400586af0d221a3435686b1005a3cfc033815f1c2e08b431580c0805b000400586af0d221a34356802c8013000400586af0d221a343568009004600b679f8003800600ae116862a8013008c0048e830352002c06886ad0d663cfc1c6806b00b21abc217849f017200ac03380c10a8a056c11987630ece00bc082886480570004348868d286d00a6016815a801300a4005800901aa1a34349851f0866175a014c6f30012002c37c816f0b9238ca012c02506061be435786ad0d62000c79d8f2308f20f32004c00100121bcc34686f90d221a543498f411dea38ec28f85c51e7a3ccc149848f00aa0684063820305b23744209846d030500060058233000200a435686b10d6600ac3c7402f8d5e1ab475280311e4100b60858762804708f40054001801608f435886b30056048c00486fb00460a2c01486ad00022bea011c6ad005200ac357802d005e008c11b8e09006317bc6c8402380461be437d86f30d66088401b8e8a805f008c3598e13006e39e2016c00b085e008a015c02b0047002c37c86fb0de60c0c017816d047a008c70b82210836009470940238052)))) (q (q (ReplayFast.packedGroup 6 0xb60018027000a003c2bd808908f9006e0018027005a0874433801b07d20f5c9cc86f700f21bb40058093000a003c1818009063600340188035022200ec27f8175262a24fc01e8009001a0abc11d9195058e261a01ec21d00ce08fa01dc003004e0014007886700360fa41eb9399005a087401a80310dee01e400580f3107e1ee42bd80090636157c29a84df10ea431c1208147262a24fc397895d02c625ea01ac003064a009a018c003004e006c1f486f700f200141928068805b000c2bd8005004e003c3b0401b8006009c002800f0af6374423c83911d91004626d802480170c5c00140098006002418f802c80130024001800502822b02004c01100161bac001833f00220034001831f005a018c1998729003600d4004401b8006009c1e381e9063600343c8830f0e521b7441f884723c2203c1ea89dd0b2a006a008c31f0061002e18f8003004e00b401d800b0006016c36b80111e19002e01d800b000600b4090805b03d2009c051403b801600c600180271579002e18f80030076009c18d83c703d2002a001c06f00e60504018803d0606020c2a3831b0006048c02b86770aca40ea01ec003015100c6037807302820c0c041854703f600c4422881b107e09648f0804900ae09740dc800d020609fc02782ed059a1a2416784f7007a0f0c0f7877902fa01b444588830c222202041c07300de01240a08303000606e44db827f125d01ce001800d13ba06e45508072800701bc0438333000600340414087864a00ea039c00d1a5501be7fe8049188a20fc8f0938b037201bc0f482f1020e01ca037c049271601bc0dc805b060609fc039c19713d101be0de808700e601ba043c1b9020e00345464073957a1b5c19880730a760c0c00681bb0006020e1928bf280e7077c29f845080df4b3c0dc403b828200ea017c00d01e6211c407802f000e1ca40cf85b300dd00be00680250a2223e4798806e804f0014016401b95862daa005c049001a2e1c0058857060a30f2006c00d0bca481a006c00d03720f44079883f04b247842f28661012a49a2006c07315ea0f44006801b07ae0234003802f0819006e57a807307a203cc42487cb055e009c13a8f770035009e57a807307a2225404980f3107e06e400683c10cf207a41f483d706be0a24128802701060d7c2bd828904a2225429a4083855e01cc1e880f310921f2c0748aeb00370e0c29b400d8af62bd403983d1001a15ec57a807306be0f4444a81b901e620fc04181e921da03ec3e7844323424bb426f80890035020e57a807306be0f4444a828b05060224128913f2889003602e82db06be225436b80970112021c13a835706a2020c1db847923420244006409786f64be4240408385b63ddc9998351277e1c3a039c0830cc206e41e880f3107e2bd403980070f1634d2039c66100e6354a041c5e524d101ce1e884d501e6020c3308847101e212457a8db10a6e0d840398f071afd020e0dc83d101e620fc8f0883d004a2c0c77080970bd6020a04bc09707a22bd40038598812f0f44079883f004a0964046830308ca132a04ac3e51a690236046832507a10236046800507a203cc41f81b921da478417686870d121a1433085f10e6a34d2048cda70d9e11340e4408d800a06e417380e48117159c0124085a3f60092041c6bb01ed01e60f383c680df320c5048d7880ab03f40cc401d803a34ac1af80071a9a01bc18180551aea14a418d8b8900f20c8c64682810652277454680fd0b66202c40991e106dd01e66c880f3107a45246ba80071a9a2c2c2f94055800e0d7c375920709f63644024812106be1bac27d8d9100aa40fc646406f800a481a00ec06f003a0d7c375807900ae020c69b80491a7215941bb408389f63fe203cc01d063e01e402b831b0cee159419c812301ca404203ccd2306be1bac69b80f300ae20f469c85650e1e08548a487d51d42009200ec1fb104a007403c818f081901be6c58d3500de0944a04406f912a18f4a118079003a020c09682db0dd61b340374083803a354c44a8d9d06360e340fb80f3024207a41028847101e020c07d8a9501fa278c2da8d7f274200942b981392802009a041d2b301e501e644a82db0dd606247c9402f864e19842f29293005e01e469a402f8bca225494980f30cc2001c6a9802f0be64ec401281390a3500be2f28cff06360e34330802f01fa2a52017c35f0bca4a4c33080071aa603cc2f993b1004a136c35d831b071a048437585d325e607a4141831f005e079c127870f06e2145203cc661152a03cc41f85e50f160c6c90a40558af20152018c0f3006101d608b85cc800300042c94073800213e2037c0010905019e000861c80cb00042e1406180024d5202fc0011b0d01760008e3680ab00047e2405380020ed2026c0010d55001618d8004808f264c61c4005800a0ce402940238c9a39f2002c31b008e015442687df000a0f442c88f5100461ca418d802507ba15ec26786dd107e47843fd805e808f008c1ee857b0a06087c0984005909a1f7c01189e5000a3d440128c4b1532360c0c98d548047013402a87df008e0f441ee81310232008c2ac843f000a15ec28184cd01f63d44012884d062e133c2a987fd23664bd2026c0470262046c07f4047862e408c011c57b07ba507424d81fd026203ec08d8055109a4a4c090879121fa0e32002cf5107ba) (ReplayFast.packedGroup 6 0x2bc37a86ed00fa01ec03a80070e5e0b1c3a7850300ca004401080ad009100760168035014a001c018800f015e007493a80a30c0233fa00ec6f500f6007200dc0070dea01ec00d40af806202ba052c07d000e0274877940b014900ce29c80330b650146028802d0f090146028866f06362e3a028c66f00a219bc05c8d5300da0b2435f80b723523bf4306812b28a215fc1c287c51062133428f40b9859219bc01889e3066e02de3d987c7070902ce01680292039024e018803d012a0034282869b0052024a04ac3d3000e02c40b5841122ca1d4c04a91928163005c018806b00fe02be03d803c81170d7c045402b80564e6a047c07b0b91017e01587f900bd00e60478038815b16042c58d84815701ac03f4065801a140c24f86a90a2e0192054c49f014f003400384110e860ee2001c145000502961588002803f007c15e40a3803e15aa050c01f0389027609680028133007c9324097a746000a04acccf0005024ea2f80028123519c001408f803e4f22046d3650005022e00f8f4881134b1400140879c96000a03fc6e7000501f6372800280f71c2400140778dc6000a03ac6e1000501ce366800280db1b2c001406b8d92000a033c01f18ed018600f8c6c80bf007c51f405d803e0dd202dc01f1919014e00f898a80a3007c649404f803e3242026c01f176d012e00f8c8680930c346ab4045803e13aa017c02f14cd010e0178920807b007c0e14039803e00e201dc02f13e900de03880371a45008e05a80ab016e1254011400b800e0b540054035801a001c9e0880480630ce4001402f800600bc1938bd6805f007c636802f269a0424001402f86362d8a016c327000500a63268002804f192400140239cce0022010c02100f201d47c540219f2e01cc88d401f866a000a00ac1030051004e00989c713b5004e2c5801e801f0034a3993950a09003600186f50af615dc00986e70d36003400780151579003e00186f500261b9c34d800d0af6001c010800f025a2af2010c0030dea004c373869b0af61a640ed800d1579007e2c289bc8027000c32680030c92004a00bc6430005004e3858013002e13740038018802715ec27e827b28fa3a6c0098256801b004c00b80030a0215dc2bd8007066a0ce40e1801f0c9a192411e800d0041007e2bd80030dea1b9c34c87a9240d005e00180070a06511437a831b067218cc00b80190dce1b2402780c90edd0066001864d0c86103200bc003046608d437386c9009d0056001812d0981004e0018007003218a437a80131c960f8c28380410045004e00186290dea006400380130a0e0104764840d0c86003a009c6290aee005c009801500b61304314805100961c6402286f5000e08ec007c0030dce1b2404f400d800615ec37783f328fa052418d86cd061200ea005cdd10013004403340038012003c005800f063e0c6c1c6927700fa0034001401d9ba211e400dc0430981002e004844f003a00c4024801b070a00b417387c50f86478412c914900fe0bb498281e90d0a0f0438181cf0069001e00580070011002e0ea800a801b009c296802e80070ccc001400b8016001e19c80071df21bd41c393a30c8600f2003c01f009a001c006874e800f0ce4026831b0d96001c04782550dea256a006c4d90af618a4a2286cb06720c6c026801f001a147c90b811e801b0e4402693ed0c861b2c37386f70722014c2bd80070672127c006804d09b218a4a22831b003e0cd414b805d036a032a02ec1c32142429402f8421213d014e00386cb009a1c24a2f879b0b05003603b807b0019013600f818c807b43ac784801f0d96001c09b401f807a014c00f8ef9070e3c2437e85a507da0f6c2fd80b127bd007e029803d03aa04b43658335000e136408e811500c2363c02682d705ea007c85c4053807a0ce409686cb000e09543248386807b0ce40ea812d0d96486c31d85d9080a1bb41c390690bfa17fc17984890701001e1938006801b02b402e4007800e07540064007800e00f201dc0530c65003619380070019007601885e509da00bc01d801d004e4d34035800280770b9c01d806b8496002a034c0e924f90186980809880af18b48b280570d92517c043805f8856017c24a80890c5a015c8b286c928be01ac37381a7098211a437a85a900da0f5c02e84d9070e0184094405f811218b402b91650d92517c03583af290a13641c388270aba459c0d386ed00be0584916406180d20182044c62d00ae4594364945f07c60fa4260405780120f9c8b280570079019e033808a810f0f8414a408381f6020600880670a0901e6212830280eb105c1814073883e0c0a037c427060501b62a685a6804b15a40124069830a0092033c5730049018e270802480bb16a484285a680b715ec09f404f9cfa071a023c0471701000e00189e48093000c945403d80062afa01dc003051900d600180808063000c64a402f80062a62016c0031b41009e0018bfc8037000c69b400f80062bda006c0032045002e001942080134a4c001c00300160c5c0048ac080172bb4004c009024a0f1a004c00b03f6000c0028303004e003c00680350222024c11a90b50006009c002800f006a15ec004831b037e0822005c0030af6009c002800f08fa0c9418d8003005a15ec0768031003601740058027000a002403a83b10ada00ba018c0030722009c002800f1d91)) (q (ReplayFast.packedGroup 5 0x4b22004c001005d001e90a8005804e000e0188005063625740018007020e014c01692c912d9001e4978005863600041a48005005a0c6c5868001063600145b180070a4e0cb43f387af0fe20c72003c00701220c6c0028b6c800f00040a78007005a00e4002831b1702048c01d85392019001e18d8001029e048c01e9006800b0014003802d009900160038009001601ec0068005000e00b45f0800f0986044c406400f954e285445a91bd00a90036003800c8013001c00680050012001c8e9802d17c10036000802d17ad00160048007001a003c000814f005a2f5c29c80330c2615fc002400f80020034048800705ce053c01b802d17ae042c00a8763101601640ac85b7024600f40958079049900360488007001700b45f74009800e00b45ff400580c6025c37a8004800f000400392c900c20b2498f83c1003e022404c400780024b2403085270a72019c048804a800b01b427480248007010c000c00f000602ac0088001000e008400594851ee1000600d8001000e00c42074001806a00240058003000e0034282800518d202d40348003001e01fc03980a3016a1a74005800d0a0600040458359008a1d9405940058026003c001807f0d3a01cc002809d0002131c0458aec8027002c0068505000a002407484c724f90026003801328ee0022009c003000e029c011809f0006001c31140118162002c003800d0a06024c9e0400b8006003c04640038052005c01a4001805a00c400180010b5a00f2000c0010016003c04380a880170004001805d008e4dda000c00f0082001c00185ad00ba0004005866b003a4dda000c077001a000c2d6805d000e140c35086a9002219ac00093768007006400180b10069000e01f80130aee000a01fc0210027001c0098d488033001c009809d000a00fc00c802101dd0066006800f000e024c281869b09ba006403f403f80ba00a4006800f00fe1a6c2828503012a015c8524013802600fc023c431001a003c03f869b0856140a01fc013007e003c020c07f00d600d201fc00700ee003400e85030d421aa4000401d800e5212001c08f001e001ca42881d0005004e009801d016215dc00780a90b89007600980b10142029a009c021018a008402e82e7003a004c6c2858b2145004e0108085010205cc07d80128043003c90c401d800e19ac2bf82e71b0a1b04382885523c2020c04d400f801e006e002809d240d004e9bb8046801f00c4007803f045a001c18d86f500fa00d423e80a50b3601043a780ec801f00c401a80a500360074003802d001e1bb403d80751ba20084155801305aa0192009c07d00f6001c0048013226244b40378f968043) (q (ReplayFast.packedGroup 2 0x40018017009d001600b80028003000c0008005005a00c4003823d047608bc11a800d001600245f98bd7020619a40919025202a3d6c06e901880130004005800d0052001400382c90012018402f805a80130b240078d9300560022007c05127890036014800900e2002e000802d0062001c029896d01ca) (ReplayFast.packedGroup 0 0x18d80030002001c002802d1522002c9a68bf68007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33512 : (runProg 6 (evenMask 217) (s33512,get4 s33512 0) p33512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h31 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s33512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z7068 u16 16),(R u1 Z4 1)⟩,⟨Z907,(R Z4950 u78 78),Z907,Z907⟩,⟨(R u99 Z1797 99),(R Z5508 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2610,Z6098,Z2610,Z2610⟩⟩,⟨⟨Z268,(R Z4101 u78 78),(R Z7364 u31 31),Z268⟩,⟨Z1119,(R Z5037 u78 78),Z1119,Z1119⟩,⟨(R Z1976 u118 118),(R Z5631 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6332 u16 16),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z454,(R (R Z4699 u56 56) u120 120),(R Z7727 u108 108),Z454⟩,⟨(R (R Z1363 u28 28) u31 31),Z5314,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2180,(R (R Z5744 u56 56) u120 120),Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),Z6532,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z625,Z4826,Z625,Z625⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u31 31),(R (R Z5400 u56 56) u120 120),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u31 31)⟩,⟨Z2402,(R (R Z5849 u117 117) u127 127),Z2402,Z2402⟩,⟨Z3498,(R (R Z6852 u31 31) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z7119 u31 31),(R u65 Z31 65)⟩,⟨(R Z969 u67 67),(R Z4969 u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1835,Z5540,Z1835,Z1835⟩,⟨(R u99 Z2651 99),(R Z6176 u16 16),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z316 7),Z4260,(R (R (R Z7457 u16 16) u31 31) u108 108),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5204 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5663,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2959 121),Z6380,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4741 u78 78),(R Z7813 u108 108),(R Z488 u78 78)⟩,⟨(R u92 Z1426 92),(R (R Z5337 u56 56) u120 120),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2243,Z5769,Z2243,Z2243⟩,⟨Z3325,(R Z6614 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),Z4850,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u92 Z1651 92),Z5424,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2448 u127 127),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3550,Z6885,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R (R Z7193 u16 16) u31 31),(R u65 Z63 65)⟩,⟨Z1023,(R Z4989 u78 78),Z1023,Z1023⟩,⟨Z1879,Z5575,Z1879,Z1879⟩,⟨Z2700,Z6228,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z338 7),Z4384,(R Z7533 u31 31),(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R (R Z5265 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2077 u120 120),Z5685,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3030 57),Z6430,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z535,(R (R Z4781 u56 56) u120 120),Z535,Z535⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5356,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2259,(R (R Z5793 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3375,(R Z6698 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z806 u78 78),(R Z4872 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1712,(R Z5450 u117 117),Z1712,Z1712⟩,⟨Z2495,Z5988,Z2495,Z2495⟩,⟨Z3613,(R Z6923 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3984,(R Z7279 u108 108),(R Z165 u20 20)⟩,⟨Z1079,(R Z5015 u78 78),Z1079,Z1079⟩,⟨(R u54 Z1930 54),(R Z5604 u117 117),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6288,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4544 u56 56) u120 120),(R Z7654 u31 31),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5288 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z5710,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u92 Z3104 92),Z6484,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4798 u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u126 Z1541 126),Z5377,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,(R (R Z5825 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3430,(R Z6760 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4895 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,(R (R Z5478 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u121 Z2548 121),Z6040,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7010,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3757,(R Z7076 u16 16),(R u1 Z10 1)⟩,⟨Z917,(R Z4955 u78 78),Z917,Z917⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5518 u56 56) u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2614,Z6114,Z2614,Z2614⟩⟩,⟨⟨Z292,(R Z4116 u78 78),(R Z7405 u16 16),Z292⟩,⟨(R Z1127 u118 118),(R Z5042 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1987 7),Z5636,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z6340 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z460,(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7782 u31 31),Z460⟩,⟨(R u92 Z1370 92),Z5320,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2187,(R (R Z5749 u117 117) u127 127),Z2187,Z2187⟩,⟨(R u126 Z3302 126),(R Z6584 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4833,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5405 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2411,(R (R Z5854 u56 56) u120 120),Z2411,Z2411⟩,⟨Z3505,(R Z6859 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3824,(R (R Z7141 u31 31) u108 108),Z35⟩,⟨(R u84 Z1002 84),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1843 u35 35),(R (R Z5548 u56 56) u120 120),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u99 Z2659 99),Z6184,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4300 u117 117),(R (R Z7464 u16 16) u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5231 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R (R Z5669 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u121 Z2963 121),Z6396,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4745 u78 78),(R Z7839 u108 108),(R Z492 u78 78)⟩,⟨(R u92 Z1430 92),Z5341,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2247,(R Z5775 u117 117),Z2247,Z2247⟩,⟨Z3333,(R Z6658 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),Z4857,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1677 1),Z5429,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2452 u127 127),Z5964,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3568,Z6889,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7209,(R u65 Z67 65)⟩,⟨Z1047,(R Z4995 u78 78),Z1047,Z1047⟩,⟨Z1895,(R Z5582 u117 117),Z1895,Z1895⟩,⟨(R u84 Z2707 84),Z6240,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z361 71),Z4400,Z7555,(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z5270,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u120 120),(R (R Z5690 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3046 121),Z6444,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4785,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1474,(R Z5362 u127 127),Z1474,Z1474⟩,⟨Z2264,(R (R Z5799 u56 56) u120 120),Z2264,Z2264⟩,⟨Z3384,Z6708,Z3384,Z3384⟩⟩,⟨⟨(R Z810 u78 78),Z4876,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1724,Z5457,Z1724,Z1724⟩,⟨(R Z2503 u108 108),Z6006,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3618,(R Z6940 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4012,(R Z7293 u16 16),(R Z189 u67 67)⟩,⟨(R u54 Z1086 54),(R Z5019 u78 78),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1951,Z5611,Z1951,Z1951⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6298 u16 16),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4611 u56 56) u120 120),(R Z7674 u108 108),(R u65 Z418 65)⟩,⟨Z1296,Z5296,Z1296,Z1296⟩,⟨(R u121 Z2128 121),Z5718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6500 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z583,Z4808,Z583,Z583⟩,⟨Z1581,Z5383,Z1581,Z1581⟩,⟨Z2344,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2344,Z2344⟩,⟨Z3441,(R Z6787 u16 16),Z3441,Z3441⟩⟩,⟨⟨Z864,(R (R (R Z4934 u56 56) u78 78) u120 120),Z864,Z864⟩,⟨Z1756,(R Z5487 u127 127),Z1756,Z1756⟩,⟨Z2563,Z6050,Z2563,Z2563⟩,⟨Z3708,(R Z7031 u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7081 u16 16),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z4960 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5525,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2635,(R Z6134 u31 31),Z2635,Z2635⟩⟩,⟨⟨(R Z297 u78 78),Z4216,(R Z7418 u16 16),(R Z297 u78 78)⟩,⟨(R u7 Z1135 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R (R Z5644 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),Z6350,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z469,(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7786 u31 31),Z469⟩,⟨(R u92 Z1375 92),(R Z5326 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2210 u35 35),Z5755,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3317,(R Z6592 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z657,Z4840,Z657,Z657⟩,⟨(R u92 Z1637 92),(R (R Z5415 u56 56) u120 120),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2423,(R (R Z5860 u56 56) u120 120),Z2423,Z2423⟩,⟨Z3521,(R Z6870 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,Z7158,(R u1 Z39 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4980 u78 78),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u99 Z1850 99),Z5559,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2669,(R Z6198 u31 31),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z326 71),Z4308,(R (R Z7479 u16 16) u108 108),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),Z5247,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2056 u56 56),Z5673,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6404,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,(R Z4749 u78 78),Z7846,Z514⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5348 u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2251,(R (R Z5780 u56 56) u120 120),Z2251,Z2251⟩,⟨Z3351,Z6672,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),Z4862,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5434,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5972 u16 16),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3574,Z6895,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,Z7232,(R u65 Z71 65)⟩,⟨Z1054,(R Z5004 u78 78),Z1054,Z1054⟩,⟨Z1919,Z5587,Z1919,Z1919⟩,⟨(R u54 Z2720 54),(R Z6260 u31 31),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u71 Z365 71),Z4416,(R Z7599 u31 31),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R (R Z5695 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6452,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,Z4789,Z548,Z548⟩,⟨Z1495,(R Z5369 u117 117),Z1495,Z1495⟩,⟨Z2310,(R (R Z5808 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3390,Z6725,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),Z4883,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z5465,Z1735,Z1735⟩,⟨(R u57 Z2509 57),(R Z6016 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3629,Z6953,Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4056 u78 78),(R Z7301 u16 16),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1095 54),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1961,(R Z5616 u127 127),Z1961,Z1961⟩,⟨Z2839,(R Z6306 u16 16),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4639 u56 56) u120 120),(R Z7682 u108 108),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5302 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2151,(R Z5734 u117 117),Z2151,Z2151⟩,⟨(R u126 Z3199 126),Z6514,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4814,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1591,Z5390,Z1591,Z1591⟩,⟨(R u126 Z2377 126),Z5838,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z6800,Z3452,Z3452⟩⟩,⟨⟨(R u84 Z891 84),(R Z4940 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1760,(R Z5495 u117 117),Z1760,Z1760⟩,⟨(R u54 Z2579 54),Z6060,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3716,(R Z7044 u31 31),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R Z7103 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R (R Z4965 u78 78) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,(R Z5531 u127 127),Z1831,Z1831⟩,⟨(R u99 Z2645 99),Z6162,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z306 7),Z4232,(R Z7438 u16 16),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5652 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2955 121),Z6358,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z481,(R Z4736 u78 78),(R Z7808 u108 108),Z481⟩,⟨Z1393,Z5330,Z1393,Z1393⟩,⟨(R u99 Z2230 99),(R (R Z5765 u56 56) u120 120),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3321,(R Z6600 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4846 u56 56) u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1641,Z5419,Z1641,Z1641⟩,⟨Z2432,(R (R Z5866 u56 56) u120 120),Z2432,Z2432⟩,⟨Z3545,Z6876,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,(R Z7168 u108 108),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4984 u78 78),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1857,(R (R Z5569 u56 56) u120 120),Z1857,Z1857⟩,⟨(R (R Z2691 u20 20) u56 56),Z6214,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4364,Z7495,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1209 84),Z5256,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2067,Z5678,Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R Z6416 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z522,Z4775,Z522,Z522⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5352,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2255,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2255,Z2255⟩,⟨Z3357,Z6686,Z3357,Z3357⟩⟩,⟨⟨Z802,Z4866,Z802,Z802⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5441,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2484,Z5980,Z2484,Z2484⟩,⟨Z3591,Z6899,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R Z7259 u31 31),Z141⟩,⟨(R Z1074 u117 117),(R (R Z5011 u78 78) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1924,(R (R Z5595 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u54 Z2729 54),Z6276,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4459 u56 56) u120 120),Z7620,(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),Z5280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),(R Z5703 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6470,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4793,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1499,Z5373,Z1499,Z1499⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5816 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,Z6742,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),Z4887,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5472 u127 127),Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z6026,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z6983 u31 31),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4084 u78 78),(R Z7334 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨(R Z1971 u118 118),Z5626,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6318 u16 16),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z436,(R (R Z4664 u56 56) u120 120),Z7718,Z436⟩,⟨Z1339,(R (R Z5309 u117 117) u127 127),Z1339,Z1339⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5740 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6524,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z611,Z4820,Z611,Z611⟩,⟨(R Z1603 u127 127),Z5395,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2388 126),(R Z5842 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3488,(R Z6825 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z902 84),(R Z4945 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1764,(R Z5502 u127 127),Z1764,Z1764⟩,⟨Z2596,Z6082,Z2596,Z2596⟩,⟨Z3733,Z7054,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R Z7069 u16 16),(R u1 Z5 1)⟩,⟨Z908,(R (R Z4951 u78 78) u127 127),Z908,Z908⟩,⟨(R u99 Z1799 99),Z5509,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2611 u118 118),Z6100,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z269,(R (R Z4105 u78 78) u117 117),(R (R Z7366 u31 31) u108 108),Z269⟩,⟨(R Z1124 u118 118),(R (R (R Z5039 u56 56) u78 78) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,Z5632,Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R (R Z6334 u16 16) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,(R (R Z4700 u56 56) u120 120),(R Z7729 u108 108),Z456⟩,⟨(R (R Z1364 u28 28) u31 31),Z5316,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2183 u108 108),(R Z5746 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6570 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z641,Z4828,Z641,Z641⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5401,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2403,(R (R Z5850 u56 56) u120 120),Z2403,Z2403⟩,⟨Z3500,(R Z6855 u31 31),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,Z7122,(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R Z4971 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1836,Z5543,Z1836,Z1836⟩,⟨(R u99 Z2655 99),Z6178,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z317 7),Z4264,(R (R Z7458 u16 16) u31 31),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5205 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z5665,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6382,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4742 u78 78),(R Z7833 u108 108),(R Z489 u78 78)⟩,⟨(R u92 Z1427 92),Z5338,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2244,(R (R Z5771 u56 56) u120 120),Z2244,Z2244⟩,⟨Z3326,Z6622,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),Z4852,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,Z5425,Z1656,Z1656⟩,⟨Z2449,Z5954,Z2449,Z2449⟩,⟨Z3563,(R Z6886 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7196 u16 16),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z4990 u78 78) u127 127),Z1032,Z1032⟩,⟨Z1885,(R Z5576 u127 127),Z1885,Z1885⟩,⟨(R u84 Z2701 84),Z6232,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4388,(R (R Z7535 u31 31) u108 108),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),Z5266,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2078,(R Z5686 u127 127),Z2078,Z2078⟩,⟨(R u57 Z3031 57),(R Z6434 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z538,Z4782,Z538,Z538⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5357,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2260,Z5794,Z2260,Z2260⟩,⟨Z3378,(R Z6700 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4873 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1714,(R (R Z5451 u56 56) u120 120),Z1714,Z1714⟩,⟨Z2500,(R Z5994 u31 31),Z2500,Z2500⟩,⟨Z3614,Z6926,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3988,(R Z7283 u108 108),(R Z166 u20 20)⟩,⟨(R u54 Z1080 54),(R Z5016 u78 78),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1931,(R (R Z5605 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6292,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4560,(R (R Z7656 u31 31) u108 108),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5289 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R (R Z5714 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u92 Z3106 92),Z6486,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z577,Z4801,Z577,Z577⟩,⟨(R u126 Z1544 126),(R (R Z5379 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,(R Z5827 u127 127),Z2334,Z2334⟩,⟨Z3433,(R Z6770 u31 31),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,(R Z5480 u127 127),Z1753,Z1753⟩,⟨(R Z2556 u117 117),(R Z6042 u16 16),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,Z7022,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R Z7077 u16 16),(R u1 Z13 1)⟩,⟨Z935,(R Z4956 u78 78),Z935,Z935⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5519,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2620,Z6118,Z2620,Z2620⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4117 u78 78) u127 127),(R Z7406 u16 16),(R Z294 u78 78)⟩,⟨(R Z1128 u118 118),(R (R Z5043 u78 78) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5639 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6342 u16 16),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z461,(R Z4716 u117 117),(R (R Z7783 u31 31) u108 108),Z461⟩,⟨(R u92 Z1372 92),(R Z5323 u117 117),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2188 u108 108),(R (R Z5750 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3303 126),(R (R Z6586 u31 31) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4835 u56 56) u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u92 Z1633 92),(R Z5407 u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2413,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2413,Z2413⟩,⟨Z3506,Z6860,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R Z7142 u31 31),(R u1 Z36 1)⟩,⟨(R u84 Z1003 84),(R Z4977 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 Z1845 99),Z5549,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2661,Z6188,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4303 u56 56) u120 120),(R Z7474 u16 16),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5237,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),Z5670,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2964 121),Z6398,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,(R Z4746 u78 78),Z7841,Z493⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5342,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2248,(R (R Z5776 u56 56) u120 120),Z2248,Z2248⟩,⟨Z3337,Z6664,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),Z4859,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1678 1),(R Z5430 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2453 u127 127),Z5966,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3569,Z6890,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7211 u108 108),(R u65 Z68 65)⟩,⟨Z1049,(R Z4996 u78 78),Z1049,Z1049⟩,⟨Z1897,(R (R Z5584 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u84 Z2708 84),Z6244,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4408 u117 117),Z7572,(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z5271,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),Z5691,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3047 121),Z6446,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z544 u67 67),Z4786,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1475,Z5365,Z1475,Z1475⟩,⟨Z2266,Z5800,Z2266,Z2266⟩,⟨Z3385,Z6710,Z3385,Z3385⟩⟩,⟨⟨Z811,(R Z4879 u117 117),Z811,Z811⟩,⟨Z1726,Z5458,Z1726,Z1726⟩,⟨(R Z2505 u108 108),Z6008,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3619,(R Z6941 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z4020,(R Z7295 u16 16),Z194⟩,⟨Z1088,(R (R Z5020 u78 78) u127 127),Z1088,Z1088⟩,⟨Z1954,(R Z5613 u117 117),Z1954,Z1954⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6300 u16 16),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4616,Z7675,(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5299 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2131,(R (R Z5722 u56 56) u120 120),Z2131,Z2131⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6502,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4809 u117 117),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1582,Z5384,Z1582,Z1582⟩,⟨Z2345,(R (R Z5835 u56 56) u120 120),Z2345,Z2345⟩,⟨Z3443,(R Z6788 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z882,(R Z4937 u78 78),Z882,Z882⟩,⟨Z1757,Z5488,Z1757,Z1757⟩,⟨(R u54 Z2567 54),Z6054,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3710,Z7037,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7089,(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R (R Z4962 u78 78) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨(R Z2637 u35 35),Z6138,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u7 Z302 7),Z4220,(R (R Z7419 u16 16) u108 108),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R (R Z5050 u78 78) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2952 121),Z6352,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z470,(R (R (R Z4728 u56 56) u120 120) u127 127),(R (R Z7787 u31 31) u108 108),Z470⟩,⟨(R u92 Z1377 92),Z5327,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2212,(R (R Z5758 u56 56) u120 120),Z2212,Z2212⟩,⟨Z3318,(R Z6594 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4842,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u92 Z1638 92),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2426,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2426,Z2426⟩,⟨Z3522,Z6871,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R Z7159 u108 108),(R u1 Z40 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4981 u78 78),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u99 Z1851 99),(R (R Z5563 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2674,(R Z6200 u31 31),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z330 71),Z4316,(R Z7481 u16 16),(R u71 Z330 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5248,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2057,Z5674,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6406,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z515,(R (R Z4750 u78 78) u127 127),(R Z7849 u108 108),Z515⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5349 u56 56) u120 120),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2252,(R Z5782 u127 127),Z2252,Z2252⟩,⟨Z3352,(R Z6674 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),Z4863,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5435,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5974,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3575,Z6896,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R Z7234 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5005 u78 78),Z1070,Z1070⟩,⟨(R Z1920 u117 117),Z5588,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u54 Z2722 54),Z6262,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z366 71),Z4432,Z7606,(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R Z5276 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2091 57),Z5696,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3060 121),(R Z6458 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z550,Z4790,Z550,Z550⟩,⟨Z1496,(R (R Z5370 u56 56) u120 120),Z1496,Z1496⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5811 u56 56) u117 117) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,(R Z6727 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z827 1),Z4884,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1740,Z5468,Z1740,Z1740⟩,⟨(R u57 Z2512 57),Z6020,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z6965,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4060 u78 78),(R (R Z7303 u16 16) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5027 u78 78),Z1103,Z1103⟩,⟨Z1963,Z5619,Z1963,Z1963⟩,⟨(R Z2848 u56 56),(R Z6308 u16 16),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4640 u56 56) u120 120),(R Z7699 u31 31),(R u65 Z428 65)⟩,⟨(R u92 Z1317 92),(R (R Z5304 u56 56) u120 120),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5735 u56 56) u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3200 126),Z6516,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,Z4815,Z599,Z599⟩,⟨Z1600,Z5391,Z1600,Z1600⟩,⟨(R u126 Z2380 126),(R Z5839 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,(R Z6802 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u84 Z894 84),(R Z4941 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1761,(R (R Z5496 u56 56) u120 120),Z1761,Z1761⟩,⟨(R Z2584 u58 58),(R Z6068 u31 31),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3725,Z7047,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R Z7109 u31 31),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R Z4966 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1832,Z5536,Z1832,Z1832⟩,⟨Z2646,Z6164,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z308 7),(R Z4240 u117 117),(R (R Z7440 u16 16) u108 108),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5659 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6360,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z482,(R Z4737 u78 78),Z7809,Z482⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5332,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u99 Z2232 99),Z5766,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3322,Z6606,Z3322,Z3322⟩⟩,⟨⟨Z705,Z4847,Z705,Z705⟩,⟨Z1642,Z5420,Z1642,Z1642⟩,⟨Z2434,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2434,Z2434⟩,⟨Z3546,(R Z6878 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7169 u108 108),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z4985 u78 78),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1860,Z5570,Z1860,Z1860⟩,⟨Z2694,(R Z6218 u108 108),Z2694,Z2694⟩⟩,⟨⟨Z334,Z4372,(R Z7503 u31 31),Z334⟩,⟨Z1210,Z5261,Z1210,Z1210⟩,⟨Z2069,(R Z5679 u127 127),Z2069,Z2069⟩,⟨(R u57 Z3021 57),Z6418,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z523,Z4777,Z523,Z523⟩,⟨(R u92 Z1443 92),Z5353,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2256,(R Z5788 u127 127),Z2256,Z2256⟩,⟨Z3359,Z6688,Z3359,Z3359⟩⟩,⟨⟨Z803,(R Z4867 u127 127),Z803,Z803⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5442 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2488,Z5982,Z2488,Z2488⟩,⟨Z3593,Z6900,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,(R (R Z7261 u31 31) u108 108),(R Z162 u20 20)⟩,⟨(R Z1075 u117 117),(R Z5012 u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1925,Z5598,Z1925,Z1925⟩,⟨Z2732,(R Z6280 u108 108),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z370 71),(R Z4468 u127 127),Z7621,(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R (R Z5282 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R (R Z5705 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6472,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4794,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u126 Z1530 126),Z5374,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2321 u61 61),Z5817,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,(R Z6744 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),(R Z4888 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5475,Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6028,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,Z6986,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4088 u78 78),Z7337,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R Z5034 u78 78),Z1110,Z1110⟩,⟨(R Z1973 u118 118),(R Z5628 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6326 u16 16),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z440,Z4668,(R Z7719 u108 108),Z440⟩,⟨Z1341,(R (R Z5310 u56 56) u120 120),Z1341,Z1341⟩,⟨(R (R Z2162 u46 46) u58 58),Z5741,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6526,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z615,(R (R Z4823 u56 56) u120 120),Z615,Z615⟩,⟨(R Z1604 u127 127),(R Z5396 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2391 126),(R (R Z5844 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R Z6830 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R u84 Z903 84),(R Z4946 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1793 99),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2602,Z6084,Z2602,Z2602⟩,⟨Z3735,Z7056,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R Z7070 u16 16),(R u1 Z6 1)⟩,⟨Z909,(R Z4952 u78 78),Z909,Z909⟩,⟨(R u99 Z1805 99),Z5511,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2612 u118 118),Z6102,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z270,(R (R Z4108 u78 78) u117 117),(R Z7367 u31 31),Z270⟩,⟨(R Z1125 u118 118),(R Z5040 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),(R Z5634 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R (R Z6336 u16 16) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z458,(R (R (R Z4709 u56 56) u117 117) u120 120),(R Z7770 u31 31),Z458⟩,⟨(R Z1367 u31 31),Z5317,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2185 u108 108),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6572 u31 31),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z644,Z4830,Z644,Z644⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),Z5403,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2404,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2404,Z2404⟩,⟨Z3501,Z6857,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R Z7124 u108 108),(R u65 Z33 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4972 u78 78),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1837,Z5544,Z1837,Z1837⟩,⟨(R u99 Z2656 99),Z6180,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z318 71),Z4276,(R (R Z7459 u16 16) u31 31),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5207 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z5666,Z2030,Z2030⟩,⟨(R u121 Z2961 121),(R Z6386 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z490,(R Z4743 u78 78),(R Z7837 u108 108),Z490⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5339 u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2245,Z5772,Z2245,Z2245⟩,⟨Z3328,Z6626,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z736 71),Z4853,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z5427 u117 117),Z1659,Z1659⟩,⟨(R Z2450 u127 127),Z5958,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3564,Z6887,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R (R Z7198 u16 16) u108 108),(R u65 Z65 65)⟩,⟨Z1044,(R Z4992 u78 78),Z1044,Z1044⟩,⟨Z1893,(R (R Z5578 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u84 Z2702 84),(R Z6234 u16 16),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4392,Z7552,(R u7 Z341 7)⟩,⟨(R Z1232 u120 120),(R Z5267 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2079 u120 120),Z5687,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3033 57),Z6440,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z540 u67 67),(R Z4783 u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5360 u56 56) u120 120),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2261,Z5796,Z2261,Z2261⟩,⟨Z3380,Z6702,Z3380,Z3380⟩⟩,⟨⟨(R Z808 u78 78),Z4874,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1717,(R Z5453 u127 127),Z1717,Z1717⟩,⟨(R Z2501 u108 108),(R Z5996 u31 31),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3615,(R Z6934 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3996,(R Z7287 u108 108),(R u84 Z186 84)⟩,⟨Z1082,(R (R Z5017 u78 78) u117 117),Z1082,Z1082⟩,⟨(R u54 Z1934 54),Z5606,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6294 u16 16),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4579 u56 56) u120 120),Z7661,(R u1 Z398 1)⟩,⟨Z1282,(R Z5294 u117 117),Z1282,Z1282⟩,⟨(R u121 Z2125 121),Z5715,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u92 Z3115 92),Z6492,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u92 Z578 92),Z4802,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1547 u78 78),Z5380,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2336,(R Z5828 u117 117),Z2336,Z2336⟩,⟨Z3437,Z6773,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4901 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,(R (R Z5485 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2560,(R Z6044 u16 16),Z2560,Z2560⟩,⟨Z3696,(R Z7023 u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R (R Z7078 u16 16) u108 108),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z4958 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5520 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2626,Z6122,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u78 78),Z4192,(R (R Z7407 u16 16) u108 108),(R Z295 u78 78)⟩,⟨Z1129,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R Z6344 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z462,(R (R Z4723 u56 56) u120 120),(R Z7784 u31 31),Z462⟩,⟨(R u92 Z1373 92),(R (R Z5324 u56 56) u120 120),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2189,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2189,Z2189⟩,⟨(R u126 Z3306 126),(R (R Z6588 u31 31) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4838,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1634,(R (R Z5409 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2415,(R Z5858 u117 117),Z2415,Z2415⟩,⟨Z3517,Z6861,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7146,(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4978 u78 78) u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u99 Z1847 99),(R Z5550 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2666,Z6190,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4304 u56 56) u120 120),(R (R Z7475 u16 16) u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),(R Z5671 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6400,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z499,(R (R Z4747 u78 78) u117 117),(R Z7843 u108 108),Z499⟩,⟨(R u92 Z1432 92),Z5344,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2249,Z5777,Z2249,Z2249⟩,⟨Z3339,Z6666,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),Z4860,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1680 u35 35),Z5432,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3570,(R Z6892 u31 31),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7221,(R u65 Z69 65)⟩,⟨Z1050,(R (R (R Z4999 u56 56) u78 78) u120 120),Z1050,Z1050⟩,⟨Z1899,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1899,Z1899⟩,⟨(R u84 Z2712 84),Z6248,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4411 u56 56) u120 120),(R Z7574 u108 108),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),Z5272,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R Z5692 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6448,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z545 u67 67),Z4787,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1484,Z5366,Z1484,Z1484⟩,⟨Z2295,(R (R Z5804 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3386,Z6713,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4880 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R Z5460 u117 117),Z1729,Z1729⟩,⟨(R Z2506 u108 108),Z6010,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3620,(R (R Z6942 u16 16) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4039 u56 56) u120 120),(R Z7296 u16 16),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1089 54),(R Z5022 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1955,(R (R Z5614 u56 56) u120 120),Z1955,Z1955⟩,⟨Z2825,(R Z6302 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),Z4624,Z7676,(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5300 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R (R Z5729 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u126 Z3195 126),Z6510,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u92 Z586 92),(R (R Z4810 u56 56) u120 120),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1584,(R (R Z5387 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2346,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2346,Z2346⟩,⟨Z3446,(R (R Z6789 u16 16) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z885 u20 20),(R Z4938 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1758,(R Z5490 u117 117),Z1758,Z1758⟩,⟨(R u54 Z2573 54),Z6056,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3713,(R Z7038 u16 16),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7091 u108 108),(R u65 Z21 65)⟩,⟨Z943,(R (R (R Z4963 u56 56) u78 78) u120 120),Z943,Z943⟩,⟨Z1829,(R Z5528 u117 117),Z1829,Z1829⟩,⟨(R u99 Z2642 99),Z6146,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z304 7),Z4224,(R Z7428 u16 16),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),Z6354,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z476,(R Z4732 u127 127),(R (R Z7791 u31 31) u108 108),Z476⟩,⟨Z1378,Z5328,Z1378,Z1378⟩,⟨(R Z2213 u35 35),Z5759,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3319,(R Z6596 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4843,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u92 Z1639 92),(R Z5417 u127 127),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2428,(R Z5862 u127 127),Z2428,Z2428⟩,⟨Z3524,(R Z6874 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R Z7163 u108 108),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4982 u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u99 Z1854 99),Z5564,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2680,Z6202,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),Z4340,(R (R Z7484 u16 16) u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5254 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2058,(R Z5676 u117 117),Z2058,Z2058⟩,⟨Z3018,Z6408,Z3018,Z3018⟩⟩,⟨⟨Z517,Z4772,(R Z7850 u108 108),Z517⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5350,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2253,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2253,Z2253⟩,⟨Z3353,Z6680,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),(R Z4864 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5439 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5976,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3579,(R Z6897 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,Z7242,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5009 u56 56) u78 78) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1921 u117 117),Z5590,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u54 Z2723 54),Z6264,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z367 71),Z4436,Z7618,(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),Z5278,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R (R Z5699 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),(R Z6460 u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z555,Z4791,Z555,Z555⟩,⟨Z1497,Z5371,Z1497,Z1497⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5814 u56 56) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3417,(R Z6733 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R Z4885 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R Z5469 u117 117),Z1741,Z1741⟩,⟨(R u57 Z2518 57),Z6022,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z6973 u31 31),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4064 u78 78),Z7314,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5029 u78 78),Z1105,Z1105⟩,⟨Z1965,(R Z5621 u117 117),Z1965,Z1965⟩,⟨(R Z2850 u56 56),(R (R Z6314 u16 16) u31 31),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R (R Z7701 u31 31) u108 108),(R u65 Z430 65)⟩,⟨Z1322,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1322,Z1322⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5737 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3202 126),(R Z6518 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z602,Z4816,Z602,Z602⟩,⟨(R Z1601 u127 127),Z5392,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2382 126),(R (R Z5840 u56 56) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,Z6812,Z3456,Z3456⟩⟩,⟨⟨Z897,(R Z4942 u78 78),Z897,Z897⟩,⟨Z1762,(R Z5498 u127 127),Z1762,Z1762⟩,⟨Z2589,Z6070,Z2589,Z2589⟩,⟨Z3727,(R Z7049 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,Z7112,(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z4967 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1833,(R Z5538 u117 117),Z1833,Z1833⟩,⟨(R u99 Z2647 99),Z6166,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4244 u56 56) u120 120),(R (R Z7455 u16 16) u31 31),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z5056 u78 78) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R Z5660 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z6368 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z486,(R Z4738 u78 78),Z7810,Z486⟩,⟨(R u92 Z1424 92),Z5333,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u99 Z2233 99),(R Z5767 u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3323,Z6608,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),(R Z4848 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1644 92),Z5421,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2438,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2438,Z2438⟩,⟨Z3547,(R Z6879 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z7179 u31 31),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4986 u78 78),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z1870 u108 108),(R Z5573 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2695,Z6224,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z335 7),Z4376,Z7506,(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),Z5262,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2071,Z5680,Z2071,Z2071⟩,⟨(R u57 Z3022 57),Z6426,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z526,Z4779,Z526,Z526⟩,⟨Z1447,Z5354,Z1447,Z1447⟩,⟨Z2257,Z5790,Z2257,Z2257⟩,⟨Z3372,(R Z6690 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z804,Z4869,Z804,Z804⟩,⟨(R u65 Z1703 65),Z5443,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z5984,Z2489,Z2489⟩,⟨Z3595,Z6911,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z163,Z3922,(R Z7262 u31 31),Z163⟩,⟨Z1076,(R Z5013 u78 78),Z1076,Z1076⟩,⟨(R u54 Z1927 54),Z5602,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2735,Z6284,Z2735,Z2735⟩⟩,⟨⟨Z386,(R (R Z4504 u56 56) u120 120),(R Z7634 u31 31),Z386⟩,⟨(R u121 Z1276 121),Z5283,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6476,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4796 u56 56) u120 120),Z573,Z573⟩,⟨(R u126 Z1533 126),Z5375,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2323,(R (R Z5820 u56 56) u120 120),Z2323,Z2323⟩,⟨Z3427,(R Z6749 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4891 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,Z5476,Z1749,Z1749⟩,⟨(R u121 Z2542 121),Z6030,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R Z7003 u31 31),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z247,(R Z4092 u78 78),Z7347,Z247⟩,⟨Z1114,(R (R Z5035 u78 78) u127 127),Z1114,Z1114⟩,⟨(R Z1974 u118 118),(R (R Z5629 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6328 u16 16),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z452,(R (R Z4683 u56 56) u120 120),Z7720,Z452⟩,⟨Z1355,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1355,Z1355⟩,⟨Z2167,(R Z5742 u127 127),Z2167,Z2167⟩,⟨(R u126 Z3209 126),Z6528,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z620,Z4824,Z620,Z620⟩,⟨(R Z1605 u127 127),Z5397,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2396 u78 78),(R Z5846 u127 127),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3491,Z6833,Z3491,Z3491⟩⟩,⟨⟨(R u84 Z905 84),(R Z4947 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1794 99),(R (R Z5506 u56 56) u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2607 u118 118),(R Z6086 u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3737,Z7057,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R (R Z7073 u16 16) u31 31),(R u1 Z7 1)⟩,⟨Z915,(R Z4953 u78 78),Z915,Z915⟩,⟨(R u99 Z1808 99),Z5513,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2613,(R Z6110 u16 16),Z2613,Z2613⟩⟩,⟨⟨Z289,(R (R (R Z4111 u56 56) u78 78) u120 120),Z7383,Z289⟩,⟨(R Z1126 u118 118),(R (R Z5041 u78 78) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1986 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z6338 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R Z7772 u31 31) u108 108),Z459⟩,⟨(R u92 Z1368 92),Z5319,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R Z2186 u108 108),(R Z5748 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6580 u31 31),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4832,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R Z5404 u117 117),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2407,(R Z5852 u127 127),Z2407,Z2407⟩,⟨Z3503,Z6858,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3823,(R Z7139 u31 31),(R (R u65 Z34 65) u67 67)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4973 u78 78),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1838,Z5545,Z1838,Z1838⟩,⟨(R u99 Z2658 99),Z6182,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z320 71),Z4284,(R Z7462 u16 16),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5219 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R Z5668 u117 117),Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z6394,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4744 u78 78),(R Z7838 u108 108),(R Z491 u78 78)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5340,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2246,(R Z5773 u127 127),Z2246,Z2246⟩,⟨Z3331,Z6656,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4856 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R (R Z5428 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2451 u127 127),Z5962,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3566,Z6888,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R Z7200 u16 16),(R u65 Z66 65)⟩,⟨Z1046,(R Z4993 u78 78),Z1046,Z1046⟩,⟨Z1894,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1894,Z1894⟩,⟨Z2706,(R Z6236 u16 16),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z344 7),Z4396,(R Z7553 u108 108),(R u7 Z344 7)⟩,⟨Z1235,Z5268,Z1235,Z1235⟩,⟨(R Z2080 u120 120),(R Z5689 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3034 57),Z6442,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z541 u67 67),Z4784,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5361,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2262,(R Z5798 u117 117),Z2262,Z2262⟩,⟨Z3382,Z6706,Z3382,Z3382⟩⟩,⟨⟨Z809,(R Z4875 u127 127),Z809,Z809⟩,⟨Z1723,Z5454,Z1723,Z1723⟩,⟨(R Z2502 u108 108),Z5998,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3616,(R (R Z6937 u16 16) u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4000,(R Z7288 u108 108),(R u84 Z187 84)⟩,⟨(R u54 Z1083 54),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u54 Z1940 54),Z5609,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6296 u16 16),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4584,Z7673,(R u65 Z415 65)⟩,⟨Z1288,(R (R Z5295 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5716 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u108 108),(R Z6498 u31 31),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u92 Z580 92),Z4807,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1580,(R Z5381 u127 127),Z1580,Z1580⟩,⟨Z2342,(R (R Z5829 u56 56) u120 120),Z2342,Z2342⟩,⟨Z3439,(R (R Z6784 u16 16) u31 31),Z3439,Z3439⟩⟩,⟨⟨Z859,(R (R (R Z4902 u56 56) u120 120) u127 127),Z859,Z859⟩,⟨Z1755,Z5486,Z1755,Z1755⟩,⟨(R u54 Z2561 54),Z6046,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3707,Z7025,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z7080 u16 16),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R Z4959 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5524,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2634 u35 35),Z6126,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z296,Z4196,(R Z7417 u16 16),Z296⟩,⟨(R u7 Z1132 7),(R (R Z5046 u78 78) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5641,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),(R Z6348 u16 16),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z464,(R (R Z4724 u56 56) u120 120),(R Z7785 u31 31),Z464⟩,⟨(R u92 Z1374 92),Z5325,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2196,Z5754,Z2196,Z2196⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6590 u31 31),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z651,Z4839,Z651,Z651⟩,⟨Z1635,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1635,Z1635⟩,⟨Z2417,(R (R Z5859 u117 117) u127 127),Z2417,Z2417⟩,⟨Z3519,Z6869,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R Z7148 u108 108),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4979 u78 78),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u99 Z1848 99),Z5553,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2668,Z6192,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z325 71),Z4305,(R Z7477 u16 16),(R u71 Z325 71)⟩,⟨Z1182,Z5245,Z1182,Z1182⟩,⟨(R Z2055 u56 56),Z5672,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6402,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z503,(R (R (R Z4748 u56 56) u78 78) u120 120),(R Z7844 u108 108),Z503⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5345,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2250,(R Z5778 u127 127),Z2250,Z2250⟩,⟨Z3341,Z6668,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),Z4861,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5433,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2459,(R Z5970 u16 16),Z2459,Z2459⟩,⟨Z3572,Z6893,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R Z7223 u108 108),(R u65 Z70 65)⟩,⟨Z1051,(R (R Z5001 u78 78) u127 127),Z1051,Z1051⟩,⟨Z1902,(R Z5586 u127 127),Z1902,Z1902⟩,⟨(R Z2713 u120 120),Z6252,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4412 u56 56) u120 120),Z7582,(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),(R (R Z5274 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2086 57),Z5693,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),Z6450,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,Z4788,Z546,Z546⟩,⟨Z1487,Z5367,Z1487,Z1487⟩,⟨Z2308,(R Z5806 u127 127),Z2308,Z2308⟩,⟨Z3388,(R Z6716 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),(R Z4882 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,(R (R Z5461 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2507,(R Z6014 u108 108),Z2507,Z2507⟩,⟨Z3627,(R Z6950 u31 31),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4044,(R (R Z7298 u16 16) u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1092 54),(R Z5023 u78 78),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨Z2836,(R Z6304 u16 16),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),(R Z4636 u117 117),Z7677,(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5301,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2140,Z5732,Z2140,Z2140⟩,⟨(R u126 Z3198 126),Z6512,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u92 Z589 92),Z4813,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1590,Z5388,Z1590,Z1590⟩,⟨Z2347,(R Z5837 u127 127),Z2347,Z2347⟩,⟨Z3451,(R Z6791 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R Z887 u20 20),(R Z4939 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1759,(R (R Z5491 u56 56) u120 120),Z1759,Z1759⟩,⟨Z2576,Z6058,Z2576,Z2576⟩,⟨Z3715,Z7041,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7101,(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z4964 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1830,Z5530,Z1830,Z1830⟩,⟨Z2643,(R Z6154 u108 108),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z305 7),Z4228,(R (R Z7430 u16 16) u108 108),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R (R Z5052 u78 78) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z480,(R Z4735 u78 78),(R (R Z7792 u31 31) u108 108),Z480⟩,⟨Z1384,Z5329,Z1384,Z1384⟩,⟨(R u99 Z2226 99),Z5761,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3320,(R Z6598 u31 31),Z3320,Z3320⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4845 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1640,Z5418,Z1640,Z1640⟩,⟨Z2429,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2429,Z2429⟩,⟨Z3525,Z6875,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,(R Z7167 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),(R Z4983 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1856,(R Z5565 u127 127),Z1856,Z1856⟩,⟨(R (R Z2689 u20 20) u56 56),Z6212,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4359 u56 56) u120 120),(R (R Z7485 u16 16) u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5255 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2061,(R (R Z5677 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u57 Z3019 57),(R Z6414 u31 31),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z519,Z4774,Z519,Z519⟩,⟨(R u92 Z1439 92),(R Z5351 u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2254,(R (R Z5786 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3355,Z6682,Z3355,Z3355⟩⟩,⟨⟨Z791,(R (R Z4865 u56 56) u120 120),Z791,Z791⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5440 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5978,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3589,Z6898,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R Z7244 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5010 u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1923 u117 117),(R Z5594 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u54 Z2726 54),Z6272,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z368 71),Z4440,(R Z7619 u108 108),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),Z5279,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z6462,Z3071,Z3071⟩⟩,⟨⟨Z561,Z4792,Z561,Z561⟩,⟨Z1498,(R Z5372 u127 127),Z1498,Z1498⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z5815 u56 56) u120 120) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,(R Z6739 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4886 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5470 u56 56) u120 120),Z1743,Z1743⟩,⟨(R u57 Z2521 57),Z6024,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3654,Z6976,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4068 u78 78),Z7326,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5030 u78 78),Z1107,Z1107⟩,⟨Z1968,(R (R Z5622 u56 56) u120 120),Z1968,Z1968⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6316 u16 16) u31 31),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4648 u127 127),Z7706,(R u65 Z431 65)⟩,⟨(R u92 Z1328 92),(R Z5308 u117 117),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2160 u58 58),(R Z5739 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3203 126),(R Z6520 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z609,Z4819,Z609,Z609⟩,⟨(R Z1602 u127 127),(R (R Z5394 u56 56) u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2386 126),Z5841,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z6823,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z901 84),(R Z4944 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1763,(R (R Z5500 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2590,Z6080,Z2590,Z2590⟩,⟨Z3729,(R Z7053 u16 16),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R Z7114 u108 108),(R u65 Z30 65)⟩,⟨Z958,(R Z4968 u78 78),Z958,Z958⟩,⟨Z1834,(R (R Z5539 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u99 Z2649 99),Z6172,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 Z315 7),Z4248,(R (R Z7456 u16 16) u31 31),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z5197,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5661,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2958 121),Z6370,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4739 u78 78),(R Z7812 u108 108),(R Z487 u78 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5334,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2238 u108 108),Z5768,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3324,Z6610,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z720 7),Z4849,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1649 92),Z5423,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2440,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2440,Z2440⟩,⟨Z3548,Z6884,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R Z7190 u16 16),(R u65 Z62 65)⟩,⟨(R u84 Z1019 84),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1871,(R (R Z5574 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u84 Z2696 84),Z6226,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z337 7),Z4380,(R Z7513 u31 31),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z5264 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2074,(R (R Z5684 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u57 Z3029 57),Z6428,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z529,(R Z4780 u117 117),Z529,Z529⟩,⟨Z1464,Z5355,Z1464,Z1464⟩,⟨Z2258,(R Z5792 u117 117),Z2258,Z2258⟩,⟨Z3373,(R Z6694 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z805 u78 78),Z4870,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1704 65),Z5448,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,Z5986,Z2490,Z2490⟩,⟨Z3596,(R Z6917 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3976 u78 78),Z7278,(R Z164 u20 20)⟩,⟨Z1077,(R Z5014 u78 78),Z1077,Z1077⟩,⟨Z1928,Z5603,Z1928,Z1928⟩,⟨(R Z2745 u61 61),Z6286,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z387,(R (R Z4543 u56 56) u120 120),Z7637,Z387⟩,⟨(R u121 Z1277 121),Z5286,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z5709,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6478 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z574,Z4797,Z574,Z574⟩,⟨(R u126 Z1535 126),Z5376,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2325,Z5821,Z2325,Z2325⟩,⟨Z3428,Z6758,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),(R Z4893 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R Z5477 u117 117),Z1750,Z1750⟩,⟨(R u121 Z2547 121),Z6032,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R (R Z7005 u31 31) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z267,(R Z4096 u78 78),(R Z7362 u31 31),Z267⟩,⟨Z1116,(R Z5036 u78 78),Z1116,Z1116⟩,⟨(R Z1975 u118 118),Z5630,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6330 u16 16),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z453,(R (R Z4684 u56 56) u120 120),Z7722,Z453⟩,⟨Z1361,Z5313,Z1361,Z1361⟩,⟨Z2171,(R Z5743 u117 117),Z2171,Z2171⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6530,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z621,(R Z4825 u127 127),Z621,Z621⟩,⟨Z1606,Z5398,Z1606,Z1606⟩,⟨Z2401,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2401,Z2401⟩,⟨Z3495,(R Z6850 u31 31),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z906 84),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1796 99),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2608 u118 118),Z6094,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3739,(R Z7059 u31 31),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33512 ok33512)
