import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 1071961177267748926) (lf 57349)) (node (lf 12953329817) (lf 6641602569237720039448) (lf 12953329817) (lf 12953329817)) (node (lf 55530505183301) (lf 1008906379606097974) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212113) (lf 7231790284410349322248) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 9740205143287027277830) (lf 3359091) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637815463) (lf 8486457120597125791768) (lf 15637815463) (lf 15637815463)) (node (lf 1044949476249731208) (lf 8265105225299742343240) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500755017) (lf 8560289124092278980616) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473609) (lf 963869285364187188) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 7896161321232462676012) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 8486466160781729382484) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023669) (lf 101165002047508) (lf 2023669) (lf 2023669))) (node (node (lf 2214797321) (lf 116557293158484) (lf 2214797321) (lf 2214797321)) (node (lf 16711622839) (lf 8265105214304626065460) (lf 16711622839) (lf 16711622839)) (node (lf 6510256153) (lf 1117012562812010586) (lf 6510256153) (lf 6510256153)) (node (lf 3547567) (lf 101165807747104) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335429) (lf 3342661) (lf 1044957171689521246) (lf 1335429)) (node (lf 11476983971) (lf 8264952076524132401176) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 900825486107148352) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 693629114103578632) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 1044931881714614408) (lf 981868288764755992) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 981897982089117834) (lf 1026930673317609544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117020816129425608) (lf 8559955859918876213260) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1204243) (lf 100064618741814) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 8412697176895033917484) (lf 12953460881) (lf 12953460881)) (node (lf 14430150867) (lf 8486529211176512684116) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 87965628104726) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269907) (lf 117656804900950) (lf 1269907) (lf 1269907)) (node (lf 12013887643) (lf 1026919678201331764) (lf 12013887643) (lf 12013887643)) (node (lf 1558295504352788506) (lf 1035953267077333092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 8191291225207982391364) (lf 2483101701)) (node (lf 12148121765) (lf 7896071238244798824472) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 963875880890449984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099005867797004452) (lf 8560036922513145774088) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 139271) (lf 918817891967762443) (lf 139271) (lf 139271)) (node (lf 24741897609229) (lf 9150620972045170425880) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 8265105227498765598796) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574827) (lf 828753600296828940) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516071190675) (lf 918844284206678088) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856916) (lf 1116987273641803820) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098999269653364884) (lf 981902374027870294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2039929) (lf 122058139484182) (lf 2039929) (lf 2039929))) (node (node (lf 120957017735308) (lf 1117015861950873696) (lf 120957017735308) (lf 120957017735308)) (node (lf 35738356162593) (lf 8486403093894271664182) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843421) (lf 1103473177297993736) (lf 1843421) (lf 1843421)) (node (lf 3244315) (lf 1044936279760633894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 900803495874592792) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874309) (lf 105561572900928) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726957799) (lf 7674701293364533772296) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302667) (lf 900814492534374444) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 7822284272944942678060) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1026932872340865100) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 1044936278015803404) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 47832447000599) (lf 112157300195335) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 900818888634728500) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830145746) (lf 1117010363386036310) (lf 135254830145746) (lf 135254830145746)) (node (lf 1720444884026638398) (lf 1071971067906097174) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14966595743) (lf 126451354222603) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231119008) (lf 954863183674900534) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025195679) (lf 1103486373048336416) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 882806693846089776) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548869) (lf 3473719) (lf 999906881764573252) (lf 548869)) (node (lf 15101075617) (lf 7895981166252251250712) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 1026920777712959542) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 8559955857719852957704) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10268844169) (lf 3506547) (lf 10268844169) (lf 10268844169)) (node (lf 12416589989) (lf 954846692342661144) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 9150548940839411433544) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 5903624713299868942348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436219409) (lf 1035926879402246196) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 954857686116761644) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 963886876946251860) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023635) (lf 828753600833699860) (lf 2023635) (lf 2023635))) (node (node (lf 101715631349897) (lf 116556688949259) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184565) (lf 963869283820683316) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120967241) (lf 9150612004428334268512) (lf 8120967241) (lf 8120967241)) (node (lf 3260681) (lf 1071957877122252832) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3260743) (lf 7674728344649111994430) (lf 1335431)) (node (lf 15235113123) (lf 9150395792063801491480) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 918839884214009920) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 7231844327605877866504) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 8412724187497681911832) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1035937872975020104) (lf 42336231399437) (lf 42336231399437)) (node (lf 925803) (lf 76970511745036) (lf 925803) (lf 925803))) (node (node (lf 5570224147) (lf 100064014286859) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 981879285223211052) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 1026937271729553492) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 101166210138134) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111123) (lf 119853881704459) (lf 14698111123) (lf 14698111123)) (node (lf 11946770586) (lf 98963563561012) (lf 11946770586) (lf 11946770586)) (node (lf 122610245001371) (lf 125352782200932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 1044936279626416164) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 999910174259494982) (lf 4630618117)) (node (lf 15369412773) (lf 8486367048604578218008) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 981890279399964736) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 792708305905909768) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 1008889888475185176) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 1116976278525575192) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 963882477960216652) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 828755799320117260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136283283) (lf 1008916276754251848) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 7822239241346715402292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1008923971389489238) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 936853181466918934) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214846491) (lf 125351439925259) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 900819989488533558) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 134699301781512) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 8191210143922015158310) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 7896125281440327368728) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 918844282260521032) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365787996386) (lf 7453367386077380771848) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1433735) (lf 1008900883591462956) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 7527172396562072010796) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1035940071595622476) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 7453367388276404027404) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546408279848181766) (lf 112159246647372) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 8412634130898297126964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272597) (lf 1008926170412744794) (lf 6510272597) (lf 6510272597)) (node (lf 141303889002688) (lf 882806692369694746) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1318945) (lf 9060614250) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8043744286519220420662) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708973774) (lf 134703328313412) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309867) (lf 1071957878195994672) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 114361557975110) (lf 548875)) (node (lf 2617548835) (lf 8486276976612030644248) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 1035927978309894198) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564941984) (lf 101164196741128) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 15637880997) (lf 8486466127796380549144) (lf 15637880997) (lf 15637880997)) (node (lf 113813212455107) (lf 981894678385999944) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638257893) (lf 6493920523659648335884) (lf 15638257893) (lf 15638257893))) (node (node (lf 14026940557) (lf 98965107228724) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 8043744281021662281772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322190992) (lf 981901274516242516) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 999900282278887444) (lf 1728691) (lf 1728691))) (node (node (lf 101165338624136) (lf 1026938371845161046) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526425) (lf 981883682330198068) (lf 12953526425) (lf 12953526425)) (node (lf 12691792315561036808216) (lf 1035951068054077536) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3195149) (lf 882793492593016864) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3490121) (lf 1071961172301365310) (lf 1597579)) (node (lf 55528894341157) (lf 8264961083723387158552) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 8412670166292385923136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 55531981545509) (lf 8560009900915381501960) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13758505101) (lf 112159246352395) (lf 13758505101) (lf 13758505101)) (node (lf 96218878664867) (lf 9150593950447406153752) (lf 96218878664867) (lf 96218878664867)) (node (lf 5167947789) (lf 1117002666804592712) (lf 5167947789) (lf 5167947789)) (node (lf 925797) (lf 7010456379322219577356) (lf 925797) (lf 925797))) (node (node (lf 14161240211) (lf 963875882433953856) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 9150593961442522431532) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 116555749605460) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 1044926379994693654) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832328853) (lf 119855828156506) (lf 14832328853) (lf 14832328853)) (node (lf 69823216672815) (lf 98964503134260) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253801626) (lf 126452293828710) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 1044949469739221062) (lf 9463472261)) (node (lf 125905692565637) (lf 864774699795087384) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1008911877164236864) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 882806691161735176) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647199) (lf 83571944275992) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 810742498040643628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 981896876067078220) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291535) (lf 8191120057635816423436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516071190661) (lf 109960223391816) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 819754095341912116) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376054855) (lf 1026938369899003990) (lf 6376054855) (lf 6376054855)) (node (lf 1121531563521933496) (lf 107756837699606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080595991) (lf 125353654616164) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 8412634131997808754742) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825498701855) (lf 134700106694676) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178789) (lf 909818389160575014) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 8486421091800106762264) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028745) (lf 7896161336625625464904) (lf 7047028745) (lf 7047028745)) (node (lf 1108016365787996326) (lf 8781532959386884407304) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1695919) (lf 94565516541963) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 900814490588217388) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 112157703094348) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161841) (lf 1044912086343794700) (lf 7584161841) (lf 7584161841))) (node (node (lf 13745439023113) (lf 1117004865827602443) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161190) (lf 8265096207105371308084) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510272585) (lf 1026940569324912730) (lf 6510272585) (lf 6510272585)) (node (lf 3227907) (lf 828753601639006240) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884619280) (lf 9060728938) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 963870383332311094) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 5460866824533992112136) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244337) (lf 1044931877553094704) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 936859785516154954) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 774702707247513624) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 7822320312737077985344) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 936823494652641288) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3539321) (lf 614411) (lf 614411)) (node (lf 15637815433) (lf 963853891597418520) (lf 15637815433) (lf 15637815433)) (node (lf 8043708269824413548682) (lf 1008916275210747976) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899593) (lf 666609715362562060) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879587985) (lf 963870384875814966) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 963864885774172204) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1008922871877861460) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 1044916484390305812) (lf 2007253) (lf 2007253))) (node (node (lf 1270031589404983306) (lf 117657073172566) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9150449853405433594008) (lf 1008905280094470196) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 52232909840411) (lf 123153758945376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 1044923081460072480) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 8781695118660283990078) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 819738702581776408) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 8043744292016778559552) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778560549) (lf 7231871349203642138632) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 819738704125280280) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 1026904285441196056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 7896161338824648720460) (lf 121510062301381) (lf 121510062301381)) (node (lf 827437) (lf 8781343810401557757964) (lf 827437) (lf 827437))) (node (node (lf 46732801155093) (lf 105562176880704) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 1531270608053633044) (lf 116556689178708) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 1071953475719790614) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832377997) (lf 123154362876000) (lf 14832377997) (lf 14832377997)) (node (lf 12819292335) (lf 7822320307239519846454) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 136347898544234) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 101166210400294) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 8781695125257353756746) (lf 10000375941)) (node (lf 56628540137507) (lf 8043681219631762702360) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047028807) (lf 1026926275673751616) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 999900281473581064) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187975) (lf 1116976279532273688) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 8043600165833586163756) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1008918473831350348) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 855785093665898508) (lf 16040902862) (lf 16040902862))) (node (node (lf 14295408773) (lf 109959619084299) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 864790092018352180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 1035945570495938646) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 127550328717334) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 125352782102539) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695649) (lf 8043735279319965663286) (lf 141300197695649) (lf 141300197695649)) (node (lf 105784551419033653416149022) (lf 134702925594646) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 8560199068592405823526) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 7896161310237346398232) (lf 11208532105) (lf 11208532105)) (node (lf 128106595131529) (lf 954873079682203720) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755045) (lf 1044909887320539144) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 94567060717612) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 8412634126500250615852) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 112158642667596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 8781559983183671934988) (lf 811091) (lf 811091))) (node (node (lf 1677910025) (lf 1008922873824018516) (lf 1677910025) (lf 1677910025)) (node (lf 12953526455) (lf 954862084565925940) (lf 12953526455) (lf 12953526455)) (node (lf 5839069209) (lf 1035947769519194202) (lf 5839069209) (lf 5839069209)) (node (lf 3318163) (lf 765699902281170976) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 136347495825419) (lf 12953329823) (lf 12953329823)) (node (lf 1017928978064244931) (lf 981884781841825846) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6510338081) (lf 7453115184498247565320) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 104465953243198) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 107764488126532) (lf 90117)) (node (lf 15100813465) (lf 7084324427007554584600) (lf 15100813465) (lf 15100813465)) (node (lf 55531042054213) (lf 9150593966940080570422) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490641) (lf 666607516339306504) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10268778629) (lf 3391859) (lf 10268778629) (lf 10268778629)) (node (lf 12416508041) (lf 954846691000483864) (lf 12416508041) (lf 12416508041)) (node (lf 127556839309448) (lf 8412679177889687191624) (lf 127556839309448) (lf 127556839309448)) (node (lf 66528037642341) (lf 8781695088973470040072) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957257) (lf 1008905281637974068) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 8043735273822407524396) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 963886875604074580) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 81368558256148) (lf 2007267) (lf 2007267))) (node (node (lf 88520954912905) (lf 116555749425163) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 8412679166894570913844) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120868937) (lf 8486529217773582450784) (lf 8120868937) (lf 8120868937)) (node (lf 3178761) (lf 936849888300892192) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3162439) (lf 1071978769453793374) (lf 1597573)) (node (lf 12013854883) (lf 8412526029114077249560) (lf 12013854883) (lf 12013854883)) (node (lf 125907571875973) (lf 8265060184905422045248) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 6493974564656153624584) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 1044936279761125512) (lf 981868289167409176) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1679437) (lf 1026930673720262728) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 8781316788803793485836) (lf 7449960523) (lf 7449960523))) (node (node (lf 1543675923) (lf 100063074762763) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 981879283881033772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 1026937270387376212) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 999887084514967574) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 117656200593419) (lf 14698111123) (lf 14698111123)) (node (lf 12752142506) (lf 1026919678603984948) (lf 12752142506) (lf 12752142506)) (node (lf 12765570287405265141786) (lf 125351842627684) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293455) (lf 747687702794911780) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 8560226106682844512324) (lf 4630585349)) (node (lf 11611185285) (lf 8043645190834743672856) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 9150548936441364922432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 8781397851398063046664) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 253969) (lf 954846692946640920) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 1035911485635477528) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 8412679180088710447180) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574823) (lf 747674508655378444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235091) (lf 954873081225707592) (lf 117108257235091) (lf 117108257235091)) (node (lf 169328347742228) (lf 94566456573996) (lf 169328347742228) (lf 169328347742228)) (node (lf 1098995421161226388) (lf 981902374967394390) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 206716307161192) (lf 127555697704982) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120956615032972) (lf 123154363039840) (lf 120956615032972) (lf 120956615032972)) (node (lf 175926223028272) (lf 900819988146356278) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 134702523547656) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 1071957877524906022) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 9150485864056349065240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 7896125307828606435400) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777063) (lf 8191210127429340741640) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433739) (lf 918828891043889196) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 8265006130714777223212) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1026932872743518284) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 1071957875780075532) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84022336846697872777953286) (lf 112157300195339) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 900818889037381684) (lf 105015777091751) (lf 105015777091751)) (node (lf 16510542034) (lf 117656200806486) (lf 16510542034) (lf 16510542034)) (node (lf 17249018081) (lf 1071978764487606294) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 1117019160485757030) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231053472) (lf 954863184077553718) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025162911) (lf 1103473179177041956) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326247) (lf 101166881488944) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 1044942878038360132) (lf 286727)) (node (lf 123708011454617) (lf 8043555118842196099096) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115943860034904068) (lf 1026920778115612726) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345375905) (lf 720650709317632008) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13490069641) (lf 3539315) (lf 13490069641) (lf 13490069641)) (node (lf 11879620745) (lf 8043744270026546003992) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 963880279876485192) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282160193960349040712) (lf 6051198665889813790732) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731940489) (lf 98965107114036) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446929) (lf 954857686519414828) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008921229322191048) (lf 8265123246295321624660) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023603) (lf 882806691967041556) (lf 2023603) (lf 2023603))) (node (node (lf 828750302635262088) (lf 116557561708628) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 963869284760207412) (lf 12416622745) (lf 12416622745)) (node (lf 6510157849) (lf 1026943868799320160) (lf 6510157849) (lf 6510157849)) (node (lf 3293449) (lf 855771894828744736) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3293511) (lf 936853181466984510) (lf 1597575)) (node (lf 8338730055520019054755) (lf 810731504266543128) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 918839884616663104) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 720650711867850760) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 9887797121270329483274) (lf 3506559) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 10994466657705893576714) (lf 8486511163792654336024) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5167996941) (lf 9150620998433449492552) (lf 5167996941) (lf 5167996941)) (node (lf 876645) (lf 909804095509020684) (lf 876645) (lf 876645))) (node (node (lf 10403094675) (lf 900825487650652224) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8412724198492798189612) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 1035944469642133588) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 855775192826560534) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797013) (lf 119854284357639) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 1116991671688314932) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 126451354255462) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 936838887815823396) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3227993) (lf 1044946171204288582) (lf 2483200005)) (node (lf 15369281669) (lf 864774698452910104) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 8412724209487914467392) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273482279) (lf 7674638242969750470664) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 385035) (lf 1008889885857349643) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 83571340345368) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 963882478899740748) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 7010528436916257636364) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10268876933) (lf 1026930675263766600) (lf 10268876933) (lf 10268876933)) (node (lf 1098977826827436180) (lf 7896026217641687826484) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054867) (lf 1008923971792142422) (lf 6376054867) (lf 6376054867)) (node (lf 1153058410315284712) (lf 999903577189629974) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214846487) (lf 125353654567012) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 7822338321638029361206) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034775) (lf 1103496267042521096) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 8560145025396877279270) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3228009) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 8043699234030272217112) (lf 12282355879) (lf 12282355879)) (node (lf 7047094345) (lf 918844282663174216) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 7674728314962298044424) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 1026915282100977708) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434569) (lf 1035940071998275660) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 909804095509413900) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546408279781031942) (lf 112157702848523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974287311026) (lf 918833287144243252) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 5839167561) (lf 1008926170815397978) (lf 5839167561) (lf 5839167561)) (node (lf 3162371) (lf 101165405093914) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293657) (lf 7517061131) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 8265105215404137693238) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 134704133701702) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326251) (lf 882802288686039088) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 122058139484230) (lf 286739)) (node (lf 2885984291) (lf 774702705905336344) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 100063075188790) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564843680) (lf 855758700152012808) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 15637717129) (lf 963853890255241240) (lf 15637717129) (lf 15637717129)) (node (lf 120410416455883) (lf 8412724213885960978504) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915977) (lf 828743704692031500) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715081) (lf 900819990092513334) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 8265105209906579554348) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322158224) (lf 981901275455766612) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1108019663920054450) (lf 882786895523250196) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 101165808427144) (lf 1035945571099918422) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711688377) (lf 981883683269722164) (lf 16711688377) (lf 16711688377)) (node (lf 12691900401952093700120) (lf 123152819372128) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3244301) (lf 7674728328156437577760) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3195211) (lf 8560199081786545356862) (lf 1335443)) (node (lf 10773348923200854310916) (lf 8412535036313332006936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 954868681233039424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 7231862342004387381256) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 117656804573195) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 1008889887871205400) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 109959619362888) (lf 114912724082885) (lf 114912724082885)) (node (lf 925773) (lf 693631313126834188) (lf 925773) (lf 925773))) (node (node (lf 945853788618653843) (lf 1008911878707740736) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1499315) (lf 1008900882987483180) (lf 1499315) (lf 1499315)) (node (lf 8043744303020015894674) (lf 1117009263874359380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 101166881308694) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832328845) (lf 119856096591962) (lf 14832328845) (lf 14832328845)) (node (lf 12953575607) (lf 8265006136212335362102) (lf 12953575607) (lf 12953575607)) (node (lf 990912328639266970) (lf 1117019159881777254) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 8781442903887011250214) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 1044957166320730182) (lf 10000343173)) (node (lf 125906229436549) (lf 7527172385566955733016) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436416071) (lf 1008911878103760960) (lf 5436416071) (lf 5436416071)) (node (lf 61029808365607) (lf 101164197134344) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647215) (lf 83569997447179) (lf 647215) (lf 647215)) (node (lf 96768634470540) (lf 810742498443296812) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989323) (lf 9150566957436944203852) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291503) (lf 8781415867995595816972) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235077) (lf 109960491827272) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 819754095744565300) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054807) (lf 1026938370301657174) (lf 6376054807) (lf 6376054807)) (node (lf 1153058410180968632) (lf 111055641034774) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 4228112411) (lf 1117018060974129252) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744801) (lf 918834386655871030) (lf 141300197744801) (lf 141300197744801)) (node (lf 69825364451415) (lf 1103486372243030036) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 936839987327451174) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3441003) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 918817893981454360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754491495030974873608) (lf 8265096218100487585864) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1108016365720846502) (lf 909801896486158344) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7600842271574581133446) (lf 94567329038380) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 900814490990870572) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 1117004865827848268) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 7674755338759085572108) (lf 7583965233) (lf 7583965233))) (node (node (lf 1677910037) (lf 112159246762060) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719541) (lf 8412670159695316156468) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967255) (lf 9150612001129799385178) (lf 8120967255) (lf 8120967255)) (node (lf 3252619) (lf 747685503771656224) (lf 3252619) (lf 3252619))) (node (node (lf 10625756967207516225552) (lf 8456585227) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 963870384271835190) (lf 15235326147) (lf 15235326147)) (node (lf 1004422578034032798) (lf 828739306377019400) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309873) (lf 1071953475719970864) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 999913478834339920) (lf 1106053)) (node (lf 11476967587) (lf 7084360455804573614104) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 7896107289032050409536) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 999873890375352328) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3187075) (lf 1155211) (lf 1155211)) (node (lf 15637880969) (lf 8265123213309972791320) (lf 15637880969) (lf 15637880969)) (node (lf 927853687049044106) (lf 9150593976835685220424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712016101) (lf 7453151215494289850380) (lf 16712016101) (lf 16712016101))) (node (node (lf 14027071633) (lf 1008906381149601846) (lf 14027071633) (lf 14027071633)) (node (lf 12953460909) (lf 9150548925446248644652) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 1008922872280514644) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 792721498568917014) (lf 2007221) (lf 2007221))) (node (node (lf 10404368998033136959498) (lf 117656804786262) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259563) (lf 9150593965840568942644) (lf 12819259563) (lf 12819259563)) (node (lf 1558297154224275530) (lf 1035953265735155812) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 8560226086891635212320) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3211601) (lf 936856480001867844) (lf 1089541)) (node (lf 99517413499043) (lf 7379562404179991855128) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 8265105220901695832128) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 747672309632122888) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13758734477) (lf 864774700399067160) (lf 13758734477) (lf 13758734477)) (node (lf 1417261) (lf 9150611964845915668504) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 954875278302806092) (lf 114912724033677) (lf 114912724033677)) (node (lf 630829) (lf 6272613637970259607564) (lf 630829) (lf 630829))) (node (node (lf 10182981044251920580612) (lf 105560632983563) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466515) (lf 1035922479409578028) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 8265123247394833252438) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 104465953177622) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832279693) (lf 123152416636939) (lf 14832279693) (lf 14832279693)) (node (lf 12819292319) (lf 7896107283534492270646) (lf 12819292319) (lf 12819292319)) (node (lf 1810651) (lf 136347898544240) (lf 1810651) (lf 1810651)) (node (lf 3326231) (lf 909828290939273254) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 8560289163674697580624) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 8265042148516679974936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528713) (lf 1035933474525855808) (lf 4899528713) (lf 4899528713)) (node (lf 108203214755541699262988326) (lf 1044936277747367944) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302673) (lf 83571944439832) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 819749697295401004) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1008918474234003532) (lf 7449862223) (lf 7449862223)) (node (lf 16040902830) (lf 101164465569804) (lf 16040902830) (lf 16040902830))) (node (node (lf 14295670933) (lf 963882479503720524) (lf 14295670933) (lf 14295670933)) (node (lf 11437512784544503578646) (lf 7822320306140008218676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038389123694614) (lf 117655261233238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563640414) (lf 130849266253846) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 125353654730852) (lf 6375858207) (lf 6375858207)) (node (lf 141300197630113) (lf 8265096208204882935862) (lf 141300197630113) (lf 141300197630113)) (node (lf 105785658228184424664121374) (lf 16442245142) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 8781559997477323096102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637733541) (lf 8043735262827291246616) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035209) (lf 9150539933640156676168) (lf 128107132035209) (lf 128107132035209)) (node (lf 57731273498697) (lf 1071931485487415304) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 900818890580885556) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 918828889097732140) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 8043744303011894837332) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 8781650055176219508748) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 1026937272333533268) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 9150539922645040398388) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120885273) (lf 119854284488794) (lf 8120885273) (lf 8120885273)) (node (lf 3326211) (lf 792721500045443104) (lf 3326211) (lf 3326211))) (node (node (lf 15100813471) (lf 9060728944) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 8412724203990356328502) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 666607513118081032) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 936853188446388286) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 909834889216999492) (lf 155653)) (node (lf 12953329809) (lf 7379472332187444281368) (lf 12953329809) (lf 12953329809)) (node (lf 55531042086981) (lf 1008906380545622070) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 7674512142180183867400) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 110511187370117) (lf 3424627) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637880999) (lf 954846691403137048) (lf 15637880999) (lf 15637880999)) (node (lf 127557309112456) (lf 963880278534307912) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129454227529) (lf 666609712141336588) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288604689) (lf 1008905281906409524) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 8412670155297269645356) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724066449) (lf 963886876006727764) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007251) (lf 828750302298767380) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349909) (lf 1117009264881107028) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 8486466143189543338036) (lf 12953526453) (lf 12953526453)) (node (lf 5704851481) (lf 1026943867457142880) (lf 5704851481) (lf 5704851481)) (node (lf 3211529) (lf 999900283084193824) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3211591) (lf 1071984267011932264) (lf 1138823)) (node (lf 15235080355) (lf 810731502924365848) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 8412634137495366893632) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 828750301493461000) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1044936280432230536) (lf 9150566928849641881624) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535388921925) (lf 9150611991234194735176) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 693631310174011404) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 981879284283686956) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1026937270790029396) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1044923081459761174) (lf 8121147447) (lf 8121147447))) (node (node (lf 1794203) (lf 1008926169741606919) (lf 1794203) (lf 1794203)) (node (lf 12752142490) (lf 1035926877456089140) (lf 12752142490) (lf 12752142490)) (node (lf 122610379350171) (lf 1117018059967381604) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 101166076182564) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 8781695121958818873412) (lf 1409392645)) (node (lf 15369347237) (lf 8265006119719660945432) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 8265123235300205346880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099004218327990436) (lf 765686708141637640) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385041) (lf 963853892201398296) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 83570400772120) (lf 3288703013) (lf 3288703013)) (node (lf 990906280989720716) (lf 8486466156383682871372) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856897071) (lf 7453232280287582666764) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12147925139) (lf 963880280480464968) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319140) (lf 1116987273641852972) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 8412724221582542372950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956300009) (lf 130854232637462) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120957017686156) (lf 1035953267681312868) (lf 120957017686156) (lf 120957017686156)) (node (lf 175926223028256) (lf 900819988549009462) (lf 175926223028256) (lf 175926223028256)) (node (lf 1810645) (lf 1103486371437723656) (lf 1810645) (lf 1810645)) (node (lf 3293467) (lf 855775193363628070) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419427) (lf 900803496814116888) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 8265060189303468556360) (lf 7047028805) (lf 7047028805)) (node (lf 131407143526567) (lf 8560145008904202862600) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 954857688062918700) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 864785693569187884) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 9150611993433217990732) (lf 16040714443) (lf 16040714443)) (node (lf 7584211025) (lf 7453340366678639755276) (lf 7584211025) (lf 7584211025))) (node (node (lf 84023517438318590189256710) (lf 112159515033676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 9150485879449511854132) (lf 135802102669479) (lf 135802102669479)) (node (lf 16510599383) (lf 8412724223781565628506) (lf 16510599383) (lf 16510599383)) (node (lf 17249018049) (lf 1071984262045827094) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 126452897923174) (lf 14966579355) (lf 14966579355)) (node (lf 1153027619828400288) (lf 9150539923744552026166) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610245099727) (lf 134702523793446) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162411) (lf 936849889374634032) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 1071964475802632260) (lf 155659)) (node (lf 8265006124671624741008) (lf 8264916047727113371672) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 112713432342723) (lf 1035927976967716918) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564942032) (lf 747672307484508168) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13490135177) (lf 3252619) (lf 13490135177) (lf 13490135177)) (node (lf 15637815461) (lf 8265105198911463276568) (lf 15637815461) (lf 15637815461)) (node (lf 99739700883462732043010058) (lf 8265123239698251857992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 6124985642184786214924) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715085) (lf 98963563118603) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 9150539918246993887276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 8412697198885266473044) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 101165002440724) (lf 1859795) (lf 1859795))) (node (node (lf 87971199090824) (lf 981902375571374166) (lf 87971199090824) (lf 87971199090824)) (node (lf 16711622837) (lf 8265123228703135580212) (lf 16711622837) (lf 16711622837)) (node (lf 8120967193) (lf 1035951066711900256) (lf 8120967193) (lf 8120967193)) (node (lf 3326217) (lf 7674701306558673305632) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3342663) (lf 999903577189695550) (lf 1204363)) (node (lf 1351717) (lf 7527091320773662916632) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 7896161332227578953792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7674566185375712411656) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 90068884478223274941366282) (lf 1008889886529028120) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 1035937873914544200) (lf 44535388872717) (lf 44535388872717)) (node (lf 876621) (lf 6272586616372495335436) (lf 876621) (lf 876621))) (node (node (lf 12013707411) (lf 918839886160166976) (lf 12013707411) (lf 12013707411)) (node (lf 1482931) (lf 1008900881645305900) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 1035944470044786772) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 91264163037206) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797005) (lf 119855828041818) (lf 10805797005) (lf 10805797005)) (node (lf 35738356211759) (lf 98964503085108) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867210) (lf 1117019159479009382) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277077) (lf 1044925280483328036) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 1071967769371164742) (lf 4630683653)) (node (lf 99517413499013) (lf 864774698855563288) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528773) (lf 8486511185782886891584) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616135) (lf 8191147077034557440008) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385031) (lf 1026904286984699928) (lf 385031) (lf 385031)) (node (lf 97318390243469) (lf 7379508371979579588652) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8265123241897275113548) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 7453250294686092181516) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12147957909) (lf 1035937874518523976) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296204436) (lf 8412535051706494795828) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5839151175) (lf 9150593984532266614870) (lf 5839151175) (lf 5839151175)) (node (lf 9445854497302812360888) (lf 1044939574134423574) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4228128799) (lf 125353386180708) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 8043699250522946633782) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825498701915) (lf 1103503963624030216) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 8781505954281794551846) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3309929) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 8265060162915189489688) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 9150503904843137646664) (lf 5436416009) (lf 5436416009)) (node (lf 1071984270166999206) (lf 8191237149027105013768) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1433759) (lf 94565113888779) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 8412616112101741101100) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192783) (lf 9150621000632472748108) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 936825693676290060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 112159515082828) (lf 1253401) (lf 1253401)) (node (lf 1107986675685277862) (lf 918833287546896436) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8120885333) (lf 1008926171754922074) (lf 8120885333) (lf 8120885333)) (node (lf 3187075) (lf 936849887898239002) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293649) (lf 9329049706) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 8412679167994082541622) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973726) (lf 134705073340486) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178801) (lf 936845484885590064) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 127555697705030) (lf 548883)) (node (lf 2886000675) (lf 774702706307989528) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 100064014762038) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214430625952) (lf 882780298318888968) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 12416589961) (lf 963853890657894424) (lf 12416589961) (lf 12416589961)) (node (lf 120410282221763) (lf 8486511190180933402696) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712016103) (lf 7010429357724455305228) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456905) (lf 918834388602028086) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333661712) (lf 8486466138791496826924) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1008921229187940496) (lf 8412724220483030745172) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040053) (lf 936830091722801172) (lf 2040053) (lf 2040053))) (node (node (lf 828750302635262088) (lf 117656804737110) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136902151184537) (lf 8412724202890844700724) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900407449786056728) (lf 1117015860944126048) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3260685) (lf 909815090625691680) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3244363) (lf 8191291221909447508030) (lf 1597587)) (node (lf 11611185315) (lf 8486322012608304431128) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 954868681635692608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 738665110377365512) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 774702707851493400) (lf 11610988677) (lf 11610988677)) (node (lf 11611234467) (lf 8486529178191163850776) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 1117002666804641864) (lf 114912724082829) (lf 114912724082829)) (node (lf 925741) (lf 7453178237092054122508) (lf 925741) (lf 925741))) (node (node (lf 1220629) (lf 1026926277217255488) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1026915280154820652) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 116556689129556) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 96761721258006) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805747853) (lf 1026943869403299936) (lf 10805747853) (lf 10805747853)) (node (lf 12953575599) (lf 864791191529979958) (lf 12953575599) (lf 12953575599)) (node (lf 15101305051) (lf 136347495825514) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3211615) (lf 1071978764487606342) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 7822320290746845429784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 8486529200181396406336) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 909828288926007304) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 83572212711448) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119165653132) (lf 7379517379178834346028) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731147) (lf 981896877409255500) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 828759097855049740) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 1117002667811340360) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 7896071253637961613364) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839052823) (lf 1026938371241181270) (lf 5839052823) (lf 5839052823)) (node (lf 2105565) (lf 114354578571286) (lf 2105565) (lf 2105565))) (node (node (lf 6375596059) (lf 1117018059967332363) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 918834387058524214) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825364451407) (lf 134700912082966) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 999890383050162214) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 918817894384107544) (lf 11879637157) (lf 11879637157)) (node (lf 128107132035269) (lf 8412670170690432434248) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 936823494653034504) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 1116987274648551468) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 7822338316140471222316) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 112158642618444) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 8191264172823892541452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619768329) (lf 112158642372619) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639157) (lf 8486457135990288580660) (lf 12416639157) (lf 12416639157)) (node (lf 6510272537) (lf 1026940570264436826) (lf 6510272537) (lf 6510272537)) (node (lf 3260675) (lf 7674593220167616217120) (lf 3260675) (lf 3260675))) (node (node (lf 87046201075363972919787536) (lf 9329164394) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 8781695110963702595632) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1044949475108126800) (lf 1138821)) (node (lf 12013838499) (lf 7527082313574408159256) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 8265042170506912530496) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 1044909887320145928) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 828759099600830600) (lf 8412697165899917639704) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981897982156300426) (lf 1008916276150272072) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15638241481) (lf 7674512144379207122956) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027202705) (lf 1026920779659116598) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 963864886713696300) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 9150593983432754987092) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 101165807435798) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 117655261069323) (lf 1302683) (lf 1302683)) (node (lf 12819259547) (lf 1008905281033994292) (lf 12819259547) (lf 12819259547)) (node (lf 1558297154224275482) (lf 1035953266137808996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 8560289137286418513952) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3244369) (lf 999906875724578884) (lf 872488965)) (node (lf 125905692565667) (lf 7527136356769936703512) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 8412679173491640680512) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108474179749) (lf 7674593206973476683784) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7527046280383705464964) (lf 900803497418096664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 1026904286380720152) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 954875278705459276) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 720652910891106316) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 1116998269764829248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 1035922479812231212) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 8412697199984778100822) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 12348604438) (lf 16577650871) (lf 16577650871))) (node (node (lf 87971266199692) (lf 123154362925152) (lf 87971266199692) (lf 87971266199692)) (node (lf 864796144030826654) (lf 8265042165009354391606) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 1103463281693196296) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 936849888703545382) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 8781695128555888640080) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 8412616101106624823320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 1035933474928508992) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118569510) (lf 1071957875511640072) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1433745) (lf 810742499986800684) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 819749697698054188) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1008918475173527628) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 909828289194442764) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136283269) (lf 1026932874287022156) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 7896107282434980642868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830145746) (lf 1117010363385987158) (lf 135254830145746) (lf 135254830145746)) (node (lf 1720444884563640382) (lf 999913472794427414) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805829787) (lf 126450951569419) (lf 10805829787) (lf 10805829787)) (node (lf 869299194036617376) (lf 8412670160794827784246) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025195735) (lf 134703730999318) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 101166478835754) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3342703) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 8265096191712208519192) (lf 12416589991) (lf 12416589991)) (node (lf 127557309112516) (lf 954873080621727816) (lf 127557309112516) (lf 127557309112516)) (node (lf 66528037642343) (lf 8191291192222633558024) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 918833289090400308) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 918828889500385324) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 8265105231896812109908) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 8781695091172493295628) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 1035944471588290644) (lf 2214797333) (lf 2214797333)) (node (lf 136902151184567) (lf 954862085505450036) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510256201) (lf 1117012562409291866) (lf 6510256201) (lf 6510256201)) (node (lf 3416479) (lf 855785095008075808) (lf 3416479) (lf 3416479))) (node (node (lf 123705863954585) (lf 8456634379) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734143692867) (lf 8486511180285328752694) (lf 46734143692867) (lf 46734143692867)) (node (lf 6510223393) (lf 5903624711100845686792) (lf 6510223393) (lf 6510223393)) (node (lf 3473717) (lf 999903583229689918) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 936856486981271620) (lf 286725)) (node (lf 15100813457) (lf 7822194189957278826520) (lf 15100813457) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 8486529194683838267446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490593) (lf 8191020976244990836744) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 13490004101) (lf 3473779) (lf 13490004101) (lf 13490004101)) (node (lf 15637733513) (lf 9150539907251877609496) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249731208) (lf 963880278936961096) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500738633) (lf 5682263784414951669772) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 1026919680147488820) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 8486457131592242069548) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 9150548947436481200212) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 720657308937617428) (lf 2023651) (lf 2023651))) (node (node (lf 101715094446217) (lf 116557293273172) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 963869283418030132) (lf 106115288703129) (lf 106115288703129)) (node (lf 8120868889) (lf 1026943867859796064) (lf 8120868889) (lf 8120868889)) (node (lf 3227913) (lf 1044936279357980704) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3227975) (lf 882809985267433534) (lf 1204359)) (node (lf 12013887651) (lf 810731503327019032) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 8486421113790339317824) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 7010483398720960593928) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044936280432214152) (lf 981868290106933272) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535388921869) (lf 1035937872572366920) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 765688905285681164) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1812127763) (lf 100064618856502) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 9150566939844758159404) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 9150611997831264501844) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 90164651393046) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698143899) (lf 1008926172358901850) (lf 14698143899) (lf 14698143899)) (node (lf 12752076954) (lf 1035926877858742324) (lf 12752076954) (lf 12752076954)) (node (lf 122610245066955) (lf 1117018059967430756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 936849888569327652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 936859778536783942) (lf 2483134469)) (node (lf 12148056197) (lf 8412580072309605793816) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 8412697187890150195264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099005867796758692) (lf 7231916385199915925512) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 647185) (lf 981868287690473479) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 83571340296216) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 963882477557563468) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 8191102043237306908684) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295408787) (lf 981894678989979720) (lf 14295408787) (lf 14295408787)) (node (lf 1098979476296319124) (lf 94566456623148) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098999269653250196) (lf 8486511197877514797142) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956299961) (lf 104458302767126) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302559) (lf 125353386131556) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 9150485880549023481910) (lf 175926222913568) (lf 175926222913568)) (node (lf 1810637) (lf 1103489669972656136) (lf 1810637) (lf 1810637)) (node (lf 3178785) (lf 7674701309857208188966) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 7822338305145354944536) (lf 12282290339) (lf 12282290339)) (node (lf 4899512329) (lf 8486421118188385828936) (lf 4899512329) (lf 4899512329)) (node (lf 135805726941351) (lf 882780298453483528) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 963864887317676076) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 864785693971841068) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1026932873683042380) (lf 16040845519) (lf 16040845519)) (node (lf 7584210993) (lf 8560145011103226118156) (lf 7584210993) (lf 7584210993))) (node (node (lf 84023517546404981246148614) (lf 112157702848519) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855785096552530086) (lf 900818889976905780) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 135254830145746) (lf 8486511200076538052698) (lf 135254830145746) (lf 135254830145746)) (node (lf 17248821441) (lf 828753601236353050) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966841503) (lf 7517061127) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 954863185017077814) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 16443179078) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195179) (lf 1044936280431722544) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 111063023042630) (lf 286731)) (node (lf 1335331) (lf 8412490000317058220056) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 1035927977370370102) (lf 117111478853827) (lf 117111478853827)) (node (lf 1013431976714698912) (lf 792708304429301768) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7379382255801213173892) (lf 3375481) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 8412679151501408124952) (lf 12416491657) (lf 12416491657)) (node (lf 99740291179273090748661770) (lf 981894677446475848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608659657) (lf 6272559594774731063308) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879456909) (lf 1116991672695062580) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 954857687458938924) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 941365585509941392) (lf 8486484175180238897236) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 936849887495585812) (lf 1859763) (lf 1859763))) (node (node (lf 101165808427156) (lf 1008923973335646294) (lf 101165808427156) (lf 101165808427156)) (node (lf 136901614280857) (lf 981883681927544884) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120770585) (lf 1035951067114553440) (lf 8120770585) (lf 8120770585)) (node (lf 3178765) (lf 8191210140623480274976) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3457353) (lf 1044939574134489150) (lf 1335435)) (node (lf 29140078338053) (lf 7896026202248525037592) (lf 29140078338053) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 8265096213702441074752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806309) (lf 8191075019440519381000) (lf 6778806309) (lf 6778806309))) (node (node (lf 11611021453) (lf 105562176487435) (lf 11611021453) (lf 11611021453)) (node (lf 10994736874783114616842) (lf 1008889886931681304) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5436448781) (lf 109958679838792) (lf 5436448781) (lf 5436448781)) (node (lf 876589) (lf 828747003226963980) (lf 876589) (lf 876589))) (node (node (lf 14161191059) (lf 954868683179196480) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1008900882047959084) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1035944470984310868) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 999890383049900054) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094669) (lf 119854284357643) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956087) (lf 1116991671688364084) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867162) (lf 1117019159479058534) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326229) (lf 828755801064947750) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 999913472794427462) (lf 4630814725)) (node (lf 125906229502117) (lf 9150449835259330035736) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1008911876761583680) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 855785093397463048) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385055) (lf 1035911486239457304) (lf 385055) (lf 385055)) (node (lf 96768634470564) (lf 7527082324569524437036) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449747535) (lf 8412697194487219961932) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324271) (lf 7674611223571009454092) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295441557) (lf 109960223342664) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 8486322028001467220020) (lf 1499191) (lf 1499191)) (node (lf 5839151127) (lf 8486529212276024311894) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315284664) (lf 1071961172301299734) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6375612447) (lf 125351842578443) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 8265060179407863906358) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825498701911) (lf 1103463281961631756) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326241) (lf 882796791127900198) (lf 3326241) (lf 3326241)))) (node (node (node (lf 581639) (lf 3342697) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 8412634115505134338072) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 918844283602698312) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108013067185963174) (lf 8560172030501967134728) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1695903) (lf 94567328989228) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 8486403088396713525292) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 1035940072937799756) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584161873) (lf 999876089399001100) (lf 7584161873) (lf 7584161873))) (node (node (lf 18143619768341) (lf 1117004866834595916) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974287311014) (lf 7896161325630509187124) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5839167513) (lf 1026940568922259546) (lf 5839167513) (lf 5839167513)) (node (lf 3195139) (lf 738678304516898848) (lf 3195139) (lf 3195139))) (node (node (lf 10625612834976808763408) (lf 136348502524010) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13624713411) (lf 963870382929657910) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708908190) (lf 134705744511046) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211569) (lf 999895880608301104) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 130854232637510) (lf 548899)) (node (lf 3422871587) (lf 9150359763266782461976) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 7527172407557188288576) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 74771488489480) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 15637881009) (lf 9150548914451132366872) (lf 15637881009) (lf 15637881009)) (node (lf 120410416439491) (lf 1008916274808094792) (lf 120410416439491) (lf 120410416439491)) (node (lf 15638257865) (lf 7231790286609372577804) (lf 15638257865) (lf 15638257865))) (node (node (lf 14026940553) (lf 954863185621057590) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 963864885371519020) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 8486511196778003169364) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 999880487445512212) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 117654858416139) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1008905279691817012) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1117015860944175200) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 936836688792567840) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3342667) (lf 8560226103384309628990) (lf 1597603)) (node (lf 12148056227) (lf 819738702179123224) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167501956) (lf 9150539929242110165056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 828753600028393480) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472325) (lf 810731504870522904) (lf 13758472325) (lf 13758472325)) (node (lf 11745452195) (lf 1026904285038542872) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 109959619412040) (lf 112713566560397) (lf 112713566560397)) (node (lf 827469) (lf 8191048000041778364428) (lf 827469) (lf 827469))) (node (node (lf 46732801122323) (lf 105560230330379) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 1026915280557473836) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 1117009263874408532) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 936845484885409814) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832378005) (lf 1035951068658057312) (lf 14832378005) (lf 14832378005)) (node (lf 12953575583) (lf 7527172402059630149686) (lf 12953575583) (lf 12953575583)) (node (lf 14832853205) (lf 8456634474) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3244383) (lf 8191291228506517274698) (lf 13221568645)) (node (lf 1368103) (lf 7896107267041817853976) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1026926275271098432) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 936849886690279432) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187979) (lf 83571944325144) (lf 1187979) (lf 1187979)) (node (lf 96768634421388) (lf 7822239236948668891180) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989319) (lf 8412724216084984234060) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 792710504929165324) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12147925125) (lf 109960223506504) (lf 12147925125) (lf 12147925125)) (node (lf 11437260579116744491030) (lf 864790091615698996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641470487) (lf 1035945569556414550) (lf 52232641470487) (lf 52232641470487)) (node (lf 17181868252) (lf 122052099489814) (lf 17181868252) (lf 17181868252))) (node (node (lf 4228112407) (lf 125353386295396) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 7896161326730020814902) (lf 141300197695665) (lf 141300197695665)) (node (lf 69825364451359) (lf 134701314785302) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309861) (lf 1044926379994955814) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133852209157) (lf 3244399) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416508069) (lf 918817895323631640) (lf 12416508069) (lf 12416508069)) (node (lf 114912455598217) (lf 954873079279550536) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454243941) (lf 999873890375745544) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140957193) (lf 1116987273641295883) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 8265060173910305767468) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1117004865827897420) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 8560199054298754662412) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 963886877550231636) (lf 2214797335) (lf 2214797335)) (node (lf 136901614297269) (lf 954862084163272756) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120885321) (lf 1035947768579670106) (lf 8120885321) (lf 8120885321)) (node (lf 3293443) (lf 8560036935707285307424) (lf 3293443) (lf 3293443))) (node (node (lf 10805829785) (lf 136348502524016) (lf 10805829785) (lf 10805829785)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 630578719320277000) (lf 6510338129) (lf 6510338129)) (node (lf 3375413) (lf 882809992917844030) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1071971072872398928) (lf 1204357)) (node (lf 15235063971) (lf 7896017195049270280216) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 900825485704495168) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024067) (lf 828747002958528520) (lf 6913024067) (lf 6913024067))) (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (node (lf 1044936280432230564) (lf 8486484142194890063896) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 981896882577490058) (lf 8486529204579442917448) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712016073) (lf 8191020978444014092300) (lf 16712016073) (lf 16712016073))) (node (node (lf 7674638256168252833928) (lf 1035927978913873974) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 8265123224305089069100) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 1008922873220038740) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 855771894291628054) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698143899) (lf 1117010364392734806) (lf 14698143899) (lf 14698143899)) (node (lf 12819194011) (lf 8486529193584326639668) (lf 12819194011) (lf 12819194011)) (node (lf 1558297154224209946) (lf 9150621013826612281444) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 8781695102167609573408) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 1044942872669372484) (lf 1409359877)) (node (lf 125906229436579) (lf 7822284261949826400280) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 963875880487796800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099005867797004484) (lf 8191102041038283653128) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 139275) (lf 918817895927611416) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 1035911484695953432) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769924) (lf 8043744298613848326220) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856929895) (lf 7453205258689818394636) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268876947) (lf 105562176995392) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856932) (lf 94565517049900) (lf 169328347856932) (lf 169328347856932)) (node (lf 1098999269653364932) (lf 8486484176279750525014) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1117028512710705334) (lf 114361557975062) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120957017735316) (lf 123152819290123) (lf 120957017735316) (lf 120957017735316)) (node (lf 1581121) (lf 8412616117599299239990) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 134699301388296) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 900803495471939608) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416069) (lf 105560633327680) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777123) (lf 855758700689211400) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695889) (lf 819749699241558060) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 7379562415175108132908) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 8486529206778466173004) (lf 14966989007) (lf 14966989007)) (node (lf 16040706222) (lf 936849886958714892) (lf 16040706222) (lf 16040706222))) (node (node (lf 7822230218758660702340) (lf 1035940073541779532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503480342) (lf 8265042163909842763828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14899929298) (lf 117656200757334) (lf 14899929298) (lf 14899929298)) (node (lf 1720444884563509310) (lf 1044949469739221014) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12819112095) (lf 126452897808486) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231119024) (lf 8486457137089800208438) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025195727) (lf 1103473178908606496) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 936849888971980842) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 8412670144302153367576) (lf 11879637129) (lf 11879637129)) (node (lf 114362699776136) (lf 8043744296414825070664) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129454243913) (lf 8560226073697495678984) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731785) (lf 954862086109429812) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 9150503889449974857772) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 8412679184486756958292) (lf 123709085573325) (lf 123709085573325)) (node (lf 1666396739890462770) (lf 720657306387398676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1677893641) (lf 116555346771979) (lf 1677893641) (lf 1677893641)) (node (lf 12416639129) (lf 8043744285419708792884) (lf 12416639129) (lf 12416639129)) (node (lf 8120967253) (lf 119855224062042) (lf 8120967253) (lf 8120967253)) (node (lf 3449251) (lf 882806692772347936) (lf 3449251) (lf 3449251))) (node (node (lf 10805780625) (lf 136348502573176) (lf 10805780625) (lf 10805780625)) (node (lf 46734412161093) (lf 1008906379203444790) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457250336) (lf 828743704423596040) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506485) (lf 1044939579503476798) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p34138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3638a874c8ea31c543a8474f8e2a1d3a851c71b2145418e0399062a2bb457403c51b38976143a8d8c7690ead1e1e3c3888d0fe20c3435a8312a267040489951af8e6a1d2a8d6c2df020a0f04186515783a601b41a99156a12b181484a51ab8bde17c429485b2a353046c2874837901a20da3dec89b0f79452604980fb0586011c05247e1803245243f0507980ae41e23d0c2fb0dc50976036825c81ab1e8406a51a78aa62fca8d2c11d2347137c07947d98fb202a23d6c8790f59468637684f8a33f0f040f7519d90461e0a8cdc7bf10494666251850ea223444406a50f185c643c28cbc18103e1464608e8826a2272094419c89d1065209e04f82ef01e51276050849c8f3f035488981648f3703543cd879f113622343c18827232210fa250c0a10941465603982f101e5464e23184f6a31b074c04a918ca323002403e518f86a643fa8c6c12706a644d28c5c0bb0989462601e80a8a30f04042689174a307132403483ed23054616034918388ae11028c0c3010dbd45fe17d86de8f4b1e9406a517d81aa1e6c44d878300f945ee034817502c945e62fd907ea2ef44e441e517588ba1dce0348772a2e71e6c06a489fa1e60972441c89f11061bfa8a9c17522a545b6034916ca2e344e43f8516f81fe02060348080a2db010403c516b82ea03fc16e90fea2d31924371516780d2010c234807aa2cb0f0418951638bf613ea88ec6630dc543fe034911d10b61f8412d8013000e43fa88ec0690f161ee488e5111a22209828b0c7b50f811fa642d87e8903f223440f515f84360b4a416c80d10591f663ec80d48f3b1e7406a507f81aa13ec83f879aa2bb44ec0f7515b80d203dc052807b22b344e43c95157824e058a8aac5cb1b150aae04b82aaa2a701a407f81cb03de058c8a8c7b50f95453e420880d0f3145363f4885b0f2d452e4498812a293216c3bb51478e3e1d0a8a2c8a510a3227c4284893912a224a3d1c7a301a9210e44f8842a2871ca42e7875ea2830c0489fc4e10dbd228645188a121c51ea63d4889d0f0944f627080f28fcb226c3f247dd911a1f7289dc7cb227322343c3513380da44ca89bc17503dd44d603580d5222605aa86fc33f0fdf437c3a147e78fce1fbc18750ab80a642aa899c03f00f11fe687087428efb1df411687f9067d1e4644e8790a1df43bc1875123812e01b410a9123055a1f6c898c89d0fcd444688887dca25f08241f2510d80da448a3ecc79b11361e3a3bcc0fb05860c3a3b6c7d90fc21db43bc878310564432896c79f01a91dce06a879b0f3e1db43b98783104e4436886807ca2570354220879f22532234413512781e217bc2ae51258fc2216c4155123842a0972890c3ed0ab2111a88fcabf15961b24562511d80f200140b1511b8f221fbe44e87eea233028488bc4dd01e5445688980d4a21f443c06a47b5911a1ed2889c7b5222322343cf510f8f4242940b147f38ef21fca886c00908811ec644d87b0a21701ac02080ff02ea442603c90ed81aa43b43c147c390f21f0a883c8230f8d43ee87d87d8a20b07440b1510391361f623dfc89d0f7d208e44d8822a2031f1c0f847b78f6e21e43ef50ff82c601e487ec7b121f7226c3c150f98f9243de44e87a8a13b028484e50f58ef21f82438c89f10e143ce3f080d50ef21e8a878c21504b543be06a87ed21db226c3cd50eb851a0f925a2c6a9168942d612490b4a0d71c7c835480b8e3210642e1853e8f031e0440550e98e321d3a112c223044a1c4a85dc5c72175439e38a86930e95439605884c4a1c71c7c3af50e18682437e44890dd913e1fe286dc71b06560d1a86cc0f10be1435e09a8340a1ab1cdc38a876506fa1d3a10fc21f0071434e395875ea1a307ac1e250cf901e200e45188028ff71c6429085c5029e15023bfc7fb078a1dfc40950cd9142228c3fb50cb864e0d02864c08d0909431e0b0835a910b221437f50c584121852861c77f100e0d6a860c3a5074e0ce415c50bf912a1fea315c033006a18aa85ec5c70162081c0e050bb840a02c40e0486185ee0ae228ac893112a2182285c50b01be145231fc7170c7d42e639583af06b1087610e821b075142de1d283a9013e086c17c82b8a103132c37a9080a16b1c6c1c28344a16742cc676d0b50cee1a0c67650b599ee19e467550b399ca338c33e8cde8ea71d8c3a950b1a15a39fc22c8e74a15f036c06f85eea15b11ac2298e78a15701c40898183011d42a600480050002132c2298555087e0594853c829214b21e43db50a3865a0d12850c1e10bdd427e07280eb0071087e10e821f0e25427627184a0a137139c07950998b7e130284bc7070e1a158284ac4df03c217aa840c0090002115421f908109f1424e3b28752a1231ccc3a8508f8b9a17fa846c5bf0989422e38a8752a1131814843c4df0a25421608c8322a10713dc840c82320ff226c41c45658aca1c242af507d8c1618243ab507b8c0618043ab507789be144c06d85ee8bdb02841f790768bd317b407785e8a0f301c408b8477011d41de25984dd093141d6129823f007141ce2e38756a0e316fc3ab506f8baa168c26a875aa0db04bc09881be8a13140428480f2a0d71d0c3ae888f20d3228c4505067a0ce346c2b68d4aa0cf15cc2bf8d04a0cb14942938038a0c7088417b8272a0c3172c28f859aa0bf417c2b985771839417e60d85891875) (ReplayFast.packedGroup 6 0x44540b452c1821e02f295fd0bf10254af61d98333074517562ea86cd0eb54aee2e380bb03894ae61f291fb0c294ade2e08610a56b0e4c84952b3829a0d1a958c24106894abe0aa8387068d4ab63b28756a55716f429f52a98d821d72953c53f254b1c3431f52a38a46202a950c2f907794a7e291853ea53b139c370529b8eca0e543a7443781760b5a216c42d004610da94cc11101794a5e02e84b7252b0fbc21752938e961c1c32052918e1e1912947c5b70a461502946c32d0751168e2e985a2a517148c2a25289849e0d2a943c38706994a162dc80bb250706940e152818e7a0daa93fc41f0a42150a93ec41f0a8d49ee19383af06b549e638686410c7e018c1f8842ea4ef14842a05275884a151a4f0c4250c8927764ee89e0a4e708241f0527187560e92937c5bb24db06942d7526b883e18fa934c6250071499e2e2853ea4cb17342cf5263811a121a930c81d1075497e31286230071497638b8756a4b7452c1e24207840e07ec079525982b60d2a92bc14f0a814956124834493bb1aa44ee525387560f12928c21b0571168628d85a0a49f01b4415912921ea44b4007825ca49b026426a8864a497026c08680f2910321a44405249893a12841f7908ca48f1e44412524587da1174921c4412483467403e51a383c2046c8d1523f80d6156444e90a702d548f63d8878ea477010c080846900f948e62e081c4a46f010c2288441246b467403d4feb88b6119c7f552339df21954775523189c21b72917c5e50a5216b2916c0df01ba1b7a915c6e90c9a1b52309c6130eaa183a8f8c0a523e207c2914c3c1039a4572913c1d706a6058a82bc0fd009212b405447e7857a084c3f3504983be0832823d049099a135c8235049a0ae132c824522589f61acc27b52238b8a1d5a8abc35322ae1edc12d522187e610ba1edc3db0ead487e0af85c503814876290853ea43708448b690fb04b548661958344a42f133443252158c0a0832909c03d08c612b403d9211a2b2029a37fc6ff0f020d6a907c2f50645483686783c2a41747fc1de52098946029a903c0f7007a01e2902c2e72259480e2e18756a403043c1668322a3ff0ccc1d451fd876e03ca8fdc2f303ce46928fcc1e7213547de290880aa3eb17f427b51f387d210fa8f8c7910f9147be1f98432a3db097400b8440a3d7139c8e1509b8602426a8f4c7ab0f25462689c87ab0f6a462403d518d820a01148c651e7895a029a8f2c5c30a81463615f918ca3c70cfc86e8811078547862fe81f08eeb05948528774a3bf04341b751dd83d206328edc0370861476623685fd0102475e3c487cd03e147562388080a3a711b404051518bf2154c0f8915102c947460b287b10f4d472e08391caa39f15640b551cd8a6e04ea8e5c5fd22032194880517383ce45ca8e4c5fd155d448e08082bf2245471e89c807ca38b18f415251c386021b828e0c3e9088146fe3588a0ea37b011405247e785b61f9c15651bb907213da8dcc63d086546de3d89104a35f44e403c5193822212ec05e518d814a45341565189827615ac0b251878aa210fa8c2c81707890fce1f983f10e2545ee03c90fd220945ce18083bca2d7181c3ab516590061fda8b1c0fb05ba011c10882c304b61f6c3c880a486df41f4289436786ce1c2c1b7515b84c244968928440a24700f405247d981261f6244fc06d113d44460369110a24302648c3476d80de1db2885c1cb221542c60819192a15b13348b1508185be4592451c2e92319227626991209137024c8ad489582124202446c6752161222e0e5917a9113072c8b548858996461243fc093231121f6171912290f711b4856407d80d201f203cc06900f101fe034807e80f701a403d4199812a066212dc06d04b502a604980a8815b024c05642ad812e0ab20cdc0950335110e0378442888301bc22040a581260292247c099091d10fe037843e888f01bc223444580de111212fc06d04bd098e036826284c301b4130416b80d605aa0b2c06b02c9059e035816682d301ac0b4416380d6058a246c0990919029e04980a68157024c05542af812e0aba43cc715235d21d644a888490cf22544334847912a211a403c895100d1dc6446877090d72234435484b911a212a3eac88d0fa91eae44687aa90cb226c8b9476b91361daa40cc89b10e9205e40c881690032064400486390ca218a429c86510a52116432884490632194418486990fe21a2417c87f105d1dee451877a901b203443e486f901a21ba42ec80d10b9213e406884e908320344204821901a208242dc85b10f521b642d886c8faf216c3eb485990f22162426c87910991f3643c87cc8edf22743b7481d913a20723e9c89d0fa51bfe44586fe910f222437f4881910e1bfa3bdc8810dfd00663bd80188eef1ddc00c47758eea00623b8c77100311dbe3b780188ed71dac00c515d81fe01a48ae50f180da43c2882c12700d644128dac73321cd43a639a90e890c3027c43047538e2a1d4a848c7152121424e38a9092a113046c84444998142126205ec09b0179190638b864086931c6c1a4434b8e360d2a24dc0a10935127e050849e84e701cc13942b9813e0ae23a5c7150e95150638c8540811f01c404746478e2e191a321c7170c85191638b86448a8f1c642a345438e32150a29fc7190a7d151638c8544868f1c6c1a3434d8e360d321a2c71b0689)) (q (ReplayFast.packedGroup 6 0x41a43ad86c313ed4f561be85890afa15c44cf898527a71ce49c64671a1ba0d0a336c6710e0e19b29e8d3c5089203ac06c845b0a263c529e7c5c324ed4f3622d9014a79711249bf51b98056006c8dc53c580e2114c9e2846d1ca54f263d88162a78b11b49e24f079e4205c478353c78e3e1d6a88ac35305d244529e2c45309de0df403885890afa162c2fe857112de267c4c288d91c56170c0c292769c671a8414b82910c92391c71993c384224dea9e0c3ed09194bfe0e892fea77f039c06c816d041a4e828f4c0a723d204ea9dec3812739490e00b800724854eee358894aa77316e498b53a180e24e829dbc94b0d6225427aed247014d0df61be84e91eba01c41cb93b7274e06442b293ad2772053c1e5846d12854ee64a2845320253d769db8f5d0e6a4eaa9dbc071276b1a7c24253b38e6e0ddc19551e3864e478a91bc3e9246d4ec639a938ca75f01cc038845308da38ea9d6d3ad0ad215f44a253ad929215ac4c7437da74e0df27aed3ad27564e347ae53ad91924eac45e938d0afa230a9d2c0eb01ce17c49d285ee9c7f03ac06c8e3ea7574eac9d6898f0b1625129d6c5750af225229d5c8c9117a15c4462538d8a42158a7aecf5d0b0a16044a44f5d92f2162c4a14e6381d6039c39a85f09c7f1a64289437d86fa4eac71f8f5d1cc60e5c1e58f5708b6039c06c820d1e4606049c688c90ad2230c07580d900e21a7c7e4c48308321442731c393275538fe9d5839306fa15541e58179275638bc1c080e700e63f5407488b906a60ef48164e2f872e4eaa1e5c0711c36155473b437d8aca4eac07480e7131e38fc7e4837d12620f2c4628383077a398c48c43cb81ce0364038816d03d60834717437d80e2386c1ca837d118a24640bb8e63079638ba7e4d3ab072615944d0898f275603a407389311f924eb44628383077a24641d78f4aa75b039c06c816d03d608347914fc98aca4eac1cb8179118938fe2b289a101d2039c03980711c7e3cbc0bc88c5072a0e0c49883bd12320ebc7e453ab80e24e9c72c93a70aca01cc8098f411f7e116c2aa894527521ccc4c986510d3e40829d4c69f0ea14e9e07580e70be217bc39a93a58a52158a9d1c1771c214e8678293a11bfe01c40b78e10a7433c140388e249e0b3c140ba817b1e013c1678281711e39398e0388e1b06a6398a788ce591e8205c4788539fa0261954811539d80e64e6e39b939986660db29cbc3af21a64e561e19393902e22b29c8c5bb034a06fa9c7d0dd06814e364a488bd03d624aa9c5c6511e414e262dd8756865701cc195836ca70f235c35888cca70b01cc9c1c6210cdd4e0634d8432a6ff03ac06c8512a6fb1e244148457087e002403d537b85ba227a3b6c76d04b94de6386871104554dde19983a4a6eb0fa4226843ea6e708449b8c2eb04b9471e27b91c710794dbe028810b011d4db606f80dd0dc54dae25b914d87de12623f4c2e101f644b23e1c2bf0f860664002801322991f0e3e287c30fd21e54155800701494da62cc819aa29b0b6c8a6536783a2049c0b5536580d607643d1536387ee1c4a9b0c0d901ae0fbc0308038a6bf088415c535d83ae05aa917c5b9092648ba9adc6ad17a94d6667886bb167d33ae3568ceaa6af046c30853558d5a2bf29a9c6ad19794d463568a74a69f13941fb849aa69b1ab466443e186f20f82105c071041606329a5c5210e7a1c4a9a4c7670ead4d1e39b83810e9d4d160ef92cea6870e4c99a532f8c424cba94ac6410c7e018c94a4149866205241a5459b8b9a166a9a0c0bb05a54cfe208842300714cf61c5808d03214cee1d783c4a6733ebc7dd86a51f854cde39993358eca1d32999c09b013e093c16a5331883e120a997c68f0c7d4cb6050809d0b7616c2995c1611e814c5607280d70142026c98a53298eca4c9e34f874ca64b082c1f253238a061852990c08d0325221e4228886a0c3122c830531f8b8e1302922c09b013a491298ec7390ac54c6e2de9276a6331b5c42d87a2a48b170410481c0a18f1cc4863521f813600b400e809d243e06f24e8c09b013e0b5232fc65f0e252596268924491e71aa4359896491df23cc4f686b511dd23ce35486af11e5272e4e586b10d5627b24e5c9cb0d522742861d0c3114d4c5e38d8756a62b144c26053138b9a1672988c03d00f6456443f530f813602742e0820303814c3639a874ea61721d445353098e6a1d943a75167a2ce4c1e87e8162a60b017405e53038be2036c2885301823a14423b5c06d04221daa97fc1270f3d4bf604c84d310c94bee17481db22594be62fc85fd1cf94bde08782c901794bd6393875ca5e704640ef80f2a5e30464977c1e101e54bb602a808ea5d71a1c3418ca8a5d319f4340867919452286450888ea5cf14a49365235a46a10fa972c1791d094b8e8a2859ca483046c0868e9c8def3d647ad864f1e590d7e2658457248211121abc3570dee0d7a970c03d094e029a8a6c2bf22994b7e02f815ea29b02948a682aaa5bb1d8c3ab52db83be4b2a96cc6a5091d4b5e0e8812703314b568d78792a5a7484403c52d18f22029a904c0f7007a1814904850ca39b01348e652cf813e0be407947a988ce14dc3d4807aa59b048c0938e86a5970bcc1de47a98f5204ea964c1df07791e7e035879ea58f018c01c52c585b6084c15e82aca58713643268440a237446c18751158396) (q (ReplayFast.packedGroup 6 0x16244c7430b8616116c1e58deb061622cc2e48565089203ac06c807306a23cb423384710aa63f3c1aa8fd686a30f2c6f5830b11664f2c22480eb01b2019c1a88ddb1e6a119c238810105ba3d447ac829120fa143c7938f21096601040c081cf1ea601e497e878286a30f2c6f5830b116617242b2844901d603641a88feb08e2154c7f883558a1e239c4cd4351861605e416e830b02020f2c0ec88b30b92159487f835506a211c42a988c5072e0e2c4cf87f91201370e08082dd10ca1e7c3c1800500f122ce22480eb01b2144c18583cb0b9215940388de686170f2c2e4856500e20c2c7298e111b864b549e5430ba7960f2c2e48deb0aca112418588b31b9a371c3ab907d0ec640f26e3c449116637340388e171cf21d5c2a987631fdd22ce03893ef0c1711642328e66861717242b28071061637247248e170aa61d5c07480e700e21d243b3860b133e24c4715858f0782392c462430b81b21124075850f0b921594039807109ae154422688b31336239c6e38e470eae1d243b3860b133e24c47148583061625dc14892ab1c2a38e40e58e330e1a1912473c29109760b5c35a88e69c0703ac06c93490a2537ae0388deb1e32380c6ff8459052e382278ccdeb08b63c3423882971e31381e88a845b1c0d445603893e31c0538b62fc8e2c9bd70f2c2e48565089203ac06c80711bd6443488a8e531c22370c28992d5a0fa064c8ebd3e71c49445688685c90aca112407580d900e2144c6f3c45b1e7a379c2a98179118a41f40c9510da7e643ce22d846d202137ae6f584ea9f5b01c422d888d08a639fa6f5c3cb1bd60f5c22480eb01d2036414b851305120c8c3b1860b05763eb422d83cb0b92159481ec3cb00e2154422c899f134238c470e914727ce22441c5837f21ba240486589189f5b036422480eb0a1e17242b280711f5a385c73c85531fdf266c344899e9f5b128c7ea84bb08e23e647d68f591de203fc0ba804122da45640544fd588ce11c481f4deb8b92112407580d90eae4ebc6e681851b8e18442898dea9f47119c6f44deb88b637ac2318de89e2f17242b280711c564be470b893f8aa6263a275c30300e20a5c43d84eb127e39d2275c45908b639fa1e5c3cb08b613aa761c175039618026dec215113d18068eb807889d736f478b83cb09d61124300846708da40ec6f593f70ead3986171910c915f1b0c80b46018796119c78b8dbd115e18042758e611bd21d5a730c4491e2e36f41e588af0c0213ac6e687569c7b24bc1848980927b27dc184893c9bdb04040398fa31d86010416192d510fd22be27584491bda119c236903d209e4f443ab44eb89d6116c457893f0c063fbc238829720a524fe702829708da3fb2275c45b00e622bc2758fd50c063c52457d01308da180c80844eb85ba22bc080847102f211b427581d7231d13ae3b1876701d2039c27583bd127e22841bf88d8927f0dfc46d48af9eae11b43018f5489d740ac301902c87973c5c6de844900e20f2c9f2888d27e624fc78a8e751c2e39e422f8e67052238d41088e3d0ece1d8c30382971c5639240bb810727f239841e088af09d624e2730c07101d2039c725ce5f06fe0ef271ec07127ee372e6e48756915f0b740e5806706a60f0412d88af21e524fe9f98071111a0f2c22480e901ce01cc229844d1c7a386473f8e6b0aaa372c3b387630c0e0a5c7168e4b02ee4fe449f91151cc224f249fc0e901ce01c449f8e6187820dfc1de8e60a22b0414033871f228e223c834875b0ebe13641e088af22294fe645d88db11b20f04450c8a1228d372e9fb80711b961d5a9fbc02b003614f49fac5bf085d4fce03893f19ca6114c72b53ef80e24fb673c844d1cdd4f966de8f1707964f9483d8dc780e237242268dc6a7cb36f42248dcd1e2e41ec1e553e18e4a3a063f790ca9c9b266c498830911cd3736015801b0e321c5c21943cb889203ac06c80711cb239dc2b283cb08a611642268e7d1d0239b414893d11b9a1d9c14b89310a1e266c72684bb06120b5c47353d18056006c25c853d085d37360388dcd0ead4ebe013801b0e361c640af4fab834a4dda7c9cf9108ae3e4a78bcfab27a20df44e093af136e1a0478b53af86fa27049e98577131d3eae9e8837d1382160c4bc4f17a7a20df44e08dbd0b1e15dc464898f02aa4e3448189c30e7a451c48d889121ba432a78ac073275e3f4a789c46d1f553816236847120a136f66de80711c063814703c46d1e2938160388dbd1c063c5c22493cb0c0a119c7028f129b7b116c6de4e0581d603648d992389c0303ac06c850e9b7b01c470393e127ca0df4229844d1c0a36f470053e5a7a201c470393e127da4f94224937f27c54f9603893e503194fb60388453089a38147008dbd1192163c4e04dbd80e236f4224802b00364c6c30193eba0e610ba9f0c0711c0e11249f093ab00e237ec9f293e71bf94fa63bd888ea7cf05dc2aa88c4a7cb18149f1c4531c094f860388e071bf64f449f08dfd08a615547028605131d4f8603891dca7bb26d435589b8a7a3112407580d900e217d49e293d127ba144c70253df905244a4852912d001a05929eec5f506fa16242be858b130a053c46c53db889e39aa9ecc6210c814f5e38687070ac54f56174918ea7a34f441be93d50b1215f42c5857113c6261446c899f02aa4e3448789ff0e3a1cf449290cb0fee) (ReplayFast.packedGroup 6 0x15942e4860508710d460b98555089a048c09a844900e2063446285650b9210e4301931b09d638a40e581650f661eec3da8791105a1f2c1a8836e89d700ac00d8dcd27d510e6464837d0b1223621b7c44d089203ac074807300e238e41b788cf0caa1b84738436f81d603640388649088e143c00483ed0946372473484b51be90d460638439119e4f4c461857d03e1062e185818b02e606cc038845b1c21062e886807103660d4422480eb01b2144c3eb84a3061601c41b7844909d637cc0228e1102461804712818b039637242a487930f6a0592300c36f03660c2c09a80710c0a06442b286008faf0dbc0d9830b026a112407580d900e200ac00d850d085e4c6c0c586050322180672c85511189062e038836f1c2206cc18581350316475a275c0eb01b246ca25ec7d704650ffe0ec83fd8ab205921b7c45b036706cc185836f1e7a05c41fe8071026a1124879819126fe18142b28dcb20250dbe1fe81b30616112407580d907fe0dbc25e817f08da3fb428784eb1dae03dc01f84a30c021e1403c460181ee00fc96844bd88920dbc6e683fd061606cc01f802b003618040b88123116212f42758f1522661e1487b87d305223c4c1088e35086618b41628232897b112407580d9097a381483e850c916318040b88101026a112407580d900e6019c6f48e051bda37dc2388fd720960b7489987830f0a1e4490488b120a537de015801b1bdf12cc2f6928f085d37b62388ef09bd318040b88101007e11246f48f1522661e143c887d305223c4c6f6846d1dd937b6108802b0036029c16184a3046618b42184de981d6036428784b3094605c4080803f00f21e0c3c28791052237b416e80a72112019c7778eeb1163076497e4601820200fc224846d02fe11c47aa80791eb21e143c884eb1d52380425180a905860a4479344eb9b9a03ac8ef436f87fa06cc3008fa308920dba1ffc4eb052e0ffa3b5c76b08c611a4828476ba07611bc81f460188da119c81d44eb852e1124702836f81d603641b744bd9c0a12ec7ea43ff889237346f784691bd10ff60d984eb1f020ff47bd8471052e3e621fec30b09d63e040d98f21024604d478380731ee644cc3c187b1244e3e2c3c287d321ee1e44080803f089204ec29a84bd1f2e18047c8846907fe0ff47cc80a71d7a0a447b7876b013222c425a8f948c0300ac00d842f094612ec0538ebc897b01cc7b98101089200ac00d84e908c611bc7c98f99237210bc2198f6f094618b410880a704663af415e84bd1ef20e7c0df44eb836638842758601039611b47aa460183660c2c0bd80ff007e01cc3008fd31eaa3fb409191330f0638b43d885f51e32222a300c1b3061605ec07f803f1bee180271ac535027513ae0d980ff061600fc2758df71c6a3b0c79e4e3589d637dc0d9846f061603fc01f8ec31c6937de2fa8df69c6b0a5c7ac4e2f82f600fc715c1cb22b913ae71084eb2021388671081cb039e3d5c6ed907b2795388622480eb01b2144c0d9830b02f603fc01f8e21235e1f2a710c5f503660c2c0bd80ff03e1372e2a988c4836701c41858e531b9606ca6fbc5fb2789372607c80a687b315944cf41b3889206cc29a802b003601c429b8e67085e160c2be8e1702e6048c2e38df707b204d40e243d980e237243ab83d91c4217242b288c504064eb2710c0e701b201c473b8607041a38bc4e04df7889200ac00d842f00e601c471d8e17252e12ec7398e75013221ec26482971c920b74084879f0396074471581ad1c4106ce0388e1702e604d47228df71c6a38840d981ad031a230c93b88c49c6b04d47e7844900e2385c0b9812303a205943d990f70f7e39146fb813501d604ec0cd804d0096399c71a936b1ce6166473b8e5f031a230c4628f178b8a49da72fc0711b9203ac073802b003606e43ab83d90c0e0a242f58e4924ee38f421780bb11c939160388e170246391471081d123a24452722c04500e2385c09180731c7604ec3d387ab0f621e4c91381651cbe030c1cf80a51e2e39127e7d28f12ee15942e485dd06fa3d464bc85891309372e18580711c2e394c09a84491ea23f3c73a817310f6154c2bb845f1cee399c81e8dcaa22b011409d4dcb9fe201c46e5503d80e21d24303818d11b13fc6015801b0b7a4fd27f7c4a9014d3f3e18580711c2e3d447e78e2b02de048c09a844901d6036428784a30b7e06342b588c30a8e12ec6fb8feb808a03e48f44fcf80e2385c30285531ced3d4e38685449ea301c470b8f198aa615c42bb837d13813c5e15f82c11c920a2471a4e4b80e61ce43374e4788aa4f6a719c353111138b60ba86009c131e0c03c4e07858602a26f5c6210c7d379e2ec885d0f75371e4ad86b313350f5e1eb875691cf084412d48b38d86195a307c6c3075e4bd21e5c7110e16159a1aac3511ca6119c801435188b61134728430b861617041a8830b089203ac06c85c70a190d4618583cb0b92159470385c1036e0d4478b8449275a119c236903b1eaa14f42a9897686a317242e08565089201c49d6845b08a6154422689770a7a39aa185c3cb0616443470383510c1e3eb42e48565089201c4229855106aa4eac4c781851c590d562b283548c1f01c444685c90aca39d470b8e790bee154c4c783558c1a183c3a48185133e163c4624351a21a17242b2845b08da3d540bc8553118a0e5c0c2899f0c26)))) (q (q (ReplayFast.packedGroup 6 0xd9aa2bd4570d561aa46515457995e1ac4650537d8b1215dc6a451e7a6fa479aa2ac6a928a925560c589549257062c49554558316253a4f8c9950b9e27c2a29ccb71b6219ec6d45451806a008c0af544f8d5635c2a26c3ab06b1512e20d8fce8a0b1414079544981765082a1ec02b2879511e0f483c4a5bb1c5496e54458d6235eaa21c72b075e1d72a20c1f701e550fe0ff815ea87b03ac250543b87ee12821b7c61d0e420dba114c22904361902a1cc67d283a4f6e9ed88a6a86f14b401c54358afe160c64b54338afe160c64c543188364cbaa17c3af16a150b608d8512a8571aa45a954298de20f0aa13c77f219550964488742a8471a346f5542186364c0aa0fc5cd0b364514a0ec7270d861d6a695cd2b1a61506e1dd836a858f0a9416382a298b7317c3618c5a9a571b0c69554198d821b2465454178d821b246c754158d821b246964cfb8b9a173c67d52618b024982a09c6c10d922e9aa08c5730b1231c22cdc51b0b35503e01c833b111b14b4389487b911a21eaa06c5d31a8d502e64d856b1a99502686592bf078d501e1e3914b0e8550163558c4a972b1aac5ca431f863e0b5a956c7152559500e076820ca8031afc69753ff8d5230d29fec61d0d921a9a9fdc21b0c894fe618d82d69c0b381465753f7883619129fac6910c814df6355937ca7e71aac3548d52a7df018c26253eb883a13129f4cd5127cf1ac46ad53e588524f8e1288644a7b7224c8a353d18d864bd29e5c1dd01e54f1621484c49c8b391452d856b15194eae6c286b11b254e9e122864491f7062c47d5381848a191a9bec6a91b4d4dc62be857f19494da62be857f19614d2e2bf856907b14c261228640a607091416b52fb920e1ac448552f98316250a979c6b11a614bae34b866ca5d333fc2b88c74a5cf1aac61952d58d56321295bc08d03194ad634e8646a4db15f42bf8569191149862be856914ad490e2b98a78a47f1aac3548c58a4572a3c909c6b11529482618e82d6a3e31aa43558d24a3d32e9c3648bb0a3cf36d43588da4938f271c35486ab1399271e4e386b113d1477e2be857f16c947668e891d797421aa45d151d18d621aac5d451c78206471a3e1c2df0f8546be07c91f0a2a3073c8a8519782064762459c72711654636081937c8fd3024c3f4518b80da4bea8aec0ff232d455e26f930286bf040c1af513383b248fa88ac4d9245544361749156a15b0b6c8c64e3589d238d2710c09b1c41381e0238e069c8f11747234fd588b63f5284dc1d526d1420638c934aa0ff080c95b50538cf24baa81ec0fd23cd3fc617992f28b47147c2d14fed81fa484a7ebc10721593f4e0829080913b01bc44e489b807a226a7b7c5bb1edd3d462db8f509beb07946fa420ba636082a6e4c0451b913f3e2e3918a9f5b0ebc8694fa38b764b9a43fc0f710fd3e5e19683a29f2b1d8c9864f93872a4c227c8cf571ef602f27c5c49d09360fd49364f7b8042008c7bcc2b901e2126a7b9c6550ed93dbe0d285b09eb306942d7871107513d5e06e80df057200dc24d4f5589ce0bec0794f51834a386278cc68d0e953c5619983689e271a7c95a4f07a486097a782c73b06da3bc6387866e9ddb05d49ea4eeb8e220db276bc32d07493b0e1f484429d7b0af48d64ea989ca1e823b6d2430ed939ce27381e70bdd366e18b825499e31a0c33e8d9a99c339a467886b30d623382678ce691b461adc6784e698d521ab43558ce29cbf2c2435a8d309c9316f42a04e459e0a384478281771c4938e6342867f0d12367a71ac4570ed538b67028cad0d7e32ca702c6c30d82329a446ce05111938a61d482c7216d21ee702887b1cfd381622d8e04995719dc34286831955327e65292e9193d3886038810b2135386e10882e904b5386629185ae9c2b03f426787d89c0318a401c4df7822e11ec0474861844221826fac4e30b5217ba36dc21904e51b6636c80f10db51bee361875d114e201c43383590df619626f9d161033537b616f81090dea41fa6f4c45f095a012407e84cb07d237a49ba88252252207441e84070b0213da6f4c45f095a012407e856f0aea101c93084f69b9b15bc2ba857b1a3925e602b8479011d234646889791b9715cc4bb48d18afe15b44c748b18a2211fa3ebc6190cf20dbe9f48742861723242b4857f118a23649d38564836719549b8418b861606cc0c5845b00e204d42248dbf08a6113470c8e1527963fc43eb85651c3615441b792dd133d0dbe038858f06dd1f5e0388dbf20f5180e2e381c48c031aa44684439839604143cf435181d203641c88322831706cc22d818a8417159407580e70c01062e0d9830b026a01c4229844d0aaa082c73583510872263c2c4818a8873112407580e70056006c2b28439085e180694785ee8317062c22484eb27550d460d9844d08a601c41058e6b1f5a0c2c0b98555031604d4224860106a2180c1cb88c48c0700ac00d931b27010d46038813506a22362300c1b300e20c2c0b98555026a160c300931b06a2230a300c13500e20dbe462835184060632105c30b02e606cc22c8555031604d4039835103d20dbc30086090c0a082c2b28931072e267c2c189770a821c243888603078a0eac1b88919075e2682301c8131126451c4d04601889203ac06c850d0872263c2c484eb872e267a21cc565279e17241be8f510afa160c4e0436f918a) (ReplayFast.packedGroup 6 0x540aa85c0710326057aa84c071032508a61148a20aa0353b41d1540baa125404a054a21944253baa84ccfd1a3a15dc63955079a361aa468c55018ada160c64054878ed2536aa1ec09d005e5302836c23929dd391608d90e48e7f0364a1e45339c8a540426240b1a9b6171c94f80b128621da48369463013602dca4392bd0e7e14cc038869d090554161c88192a0db188ca7145338b8e518c299809b016e534ca7740b1a53e41b4058926d29e2540e683857118f539162e384c3097e06b428980f12181304638f87250e423042058c5e920da4a7c05880350046188c0af863f0c8a0a441498e4507f2089c81a940a9c8b00dc2e3871107ea530426181ad206a391468e40b18b8e518c04d80b7016250f4a6f94eea87b03aca1e8513097d537e31282390c89521e9fd80e9056e53ba299c70d0e2214cc32281a1216d41b6a6d8769040241b4311863f0c8a0a441498192a0db536c3b48201253e171ca31809b016e02c48369487097e144c07580f129de53b49fd862507460ea431f8645079a06bc1498190a90f171ca3194df016e026ca1e94ef0c4a534c31f86910e7d41b68368532920b241448194eea53f521c94f54cfa9b62bea94fc5c5253e533a5c9c66f0cd209b436f4b7f96fe2e4c2e58b8a96ff173c2e68b7eaa03124428954ffa6b22e5a84bc5ef212d53f603880d901d653f2510c0e90571287e50f8a210af62e0250fc58d0ae6287aa7ec51109015396a7283a529f7077c0df54f98b8a151aa6fc37b29bd53de1d283a7013e53b2a7aca170aea2c6aa79c09d013e0e9aa78c58d0ae6162452b521f81ae0384106921ea9df53b401c81a1298140d681a857b0b1e320281aca5b0aee2a327c7c0df0bd53e367c690350bfa3e3a7c6c5f90bee3e32a76c339067600e2a75c09d0136070aa74c20d0381539e49e88f4a99f1714a67853ea9cb06fc0e1810d0419533e57d85250e221c342e289e1216e533ca31d463098543e609d90f903e1538e34e863ea9b30fbc24d54d38e2e0ce43128712915722ac35794d8a90f109457dcafb0d5a1abc3548afc9b47368c6bd86af1649368e3548da2968b534c3578b4495ff2bfca434add8d5e1aa456e4adb8d6a2b6aa66c5c52999538639d826f0c421a443354b2da6b22cb29cad3950eb9524e31f94930c8d537ea4592bd076606b49fd82ef07b953762e993c695ef1abc3568af6a84719d4953535581da079c8604227844e4d54a1186a91615536e38b9072a83f510c1d79394a6ab089ca11941f0d524d52a6cc6a9168d508e3578226a83f1714212946b0a7e151c26281af29b14d6635786a9165d4cde34a9336a1231a548484227966a166c1f79359044e106c5968e5f283e1ad42be8af0a83f15f46574227893e16ec1138f5896870b147c5459ba6b2166c591c5bb1eb250fc113459ba6b2536c57d8b2d0e2e171c3ab8e5f0b361d94a69459b9156166c3b448ab9b6e1ad45a1459ba84612242cd86b51646507c59d459ba84612246bd8c5f1b5617342cd872710a622ac3af8fad0756304c1998737074621841b854dba6b22cb42bf8e5ea9b31c3438890b70c892b9662f86b515c94d6659a9359084a2bea9acd35929af16dc94f5359966a4d6421294d187de127a9acd4d115f74d6435986b515f553562e6941ca9a736d435a8b40a9a3170c29f85c3287a028438685250c8a128426e84c500b64194a67821c9b471ad45914b359b461ac435a8b349b47368c35c8b3ea99f06bc2a34b2d965a1ad46c954cd829e151aa65c6bb15e1532666c86bb1659531e2b985891909516e2e6945aa98b0ebc8a154c38e7618a438954c187520e9417c82b8a1030ccc84054bf88d6119422c903aa97b174c6a254bb8aee3512a5cc3ef296f018421854b5826a432aa59c62504721902a58c7390e2552be3568bd0a4e3438c0cb9270a95b1c5419987370e254fee9fd82b8a9571abc58651e3875e478aa3ec30328f952a61fa855ca1cb171c87254a790b620aa9fdc62527f552960318432a94722ac36487270eb552261379488999f1ab466754a18afe2feaa4fc7350e2521b6436882aa93b07a4929549b864e1cbc3bd4ae18d5e2b82934c6470c8210a49345499a932526c35c8d22a9371abca4ccb050d562c22a4bd395288552567c582c5078550fe2dc947f092606947ac85af0e1a1c4485b83a50c8a0be425b842905720704a1f80292689524e38790b6a9231884a47c73b290552360918438a87f02c40e0943f038551f60f483c6a6c71c84a3e4f9184623e2e193833e9eb316ec7ac4f7b87ea4d8a57fc6ad0d5e2bfa7bcc56d0afe3512567c6af0d5a2b3a113cf791ef63e4443080a11f1606940e080f101de125c84f85af03864304113870902be0614100836d0779522e19983b30749522639d8f14a90f2d0435d8cf29ef300cc01a8f78a90b2b4435d8b6aa90709bc3375427875e509aa40d4811b0a1adc66c54818d5a1aac66b547ba8f6315aa3fc531035216baa3ec6790e8551ee35b8c28a8f31ce4334542fa85e2eb2a3bc6ab1a8946168c288aca8eb091416754738ada3522a38c18b129151be1fa8131213e1282a36c9eb0d56273aa35c5c30966137429f85250a461282a34c4dd0a25519e39c8672a8cb06840e1546389421374262545fa8be5186649858f1551517e2c4858d14b9517607783bca8b7173c69e545986f2)) (q (ReplayFast.packedGroup 6 0x1abc3558b36962f17342e78d4095ff3eb48668f8a959f17342e78a8a9443052c05b81c293df434495f83408a0b1064a6644fd89c617aa248c4fd0a090fe634f8878845306fc0e0805902bd02c605883f8843b2c8c638857514a902c60588229043a53fa114c229034a0cb485b90a30922536ca60802914421d2476b83cd0ed1124624882288e7f3044640856f14b5124694f832d034a42dc8518ed70b761c5c4f7873f236102c611481a5253e2b3c058922f159e124239fc32d0e7e1a6468f4acf95f608a40d2832d216e428ca6080290afe536c5108749168927be2dd83cd0ead26e635a8b16920b162c63d4491843a41b21d3c11b041a08fe077851084532beca6d82290e8202c419690b50ed108a6248821d045208fc5cb8d9513721a645108afa847f08a4248821d15f6106ca6d839d047e02c44f78904847f1d9411f4229892208741d38acf073a08a405889c1120b1a745104229a9b6106c34c8765292618fc04e86250c4608a44824acf95ee0e9e57f83a729b61d9456743a795fe0e9c567c0b1065a42d21d3caff0922087434c83a7159d2bfe248821d15fe106ca6d839d0ed208fe34c94930c7e191c04e81a1033a188c5cd8b5b047e2dfc1be4aff95fe08745678c5b865a316a72fc4e30939316e1c6925495eb09243214491892202c419690b515e92dee295871295eb1244a438afa94430cb468f81a104a650f45ad863f0c82105483a49f1a1ee2092248c69b09211cfe1968e5e892308742488a210b8e0e7498a873f082a08a4a7f929f044e1244510839d0b8e4c5439f8415045215f410e8acd0d5e2d82114c229065a3e5c1d481e3034208fc851926906ee00a44f8423f847e2dec83a4a2195ee4a7c57a8a210afa2ba43578c68944328842518af6982315ac2c28a8c9443128c94f8a2115e92dee9d989f0964715c42c58a78944315f435694ca93e30cb4a1e8039144203a41de8f9684a7055c129834a892308743b294db20da0e9e3b283892115087619e80b1074e08721cac39521250e9e3b294ce867301740e1421d81624a7c93c83a70b76069459185c926aa0df410e8491181a1c442d980a1067112460d28b7a874f49e424883a715f5214e36094428eb70e043a843a78eb649e459689f1253e0e7442983a693e31d6c93c8b2d253e0ccc68f8853832e214a39fc39d0b8e1cfc5ad863e8eb749e459680b10eb6124657d80b10e6618842e3839d286218fc98a84908eb727c457d929f073a0e9c0cb82271156368c2e68c11228a1d6a1d3d493043a10541d349f195f60ccca1e839d1a3e316c20d863f17362d6c4f8837c98b71cdc94f82270afa16043a8838314bd30361d492a10749214e11388ab1b461aa43578c110b9a2cf442994a28eb730343958fad18b61d6a606cc13283a30325bdc3331a3d0ce65bd8339224d4a5635f8d90874f039c07483bd074d49e634d80b0a45f50fc2e4837d0d3608762e39493083610a498a821ca3bf138c24d4e5f87520e9417c8e5e964706942dd8b230b61449e94a92790b65430644b88690cb142ee31094788673347ca49833906764cfa134c2690cdd425e1bf836c96131cec3374af595ea1aec3568b0895eb32ec3578af4a0db2b3ca424e5fa7f60ae4722c021006e10ba68fcb7b216e1902058c0b115f5304628d931295ef2bdca644c038496191a5adc6250c4653ba248c415092108765bd863f0c82105410e94ee8b37105432244918d224e14836864087f34a7c11343d18b36502a1dbc57f0b06161c52d42279cbe1aa43578b0a8163089c5bd80b10836538a058d487044e42ec2e380b129b64a7c98a83b71f4614a491785e70b66144c24a8b71074e0ed41e683d301e606fc013950a876f171ca439315044e02c494f839d07a219d43488b5b076e10541d383ab168a50cc2bf85831c5a41ac64e43b78b8e4c541ce90bb16f6191439f90b70e221c2ca7683b7218203b489343b7876a0edc079849107f12d6e5ad8b4487a32deca6d863f0c82105485b83a729da0f341e8950c96e3171c05b93c4844f02c40d2819d03420e745cd82270c8218fc20a8239213e17bc2b2439d8b8e008c05b842928c5089ea4380b1253e2e6c113839d08362d145ad857f26b250d25adcb5b0b1231e43548c7696b74d6468c459b8b02161464d45339a3e1634544439d834a02742e386450d3a0a4414682390e7e0f74a7781ad1c8a14ca113c0b1173619d4a43929f044e105420d863d0d222d6c1d9839d073e0eac2cd909716891bee39586fa96cb300c2be8bc68b372dc404e8c1125f22d943a194ef0b12223c1158bb91006095c2cd5097a86615fc2c19435193a1b04835459b864e1c941ac4227a90e0ed40588b9b033a069404e85c70c8a1a7411c873f29de14ac84b907707f2166c1138b450d5250ca84bc5c721ca12fc24880f2973706840ce81a50c4a188c84f909696f71c3c31294c096cb2d9468f8d170d9234621d3c3a5074e009419c8a2096e352ac6994b659a3e345c639868120d52d6e5ad8b65173615f45bd4b5b96e2477c2c48b5a96e32d7c2c18b7097b72f6c2c18bbcaa1b01c403982a4a8172ac4531857d150d02c605881a5253e50fc9aa85c70be2502ca86535581c24d52a86c4df092612faa1fd43f1edd540e27185f0a823062c45e40b1a53e02c4a05c41b24d9009604e802529ed49b6a05926d2822) (q (ReplayFast.packedGroup 6 0x49ec49fc37d0b92159449f527b86fa172493d85650aa2263a93dd27b11920e5c79e527ba4f61a7ca38527b80e601c493d8903071a0a8c120807300e20a9407480d91e863cf432889b71a3e0c8a93dd3bd1236564c1c9893302da0364073820d12360c9c074807113860ef439583af24f6384c78f880502f64e3aac9c07300e20a8c7a18f3d045a270c328872b136e459468f8932ab233d4c322558f8a9223444c2856913811f8610887e11c354636265918cab1b05bcac650478b92411aa8ec0bb2a3942f62df90bca99f16eca6752578b8a495a971c69725c538860f38e209c0f03ec703507f8ec641fa8dec0f9237951fe2dd947ea31305cc8c4510f80d6443a9efc06b27bd3c663998f18a24b195489281b2ab1b072caa3558b88c6010c03d52ff8fbe1e2403c800704b948d60ba918d08ae42944458015000a48d210fc09525fd015602a821eab13014c04755878c7e52cc99f558580c210baac1c11b2279496e92d8742ab032f4c3598c12aaff0bd49784cf3aafe36d43598cf2aaff1aa43568cf6aafb1734869431f815e0c7aa74c09d013653a2abdc09b0142130aabcc09d014216ca446d40b111955de384870b0265482e385856281c7109431f4025813a027c07080e324160092abac10b01791f0e07d87c2aae7191c3208623085d55c6133822aaadf199c3895239841248e2ab6c51b0a712f1e2e4861096cb2f1c5b2556b8b8a53ac0a7921eaad3189411e8640aacf04bc0e1556581ba500aab1c1c5038204ac96f556180c2057aaafc1a3027e070aaaec039034253daaadc3332a5938560248e1496f71cf45bd55598b9a49c2aabc1df1819543e97c818b0afe2522a7ad50f0ada160c60d4b31a9ea2cc2aaac14f251d151620b85250a89554e04e809f075155460a58064aa9f3fdc8048759201953a606b80e129d155260509548aa9b079c1d2554b89be17c28d5d1ab0b6140f6024903caa930fbc01c554782460592823c4d3208d0ab635282ac97b70fd424c4bc797b616245e3477f8efe0cfa7b7c0db1edd55160a68190aa87540c2d955418e5649eaa9fc55925fd54f62b2926c897f125425f53db8b7614c40d193db29e3477c2d953db8b764f6c2d7849b0346427a8b2cf8b22ca49ea0cfc19f0b5d2f1e5dc8bbd0afe2f1a81ad4f12069223639e888caa77190438786230c4a0d2c0a2c145007154e619783310071502e19a940aa32701748c9540b866e00e28cbc4df0a19370e6e18a550b1a31ca6e1c5870afe296a68ec06d1b85342e0c0919699f73fec2fe8f7c920b33ec68543d187a2502c4828d1caa6f05241a5832f007154d680f87591ff526c64e189b10b962682527c9870ad22682520ca41149d54ce4c389ff0afe270aa98c73d0a5a0cdc389552f8b8a419401c81470a8154b639e836caa5702ec98f4be5829a0d325b2cb6517c9498610186129a1733f42e98d0a959f2b3c54d85d315190876930821caa532a9c54cc5cb1531549e68d8d4b0ad63262a92c807114d548e096812f0e25548606f80ef0419547e0f085f0a88307fca20551d8b8e130a9edc5bb0b5947f605781c0986f4f6c9e343b5876a47f258dcb1b2a3a16142b58a9896373424544857918f9293e5278c3694832c6c2b68b1b0b0e2902a8ecc8b0ade2992a8dc01b005601c421a847eaa33006c0158071086a120aa8bc2032a270dfc9904c7baa2615b42c38a92988715ec5424b1b985a15ec51f448989124262575cc7b163616142b78c88950734dc564856f1ac1293e621856f149d281e50385830b0e2812503caeb0b1e281a52fca830b06161c52f4a8398ee163c5414a798b06163c53c5485805a5212a8ad5150ada161c5045515960215ec50355139a0615ec5415511aa22160c2b68c84aa2331dc2bb8d02aa1f30642bb8c2caa174a8ca854c7b9a0e2a1c2bc8c7a9637298c2b58a96961b2c3458d856f142d543638f87231ac5305638f87251829542e2e084190a06202c2a38525098a12fc0da909d0c2553fe0c588e0a9df50745d254e39f0e3f9c1e08ffea99f06942d954cb81ba036c1de54c9894a471aa60c2a525da0a7aa55c67b1b5d0f863b3820907660f82a51c5c91f59525e9898344a9270ebc1e1548781fe01f2a42c01d02be53aaa1ec5dd1f454c8e1d791852885439e39990e68bbf0ee41dd85dea1cf1d8c87350bd8ec64c8a7b7c0df0be5177ea1e80b1034a530485e802901e6124c2ef8f6ea8f3170496e54618d7223d2a1fc50709fe03ca9fdd3fb1a8a1fec8fb9460a7f715dc2bd93faa86b17142a05417955215ec6a253fb9926141455453c58ae6163454753b3875e4512700c57319fd189e3138e0084d318a4134535590821f3a938c891111e214483492710b39179e0d28fa30bce3032989c237048e00e2971c73b04de4afe313866ea5430ef418082fd0cd94a7e193872b10e9425e39e909696732ce43578da4a537453c27b5295811a120a59fc6b90d621aac59f4b418d721aac5a0527982121bb417090eea4ab161c2b68a8ca45f10142018c6aa3630ebc360949690b3035442c85d8a28b1ca428f85d325c61d7a893c5d3198142de5fa83af1ad928862dd81a5092a2884a765075a82e4a546cc506d864e365609c8340982317146084d1f87264cda608d29b0e12495a5cdc5c5243902c60588b2296b70e5c9d44b35872e1d42591cb350d52) (ReplayFast.packedGroup 6 0x54ce9b7829caa2b16bc2d984e307de0ed4a7b5505899213e2a38c06304a94f763b18878a77f1cd43a853ad8de24e5a9c7d539007205041a353858e1a16bc2d983f723bd4c2e985875ea697138c24c4b0daa2a2c3242ac5d903361efc42a48819102195a975c30305494a86832853e915321a4454527b8a5a158a1b9c37321b5488e0319548a39f1d8c3a551658e5645928d0c6550c9e4052861c72b2186434a8bec2b30161445e0ee809d0236445a892c109234100664168018a1c301a48be505583b2154caa34fc989ae4dd2796c4cb0aaa4dd209ec7b321ee04f2795c09f05ee03ca793c4d107da10fa731c5f9039e45723d4c03f0f510f4e1e987569c3307648e74dc787d2113429b840696b716dc70c4a4f8d3a274a497c7192445246e080807c91d322d435a88d691771064796472980e64baa2a6c22d0cea0a8a28ac7292186450a185c3d9065601c42a6830b0322145445d857511b223464da837c917701c40c8899f118a1d3c3b293be8a2b01c40c885730b1a2312185c8bb06161c7c195818b0a9a01c42b988d10b1a251494788c5131a06340f48f2b090611fc33a84e90e8614542ff430b865622ec18585cf0aea15a41be88d9130a2554a66841911d10c2e195854d133e0df44c6928f12ee16041cb830a917722ec48d839713fd246e4e189a091772684195857511b5153645d854d13420cac2ba814f11b522ee2a68a4f06551536195854d1176173c1be958e9177009c00d854d02be0cac1ec8977117615fc48d8b5b275922ee19580eb01ce17c41be934a8a9b0cac2a6898d06fa22ec4cf858d029e231245dc54d131a270c1be832b029e15d446c454d8a9a22ec29194d7065615cc1be89551207202c474c41f120625ba45dc523031625144058dc68a9b0cac2e7852329ae062c4a4880b1e4d0f661ec873506fa26343848e6324dd0f6619583d90b1a15fc2a687091f9223a449787fb11753f26195858d0ae6234492b88c491d30cac1ec858d0afe1cf42b285c91f92438482a88ff116e23a4a6650e1922e1fec45c505580e601c41d7939715fe2284181822d0cea0a827e4d5330ff6236a1ecc54d0e161c2407580e71f920f644cf85ef0e7a179a7e4c32b2b1e15d492b88d89e9f159448c4f418d3a3cd648e86b1124124c649883af12313cbe80086551ff1250626c8211224922c60c589448a9b153445889409e072604358897a91630cac2b9818b128a1c2407580d900e22344405895b1162062c4a2841f1e053cb645f841f0d6e2332795c4191e4f107c782c95b1e071adc4c849c38ae60caa4e0c92109e624524dec69d25f5263e4c789f6936f1ac44e949b188a2410a4c6c32b1362173c2e6898c936b236c2e788c492831534195818b12820df47898949928a173c4ab49418a9a25041c8894911b1263e279896e92bf01cc7a78f2b0caa3d1a4a4c99f0aea0caa4a0c54d133e0cac07580e70be2246c80985551e81246e4ff85cf133d23f648c85cf124d15362a688fd0e6a03ac073895523ee15944b785ef29ae107c481c6b713a523f62a6873901d6039c0c588fd129a47dc2b2895f0bde535c20f86b7138923f6384854d11fa246c481893f8b8614fa481c54d11fa062c481893e9237062c481891b127f250435989509237062c21293b692071cf407580e723ee159410585ef026a535c20f8903064e246c4ae90e126c5246e35b86b31399240e48a86b7123923f607580e70aca17bca6b88e991f647dc20f88c991fa1adc483454d8656153446480711206246c0c988e892370e444744903840223a62bf88c291930cac2c6854d8e6a0cac4c2854d1192160446c48c980e21f5e100818c8a9b01c4013801b02be0d6e1009504865724fc4e0832b131e0d6c4db89bd0cfa270c3618c37075b17242b2435b8656263c39c818b12921a5c9c293dc865701cc038835b0fae26dc1d689030316252434b832b1236058447488c886571cec1ba832a875b1f5c4db854d123624fc4e0818b12921a5c1d6927a926705bc1e2454d8fae26dc1ad854901d6039c03983270316252434b866d0d7a270c2f8854d06a624ca2a6c7d7136e062c4a48697069e0d6c2a480eb01ce17c42a98555202640b42a692a092670d6c4da854d1266510ca9290b8936b01cc4d3cfb90ab23efa474c38b0546092412089b50d7223a2400c0730e1e1c1c1b647d786b6152407580e7138617c44de864901d603a436186e10aa6155482a45eb9c6e1954729454d86b60e441bc88c902c2246a1d6c07306fe3c121adc93f138215342bd88c90a9223442bb85eb0e463cf41bf838b1236240c193835b026a4a3c3eb851f134d0d6e4648f3d0716240c1bf891b064e0e44499893f129201c470b89c11e060d040c287f710023c84401889901fe0d6c3a18081075a0f0433a87831e6a120c8818289083e3c9c4da821126c609722a6c93f13821c8c2a480eb01b201c4796818b12924e3c1bf838b1236240c19388d10a9a1f5c09a8341100222643a186751f9212123ebc93f031625244e080730b8a150493e87090e1a26d43eb89b70d2e19ba796c54901d6039c2a885f11e8117ae0398f29271e01cc796893f13821c8c2a480eb01ce0dfc1c5891b12060c9c1ae880521ba0d0409a855111a24a3c2f58f2ea71f24fc4e0927b8af6232249fc07306fa172493d8565131e24fc2a88f2ca4f7))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c0f192cf1d1603cc74782f32c9e3a42b3fc8191d1559f600a801702ca1edc12e567b905220ac85290f502ca004c12e567980e204540795677839a0b7c4325675812e0b94896519185ba0b8c74891911d1d59ce2658e98a58f0fcc963567188aa5944750566385ba042427384e51d3e3a6c04c84cb00de114cb319129225a59be0ec8e84acdb11043288ea0acd7044c9208df12cd3114c0209656accf004c12d566585323a42b31d65f1e4d59862a88e9eacaf040c03e418983123a4a6f6c8ef0226114c03884cb00de598400883ed1d36598cb2b84e52cca194474682ff01e6071c0f081df1d3e3a542fb8ded2cb9599622984cb2cbe1112b30d6612cc73a8c36b965cacc3114c2659657087e597e2aa8e84acaf23bc089845300e2132c415912921ea20f4b2f965b1d22595cb2c565fa25220f422984cb09ce3a7c2fb96592cbb3a44b2dc2951d25596608486f509f5595e2fb8e9f03c203cc16c82fb05fe3a3c74682150ca20972436c2bd061d1a2e3268e972c4a113c961886d0d15169e27185a686c70d8c7494dbd812e36f2ad9ce8f073e3a1aacbc10905d6115c7b9518f9d2e460625995b290fb0af443e487789be4602435c181010120661478e928fdb3a14972918e8daf1bb417081090dae0c3c32684cb0fda21dcacb47ed8dda0b8408486d7061e193422a886b0d721a2a36bc64d08aa0b84376810909961fc43f687f52252206442092c3088a1b5c89284fb07ce0fb42e784a31d36477c74f51159d220b8408484571ee63a3488a965584ee3a4a88ace912caa3a8422b82e109960424745804100fa1e0c3c68819108244543569124acab0b8408484571ee63a34b29c2851d25594614d8e92ac9f084c155c2bd055559361669192a2c34d9c8b092d68cbf198432f4dc3815e07121e8c3d1076f370c1db858f0b1229f2b25c5870b1a3452b24c6db054d389671281791e393bfe0bc817f03023bfa89bc0ff226d067e2dd819eac8f0fa49615645839615540b45643899617f422984faac83048c887531181ee4c42a82c4a52a0958fe081846d09f645dc03d514fa29e13e2b1ec79f27be58ee00a843eac7307ac99156378bde03840795635822e5622737c457089639bab19c021006e10caa58c521296125b60ad896c93db09bc152496d8b8a53aa479c8f312da1ab44f65631883e4a94955562f8b861094abd562d883e4872b15c5bd24f93f6e7ed8faca357028404d84c081c3039407080a1013a46aaa74c75529d158a6385870f0cd100967be81751e750076018801d00491dae33a845d0ed51d6e39b875aac4f4c5420d957a9cf7194473d51ff813e02748ff49cb8cea5242477c9cb0136027c477824505a93bc63858ef0ac4b3a2c31b8e96ac471cdc33a875aa51b0ebc727519b813e0274946489d913a466c84d562184822f927a9c5c3084a3d4c4f05501901610642929462a9ef53dc15a9500a9ef00e40d494f6a7c710ac9f1561f8c4a08f44f05483884a51ae7e7946b2a3945668ac887e8e07044c97647018e061c04a41561d8cf22afa0b3c12302cd085e1088217067d097e108825e8fdf1c943f78f8aac37208c42456198d622a3ab0bd19d1e4d58563588d1aac2733fc3588d04ac2334e4b07c6b11a5158361048610ac171ac469656098d62289ab03c08d0fad581614c83e4ac0717d428856019046206aaffd0831e4d3d7607e8f27094e3d72afecdf503852dce5bc86b116e557ee0eb9546abf3046416b558b8206562aafbc6b10d66330a9b8c4a7238d496e392925a9b13063414d818e9a4f349c9b88d88abdf160caf755f586fe0642af9cc9326e231d2af8c63515fd57be2c48d14abdb31d43418c789a2f19f455c4a299a2e16345404231945208c455d55eb8afe161c55555e98afe161c55755e78b0e2afaaf2cd250cf234b2a94c7010e0a158a6e3c04d1b8d2b3e56795291565578e7e08f4306a63ffa2d3c3f50b4e1282af0c2b50751476e01091daabbf04048b655dd95521ac455755db826a49daaecc5c3084a14fa446c88d007155fe273957eabaf0a7c150808d073155360f2954c97b714a45ed4fb385ce0b8c16d8fb2ab5f040437a95aeabab17ec0f955d380d2040416d80d4aba300dc0178029004254028b8d17122d9573e29095cd8e7a158a9e3c5cd278d43e609181cb21f14a862e292a0aaeb0144aba55cba63616f4ae4c0610a7d571e2739180a43304ac09785ae86eb0dd490c55c5813e0becac1535785d209828adc65105d2456a82cc73904d24afc01c4f7389b23dca826c5552b19412e2e185469fb74e4c99d4fd9a6ae18327e8cfd11fb2412c32a90589fa341347e8864d1fb54136328864f2099570e020807aa74706049d14e0f830205dc70755c1824e0592adfc127033556f627185a9229956ee2de8610861b0afc16d830ca8e318f4a385171a2e20c32adcc3ed09a21102adbc03d00f52bb635a86b115d956d62aa8a56ab671374a6c55b1803e00d421855af85b60c4aad6c4b30a1d56ae7dc83531ff156a683c8614ab4f20843cc55a58e6e0e049d455a38ec618528f0c10723c15686310868d0c81567e029815eab3b044c1064d9f9b0634842bf8d9e90df193c9b987e310de1a2aacdd24f088256660088017113d47d622991f4ab2f1ad435786d4ab2b0fbc8ef54a7a94e1b529fac62127e9564e035806d06b9) (ReplayFast.packedGroup 6 0x139c74f802722d23a741718e8f05ba3a441748e9501a603340658121006a007c01694ed073e3a1c84d87c1225238a474582110ee201046f882992ce259b28b4c2eb1d4605a427091909e57073c8bc4eed83ae01ac15c8783001a219417482df2ce63a32577c649110a3a62451c04110ef09d474547e3899e0bb4896426d9d1a084474c81b30fc61f7441688772cc205b41368e9d05723a3474c821103661f8c42084651d12590c37686e92cc921de26c82eb0caa05b40368447088a004443b8e9f04da114c74e487788ca3a240e7912d020a3a4414c84591d410b4617a913c857b1f8c881882d0f061104004807e855b0b9c156426d822e137c74c84651d1201c40b496511d4223bc22c80f32cb63a44082826d10ee0bfc17d8e951d1a3a3c0e683c10ca239843ef87cd03ea17d4289426d9d423a64751864d1d2201c408b816911de03cc16c88a31e5609e41368e8f05a23a2c15e8aee91473a8474c8ea30c9a13642328e891d220414746959b03963a123e9d3df087d1ee623281771d110ff63778fd68573040c083935e82d305a474c42619d523a6a0c4c44b23e505a674281691d3a132c8ea8e8d0aaa0984744818903ba077c6f88e871d2a040c451426182d23a7422984cb020e17f413087bb108213dc359964284c305dc8ea8e8d2c8a0ff4b47416982d23a443dc965b1be105a67768ea10f7237c42328e8923aa3a340e382dd020a05a422484771d323a5c32883e92b3609843f1882d2cbe110a0b4c7b91be23bb475080ef01b6144c2fa82b9235a1bac751816923aa3a3416e8e9323aa3a3407780ed051e3a2c108916904b905a60b684651d1204148ea8e8d05ba071c07780db0fbe1f340fa83c11d2a079c7428e9f0aa605a215cc0db23aa3a3416e8eed1d421ee46f880ed20f2023c9769625004200ec7458211221a09743ed87d304660aec15e82b91d1d46b68ea8e8d0f7237c47768ea110323a2c10884651d12041416e806d038e03bc06d816d1d0a46b43f88fd31d2a078c0f38e871d3e02542a9912d02d2098474c51ada3aa3a3416e87dd04ba44363288e989ddb1ee470dd6511be11ee674c87b91d2a078c743809503be3a2407f81e71d3e3a1496696951dda3a848ea8e8d038e135c2ac83ff1a3a4294748878922da386a3dcc7b91d0944168d686b51fa51ee697291d51d1a0d4c1748eed1d421ee48828e8901fe38cc90d910c9c370a3474547b98f7243d48ea8e8d06a63bb475081c727aa386c080910d9d160a347484eeda3aa3a3477680ff1d1207740ef8e851d0e3a541a992e5220a443485280070f1259d2776ceed23aa3a340e38e990ca21174acd82e91d2a5a541fe90fd01015a560ef9693ad063a22776c0c71dda3a7c26b8e989ddb475474681c703ce07847428eed1d29098606991d51d1a194426b82611d3e079c742968f86a63a52776ceed1d115a1e9728df0a3ab5a1c97291d4abbf0414080935f9d1211946f851d59d0a3a4c14195df2d1e3a7c8ea87b126be3a240ee92cd07fe3a62aefd1d50f623a641fec1c703c6079c74292cd07fa3a7a8eac7832d0e4754750828104f63a44aef8e8aa3ab59cc08091d4aceb59d403f510583ba3a148828e86accb599475056918f7620b4222568f83ce07849af8e88ad1b3b0c74b568b850a3a32b44c55908895a1e1318df0aceb117474c5673a2b63a429b3d6531d414d7e8ad80ed1d2245c66f88e9507820b7c07f96551d1645c415d82bd26be3a3a8adc27d1d253c1e08190e086bf0b9c75182db1d220d7cb3a46db88ba034c06282d900e623bc1f68f070c92418c36d8e8f1d160b6c0208e9100fa1e0c411843f1d0a1564b3a91f91d3d3c1e06289650082593a6f6c45d0ca23c1a345ce9707d21a2a437c27f050e3a4436b8ea088cb0624131c2831d2506264378e8d2ca23a84477811300e2062474b84651bda3a742708e9907d2098c747934505f63a548d18e9f1d0a135c1a9915a84c73a34b288ea11d3219444378ded1d3a062474b846511de01c413183011d2a3a141a990f10fc620b42aa8ec284c73a3410a82e309c2560c8d182629bdb59446f68ea084c7077c0ee8e851d3e3a54743855306a645a4131486f90de06260c496511d4241e474e8ded9bda3a62437d6511d423a347518e9726ce119440c886ea6cf594475086eb2cb921be745962510dd442e14b8e928f6f0b6417882f31d1a3a5410a835304c7098c3db93668feb5a0c0fa435f9d32198c75080f501be036c06e80d706be37c408b81132cf23a747448e910dea0b6c15e830f0fea2104b21435f842608b474c86631d42192407a80df0082117403e89650f061e143c58e9b06be1f4c3f98e9105b60af4119830f2c4a1bd41f78e9d0966126a1afc11d1d3a59cc08c8e89023a3a7407a80df01b61ec441180410c92025c74c845706be2214b2b8549002a1e243e6910b019e0b941738e951d463a140ba855902c63a7c1a791730be20efc2fa81f4a217442c74250fba1f601f2b3ac11d1d3a59cc74c81191d1204546f881750396025c034811d1d3a03d422b92350ab2570c74f878322722194b3a82e71d2a47ac7515685879245cab41c1751d090aae16d82aaad031564742436390460d8c8318e990c92198c222845d1d4145e62669178ac9f3a4c13b8e8a82d301c43ed87df226242940b4816506a64b347498e95013a)) (q (ReplayFast.packedGroup 6 0x1a2c83c847704c609b25edc1172ca23a84477807102d219443268e8d1d460bfc89e47f5a3aa594475087f51d320b7426584550ca2596441e91290fba47b23f6c4cb039605dc22985550fda0044b1e47ed82ee114c3f6489d89ca0bd4b3c4889873e0f723fac4650bfa3a223f6c1cb0aaa1f4a225c4cb089647020b5ce991d1a598c75195970dae05aa3dbcea309ca3a6c2738e9f08a60fb404c806f0572131c1108e8f05b659bc89691292d0210fa00bd103104606cc00b92c28dc73a140eb87ec8ccf3aa404c8e9a84c33a4c750968b1d4211047488e930cce3a24aef806d05ba0a6c1488df11d1608440c0916d0f061e2c3f291030fe6097488286491d2a47ac1558e9f1d1e199413041f5839a07d2333d5df09c2199c3db8e8f0f061b8c74682ff22391ede2328df12136116c74c46e3a206398487886491d0a0d4c334d1c31d29199e2328df102d257140c58e851d324b942aa8081233a3c9c74d8ea90c924604b464441a2163a82178c50f0b7e144a168ce991d0a15549728e8511de577c74882b91d3a05a403a82bd1d32117406380c3018a0b4474f91a500e63a34328967d2cf61102168d2e51d0a01d415e8e9908ba031c17882d12d1201cc3288e8c85e31174414882d214a1e341ff800500fd0af66f895df1d22031c17a82f105de3a8c7468e8f0c9e398474c845d25ca0af2168c16901ea0ae474e88ef2bbe3a441688ea301e63a6426e866707da3a6a333c45d258519960e792fc83eb0f040fa45a5823a0b421e6ce891be205d406380d101a60f3403985a51d1a3a4474986651d2a5a141a790fe8ccb031c06880730cc74f5474643cd8cc605a41e682f52349198e05086e28b4b05d406380d102d201cc7468e99111238cc268818b069e3a5474d808122e61e241df86650f9a4b3474387f50bea19a21e6ce891be23a441e68e8d0b4a37c433191708b4b3a246f883cd1d1a198c2d286671bea1b8e74d84d11d31199e0b492cd0cd23a1a2d2ce891be205d42638169287e14240c691eb0cce3a6422d84d10aaa295c74d8bdb0ac50f360ba80c701a2034c0b488891c663a4c1a78e9522e60efc1e685a5259a3a1c33485f50fea47ac3e6864925fd19a606884c70be239cc2a485971be6222a2d2cdcf247239cc2d287568ccb48e46fa466385fe0c047468e331d2905ae70d8ea08197032c0d08e86819b19549279599088d032e01680cb1d22009caef866502d63a8c0cb8035003e45fc33140cb82d63a8c0668e8d1d0a074404a8e9901960484013802d02d20bd4371866501e659e408c811d1be23a2474e817509963a4ca9f910f1d3e0d3c1a996851d2919960b58ea31d0a074404a8e9900d6032c26384e509ce13843d28e9b1d3e3a7441683ed0ab2114c21f4663a9da0ea2189d1eb1d3d05ae0668e8d1d0a074474c80cb0caa136418986631d22577c0b583531b7a3a52331c3131d32033474686551d0a0bbc74785550f6d0c4e74c80cd1d1a19547428121004e00b40b4831301ea0ae40798e9d09be137474f889d1d350c4e74c84d9019a3a3432a8e8503a2025403580cb0f461e9487a882d02d60c4c7488e19036637c400b8007088e058488443139d0a03347468e931d3213640e880cb012a01ac3d190f50caa0a249b98e8a82d73a6426c8e8503a2032c04a80cd1d1a195488840cd9d323a140908027005a00cc0b480cd02d603d415c95df1d3a3a44178919505a2469413984dd1d463a7c1a782811d363a84326913282d7065c066816b1d0a074404a8e9901960c4c7518e93050a0a0c7508df10c9a45d2189c0951d0a07440658197019a05ac74c812100660bfc139834f226905ae74c8027005a00cc0b484c709b2135c7518e9f05fe09cc0798337026614c42968f6e819b065c06696530cd103361898e9d032e47cc17e921b1d0a074474c8121004e00b40b4866309c2560c75080f31d12033408b87831be21ec40ba816a862709bc8ad8e91032e47cc17e921b0c923a140e880951d3201ac06584cb0cca1e8c3d28ea30fe620b43318ea108aa1bd4b4483131d3e0efc8b9521babbe1b8c74882810cd147ce8f99366a26b155489a51f3832e3a647428027005a05a433a866905fe47cc26384cb01e63a74920811d022e3a247488df122e305d48b851f3832e19d433482ff0dc6192474281d1012a3a640658e93050645d46f84669aaee58a4334870d026536f617982f91d223a3caef8dbca3ab098c74651ad873e3a3a3dcc7b91d09464648d800704b51ee63dc9686a2f3456c746509ba5ca0202714c35304b53866aef8655278659fa437c45b1ee51dce2cb84a08dc7009c016816901ea0ae407984e11d39199626c886f1be2445422b82810ee6193475042e384f63a2a0b5c55502c9033674e9241022e3a246f8817508ba0202065c0cb019a3a8c170967282630b8c0b540cd81960b640908033019a138427384e51d3a3a6474f8e9b026209cc1a784531d0a156470c82e3a14e3c9a098c0cd1d32139474d83ed09ce3a7c2708e9d0196034c0908035003e009c0168dcf0c92198c7508455088220943df94ed21360b8c0988e86819b00b416c8027019600d400f8dcf29da033436e82e38cca55ba066c03505b204840b48531026214b474284a11d0e3a6c37186491d3222742f98e9e81970b6474682eb1d461b7c74682eb1d46139474d8e9907da) (q (ReplayFast.packedGroup 6 0x3a441cf8e8f2c9e084c155403b801e001c746807d00ee3a44742801701ea098c6f88069221200ec00280430082443c74b8e8b069e032a003c2631be24b9400b80f502c63a440b583bf0f0e005c07a82631be201e40b48003000d05ae0b18e91001e3a1400b82631be201f400381d103b2072c7438e9f1d1249040b4878322063a64acb8ea322e60d3c87891ac82d3005c74281cb1d12490407a826323a637c2003c1631d223a1400b80f504c637c40348865225a442468e87830fba001c040825d08763a620b1c00f00ee01f604b80952b6501de742801702323a240e5811d1d3a03d41318df100d221943c18168801f3a1400b80f504c637c474a81d7001e3a4408c8e8902ea198cb39800f802e03d41318df100d23a1474a81d7001e44b43ee88650f8e1e0c0b18e8d06a64f548c8825f00ee01f474c416382c63a1474a81d704c637c4034801701ea003c432878302d63a5c10a803b00823a2c065c219002e037406c82631be2032c13986492a923a6c13d8e9922423a8210ace851d2a075c1318df100d2005c07a800f10ca1e0c88496831d123a4c13b825b1d1505ae1318df100860852007ce951d0a005c06c80cb012e0264001800f1d1e3a6c0b58e8b0436488c74b82150f06440c71496551d19085600b80f504c637c4066807924825a4a0b5ce95002e03d41318df102d61b8c746416b802e3a540b1816b1d1249041318df1012e3a3c742906302f2098c6f88011002e03d48b6878310462bba0b5c2631be2000c74281752451058e74a816b1d1a085413a8e970196025c747822101323a6c00b80d924463a2c006834f1d0a075c07a82631be24b940b1425b84b6005a0b1c16321fa45b213ac215001a000c1a78e8503ae005c07a82631be209d4748811d02323a74744846302ea4c1c03d4275842a026474d80971d1e00341a78e85002e098c6f8827524823a241e0915284eb005c07a82631be2118c74982750f161e343f98841050a3a8437a84f9061e128c15d8f5684eb098c0668df0842b3a140eb801701ea098c6f8806910ca1e0c3e3825f042a033474b425f9d0a075c00b82631be23a74920811d1d123a441e09136842b3a140eb82631be201a400b80f510ca1e0c06c80d70196373c274915b023e3a4c1b08365042a3a2c12dd66b1d31085610c92c682d73a1474a81d7002e03d41318df10f724f520b4c46d10d504c62b9857f1859005e00b8e98819b010c2319656802f005c06880cc802f04c4746816b1d3a05a400b82dd04c637c4aef845b0ed905a632a865104c23a8a066c16b1d3a005c0988e8d05ba098c6f895df02d23a140668649042a3a8c13084e10cea23bc22e846509ae3a7c1e686050aaa096c74a91f90be24f5c725425b86a64d5c3ef9103214a1e0c9ae8005123508561318df1002e04c474682dd2bbe21ba066ce85002e04c474682dd04c637c4aef8069042a3a8c32a84d9019a277444f911110ca001c0b08e08842b05ac74e801702623a3416e82631be2577c130865108ba448474d8ea91d1e39848818783213505ae00b81311d1a0b741318df12bbe565c22b84cb1d461db4324816b1d1e3a1410a866700d2219489690e10f361e0c3ee80070102058412d421583ae097c74a416b82623a341318df1002e0b7426595df08ae1db432495971d4605ac10a866884bf0764189421582623a3410a80970996098c6f8801705ba577c034825f225a1f7412d83531d09097e0eb8e848263005c18182631be204c417f8ea304be3a7488a8e9884bf04c417b8e8f05fe3a8c00b95df04c637c4b298ea10dd6595474587e704be1a943f88e9b2272460491d8e96826301cc0b481311d3a446474d8e9902623a74039816904ea3a7c26f88ef01e509d61318df108b6134404c81311d3a01cc00b95df04c637c413a8ea104c23a8c170966f21c201041714275802e098c6f8816911de03cc2708ea30c9a0b84b379120826301cc00b82631be205a4b298ea111de11bc07982751d321b5c75187b709ce13941398e9f1d360d3cb378e850ab204c47938005105a1e3403e42759d423a6432484c704c637c423780170dea577c0b486d71d46139c2728e9f1d36460c4159129105a1fcc41e878d2cb23f5c04085f51d1205b410683bf2b5e0c5474782bb10c1097e16d886c802f005c748407d88ae595a00bc44122f244341318df104ea01cc74282d11d1a3a6422e82b904be247c1a98e951d260a247458211008201f43c188232206005c12e8ea301a65a14b448e9e84bf09d41318df11d3211740398e8d05a20d3c12f8e8b05123a4a15cc2631be209d474c845d00e63a3416886751de20ae41a7873b06da0a24745825f84be010487d42b99d2609d415c80e902d20f241de42b984c637c40398e8d05a23a5417486e284eb45e413a8ea311de098c6f8816905d60ae407982bd1d32136423242b985d6098c6f884c705723a64232c45d0ed90ae613182d11be109d647782631be205a42d282f51d3a03cc15c846f098e13942738e991d363a7c8c18099105644a441690f50f1a25940208e8b04ea3a341318df102d2462c6f680811d2a0d3cb4183bd079e3a22136c2e12259098eb2e87f51d3a045c47784651d1201c40b48e9917b6098c75184e101e60bfc17d83011d1a3a3c74a8e610fba1fc475e967e84c73a643fa8e9d2ca23a8437588191d16) (ReplayFast.packedGroup 6 0x2dde0bb915096d703ec88d80a4889f113cb234b618e123baa0edc1db0eb24c625abcb5708b6114c2268e6a96af2d5c233845f1ce92d5e81d846d1ccd2d462de87630c192b460ac81470c4d28963b28bda8d272ea46558b970d262eac512857f16ed28965d28b87185a0ae48ec485f900e0d62349c6931b9e2892349cba917422e3c5d28b870e6a2d445ab8cab172e07ac2c5858116c22ddc8fb8b6b09e62eb456885cd211e1d4442f869320d253ba568cb5116ae0e045684ba1974a2e1c6558b9718e62ea46e78a250b022ddc2db962d1741373e5d28b8718e62ea439a8dcf275131ce5d28b870e6a32ac5cb8b610b1628945d48dcf18e61d426e7cb5116ae0e0c5684ba599562e5c2ba8a250ad22ddc2b88b611be653325a8ccab172e2d445c3857317562d445c38df11e262d825a8cba9174a2d845a88b7723ee30b25a8ccab172e15fc2c08b5086430c8410283e4974b32ac5cb85890b162d466e78baa95a32d44a178ba5285e2eb45a88fad115a476435a86b3102e0f0c5688b6b060602ec9814ba5975a32ac5cb85c90b9e17345c38b8f0a5237fc40790690c1e2e9439c85609bff32ac5cb85f9078937ce20f91d89be332ac2b88b969bdb1af461b4b358d362cd26e7cf93144937363b1874e85ef1d9c2e092b905ed1e1e34e87869b7b17048624cab975232ac6164dbb883636ce34e9380995732ac5d486b523b22b441228db31b731a744374db38ec62eac5b08db30b062dda6d9cba90d6a2b44a4191d89a7f278438695d89a3b140ca254d07aac60b5a67ec5c12c1932ae5d486b323b22dac64fc71720e131ce34d91d898e30e5c3a94ba18d622e82616c6b316d51e6e11c879a94fb0c6ca3a4a7994f236bc3648db494f31b043618dac94af36cc6dd86bf1b7100960128e4e82eb3e247a281751cb9295627085128ef31f6c3ee87910fe2381c359877891531864a0e88a911651cfe39f857714f11cfe39f857b0b0e31c239fca550ada295a10ec21d0e7e31cc53e857919f9300e08c820c8cb31b0c9e888a90cb10d760b0835c97cb3dc479481751c6d0bf617e827297b70e241a2870b0e9d2bbe8678358950f012420395a7014d05ae0b5866a945317140e24401a45e31e42008cbc92cb1acc4b7491b899648d2451c1cb03e1227e0ba8e2a90ef05f48e6486f8836191a436c6790e42437a26ac4e30ccd00ee26a803a90d700cc01b8e4524d210ca430c06123dd212e2c888491096208c3e5843f01a2031c0f8482b89ae17e42a8843f2c36164224cc4dd09312066731913b290d1ea609287a88fc30dfc3f047a18f42470c1d147f5a4be093c322437786ee436a3f3c6a919f10aae12782ab25220d2a3f0c73904de0db43dcc7110ac5005e00b8e390f721a1c3408d9c8f7338e43dc8da6854f023434b82a68f7318b471c94aa8f6f0e2c5f2479ba4be190a1fbc3f7093d1e2e35b86ab19a1198e0ab86628f0f561ca59925f267e300a3b6cf8b219a510a377c33328351b8ea9c834a8db71d5426246d79aea1a2e3588d7e8cd309041ba466787de1282331c24d001d13e66e684f90b0e163467e465d89ba12d424e45a5abd628a229ec0a109c64bba27ccdcd09f2353227ec503211913e66e685811a0d05c679f8f0f02e2395a232c5cd1a9511762e58d6288831b9437986ef1fe90ff669f85cf1acd0f363588d7486d335ac58b8d7e86cb1ac46aa4363953a1ac455143618d6642ca189c31315622a1c2b48a9686bf079427e4315862a3c040bf8e10862b05e40b98dfe86270c4c92a8a7c862715fc92142ff8876197217bc76724e50b8e04982db057e43ba168c11d210d0af69d18e2485731484aec42ab882e10ac29e953684bf0ccc12f42858832412a13ac70724d509b63578b1284c71ac45fd425fa4de097ca6742619b161ac46cc425faa9a540a12ec6b11b15096e0f385f082bb09340ae834a843300e483284130a8508562e280b7084e130a0b5c70f0e0e0da20b4c24527e9058e038952e81a712dca6840cf820a09b2065c12306a61f8203ec755038901de083921680770fac96c4017993e414c6558cb4800f001c03b8e8d002e3a5416f9672802f01dc746915b00fa0d3c03b8e8d1d0a098c6f8803b1d1205d400380d3002e03d4748811f05c20b6c7518e8f1d32098483186db0c923a6c91b918e80fb3a141318df100763a240ba8007002e03d403e8e91023e0b8416d82df1d463a3c74a8e9904c21174040839f0f0646dc743407d80ee3a340038e85002e01f4747835f10ed01f603e8e9500ee3a3474282631be200ec7448175002e03d41cf8e87114645ea03ec017023a3a7403b8e8d1d0a098c6f8803b1d1205d400380d3019e03d445180790f063bb49e440779d26001c1748e9505d63a8c00b80d922d23a7416e8e911d0a098c6f8803b1d1205d407a80771d1645b43c68841052e3a84237807d2d0a0ff474f407d800e0b7474882971d423a141318df100763a240ba801701ea01dc745916d0f06440c069834f1bda3a6203bc00705ba0a24748403b800e005c08c8e9105be3a5416d8e8f05c23a8c16e8e8d01a6098c6f88e9900761e0cb2f83628077005c08c8e911d32001c16e8e8d2cd6593a003c0071d323a1400b82630996136426b8e9d24823a8c1e68e9e801f0cb41a540078f7200ec0b487830fca3a140e88e87001e001c746807d00ee)))) (q (q (ReplayFast.packedGroup 6 0x15fc19589390ada231249cc0711271240e3798025100214d4038899f11b2064c101958e8de724ac0128801067a01cc03885650b92240c46c819303d2080c19583d90ac62d8449290cb0ffe437443188110bfe0f1c37989f6920715942e493d7067a14d4038857f0656240c49cc2030325240e03980270036057c46d8f0d1e1237b446786550ca230da400c071004e006c0b689c3100214d478e480182da153401280e701b201c4400898513fe0af418a820d0356240c4928c0d12721ee44cf490380e62d8448192aa927324ac07480e7069e0ebc1de89389003270c0388f39057a03a40738801069e0ef40388315035624ac2bd8f05271a1c2c6064f0580e2268494683af02f23cea400c0e700e20c540d58801181a1c4438585630af62462400c0e701b205b42a6820d00e62d8440092ab1016420420f857b1e093ce60b68071004e006c78ec15f0629270e03889c3057939fe35889f693871c6c0b6802501ce036410685c113863c7473f899e9e3b009447d89c30ade26124e1c0e701b205b410685c10e36270c73fd16b0ac9270e47d89778b0e15ec4bb48fb80e2056c18a472382b6150c38883468a9b24ac0128955031601cc73f836716c20eac78e8ff31e72573c4a28723138607a403980711c9204d40aa88fb078a204440990dd11260d0c2a687429e733fcc0128f1d1e7225527f9c0251cfe2554a088ff3031615ecae78944a22b15ec4a250c1829e444a78ec0711e3939fe0388e7f1e3b064c15e94109cff00944aa818b122624ac03881e91e3a504418a81352182056c47d90cb21ba204473f83c4a18350447f9c58725f13c760f4818b122600944aa807103223c7479cc2032a1d3c7609a802512aa1c94495807300e2055447d83270ff2502433a92ea9cff0ebc4ab49399272155479d494f929e160c2bb8976929f25142b68942804b4e7401246c18d82253a49cc0731cfd0096012869b127226d60c593b692731a7c01248fd9e7215547f94025925603a407380d900e601c41de8753277e0cac1be88fd127226d410681eb17ca00941a98f1c927324e47a3c0712a8939fead58f4692731d4c9df830a926b1864860492d80e6578a495c939125601c435889350d3a120c20d86b3125937b60398e4b28ce19d46f64205840a47f219cc0610671338e1d08712966f51844e949b1966e1aec671445588aa39fc4d890509c6b05541c39113233638d2889c071032138d60aa9287255e1c442a180630a82170c19891130072105c67044559c6a115473c5113865e4aba888c699083e1d2c3aa92a6966b1cd459a4b8d8e2e534ca07487f894e21fa5c0c09d27952dfe5bf8b8117193b568888edf02123b52888c0fb01fa3f927cecf9d0bfa416a6cbcd972866346a886cca9194f1aa465347d38d5232c2008d63d00221f4a75ac09301323ad24fad69102c919962fd866493b7276c35589f4a217136422251058e7a158c9eb8711111b2dec446431389f20c4a816c5530aaa40b26d2c6a91b49440e03784d92255102629b804d08113cce79d83c11e6543fe3898f9f8a623e7a87ed31d0a5650da87dc2030b8206fa7cfc52f007104ce38681329f33133c37684fa9eef3e7c7cc86551eed43c630a81e10c1935862c78577152934de8338d971ac215a469b4c438ada310a86fc4e509353d5604f8f54a1b7154c5d546658992041c33291ba9ee703dc7b950cf977a2ff421d8bea973b036c077851297032e742e98b809b1752f46c550cd8b9a172c645509d8e32480a7cdc5f90bee3e6a84dc0570869423e2948560a11b40948d08fc0a0ab2e2c2b68b7ca0a753b46064c9ba14e2eaa53cc09705b644b2531c549206a326c2ba8a6294af29e452b4e259c4a444c79347b98e161ee2825c7110a4a149c9899258a07746149e84ff5a06a2a5c644858b1a993f262a885531e8d2d0605d946296732d0459c4f5789ca4532577caef07893bb61bf92809dd74d4c6984ebd8f625632751d427219607a43fb861120d2528a6fdc1771bf53a861e2914b228d339e35986b119cd2db635486ad16d93a7e35486929d3b1aa46194e9b8172107427e4e99846a090c01c4e978a424aaa5e3c1e9178d04ce09986269d2b1ac45b64cbd99761aa465e4e938d364c22748cc0b0d56304a746ce8d1d1f2ae43558ac49d1b1ac43548ab694df29bc3588a7485cb0ba41728fae9d170f649c64e89a7e64fa2743c6a9190d3a16a278d7a82a713d42788ccc8287050c0a98038975b07245d648a98cee22a2739c4d72d111fb608387ec9cdf05dcb224e6b820e590a22ac4551cdd398638c94b08e031a5c380430d81f60c3271cc0972ba538ce0f092149c57133c8924aeb80662baa714c96d2ad51f0e0e987c29c4b13449e04a55823a295267ec76719f9062626581889c370e5c848489d8142227270cc11d241d38461c596209c1303dcadb4dff8e724afa6f9c4e522fd37c60b990549bcf15447e44dcf8a42572a02ac07100a932ae0919188866f0cdc1b64a2181422882646c4cf24f12bae00f93da897f16e425f473f8e7e2baa19ac335298516ae2d5946e98e731fc64885cf191930b66f3954697b75924152435f8b520d7a5d6c0f903e12eae0e895c0830f061cb1a4ba98f6a1f74b3392268f4701ac0eb87a2974b01741f784b708612e8626e95ac972f078c9674b8f8b5242725c3c2fb24a1) (ReplayFast.packedGroup 6 0x257a012c729080a009427588b6804b0e0401244eb91921ca420280e90c9203ac37080250dee0e3427546f786a2039c06c80731eee08349ee86f711ba3cc432a8f6491bb03a407383bd00e205e42aa89311cc91bde03980711cf205e437b44eb81d2039c1de864901d61b84495867713f6242c4908727064e0ebc577864f09d52326394840501d2192407586e100e601c49de88b702ee1bdc0c08e1d0ca2383245bc0e901ce0ef432480eb0dc20d4449588d711b622e433b86c3075e40e2202c6c1080a14e2422ce8b06151ca636084050a721a7c4da86c1880a1b0434e869b12a91b0620280eb01b201c43608483090a107c20d85110e52259420286c100e2120c20f841b090a036407585110e5201c42428483083603640758511239e1cdc38393dd1256107c1a8802501d201cc1c6930906460a841168845119215bc46d88b9122a22da464c0d901d20c8c324898711ba23f2422c9011342245448c472986a227dc46b898127ba15bc4cd46c1880a062c49580e901ce25549de895712260ef41d7895112ae192407580e900e61b043708601a0723f34275c65120611016275872928aa180434e84eb0e5219f432480eb01d2275c37094390d8610142e4856513211806275872900e2120c30088451192146620c85189193161c4bd484589d61ca430080710906106c35a88450d66238a422c0710906107c98493d712ed18061a886008e530d440c5807111ae25444e6869d0906107c2c3898089d718b44e34351804a0dfc1a84405986e15442a98f5a86a30d440c5945512a10e3e8168f4a86a30d441168405071e00941c58397108a13ac4bd898511fe260434187ee89d70e3c2028351108a00941488397071608b40388483083213ac39486bd12564bec3b689fb0d62275a275c539119213ac358867d0fde241a464c9df117f1ac44e24845804a0e2c148822d048a21140389330908b24ac47f88dd23c6261a379c67d138914e64db89f686a300941cb840506a227dc4c2814f0b8a49f44db43518a7210141c7892b01d60364038872506a222fc379814f0a0a06340f482030a22121433a94068de71c9447f89810de61d0c341867d12f605a44be46f3925601c4448889921ba205c86583c7026a47721a8c02506a20e2c49584050a7221141c7872500e601c415086750d3a1d0c44c8817078e07a446485050de5232639280d9003602f446483270d721fe44bd813514512116472814f0a0a171493e88e30d6e23aa29cc40500e214e446e814f0ff606347268203065621142b994e6908b101429c88dd0b8a053c93e87411089237671e88e4908b211401283971cfd2116012839713a514e6181843700e601c4150869d09d61466358884489d7273435b8968880b0e3c495807300e2101418184eb0e4a146445f82a10cea1a5c3a18891111e43748348538908b1acc4ae453980e215fc1958203031a04d4865890b1212183c4884519804a0e2c116853912561014485830911ba091428c4539925613ac20283030a6a0e3c7c587ef0fee19d42bf856d20d20cac4818e4d0aca17247d689fb061223e2275c025072e101445f84eb0606009449e88f50d3a0a444e986b7086e25ba275c405004a0e5c181807313ee24f447a95d7048a26da245c3d906164e942b24405804a0e2c245838f080a13aa28cc6b1120d13ae01283970a6a563a202c025072e01c4101818d026a13ac2b6890f13c6432c34b87ff090a2114281840489d701c40c68135004a0e5c2758503090a0a5c2b6864913ee23f44ff44eb89d615b448744eba1961ffc42284058a3201c42b6853912de0fec2028a4f0905122e24584eb123e0e3c49585650b924e5c4ff44eb89d6009248ac6c30ed9122e1c7848b13361aa44ca448b8e4a24ac07580e900e601c42b293d70b9224542ee8203031a04d40a689170e8619d424284831c96140c2f686e1124a19f47e88969135a122c4f4492592564e5c4f249179122223c86e906921963eb448849158afe0caa481c07300e212141508503048a5462061c0c300f522fe1c58024871f009448188bf0b923d3c48a838e917f0e3c45f8919123e249448ac921122e140c48a491780e211fc2b689170832245248fc397004923f607580e90d861b8447e48bf804a249c48193d71bda247ca1c8920871f0e3c038818d117e053c48b48bf917e15a41954903872e249245fc38f065601c448c8f4f0b9206341be8925117615fc48b48bb82aa3a2a1c7c32b004a06141c789191e9e082c2e4891706fa15fc492438f804a0cac2a48573124a0e3c185480191ca1bce35c897a8a9b090414e40258a9a01c44008903004a1bcc23f850311ae1acc45f46f39002240c2a686f31176230a012c8010de6240c46180250416056c745402592060cac4008025133e2362481c90312720cac37990c11b9624e4860832b12061bcc2a6807300e21594a8491130b9207a409a814d11fe0f642b18b61122e1c9419390cb0ff21ffc33a8863090a13a42ff49158d662452481c6f3004a43044c246f3804a240c379890f10023d1c46c4903900224ac0398f05120524c649889a09e0b15fc49c832a933f15cc46246f39002009449586f3026a267a4e1c1cf03e1267e039911311b2240e2b688c50aca4f5c2e488db1bda233c4cf88a107560ebc481499f8cfa235a481c36711711bce40086f31206)) (q (ReplayFast.packedGroup 6 0xf6400d869b0055019e00d837d0b921594014402b80364d0c0124027804a006c1c9801b004e03640158f95116100ae0c5801b06fa172419580d9004e251439a85670a52251c2e68956804f009c03388fb0a9200ac00d80e711a20caa073c02500361d94013853900cd009e2a4802506160824013406780ce036600d8f130049019e00d80670316316c9db40678056062c79c88bc8057009400d8765127200ac020c3d90e9d00ae00d893906fa0cac0128f930eca424c4c680410056173c4eb86b7277225ca020c01b06fa0cac0388e3f0d3218f45ab89488057009400d8f930eca24e41be898d13221adc9dc895a8053006c01283890615009e012801b0eca43ac3a9401b8082006c014802b01b210d42e3802506b6009c033815f070a4ebc07380710de60f6c15e40d9804a006c1ad8029004e019c0af838507c601cc03882490d3a0a8a033c02501ce0c6c06c801b00ce02f491c80b080cf03ac033802501ce171c1eb40eb81d60094073831b06b64e8447440eb804a0824073806700820f8c075807102f61a7420d9301090905ee01280e7008200a4015801b086a171c1ed40678e2e271a020c02907c60094073835b077e01cc03880270036082c1c2829707aa0f241bc828902be12041b994fd0b8e191c3018351096a0f5c033817b06a6377c6e08de30082227a0bdc02501ce082c1ea83c900360d6c0148027070a057c1f18071052e12041b994fd0c0612d42e383d700ce0efc6f08dd31c5e3712033c07300e2019c6ee8dd51ba2376c6df8dd90132134407f803f02f6073488482e91bad0dce1f1807101ce082c14b848100360d6c0148027004a0e140af831b01b2140c245420b87c6039c038820b21460a34241435181ce009418d83508417006c1ad8029004e057c0738025063601c418a88e880530f8c01280710e321714014921d04161c8c185847f20f633f2105c02907c6039c0388297090500a62e28719004a039c1eb83e30832107c2e280e7004a0c6c0398071003600a41058255054611d446788448417039c012831b0036036405e85c501d601cc038815b06e60d341a381c524720a3477883cf06564c0427581711382263c073828d00e6082caf144eb86b62364275892d11711bce1ad80e7004a0c6c474454d85d63dca275c35b004a235c1c2807300e219d434182a304922332202c3e9080d0f8e073802503160c6c4a886b511c10d6e012807106b5082e12483e304161bcc1f1c6790d06277a105c2491399039e073820b004a01cc03883910549082e07383e30a9a082c20280d9061654a4038848301d6144425c88e2880b009406c80270036140c202815f1206122e05e9238880b1c642de88e287c7039c2a6820b00e601c41528955117e1c644628e8b20f61592073c02500e20d6c33a854d041613ac3be84750916009407580e70ece082467e83e30b920eac45084050e52535c2f94405804a33f42e48e97080a236a3bec4eb004a082c3be88bf0e321714701477d804a03ac06c88b70a2513ae27589548a9b082c2a68025070a1d9c1f2871b20f9153645a8025070a082c2a6937f08ea1c8a2a6c071004a0e14039829d0492153459b832b00e200941c28073053a092445d420b84161df40128385118514e62de931684171df429c820b004a01c419584850d3a200471a858d270d200634e8025070a1534195857f100122ee2bf8f02916b00940398071070a0a923bec20b0efa01c44de84848efb082c3be802500e622d41d99458916b22d403980711e820a841228f34916b009445a837911be1ad449048b580e601c400d8029054a0a7434e82548efb14e41058071090a1a74038847f0e4a22ec44890dd064e23ac20c88b50efa10da45ac327004a01cc038801b0052095414e839111ba3e444728587116923aea8d85c50e32238e0129349091523764bd8d95119922ee03887430cea121229cc539041601cc038869d09020a8420d824512de1aec47a420b9176082c2de8025119f1d9c86248c5919e163c2bb88c4919f445445e420b804a0cac105895507221634a08420b917601cc038820b119e148446e83d90ace0a9414e802b003600a42e2854328e218f421880bb2bfa54aa46ec34d0a9a0924074c18b01d1233e10588bb00e200ac00d911306160c541a68347117a1c441248b570a82170c218420b92aa22ec467818b04160cac2c688bc919f22ec0ad830a9177255445d894e918722dc01248bb92aa22fc01288b712aa0cac45d857f128522ee4aa88bf1176230c0388b5710f646e4464c7b90689230e45f802500e2009c00d815f0402064a45fc02525f20e442c39410917701c40c8807300e20c5445e82a5053a46e45ab48b78ece44ba105c8bb041510162c38981130e50e4202897c8a9b0094039807106361532394c977118a15b446146f78b6e4a2a360ce2302f23c6a348d1cf0e12392228cc4cb087d13ae34e853886a3247435c88de81d3252c35c94fe804b062c01280e906a213ac9dd818b004a03a427583510d2e22fa275c9510d2e277a202c56527ae17246f643518d221a744a640e986a203a4039866d01d61b7a1a8c02513be01c40c5894d09060d44467840512fa161c2c0856f13c60cac9ee8992880b062c4a6841f0a31009620286c10c920d4449580eb01d2039c3708025119a275c4e693bd123a0ef41d7903b02ee) (q (ReplayFast.packedGroup 6 0xee61dc83bb01e50dee24f841d0172518a0a1c5c306e2150429f841302850dc62e185250616050c213854686d717c40f285b2866b17141bd430f86660daa137d5c90a8109ae3f8830e832b079c079416b8e8206540b5826f002e0cd433c86830e820dc433c868304d6579a19ac26f032a05ac3a080170cf21a0c3a0833506e334b48fb88f4866b1a0c33c857f1b1d09be495816b82d60f840ca868304de19e46ab83350af62afa19ac1950d0609bc33c8c5d1aae1d0400b816b066a34b41b88d771b62174c37787090d6e243a1b8d2a311e90cd613781950d0619e4195c56d1aad09be137837905ee05aa137c26f0e7605ac0ca86830d0e23bc19a8c87122e2a542c38d05124223f435e868318821a1c643950d11de358c1b8832b075607a4472d1850eb90cd6472816b032a1a0c3438335126315ec530433584de1cec34188ef25c6310c2bd833511fa293455186bd12625374565493191de22b440b8371293a0cae1b883b907760cac3098f6f06b524b6a4e939091cb05ac33a891711ca0654343856d2bd923d635b8cec82d7065433c868302d6363c2b98d5682d70654341868702d623d248acd050b0e2a5247ec5c504de1cec47786750cd60dee38688cd0a8105ae0b581950d060d861b08d4b0af62aba1b0c58d0ae62a5219bc6ab1ab505ae0ca868306f61d041bf8675011a27b4137816b0546480439d833711de4b8c46890851a6e053c514426b86fe02340c981fd06c209acaad436191de19d419590c8832b065448a8741125a005c1b095171572161c69291f719c10d86496867d122a06543a0801711fa2ad42c38360925b0654495c67527ae523a47ec7e12a2e005a377c08d06fe23bc33a86ef11fa09ac133832b24c6108420789258616050c72448fd854a3c5418183ab07864e4c871416b8e760bcc17a816a832b23f43a08017122a24ac6a98915124a080c1bf808d032a053c2b68d24925719f46a7867d125a080c1bf808d032a053c495492d8af62ad2495c56d1a41248619a840f29ad23f647e8d53124224962bd8ab8924323f46a98915122e15dc651491f8d52348a47ec91507c224543448921124a1d0447e891512421a24492891f125615eca8595f6925715ec67f491f84de1a2439d88ef14fe2af452e8a8f148e1c7c9718335153a174c1b883ab0ebe22b440b9428866b1c64291891f066a249e0ac8602924b19d448b88e518e924862c3892086e30ccc1b84921924215b454749218d12245448b856d1905245e1bf820304de23bc33a808d032a052c09f86271611245633a89151b0e19f46c1826f1242523c48b870f1a2a425c2c38aa8924324546c38f791a2a4fec3598cd6923f1c6429183350a86108420c840f15d600e248ac915123e163455c491f922a15fc2b98d250ff6354a48bc5c511de19d448b437b84de1cec1bd891f0e1e0db248fc675291d24763548d50922b245433e837f123a247a1b0cd2123ee0d8248ec91506fe23bc33a857f0b1a15cc53f8a8f0b8a245e48b948e922b19f448a891d123f163455a491d8cfa1d042b98d9f0ff6353a48cc6eb0785245e4669276922b09bc39d939892270ecc1bc948892231aa4678490f901642ca485cd870d6a2caa484c39105ed0c761c8831c8317171c0c54907a1961a4a0b7c16f21f1157e290855e920716fc30a490198e617342e98c8091ff02ec2e381c08a2b058428a48d782c2174c861466392da235a18ec76726490bde104924505ee33f218bc30b0a81086618b831d01e5003e2e280bb03860684a758663001e08ec10c48fd994a29742bd8c8291f73e2c865822d026a23aa47cc57b18c523d664c8573190d2396472925691d74aeca3e843691d3045404748d78b8a056c46b854091cb1c34a4748e383c653ea00dc01b1ea9238600d8b8091bf006c88248dd803643fa099c01b0265223600d888c91b7006c87e48d980362e3246bc01b2095234600d8e988287006c0a148cf8036414a466c01b15a1231600d8b9685ef006c17b42ab80360aaa371c01b0dc51fd600d87f48a7b006c29e486b803621aa313c01b0c4d230e00d9118917f006c91142198036086245ec01b29ed22ee00d925e9173006cb1b48b78036503a45ac01b254122c600d9058913f006cae2484580365452413c01b271d200600d957e8f0f006c3c3479b803655723bec01b28811ca600d953a8de7006caa443b580360ed2301c01b2a5d159e00d95388a73006ca1f45098036502a275c01b1441124600d84908917006ca764483803649a221ac01b267d0f8e00d934487b3006c41343d780364bc21eac01b259d0f2600d8ff086fb006c92542078036081a1b9c01b23450d6e00d91f886a3006c8fd40f3803603ca195c01b0a1100e600d80388617006c832420b8d561ac4657418b803602ec95d8fcf2a3a445c0e1417b829a4aea0a2c22d27f103ae07586b10d722bca075caed194503a605d82d481cf1ac406ccca30d523282039c59918fd01c600d949680cf298c7fa404180361e6a015c2b50b8e02ec01583f107ea130a015c01b2aba00e41cf95668053006c7ac926f056a3e7a013c413127d009600d81570289006e012947900350096012801b0eca0df42e485650052010400d837d0b9200ac2b28029004e00943b283450e164c9a015c01b004e0094512802b004e0094039807100ce0a7418d80e88057) (ReplayFast.packedGroup 6 0x3a44358824691bf237c2c385831475237e51f858f183113f62c785771525103620684fc816702cc9044827804602e403094628d07160c2c78a888cfb1d044a2438b8b06163c54240718716159c038441d8616392219bc3d907450caea9292a8848f1aa460440e3848e0cac07183370a0a33821f0d3c5282d0cde1f0824706560cdc341841d27f61634746441d865633821f0c67501c6091c19589ca848f0cac41383e1066e1a0c12380e30cfa1d046cf841d19c1209e19583370d06247c413832b066e1a0c071856d1222247433a8739219214049eb8b92904f0cac19b86830d52177674685871a450cae19b867d01c619d4195943127b2091457d432b865636ec46f44d594ce15ec65c4337866e256c07184d519c214141f0841d136e15fcaf244d581c6256c49e833709aa36ec113857f26b2364a26ac0e3127a236a038c827006601c219bc16b066e27a4748433781c6256c33a8337138e277c281926324c2177426a952b1645277e67089c792b60cdc33a80e3137a2bec9eb93088a9f1ab4615433781c6256c1018337029e4ada19bc9e9138e05ac60a89df066e34c461a8d0516f2349469c861b064e153a19bc9a10ada0cda4dec503137927a64ad80e311de279409f878693cb080c95b49df9212256a4e3c0e312b6053499e434984920cbc1c5834902821e1a4adc9df13ca256c1b093d3136e16344e349e592b6038c33a89df1395278e0d28c0c93bf038c4ad85c5083e508a4adc95b0dfe256c2c38e8e93af0e1417b495b92aa038c33a894f12ba161c4ad4331a3d21a4a197c70f065e0cc421a8af493a70584aa049cd859a4b024e5cce10a06106423e49c7ac3a2ae24e2d09d19c127065f1858714711bfe8f88d308a9f0ebc2a785530a961bfa2a7d30b0a9e430a48acc43122926f620d926291b725742bf88da936f361c33c8d8e936b2fb42bd8a32935b2fc42bd8a38863b0c6c18e48db99b61ab46c9441d8e7223bc33a929504d2107446d49a19a4a15b46a9499f883e36ca4cdccc90d5a356a4cacabd14660ebc52343e1a0ce1a0c1f048f5a8b623d24c9ced71f2e06748be80f2922f15fc2b98d028e4719e454743e19ef20f821fec3fd0b9a503211bc385046d1a0669485871579091eb258916846f056c39183470842103c2b3415782ae091c11b8680932314ac2b1497b980a15fc5f34157868a0d340ab85668d0300942b383468c83079c2b241db89b6076a153c391054d0dfe39486410e1e094a071c0e30cea25ec3409457132609141bf86468d03038c34086890d0e36744bd8675132209143238425065525ee07186751326266ca2b897b048a2654181831b133e19f46578c21196e5064a0f499f81c644324cdc0e30d121a042c18d2c932b10dc16b80b52ae5264e4ab89918d02038c46f497b82d62f0433e8bc481c7038c0b4897a931f1ab45db497b92f6515a4c6c98d15d21ab4578498d8d5e1aec634497b92f61a1c34480e30aee163c0b48d530ff62ae246cc6210e7214846e78e97082e2362071cafb0cea25ec591862101c51ede12487b685434dbc150476b8ed6391c73384611ce925ee4bd8169130b26141134987875e4aa24c2c58312af255c35486b515e126063fb8803217125ee4c094570d1225ea4c0c68728ad1b5635586d492fb1b3442c497b8b0634924b9c58f0b0629fa4b4c6270cd5259620b860292bb32f43598eea929700e445d8b7a92932db434948df92ca2522296c5a50cfa25521bfc42506561a0433e8968865725746758daa849714b4ae6416b865605ac125867d1296092c344867d065605ac33a88df02d6092c344867d06fe329a4a5c41f1b66272c4b248df884a52443598c6686ff19d46f5424b849605ac195837f129619d40b6963106c1092e195816b0496109446f868112d1092e125894b865605ac4bd88df0d02252c657496992e632ba4a5c32b02d60ae44b948df86fe25a42c78ca886ff0cac0b588ef0cea237c1bf841f12962a542b98aaf2556191c29289778a4e25424a5c41f25290dfe4b488df12ee25a436c832b02d623bc1bf897d0d0232bc6438cb70d92092c21584170ae6405c64c86511f86099c492424b92fa1a04643832b02d623bc4a5824b04720c2c2b992ab193125f64b4832b02d636ac4be842519d525f64b4816b129609144a4497b8b8a58b24bbcabf0d0229824b7c6af15a50cae19589690cfa25744b7867d02d636ec4b2496f8cfa1a24653432b865605b446f857b122912062e09348865725a446f816b0cea25bc1958d2d0d0231e42408eea865705ac33a832b0d0215b46438d5b269a12066dd841b0a061204046895e92e71ab4635496f91be419a4b4c9cb02d5259635486b51675257e56286af1429257635486b319d1256e53a86ad15892556af48d1b0b1a2a1246fc16b0e2e23bc4aa824b0472237a4abccaf0d5e2bca4aac16b0cea4f5c3204951849608e401c494f8836140c23e494d825e55824a5c6750c8d25266d586af1679251e06e80f10a2125162c48d96928715fc2b68cc08c7f22ec31f493d883e5332098c131187615b46174939884a4a94aec492d882a18fa241c647082a120a495c5cb1b2124864968faa922f2aa42bf8a7e921f103c30148fd8d6e29c22dac5b50ead23d66c58d648fe3531c64b473b80ba0712137c26f00711bbe210848700a6151a1f0ce011a29)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c46781491cd11a3e34788cf8d52236a347c6a90d5a336c07187250e86224486e81310d5a1aa42c48ce118d649fc09a90cb16d9187630e85678a36526a1b8c6ab0d5226820bdc20302f505260aa8148826304c40ae87b702ba04c47088b22846f1e6c467803882631c9409880e30e86223c834815d06e223644c382370d1e15b42b38b88930f23645b64985933615dc63548d98e4a04c407187431122437486581350fde08b41b88899102e057446c8d3f11f6261c4f28984930f34fc3a08db924d9236639280e30e86224486e90cb026a1fbc116837102ba23644c38afa931f34142bb8c78930f27942e08203031a071405a8d892ae5236657d80e311b225be354906691b31c943a188910fde08b486e90cb026a0c9c447880324ae53e4714842b11b10cc639280e30e86223c834833091bf1aa44b748a1820601ea28fc51f29351a3e5bc856790a641521b8cb2323b204c407187250e86224486e8899102e23ec73442abac5e587c1b895d8846f58bc21295d929be0dc20a4c2ab2666093c0a492890a8a10ac2b3413182ba48fc3db813102ba48fc0c680e329ea08dc39289e50e8604d444890dd219615b45aa4237a7fe063698785c10406495c0a781c529f210ac212818d061655d46c49568826308dc09846638f6e057211bc72502ba038c82f82372849141629194f116b508deaaa88510d56141449e8c25189630f48308c4682bb057411b8a370af6163c2c3858d17de2f0c5f08bff23ee16f45e9962d0d6e302230dc1cf220108de392815d01c608dc52587431132205c4479069158e510ca4986e7158908de2c685870b1e05740718237186631dc68c8d35075e22842e4925b03d2184c69885030d6632ea11bc23702ba1c9407185210b8a198c2a0826d8d2604d474042378b0e163c2bd815d0e4a038c3a08d03190a1d0c44890dd0cc60e6434990cb026a05cca7c831508f23d0a0aec2370d1e08dc136815d0c360ae43568a2c8c3708dc30d415d846e0574136c23704da1a3e35489c084db16342c7823704da186c15c868f0b7a58b44c7468f85721ab45e7461b8d5226b2136c58f046e09b456891f70d5652ba136c6ab136908de4c3826d046e1c9407188df0e86223c8348a030c361abc5038a1928861af4364868f1421186e11b89870c35280e13682370e821abc58648df91be261e13682370e4a038c2c389870e86223c8348a1f14061abc5154a1f8b0e287a515ca07161e510c36486bd0d1e2c1a50fc57b0d5e2c02501c23704da161ca4c49878b0e09b411b8ae084db08dc1368aa291bf08dc3578a028c371abc3558a0e84db08dc2bd858f0b1a186c13685bd11be0ae4b16898c91bf08dc2bd86af0d522c62136c26d05722bda30dc6630c351ca61c58a6086df29a42bb8a52846f1c94071836f0cc61ca43a1888f20d2237c5158a1f046e160c530898714c928ae46f8e8c943f2a244c38a8491bf1ca439280e30e86223c834836f0cc6163c2c388df046e31e44c38c7c91bf1c941b7872901c6161c3a1888f20d2198c3558d25130e34a2394c36f0e52198c46f86ab046e291a394c36f0cc6237c2c392e7046e30c21b7c72501c60dbc3a1888f20d21ca450f80e306de1ca439287431122437444c881711f628863549350943f289c4c38a2a91b30c2c3888a63056a095ca2683a28e530dbc39280e30e86223c394858720d223645be898716f123662c3872501c61d0c44c88171122437447d895c8e531c94071836f0e86223c834889121ba186c2e287290b1e520c00e8a1b143e49dc46c813521962d9ca099442943f163c2bd8c870d66318a50dc41f2c564aac0ac870d116a08f432247298b1a163c2bd872916be2ba46404729ac5a49f4a5a8a1e8c37038c2e2861b0b1e299ca2b461b8b1a1c943a1889121ba186c93b813521962e5230dc58d0af651da1b7ca2114360c9c39280e30e821ca451f8a410afe2914a1e8a4314a2146c8a3836f11222924441861b02d2291a394ca21149a1ca4a4186b3147928862c393ff0b1a163c578824513a2297420f8a2095e35014a2b950b0a9d2bb63108e6094e32aac2798a7091c73d4c4f08159028e22ea467c1a111c6233a575cfcf0de654aa4dec169048a0b3c83189bd0d3a0a7a574d5db21950cc6354833128862ec2573c6a90d5e2b9a568c6ab177d0a76831829c86ff4ccc1bf4aa38d52257a129c6a926b508de124869d266608dc12947298d56291a129c2530e51153e354854e94cf542c6704a6386160ad49bc4a5d848a249e2e286452b22537c3118926949f2c5451dc6b51aad284e50986b5158928863548c20938f1acc63449bd859e0b5c831953282bb1aac519414982921fd4322870f02b925b695189c686931a744de432f8d3a0d2211bc69d065d056e4b68236801f056c00746978d2e523a014d32d005127fe0848f9890d700bc4354945820e251248ec1071239246e07f891a8d1f1a3c85d49fb8ece36f24a6c53b129927de2dd928284eb1a6413a49ed823638ca4f4c03515d524b6311892c93bf025475a477985ba1de2065c06d0195272e1cb818e908b55e442242e381f60b8a0b1c05702c5271e2e1950090ab075442a49b7807e32aa435c02110d51ea60bf87a892b70414b3b4077839e01da4a2c4cb23e924760e795d492231cd4a5442aba6660aaa3fad3330fe922f6a7988bc848f) (ReplayFast.packedGroup 6 0xd161c283448ff352fc3fc904308a640fa3fcc45f089a41423fac6b12a4d055e0ab91bf14291f9e33b8ac88b4b169456045e78bce1acc3588ce48d9f003c5a246878d0e1b3a3ebca6f0d661adc55c46898b7e4b72343c6890d0e2ae2197c6b70d622f520adc15b1c2205340ad919b065e2c8a38dd1551ae9056e4eb815a8ce7161c26a461b8b0e2aca120c1b50985056e0ad824104922c8a305d5430b5d179e67b86b71b4d175e4aa8ac887fb0ff435a86b30d622be21fec9b10d6e1ae457e438587fa35e42e58d58868b0ff46c8415b829a056c1c283450e164ca41898385119111be6d386ab1b69055e35a86b9157105368cd846f070a05340ab92b10a56482a237cb23029a1ee485a43df94ae40921e9cf3f1ff60d4c7de43898e72189c33943879faa182c237413d824604f4aa3434d806a10ca0a6c389070a05341c3834d0c360a2c14c85d6869b1c0c2f3414d870a0bdc0a6838507120d3414583d307ca01f40c7936e87a70804381414d829a11720bac17b02e90e263eb876507121d3c8498a25051a186c3858347036e1c6c1e983de8faf0e143eb82f708b91f5e0a687d68f6f17142e3842c845708ac00d86728ed7298452984f314b51b8e55c857b1aa513be2778aaf09e229b2367cac90d0a2aea22ec45d00cd09b6285887a82f709b40bd44ef89de13d453a445da06a1172366c5bd2691054e126815309ea449a347c1791e5119f678390e101ee3b7a331c6630c9e194480b46639f7219347e1461da03a402c2568ee089d713ac71d864d1c85186e1c4876507c9179e855834c8baf0e2499a870b06891756030843289d7193c73d42c19f423b041608fae870f0e1c27590928b3754446ae8d330ad632c2282c90118e6433464e426d9c5a09b222ac76b08a913ae1498a2488df3f549f6446989be1842231d3cd1cb5118613b866e847708ec231846f08c23942231ce5b08c6402a22ec45d0b1615c454b445d956215e46a64369a03e40643528fde869743cc9f8424f884a142a126c24d049d0cc62e7901284db506465b424f9a9636642e98368849b2c5c22e83688477407472b8469200d05ee7028cb282bb1a7c3a94151a86619f463c4141a60a4a647b786128263163c2bb8a8e80e3148c28283ef0b65003e007807102ba04c40a08c13031a2f840a88adb1a3a160c5e1415180e2003cac0413180e2003c5ff815d02622fbc3fd857f17c104c600780710ae62ffa038c00f15ba0504038815d04064c3c09892bb027e052c45d93a7082a00e411e8149856a03a2038c151029201c4098800f0e8236ec5b24151801e2b72038c149001e1aac0384149801e050456e815d055604c20a0c00f048d04c6007825280e352845ee400f829201c4349800f028204c40ae815115ca1c9407187431132205c447880320d2224442883270ff204d43f7822d1ea61704101816d272206fc0cb8da31156089c28d85a1075e510caa094930ada41bc09b8099078a0b8421c4151801e2bea0a4c6630261050600780b082632c8c007c0710e4a057407181310e86224444c90dd102e05240a088fb25761a4c0f48203001e23ac92d823b049a0eac0a892bb040607fc2e380bb038653ac0d0899315d6137c2b2415182a2093c2bf93aa82a3340c2b98d188283057403881310e4a038c3a1889121ba052444c8817111e41a4428816d028243ec2fa819702a2258c4b081a519a205ec3fd8cbb19ea146c1d794431f5a41bc2eb9493078a0414170910082f701c40a8815d028204c439280e30e86224486e814921f6065c0d28cd1198e4ecc67a415182621c940718743112205740a0807121ba052487d85f51132205c447906902da1acc4f389eb1b6e06941d794431f5a524c6bd83c509b6041417085d7220105060ae807102821fec0a88cd90afe32ea0a8c0710d66364c0ae81410afe1fec4ae4149826a05344834141826201c439280e30e86223c83481410d66266c2b98d928283336467a94c5198d04c6038872502ba038c0988203028201c461486b318bd04c6038815d02621fec619857f189d04c6038872502ba038c61f8573189e080c098814182f609b495d413180e230fc2b98c4f02ba04c40c6856d186504c6a3d807182ba0cc43db8131069605240ae8071028215240b684eb0bea1aa439280e30e86226440b888f100641a444890dd02a21abc45588f115a60ebca498ea12886550436785d5291a432a0a8c7250e86226440b888f20d22c944d78d7f13560ebca498ea128863eb4367830702a10d2e0a4813106620ae403882270afe4d62198cb2300e30d2c0a4815d00e205040a4813106960ae439280e30e86226440b889121ba23ec4479069066250c42cd8b7d10a62de22cdc59b10a6160c5b3459b8b062d8a1a5c1490282057470880e30e4a1d0c44c88171122437447d91d882a3073c4be414195ce05740a485e7247e01c6999824f02a205043fa841500e1093e127834b0c361c3c2cd461b849e4ccc1a586e30e1e4f922f3c131029248fc07185e705724ffca1e87250e86223c354861d28621a3a2f3c131029248fc15c93ff0d5215fc628454f8a4224fa275c529299e13ac2f341498e4a153c07187431132205c4479069029217d40ae816d0d5a1f9c1d794431f5a214ca498ea10d9e1b344b3896b020a186a347c583184118765ac8c490c3a31720a4cafb02ba)) (q (ReplayFast.packedGroup 6 0x37ec6fe49ad956628c41d78a4492bf278c2f9438f9f920e3a22ec5f915190d360e2895f038509eeaab83a484bf007c1a64171aa4250b20a9c45d2736273422e875b043a2794143815304ce0564185825f13ca0a1c140827b02a6275c15e81b505ad054e10e928f0a1617a44eb81711e22141412681531359279622e875b050209ec21b407d8eaa01f40e181dd2b3927364e6821c93af17a42858375159e406a4e6c3fd04ce22d62e188b4936b36e407049b19ea60382118c231142d266e3aa83e4931b3ee426b8fbe930b1a6c3ad431385ee0c4a278c4e30bdd054e12684f102a525eeab4803904a2120a4bbc76521d125962dc92ac92bf077460146598e4e1962492c5bd124a0c2c20b853e92bb17040a792748e9b1cdc3b1874c92871cdc6e644bf892a12fa48bc0271a7e25dcaec452f8afa4ba2284c4150852142225fc52f097e16e4aa585ac91b7236c285490f9ef6127a47dc1ad05a50ce62e281590672150a47cc69f277d22d60138603084e05642a3460b8b6e182a3c3c8d114c5182e291860a880b580420246cd856a574230dc299052610da032c0b50486021c210815900c90db6133836c8a67243c45a443380ae10ca05bc5c7016e4fba1dbc5c7016e4faa1c6c00f028b056c0a24209922e23ea0fcc61b0a65051607181f90e321b3442285c703f21e1c448838d041210642098427262a1aac42285c703f21c6459f80bb028a070c1ed9341086e086c0d08038828b04d40a2438d908a2cfc3c38891257604d4355814581761a4c0a28670841307e4422946b167d07e64228209071a23e42e38201290a07e405d831b27f24d041168243046a1e1c44886ab0d2619c409a81c3034245f45758491076d1e1e8a387430e4a1e1a47cc845071a02ec2e381c111f20e7c18d934091f321141c680bb0b8e23e2493d4512ac2518a47cc31b27f20f741c8956289df045c872438d871a082642285c709de02ec104831d2ac64fe2277c8450c5a27ec28194570b0613ba422c62d19c11e1e602897b0b1215cc5e491f717e51b3e81786551f950a9e3e688a2853b0e44046831b059e0a9c14e4635900a437431a8f8a863f056c18f8ba30ce71acc5b4452b8e2a14aa020c021008118961a98624804f1494013427584ea44421bdc02306f5076e17681da8197012c0654645820e3caa015c09f0055010601780408c4b0ba45d44163881e058a2b3c6b319bd10be35b86b119f1107636785730b1a2a4a1c5d54d0be10c7e35b8e9484a7257c56542498c32159a070c31f01c20924129841f1c52249a129c07123fe03841248787049610ba124c0e1063e01c4124838b016109260708672828302d4aa840e181c2092403880e10282573c129438b86660074493842b082e180c31282b52ae1050610187fb2aaa053c92b94f9085628a404d8141083a099c53140e182b619141c58071108a245435980e0908b1704a4287170f0e1cee9eb95308c8b01c4a8b838a8847108c2b6895c87170e2c422461582961cea1c5c0710e7a0ccc57d838b27ae19121c5c5c1063e1c5c3a083f32442561405a8729071511a62348614908b211447c86a9130923e6663857718d1211635986ad133615dc65747f1a6fa1fc2129c9310d66094a26acd570d663312211c4d5084519ce4d881508717297c354838a8baf266c26ac6b30d52331a217d06712ba1acc4a1442392ba15b44cd436f8d521acc539431f86de0c7a1bccaf70b1226321b7c31b15f50c7e0388afb05ae0de41d983dd035a522a129c36f0b1e23e2070c4d50ce615b4534407180e2094cac0407188462bec007807101c2274449384170856180c15a8a7c81c31c9407180e10e86223c83486a90d6605a466c8cd119d2535467a40e18e4a056c071874112ba25247408587026a175cb03815080e32bec00784230b760c7c0d280e1270a191419c8071085e0fc44224435a7c62592211c9b5001d03862dd89e901c206949c286450846104421a89c1891657824dac717090126c635486b318d2162466c49ad89ea32742788cdc926335844988c869357456490349a184221de40d9461b8afe186a394c757038a080c3b4438b8e520e2c2c38c788d071a0c63e858714c916d63b385b4931f0764616495f8af6358a480c95f0d52284a11fc0db047d131624884c488df2ce4480838d131e15fc237498f967224041c6857f16091dae3b58b30930f036c7c7405b80b62732099c70f026515162de854491f751cc68c476b8ed616342b98a088ed728342bd8b128d9f35242bd8aac8cd3171c5a044ef8d622552261cf7b0985092620f92b482b70924334815a86eb13bc3b54249964609241ba815a8b37166c354898f0ada160c643446f8d6a34921c6c6b111f61ae42bf8b0a86ff1acc612432da16e31120adc15b08de0924196838d001e1b3c1bf8297086e33ca4bec177078911be0ad800f065a0e34237815b065a0e3400786b11b49259e35b8a76881b02ec206496192c206040bb8e1292c3389c0bc8f1e87530e8c1de83a303c60ea24aac6b91615242e48a8a82920f015c0474901921623ee35c86b1165d236ea3484c2865b428c124832d11b523767c381771e85236e9588b2291b303c4a2e452b8a56527a1c2c385282a34aa467c64f0c9a3f12464c023006e028446e849c90bf1cac3ae885f114d214eaf995ef1a4d0e1669c94011a69) (q (ReplayFast.packedGroup 6 0x45c7608e370852106c903448388b63ee220dc7850f22106c7e181171c6e0444760803d023a3ec407a80a52292448c15d84828a131acc0a844839f422e1c7d74429822e38dc08d81811ee1106e08e8fb105c2045c71b806902223b0401e809302363dc407a8fb909b2116ca43878310ca0ac60e58f2885031cbc1d786c32729092e12280e083471fdc8654149925a2544241413f8e661d2a014c02911fe027495d812b048a10dc241829911c6056c14b8193129500a60a48b71005209142e380bb038603a415a81a115d500a601481ff0176052498f8fcf082a171c8d5813f142e03a45b88aeb056214f4212944b040614c4a9e41498052068c0a480bb0b8e091434d89d1083505260d18029040602ec2e39627049605240c181c30c3606844bd424b8052080c2e381ff017606140e185c72c4e02ec1228dbb01d210dc46d839f052e10a4ab4879a829300a410185c72c4e068c0ff80bb0bd6092c0a4843711c60a046dd88db0a1254b493645eb8052080c2e396270176106e4bd813f28c90526a24800f0052080c2e39627034607dc0b680bb09460aec12580e9086e0a040b48935113e052472e89ab1dc505262f589ab0291092e05d85c70c7a285caaf86688347105431193a682933b6c32a8ec080531c5c0d18029006e00d4011907d15d500a60d1871720fa00a40d18b710b8e46ac7e784251a3a5124a3c848b034209ec125873e805302ec98f81a316e2171c8d58029142e052484f40298e2e49249c486070051068ea24871703461da483941a3a892548420d869b125a068a20dd52b0236106a0d1c5c72c4e14c4a24952103461282298c69b12f5068ea2495210176171c38b81a30a6251fc0e1951f13da078409687351f9e300c389863b086d252e95d88ff025602ec2e38927834a249a20dd52b2a3a106c289449186663bb2057c755015e57e46e143b789220edc5754941892254aa49acdad0d5236ba490c4b30bda2e848ed842d2b624d8494748bb84064dba44bc6a9138d0ea62a883a8911f41e40c7888d80ba026c83c84770976464c09f814f085a22ec98443a9889a379c414884d0b2909962d4934a832b137c0ca422384ca088c1d4487191be1a4a37ec6b514011b2e390893526c51a9e04b92048c2f185c14c827f0516198c7d48fc11282409230bce5d0c9a195472d82811c6d1516365848e8a7301d40c9439d8f921efc3e587b5024e2eac0cd8549064b165c2f4415182a20c3c0718cb482a3054465b42a98e2e252a0a8d457064a308438b848102a209140584151861e32d407085c709461c5c1928c21228e223c834889710d22244438871f269232640a886170c4232a40bd8caf0162195c9e3857301d2389415486a682a31c5c1878cb501c2171c9a489e102a10c961878cb5228e224486e8953064a515c37e83ab075e2f141998fab07460e940d0819d0a8a03844ab82b3056a0e7429c8aea8a8b0eac1d78bc506660e940d083a30e2e0c3c65a8953045a086c4ab815b04a2285c5b188bb111a0d0c50f81350ada151463c46fda8ae0c3c65a906b195e0c3c65a86bd077e5064a70800e864b0c3c1df8769193232d48a38899102e224486e945702b62d8c4f78a25067e0d0c37e8325026a2484aac8c8e944b0c3c65a822d29b603824f7c3bf061e003c65a439582c2431c86188070b92204ca238610861f28944c2830e86571d94515430f978a27bc181830f1842056c5b1832b072a28a4515c69b211528a62e48cb70ec632642e785cd143e323c39a908e872b32dc1d783270656290457f8257045a1a6c14f430f861e298434d839493df2f1438a89ef0eca28a457986bb20e631aa514c245178a27bc19595a102f61b6418d8fe893df056c5b18cb70e5630841d791e3272a08b4ad0817a861f28a465b8a3d193227bc86a8c21061e0eac868880f20d2450c50f8a2b0c4232a40bd92f4861f27bc1958737061d27be51e8c99065632dc5e28a4513de0ebc6108765125d27be1938cb70a2a287c4bb90e90a4230843aa8541026a27ba522cbc5196e28f464c832b18f204e42b48a1f0e6a28fc610869b2669290639583592a4a434a51fc327075e27ba51ec32b0d361d4a195c381065528ae840858118f10cae65b8bc5065628ac50f839714c21a6c1c993dd02f63084b1c8c98946f1a6c9ee4a2d8e6a158a515c32b196e2f140ad8b63072e29840b08393184255043c088ad02f6510a230c6210d1a1ccc230432b8e661a345e2874b0e66056c5b18cb70eca1d8cad08c21193208b43b68aff0d7a17242e785cd0656423c6474a2982b62d8a512c20b1945287e7438c848657056c5ae832b1912038c50f92d5190653843f78bba943f321411693f5143d0cae642832b143f1aac641432b9916347c60d87330d2a32140ad8b5d0c4253843358bbb04ae0c9c1d78c870e560cac1ac4a198d2a473a50bc251047a00e250ac1072449284e32a84d926f52846037809909a244b2473c2dd11cd28362b185650a5242ba47ace551cb2166470f471b8e3623d46aa4a0982ee05e4718454d9f6a393c7fc8ed90a9a400212ac21b02b60952503d54d0be5280e3b38c9e889712b4841844a93f7495c384875093cb132425290b093c71ec4411855909ae58ec1ff49d7808601ecac580ff1ee91c6e47a871a8dc354849b694030dc1273677f89cd02e605f470549cd9dfe) (ReplayFast.packedGroup 6 0x19f416f82db1f6a0e6c7d740d78b2e106c7de80551f7e17dc06b8f710226018c760805508963efa06bc41b1f7a01547df84cd01ea17ec0e78f2901ae176442e87cf02ee07c206bc055134d033e256929b2079018e20d8fbd00aa3efc0868f710bf6042c07a8f2917ca228c3e591390cc1015602a8fb707ae3dc4158863d08363ef407a8063022a042c7d88ec1095a40f43ca87990f9a21047158fc32b8e3ed41e085fd03e5018e0318f6700aa3edc21483d71ee20ac431e841b01ea38dc27d89d70f061e243de87cd03e217d44c385970336049c794406380aa3edc20d8fbd00c638dc27d8fed019e3b02031c0551f6e0f5c7b882b10c7a106c7de80f5022a042c7d88ec1009212b481e86c50f2a1e5c3cc87cd0fe621047158fc32b8e3ed41e082df03e60c4427685310fb10156397810f1c6e042c76083d71ee20ac420d8fbd23c21f3c420806300aa0fbc7dc8fbb094e2512031c41b1f7a1cbc1eb8f71056247843e487910bfa043c71b810b1d8204547d880f5235e029c03184a707de3eea02ac10b1d82000c385871101ae379402380451f423c2409680548e5f0f5c12a8f70821f0f5c7b8841b1f7a01d427d8f290396043a389c555123513ee5f283d7822638dc34787131f6e035c06f80dd07ae3ec406d837d1d82044c71b863d08363ef427d84a71f760fbc44d80638006035c1618fa100c6122a27dc63d1c121e143c8803d09f51c4e06f80dd01b60df476081131c6e106c7de8fed02261912362c0030e1e1c2c3888de5057e1b1236ece372b161e0c41181891f711b1e0d58f708d8b338c7d7410f8bfa043c330ce370c7a45ba214c7b9000509560bb8f2883eb521c087c7890f9a4572066c4cb1f71000e2148e3704aa3b040868f710302106c7de85fd021e3ec4034863d01ea3ee426580cd1f860b8437689ff2c7e20e4001803f10ca3c240e481af1ecd033612a8ec1085238dc0868f71030218f48b7841b1f7a095476084291c6e04347b881810bfa043c7d880cd01ea1e243e695c703ea3ed232fcde91f7109562a280d701be033406e82551ee20f5c7d884291c6e18f4330865f262119962648fba8cc310a4322c68f1c6d151620d84af1f7909562148e37007a033431e841b1f7a17f4a4381810f0a1e243c887cd175a3d9c2a28fb709f6128c25382548a8b10a471b803d0c7a521c3c28791083640f47de44299f72042c76080cd08363ef42148fb70a8a128c25395951f75151620d8fbd0996044c7b8863d128a20f441d91290f221514004843f0bb71554794454582163b0427dc0f5014d10a60898f7102163b0420d8fbd01ea12b4024894525a220ea1afc6ed02a10a967b38255ab7a3eea067c10f1f62042c71b841b1f7a3ee4265863d01ea037c06e804304aa48dc03d86490f061e3489c8841019e1bb436e8fc2819f106c7de8823031215240868f71021e3ec4265806f0c7a03d46f2950509f63eec2fa835f1ece02540e4895b019e29e47da8fc308523eba12ac10b021e0a92066c41b1f7a3efc2fb8fbf1f72033476082551ee2044c225c44b0e263eea225c1131c6e00f420d8fbd099a18f48e3841b1f7a037c25184ad08950956049806f08363ef4266863d01ea037c12a8077107213dc25184a7095a3eec225d4d91f6d095612a841b1f7a133431e844b1c6e04547d882db1f5e151441e883b22521e442ed8fbb1e4e156479445db88363ef407a80dd0bb6381c7d09251057602aa2edc4a3095a437c1f78fb68a8b18f420d8fbd01ea037c6f284f72cb2128c2538fc10cc23eea225c41b1f7a133431e80f5089620f425784f6889700f431e9139290d0956037841b1f7a133431e80f51f8609547d881191ee2112c7dd83ed094e13dc332883d10761cbc419854488973f0c12a8fb1022a38dc08c8f7100de18f420d8fbd0c8a112c7eb883d22722f94704444b84aa3ec408c8f71039e106c7de84cd0c7a03d406f86c50d8e112c7db872f107a215c27b85db09461cfe2cb914c8e5f18f48948e731e51191671b803d1ee2024c20d8fbd0c7a01dc3c1948684ab024c037841b1f7a133431e80f505c227fc41c886503b23ca2066cfb900de3efc31e841b1f7a043c0868fb11ee203347dd809904aa3f0c17086ed0c8909567dd810b1c6e106c7de8fbf0c7a1cbc12a8fb68e5f133402194c884ab3eec1f6810d1ee2073c0878fb100de106c7de84cd0c7a03d412a8faf14f244a48c3425580ba3eec087810b1c6e106c7de872f0e7e0b2c8e282548e7f38dcb348fa08e5f106c7de878310461cbc8c140cd821e3ec420d8fbd099a18f407a80cd0f061e3441188410e7e13dc4ff83e70946437c7e140cd821a3dc40e7810f1f6201bc20d8fbd099a18f407a80df1bca033427b965913fe128c7e08fc30cc23ebc53c888522521cfa330d34f21be3aa433088c8910b04347b8810b1c6e18f43d0c009290d1cfe31e841b1f7a043c7d889ff1f86042c71b88850e5f19249b640cd821a3dc40858e3708363ef431e80f5107a44a40668be50e5d03360878fb1021638dc20d8fbd01be0b847e180cd09360f9c44286490f4103360858e3708363ef425b80cd1f6d1cbe034883d107244e403b800300f51c4e71b803d08363ef4266863d26e1197e15d82c3057e3e849288fae8c7b106c30dcfbd0bd7114c7dc453180d63ca2214c39b0b4e197c9b6441b8222)))) (q (q (ReplayFast.packedGroup 6 0xa6460e8c9d192632547d883c10c621962054cfbf0aca1d040048fb702aa02a47b84155a15638dc79484670aa6287a054c0091f6e018c2fc83a91f71002603b8fb9001249b40548fbf0aa2287c22d84591c6e3f048558f710d3617e43fa8d44815300247dc8003210e3ef42298162801315247dc806302aa38dc22d8199094604bc7de84cb036e040c7b88009105a1e34054400989463ee403b80631e4e10fc7dd8009252e01ec9088ec0836f132c22d8945107a44a489c87a1087d04be03184bb09663b040978fba83333ee422d807700c6000cac283ef1f7604bc7938ec1105206d40d787cd1ee23d9c73181c91f7e47848cb8fbc82ab15247dc807700c6000c8558f711e5215940e581552b0a465c1f78fbd1f76114c8f091071e4d05560e58fb900c6128c0aa8fbd128a4d548f041558006421a03bc0771f7102a6704819880ef06dc290854900ee3ef422980a900063ca42b285630b921cf40ed8e372156014c0478f7102aa17f43f68b5f193a2ef41d883271481076e031918d0e2642947b88bab037706ac7b341b780ee3ef422980a902c7176c50f40a980ee3ef429a844901523edc7dc85db02c63b047dc80a91f6e112403b8fbd0a6a018c0c48829109a16442fe81b51ee102a60dd80a9089201dc7de853500c6106429d840f08f238dc7dc81b71d8206d47b892570bfa176c54641b78bb6018c7048789109a1e0c3d8812f0b223eec2fb8fbf04ca06da0ddc0a9089201dc7de853500c6000c2a485211f72495c5cd89791c6e4634852884d0b2217f47b881ab036f3d9c5d58f2882c7062402484ad080902a60a78163015201dc7de80631f72176c5348a8d09e62a52054c147277e01dc0b1847d083e01847e088ef1f7a018c45880a914e22afa0b1cfc111de01dc7de80630b86202c8fb841912721bbc384830b1f6e121c3a8815b1f9e1dac0b18fa10516086c7d88faf0dea0afc76081b523923dc20b1c63707c208c2054c0a91a2e2aea054c6790fcd01de03b850b029e058c0db8fbb0376535c05441bb88923edc1f585350a9248740dd8ec1009212a4203881b10463c9c7dc41b780ee067e001819e8153018c2f480a882c701dc0018163033f1374288416382c611dc71b844900ee000c7dc85351f76067c7df84df0a21067e1f680630aa220ac0978f71033306d4760416380ee142a097c45b01e904b65d58f668243116c2aa80f5ac2e382203bc14f0a6a01dc7b880f520f210642598e371f763ee4031800308b60fb441590871f7d03d62e180631f6e55ec49f94d70e121c34290812f1e5203d40908e3700a611ec31f8fc10ea23ee4337855515221c8c54b41218892128c29a8043290e1e0c3c287b1103a101c00a888b0aa617a47df40f580c658d47dc83552b6901de03b91f700c64a8c84a80a9959e3efa03bc5c300c601dc2598fbb211214ec2d68fbf03563d9c2cc8a9b14b216242b88aa5151625dc0b84077a85a137412040638c8a018c7de816d20f23edc03b8f09015209547b886051f7e03d47608fb91bce209440e84b11b8d01de0318fbd04aa3dc405486051f7e18240b690791f6e58d402981ab0a06056c7b38fb903aa23bc6f3812d104a567ca2887bf0242486424c8077033502a60318fbd02da41e47db80f51d8209547b880a91e1258d4029844908f6056c7e08fb911de0fa40d58f67025a567c0908f2903a215540b1859728fe066c4f683730f821f141df831922521fcc7d88443061a198c17d8fae82c7018c7de82551ee2058c26f90a082c73f0412a8f7102da3efc2b284f9212642441a286e10cc504b612a8f7103563d9c7db83e900de03d476080490126018c7de85331736535c10790951f7e00667948de7024e0062087c4e51f75018e03180f584aa3dc40da8f09015305cc79440778b323eea031c64504aa3dc403181e11f7e3ca405480771f6e3b040b6800300ae0a2c047815b1f4211240b985531f723c244a6804701de067c7ae86671f75018e79480a900ee3edc76082551ee205b400180f50d1e05cc71b8f0912f242ac7e0844900c63ed417983cf0779018e7dc855511de018c03580fd0126075c0878fbf10023f0c33187e32252442a087cfb901fa024c2fb810f113a3eec25395fe821f3f0c33186e903b503d612a8f71069e3ca40b98f0903563d9c7dc855522c1035e7ae8fb881533ec403b8fb702da000c054864512f2530414f8f2904aa3dc403b8fb702e63c247dc8555099601bc001816d12f23f0437a88ef02b63b046f281ab1ece07441718faf0436058ca2880d72136128c44a80aa81af06dc31d93090eae02c40ae86070aca242a055c0fd229e029a054c16d00061124a60897908da38da03bc65f1d81018e26784cd1f8620047df4055895a2a1a001c00300c63b02001c0551f7e000c7b8841b1f7a17ec266863d01ea024c2a284f7107620e441f87910f9a24740538001008e00f403b8fa11c6e0a2c7d883050155000e02a8fbf01be036c06e837d02323b047d880031e12043c3e080a90d8a3d9c0ea8125033102a6087879301b6037406f837d1d82044c71b803d01ae106c7de80f520ae21fc0548fb71f76128c8a6410f80063c2406d80dd01be0df476081131c6e18f489c817f1c11000e02a8fbf03563d9c0ea800301b6037406f837d1d82024c0898e37007a04647d8841b1f7a01547df84cd0c7a) (ReplayFast.packedGroup 6 0x15940c7853d05b2087c5c78f668153001478481250f061e143de87910336000c0ea81d31f7e3ed427183e30792031a03bc0051e1256343d9879109563722039c3ef00ae11dc6f740598392001478481251e52016471b80ff136e1ea43e08fb7033601c62cb85ec80b307a4002818f1e523c24092806320f23edc8e687a70f6241347dc404f820a467a024c0051e12049426b80630aa221542cb85ed1f6e010e6f389f1239900f603181e11e52228c7b84019ab1645dc4f240098086521a002c009000a3b04031803d1f6e00647de81b51ee206bc7b381c90bea041c0f887cb22523ee42ed8188803300f47db80051d8206bc7b380090b8237947dc844d003212d42818fbb20f63efc2d885650aa201ca00cc03d1f6e0fa403780051d8206d47b881af1ece072404a80590012000c6f280bd00920b3497b907b1f423ebc7df804f04260062024c5f500c637947d8810503e21f2c8948de700ed00f60028ec1036a3dc40d78f6703920024001803d0976012471b888d053211dc7d8850f1e52041426f812716ee3efa024cfb90bea018c07f81f10f961f3489c80491f42116cae14049a3263794b2682cb20f63ec47d7898d1c7100f67de8fb90996001476081b51ee200242fa8063020e114c0544011894612dc33284f6800b00242fa80491f6e001471b80111ee201c47de846d01ee018c704803d0f123efc3e689c280e301c47b380111ee2001471b8009013a03dc2fa806300063ee422d8e090f0a1e243c887cd03e2398c0e68fbf1f6a137c4628351018f3ebc8918fb080e3004405180090b82065c0e04011800a01247db800903563d9c794806303a200443028fbf21b61ecc3df95bf0b2e16642f68fba802300447de8e3700c61e0c2368e0880231ef496b400580923edc0048063000601c40028fbd018e3dc410181ab215625e47b384491f823ee447784cb1e5215540e88127002242a44fa82d91eba198c0878206818f00147de800900923edc03885f500c63ee422984cb01533ca4040c1cb114615540aa87c6800b3ee40248fb71e52018c00485f500e211dc8558f7111461f243c887cb0f6a1f1c0e5806b20f2053c00182f7012615540b28005235e029c15d84a32b0a0fbc7dd850f09a203c4270886506463f0c1708fb080e303f407c8fbd1ee2080c83c4049814600242fa80630006012407e80f701f603e47de8e371f623dc4029820303f618148558df705163efc28185011f823e841ec8fb911de18dc16083a9043205ac0388a0e809301247944077a0f63efa024c12b00120bdc03b882900923ee203bc0090bea018c85287cd1756228c3638f6680930fa422680490bea018c7968de7088610fc7938fbd1f7e192406884d91f7618147e18f71235e0aec70c8fb1057e3aa47d7400980c60024224807701023edc05480cd094612d476080491f723ca42aa80c7014e1e4c3c787b513c62eac7df8df51ecd031e03b8063019a02a425a8ec101023edc7dc8f290aaa031c07c93751ee220a40d590a50259033e70480f72421033603b819f01533ca40958f291f7602047db80090892018c7dc8f27104a20a43c890a517563d9c0d581af1ee23b0402480f91fdd020603b80090892018c23b8e371f723ca42aa80811f7603d47938ec1105242940d7812c810338dc7dc8f290aaa04bc0cf407791de3ca47de80a91f6e00247dc855500ee11e40ed8e3680ef3ca47dc855500123ef40548fb7019e17f47b880cd01023efc0f0807700c6000c7e08485030608340ad8f13036a06ac189894d1d823d9c98e80fd043e169416c866309ce03ca067cfbd1e520334067812b8aaa3ee2067c0cf1f7204ac0e881ba82573ef4004844900c642a40aa87831092165409588a11c6d04ae06780a91f6e002403b806308f2060c7e08a8d02b6253498e852c819f02047df80091ee2033c0958f2882ab208c3d8843f002a0592067ce371f7a3dc40408fbf01523edc0048449007a033c760403d820e018c01e8e090f0a1e243c887cd014e4b845d684a30549033e71b8fbd035e3d9c0e48d0a81033ca47de80090892018c0ec855302aa38dc04087b1019e05947b88005103105562a98fbd0bee1724004844900c63ee42b28155151a060c7b840818892018c04040cf80c61ec486d81ba8103040c3c1808081533ef4004844901523efc0db8f711e52041c26685f7019e3d9c0938b76819f06bc0678ec0836f06ec0548fbf1f7a3ca42a98063036e3ee2054cfbd001201dc031800303e63dc40f08f290152060c1068f13036a06ac1898ec11ece152481e923d175502a60f98f711f7a02a471b41f39e5200240f98e37025702340e58fbd00ee018c0ad959f025647841ce8f6683e73ef42fe810700c6562c1538788836f326c0c44155820e17ec4f187c7114502a603181b51fda3b0203fc6391f4100260048fb700ee02a40aa8e3708ce01fc105885283330c9c4c090ca80ff002405481551f6e38dc233804300c601fc3c2881d02a218b435486b308164da464b415580ee02a400181551f7a421ca9e4155a1563dc42fe80091f6e117c7948fb91e5a132c894883d142902a60048fb7000602a40aa90871f7a117c50f81638bb63ee20aac0a900123edc03180030a92421c7de86dd261a00247db80a90006421c7de845f061e4efc33a87652156014c04782931ee23e842fe8b352122)) (q (ReplayFast.packedGroup 6 0x2471b801301f204147608fb105323f0400c881b1046113c7dc401980863eec1f580051e1214dc0268409080e18dc251805b1f41004e0218fbb0132073417680091c6e0fac0028f090a6e0134031912d0f3a49343d5881f22621f1c20384a309523b0402895750576013c8e68fb100264bdc1568fae801301a423380ff21da0022008cfbf00863eec0028f090006079c00884df07aa3ebc00c8fb7009a14dc1f5803b1c6e01a423380ff00121e1489c881d080e12a4760809b06b63f0c15886a68077001478480191f6e14dc7df80431f76018c001803b1f8638841ad8ec1013a12a47f581251ecd00ee00280191f7e079c001801109be0f540f4803b06a2027404d81bc8077010c7dd8faf0d4a3edc0018fb100aa11ec1498fa1258a1fac41b9199007501567d88faf05ce010c7dd86a51f6e3f043758fb9089e1934a5340199f7e079c001801109be0f547d780431f76006471b8fb907da01547e088ef08b20d6c1a88fc326723ecc3318fb125861baca53405588ee079c00184df07aa3ebc14982991f423ec402a91411f85015610980431f76001478480030d4a42b48d98ec08033120c07f80051e1200fc7df81e70006004426f83d51f5e521c3c2879100323b04052912305823ec4053805480331e0c3f281e70006137c1ea8faf0086026c8c9835b032a0aec99c82d9055d00467df80431f760014784806300063ef400a81070bfa3b0404d835b1f86016471b803f003211b4a43963f1f6e1e0c3c686ed00ba1f944208fb1002202f497b805b05763ebc7d08213055901667de80431f7600147848fb900b23edc25280cf00e501667de80031f7e0054760809b06b63f0c2f58fb900863eec1f680711f8211e402c4073894a371a038c6e900e24b0a02cc0431f763efc7de80151d8217ac7dc83ed00ea000c04d835b1f86016414c86171f8256e43748071a25220f47354059802a3b047df8fbd0bd6000c04d835b1f860d7c7d8404986d617a2021c07f1f7e3ee42a8898d0092001478480711ece049402c8ec100c6010c7db80cd096e01cc7de85eb0bee287c42a84790b2e3f047ab86630cda2a449308d46809301fc7df80711ece0164760800300f23ef426e84b51f72580c024407f800a3c2402c8ec1014212dc7db8537009a12d47de845f094601c47b3812500c647343d787ad10421e24205958b1c6e01fc14986331f8101fe00280591d82028425b8fb71e1201c47b38125094612d47de8063239a013422f85370f5e208403f840a814356547db84e3000a3c240388f67024a018c8e687a70f7a12742cb819b03a23ca2038c0591d8202847df81ad1ee216a4271936b1f6e01c47de80a909462e3c22f80051e1214dc02683e7080e3ee4067c81f107a2512054c0a11f7e16a472f40a180e23ef402c8ec1000a3c2403185f7035a3dc40e7810703e21f2c3da80ce80f338dc081807880e3016476080711f7e12d426e81ad1ee2126c2fc80051e12018c1f383ef1f6e3ee429b844d0aa2212a038c5a90cb901660028f09008a01c47b880f901ae00547df80591ece16a42f68fb70a6e3ca40b785f51be901660388f7100b20052038c0a1000a3c2403180d11c6e03dc7dc845b1c12034c7b387a9015200540388fb681a7034471b80631f72116c7048789109a1e1440e87831046034c7df80051e1216a400a85ed212a3edc2a4853707d24dd476185930812136433c86ca81a300140688fb700e60052068cfb901a23ca40028f0901ea00548448fbe81a30014224801500e611ec7db8fc11e523ee41f480051e1214dc03780450126018c00181230aaa03d47df81e101f64dd476180d10cc6551c09e877500361ecc3dd83291f5e20744278213081221b42c940fb8a6e0114412881d0962101a07acdf1214e379a06bc0d3000a018c07c81cf0bf200540f880730f963edc89480ac81a738dc07b8079800a3c2471b803f00c601e43c187b1019f37c479440ad9bce3ee2051c0a31f420b0c7d88449015a3f0422c8fb8815b00540028f09008a018c14c850b1c6e128c07b92d281473e841618fb1002a0014784804500c6028c0568fc108ea0a642858e370946033a051cfa105863ec405182c1000a000c17782bb24720c8a056c0051e1201140538fa11f86031c7d88675002a028c05680d308ee0a8a069c2c105de0aec00280031bca142c19184b907b60712056c01500c6226c71b8477000a3c2402280030a162e847dc866309463eecadc92470159031e16182e10dd62daa055c5bd0859029e00a80a71c6e0a2c7d884770de20542053c0051e12011403180cf0d76226a02ac28d1f8100560028f09002a048c79440159f7a0014784804500c617ac00a80d31c6d00567de84af1f7a3ee4265801500aa17ac07e80051e1201140318003014e02ac3c9879922521eac420813b09ee251429a85f70ad23dc47df84450a7a031c23c8fc10dea198c17a8fb0818f031c50f40559f7a03f40028f09008a018c7dd84a7014e1e4c3d5813b0bd6001478480451f7a3eec25380fd014e1e6442084c909ee15a406b40159f7a3edc22f8fbd1f6e018c0028f09207a1e4c3d580fd0a6e473400a805481a712bc06740cda3023ef40668fbf0bee13340698fbf0a92001478480630b2e263c79440cd896e5652063d2971d8203f41f78fb90996000c02b808f0a92001403180031e52) (q (ReplayFast.packedGroup 6 0x4f9a097c62d1d1904b60ad801a825731ec3548914824b35442bd8ab6824303dc2bd8a1e821f52ec06c41038d62311a080d0751b1900b6019802d0286097a033ce9700ce142c822845f20b9019e82280f700ce41742568c6d0b1a3192033c06707a2148449f850a81ff56943ad83810d36054a07ec15b073103ee0b5874281f3038c3a140f782a203d635886b30d6a036452980291409035e69f80e081a7170492e404989ce0122008c72d0021013e0e6804e81a358bc48b40418066010200dc01b175d033e314822a819b55ec26240c5a336264a061c51b110e55b205ec6a902a102e60708cf2815b036405180a5930a054405287d281530544053c6a91965029601f8956814703640a88509176e00a435a8ad4814305ac8a3409b97fa36441d78c4c81033a7c5cc407f8e661a349c1407b88224cba03cce9f003501de1dc833680e71a7449c4071a7f21da2034c7331431018e03180691439018eb048a2300c6289a034c6b3144d018e01486fc80bb40cc7a68e651dce0484817405b9ff2116c72740598e4e4e5202ac6632119009e013826e80a30acc1db404d873e0b4a022c5e51f45010e0ad8b4a803721c400d803f8052092a01ec7170b724d24199948b257a0ecc0d481a7056a00f445e82a9082a12fa01ec25101724fe201dc717005202c4240800f0666177c7d5401ba3a22e8a00cc69323b200a446f40158402171c05d81c107220c6c444934080271aa435885dc802310f430f865680130ebc9ca40059f363e72001cfb91e5215547dc80431f760fb42688f290012005422380030c921b62001cfb900863eec1f684d10012000c3d98833091e1a8c7e1400380863eec7dc8f29001200541f684d1088e00440028f09024601bc04c806300060ffc5d595fb1f7e3d9c7da809d06b6198c7e082931f42012c009848f106a1dc4109839f1f5d004e001809d06b6010c0094015800a3c2409180431f760fb42688063000620944148833214a123c1ff8bab2bf63efc7b38fb5013a0d6c009c39f267100467948fb900863eec0028f0900c638dc01f8163009a004c79340099e52010c7dd8fb900223edc25480091d81004e414882d214a1e34061954680130014784812300863eec26880091ee2018c0d68f6703a211342aa91cd02aa1e9a008cf2900223ef42518fb900123dc400180131d82005471b847700363efc0ec8018803718148cb4019802a38dc2aa8477000a3c240218fbb09a201bc03180032a8e1eec3da882d1e4e11647e082991f62143c3f484e11f8500560218fbb00c60482009cf2900223ef425180431f763ee426880091ee2001478480631bca06b47b381d100263ec400a8e37007e040422d855500f605543c1401588ee22ec285401383720f6c83e850b074e11dc0c8401189460014784812300863eec7dc83ed00de00247b8809900c6000c25384a51d823edc98281ad1ece074400881091f620b241668faf1f42155485482130ee900460e880051e12048c7dc80091ee2010c7dd80110f661ed43df8a1103360b642cc8fbf03c20df42738fc305c20b9c7d882c91f5d00460e880051e123ee403185552a8d00260318009039e00447de81070bf607c43e580111f7a3ee422980431f760fb489480111f7a006428c4011803621240028f09001200447db85370bf2018c00a80130b21006e0088fb70012208c05640198aa20022008cf29000a3c2400480192b1a1ed43e580630036031445185f5002211240218fbb00ee3b0425d850a803700247948019000a3c2409180431f76134c0e781e90132018c3cf843901f203fc7d88ec11c6e0a6444740198ab23ee200ac5511f7100460f480051e1200240e785f90022005471b4011807e07d2004c0431f7600242688fb88013002430d8009090638dc0f4800500223edc00ac18f20f10046009800980123f0c0088fb5039a3efc0218fbb013200147848003003238dc01f80ff290e01443c2878905be0b943c887cd1f62006c00a803d03ca3b042fe8f6705923ef43d491931f6d00660048fc300223ed47df81e900863eec0028f09000600ec298801905be0b947d8801b051607947d08f67031e0494022829920f23f047db863707d621dc20488210f5d01160048fc300763ca40318fbd0bfa02047dc403b9f7e139c0f480051e12018c6f2810701f204147de8ec11f620a647e0828b031e223c83d8fa10c8e4dbc7db93010c6e0a1429b8a7e803300247e180111f6a07340218fbb01321e743c888650f8e0054760912d103e018c880804f23c217d47d88fbd14aa0a6423b8fc100323eda00ac1cd000a3c240318015237a013c0f782bb1f620efc70c400980223ed40e680431f7602640028f0900c61af4176803b1d82011407c800900a23ee403783ed2206493430b87c7009e3ec2028c06900a10026004804d890638da004c03b1d82001478480f900123edc0088fb505da1af40e680431f7602640318fb900de11643ce91011f821e442fa8293014646f201dc0091f6e3efc0018de5007611242f58fbd09be12ec026403b80223ed417681cd00863eec04c80051e1200ec71b8069007e03fc028d0ed290d00ee0048fb700223ed41768fbf000637947dc806f00763ef426f84bb08ee013683d850c807707340218fbb0132018c8e540098a620024009c44d1f7100260218fbb013200447da81cd05da) (ReplayFast.packedGroup 6 0x25c2018c8f70d6a27e200dc6b10035009e29094350a42051c9d88027067217140d395cf013a0814018819f2416554a018c52124ce17143fd8339009a00c420b85630e161ce409686a10aca137c033409d8ac61c2c1d286411819023e05d88db1f9d0136855808f02160702013c521145a009c04e8f1702b2051c3138e61013a056439c89910915009e0138f17035606bc0ac87fb2b9e02740d382bb0db2013407b811f01e623a44de8017204a3d0c7708fe71f0e402c30e901d00d6072c1708e1481e7013408f80271e2e06ac3fd81a701fa03ca08fce97004e3c5c0d581af0b8a069c28580b9268242741cf819481fb069c04e804d01ee009c11d40f794ba1a82079c6d902ea03da05cc11d11b501360138f17035605643fd81a70e32013405c86a1002e237407b88e90aca21ec83d82d081733c5c0a3809d0572105c50b80b8809b3c5c01381ab035e573c04e81a7009a4f5c16b823d0869013636c86a1002e01341ee800f07bd009e78b81af0ff6573c07e9421004e1d9c4e240278ff6573c07e8f17035e0c6c01382d280cf21eca2b40278ff6573c07e8f17035e069c18d81ab013a4fe40db828f033a0acc0138f170ff6573c07e81af034e50849fc809d028e2344148828f00ce104c136945680cf02740d395cf0ff63c5c0a380fd035e4fe446880df284209dc1488dff0db2005c14785c511b63f3c0334027828e171429080f3023e009c28541b7a2be0b5a0d3cb9b23ee107c670419f938200e2033c45502f6019c77e419587ba1da20c7c68701ed03d650480f483133f8c7fc83c11f0105be11385871201059636680b0819f1ce401080cf245a0e220b1d1e719e600a45a2413d8a8e015c18b412d876a0e92095cf210302385a07ace1d03023c92061c3930185039e35986b71815007e019801f0c5622da061c15b01ce030c74f40e782b603d407380c300c615e40c440f598221d943a780e701861c2c959812d16f1039e0618765261a056c5c440c38eca4c34073874f01ea04f4095816302ca422c34f81511a0a1a6c6a984030c320c9c38e80c31a821adc4b28cc882cb04ac0b780e70eca422c34f869b02a205942b585712c2a0c744aa41638256039c3b2908b261a43545f88be30d3e15ac0a8412b8256039c3b2908b0e9e1c24986816303133c4c0a84163a556535c2f4824d127e11240b1850b0312119c22f8e7c831341042368e6c82df04ac3b2874f0e12499c3b2908b0d3e4c3417b821c825704ac073876521161a7c34d80d902cb1d949868d530ae20bdc6c3412b8c5a1d94845869f0f6e4ab2073c6b10256039c3b2908b261a05942e4869f0d36515c3db816f05ee1c6a0b7c76521161a7c34d874f0e1216b4490834b064225e20b2c1650eca422c98687150d361acc8398cc282cb04f40b2941d114e219c423816f0d861d9484586750e9e1c7499b869f0d36515c17f843b04ae22cc37c855b2b56405c8f5901282df1d94845930d21aa1a7c34d82f70d6202b45f6857117f5059678982f70eca1d3c384930d02ca1d9484582f702de1a6c12e416f8eca422c98685710d360d920b2ca1f193a15a43588c7d0d660364aec8c6e805b00b4ad840e79e26039a0b1c29902c5039e0b2832b06aa039a0b2c76521160a6407a8765261a0f948558f0b1e1a113450f85551e01058e2a1853f2156266a09ec76521161a6c3b2930d266e422c17b869f025e04f43588d4f0ae2036209ecd570ae20542097cd830d62363a096c2f7027903d607a87650e9e1c2c09a8347266e04b45d3908b0d361ac45cf412d825604bc07a933705ee04b40b18a810ad22aaa0b1c1390aea541a0aac6b319dd04b607a87650e9e04d43849337261a04b468091e509a904b63b2874f0e1604d41a3930d266e03d45c2813902562a4207ac765261a04b407a874f026a422c38494350d36584a096c1350eca4c34096908b0d3e0bdc095821d251e055421d85e9202615e456741558bd203dc282932a81eb0bdc3b2874f0e1604d41a380f502aa1d94845930d0d362e243588b8282ab03d43b2908b261a04e434d812b245503d607a8155027204ac78980f70afa2aba0aac7650e9e1c2c09a8347027903d63b2874f0e1604d41a380f5027b15a404040f58eca422c09c812b0d3e1a6c07a86b10ae22aa2096c12f0eca4c3486a82f7025a2f5ca8385711e262ee2096c2f7025604b43b2930d21aa04e45178569146104be3b2874f0e1204d4a1a412da1aa1d943a7870b026a0d1c5a990d50eca1d3c385834721161ac434d8b4c82571d9484582012c0a064a02dc05b0a99048633b867b02a1043e095810f024204b4744895d0bad04b62bb810f025604840969457025e0aac4ab412f912e0542096d50b19c223cc50d8afa825704b42b6812b25e61aac095c12d0ada04ac1b88d22825b04ac1b893e8825704ac08781210692108a095c7410b35043e087896f0411043e090814f025604b4a408285021d04b62c48573143e0a142eb410f8fe21aac087412b8242495ca7c85c5127a10941bc94eb0a4e149450b80d6824b03642c4810e82430484092812102561aa4129412b825604bc06b822d0242038c3a0914711221aa486e89312c5604d41a1812c825f048409786a90dc504963548360824310740978125025613f4090813d0af6235450d8900827b26646ad8a1b137104be355812f0af6))))) (q (q (q (ReplayFast.packedGroup 6 0x259c340411f80f605ac8a380f90e021cec4ed88d080f705a407c401b81f205ac8a3898b023e1c5c310801b0e7601ec50b411f82d6451cb0840fd82d6451c3f081f881f305ac8a388aa800f001c3ba40f7800e5902079c0071425038600387a28197001c06540d7800e216206ac007191903260039364818b001c88740bf800e1e7a05cc0070edd02de00387a48143001c06a409d800e219204cc0072259025e0038776812b001c3b84093800e43ba048c4270615023e70786c080cf1cd44c840618a5217942ae405f91b2096a02bc5790b1634ea029c6a91add013635a8b26807b1ac435a8b20807709144da4031807a36040188c91007609d436b403b807a36040188c910d1635d434c804d129e00ea026c03d1b02344c3458d751ada01345538b350ad2350a026cd130b0235b201ecd7f0d6a2ca401f83cc807735fc3598cd480631a2c6ba8031154e163c2c585791b0235b451b8d4280631a2c6ba80311b020e5c34d8b350ea6350c2b88d6c80631a2c6ba89b30b0616242bb8d131ada350c06b8dcf0472249200fce411cf21954741401ba7ee0382006c7410035001e00386ab13d61ac4003c00d1392001c00f802911d9001e00689eb000e00344e480e10d6a0914476400d800e00341df800f006221cc44980a101f62764390810f13ba051c0039431057225642c1898880631aa40188007001a0efc007803d13ba025404c89cf13fa02844488851066600ec4d785a10b46260c576899c807700ec003403d8132025c35493fd13f90036003800d01f2001c38f87251252001c39089dd1226014a006c053009a51b40ad889110a243740068007121a248c86581351f1608b44da89b102a2160c4c1400d8e2e024404a809906664af4a4583b313d61abc47882b5007a094424081a50f3626fc4d7862316f600342cf403d800e024404a809901c2280c4df89fd007a49944d7404d80a601343548007028a2724003803f0d521ad4476404d80a61ac4354889100ae1c5c42889f30d6a23b402f89bb0b6a013202fc8510122025404c86b324ca258c01e89a880af1aa44e4405392761aa449b404d812a02644d485a10b46167c4bf89970b92157a018c6ad12d5001e018809d28f2001a015c3090501009609c8a3e804704e4a834007800e008c47886a911d9008e357801f8d6a27aa006c9fd0b9e2672003c01f025a001c012802309e20032011c0250b8e0254049809701b603bc0ce8ead11fe070c1f181f709423b5ca2883ef12da023a006c12d003e001c01285c7012a024c04b800d1d5a3adc47f81c3056637cc4138eb91d6600ac01183bd181a3ac41e58ea50eb215644d14023812a024ca568eaf28760614a90400d800e04b405f800d0126025c026839f26823b44965802318063aec5bb8ea6809b1b340d0812d003e001c01280290b8e013406e80f122fa03140749341117e366c1bd808e809b0684096801f000e00942e38091076e01347e78aeb016e018402b80e9086e37cc1a683970126386c1a5817b1dc5013604881a1076e00942e3871520e612cc26e88c309de062c05c84372682017c1d08669287616ac7bd94ad0e661d143a38bda804b024404c8093012e4c7c76689df056606741cf913f12823b9477c90771dea1d6403389fc800f04b404c8093000e052c01283831db9009609680930132052c04b8ecd13be0e7c772819d003e00942f7804d09be047c779819509e624ec1d78922804b052c04c8093025a3bd42b2801f01fa0932011c093012e0e0c7644007804a008c00f812d0126025c72f805301923b4424e812d0126001c04b84dd2a42236476781c51d760ddc2fd85c52a0e232c09c808081930e7c0de95210939014e096801f004a397c0498023000e1c541fb94d1093e127407b83f509ca54840a394ad122206f402983a1121e1ccc4ee906301e62b3c482813902b62dfa029c093012e3b4c76887591d95009609680930046001c04c80252a42014a012c12d012602644ef80971d9a0e7c772819d003e0092029cebf02fa230435688d2804b024c04c80971d9a45fc2f78ef91dea1d640a34023829604b44ef81b10132024c00f81ab1d7e025c766839f1dca068415a83a10e2a02fc00680c90122008c012879b02b2014c0308df91dd21d5c6838edd0e9209f477b8eab1d8a05dc1a991668047024c04c80971d9a024401181750c4e277436c92331d8a418c1c08edc82eb026404989df03563afc05f800d0a5617a47558b771de9052e00f849d09c60fdc24f83f5122252b400f811f02ea065200fc12d0122025404980970b7606944fb89df03823ab415a82b3003e27a40a59521033e02440d289df012a025c0498ead056a0acc00f815b012227dc0d289df0b76070404a809701263ab415a82b313d2052ca2891df034d052e3be814b092e427a00fc5bb034a07044fb87150052124c24a877d004a067c0d385a72a3e07841b988b90e6a43949b0931d003d069e2dd81a5038227dca3f85af25be1c4416b83c90749067e9d885bb03822d6c0f0860a81fb1acc07e41958d6627f20bac6b3127602544d78923276626720a3c9fd0d6625d2096c0bb023e1acc35689ea823f25ac07ec6a912c5013602689be81ef150c37b8525093d03ce7638efb0caa3bba04ec0c30061019e35489f2809b1aa44dd40318062275435889f8806327e401880290d66) (ReplayFast.packedGroup 6 0x1d04004858f01fa28cc09a818f27c1015e0a280570ff6242409240578012242401c40538ece062a026c145029a475a018c46308b211c4729402ba02a154481040278d66309a012c027001200ac0128031148601342c58c44809b01340ca8a37005600940188a43004e00242bc8c38806300ac012804d032a00c40508c44806301340ca8b35004e002401580250ae230e2015c0c30099009e026802501863124081804d004e00940618b35148609d40278735019e16046224027809a030c026819504ea009461c804f004e15a46224027804a01340ca8275009e30e4013856f1485009e050804c804b056c0128e9f172100960648025004e01343fd819f00562fa40e98275031a00242b88bf4805700c401280270ff60134029802b00ae07a41268fda80af0094013804d029e272a029d2570e221fec2e28763040641fc2348a0680570094013814f009a1fec015871b035e3f6a015c04d04ea0024029857100ad009e0268027006200ac03480090d3201fc056822d10de05ea03fc02b009a009459a80531a2215a46a040698056014c02680250ae2015c59a8d4080af009402686b50d66015c0148b35197d015e0268025166a2c42029c0571ad61ad4359805280af0134050802480a733340148b1e8057014c6b84027833e074c5fc86b515b200a40de40258062009415d802b0bea009c0cf805701ae06ec5fc405780ae17140138069026e00ac0f58031009a0c9c39583af147e2bbc28a813504ae49dc03f8d3c80af009c02b4069804a1ae409b802b03d617d401282bb0062015c19383af01ae28fc99d85150b8a04d4407927720d2293c9e88d4080af067c069403d8cfe0022015c025004e067c01e80570b8a00940188137009a0c9c1d7806900561d8c0d88395219604d498d86b51a8100ae6b3802b1ad501a6018802500d235ac18491b11ad101a6034804c80af009c0cf805701a706145fc405781a601340ea87630b8204dc013803100ae01343b18f191a19034e0ea8027033e009401880d31a22343c0158bd883ab009c0cf803101ae2fd2069c027033e0094069803c830b1ad401240d3809a1d8c2e0813700ae00c201ec6b517f1009e35c802580620094069803d030a009c06b80c903a7067c5fb41d1864e0ebc3bf418581a60efc19e921f009a03fc06981851a7604dc1df8bf5065a0c9c8638805100e437440990cb039305f41e241858062034c1df803d004a04dc0f581c903a217140c28be91a7a0c9c1d78a3f0efe04d411686b7197e02ec1a68436830b07ac2e78fdb0309074601880d717b215a45f441c981a60efc19e921f01fe01320e2c58b001100f6012803c81a7009406941b9864e0562069c0a5009a1d8c839878b0371009602680250ec6034a02bc1b120d9009609b862d033e00c402b8ad9163e009419383af147e14542e2813524ee2c4202bc1370c5a01340188029038a035c013827500ae00220e2c19f17f206f63598bcc826f368c0e88a6b00520d8a06bc3af01ae06f453d8137102222941e285f91f5904de1d790dd1f16432c0e28135026e07a40e483c3058a282c95d8a6b03a31ab455041c983da204c407880720d255045bb8fac838b432c09b8f8b009608b446383af0e560c9c0268fdb15de15a41e285d1042e204c4039541000e147494f862f0c3e2a74ad08a9e837b0ebc51f90d11026201c0ccc1732a81035e1d789a52a0e2a6c2b7906d02721fdc86e819920d22044a218fad07860f1417581cf09b6041406b41bb80621ad4012cad91606282c0128b1e837335bc66786890099067e0cf80531b4600a40bd419f809a35c434d875b009b01346d1803f032b0654742404d833e35f43588d73005201320d8c3af0fee437483488111f5a2f1c1e241af83d2272a01ec03d1649069e2018008833f334c3598d7c830b06145fc4093820a024a0cac6b100a5062e0529070830b1ac45fb417b8d521acc66840c98d56511205bc80d10b602dc064806d06ad05d63fb90dd20d2204448c875c82d704140e7809282a3114c004414b88be0022075c1e7077902f623880088153116400440a7889a0022052c715014a1c5c8f340a5aa52043a051c5830013515c052814b0012347ca2b80a302a21ad43598adf0052305a051c151014e02a40a886b1014502a6004814b0152054407586b52b4208b4056815b159902b63b686e723c502a6004816928ad00268868009069e082c056400981521c9c4ab8649017a2f0c0ad8693029605440bd80090186307a004c76d001208b41818437112d05661d783948297255c10580d9007e1f4c0a841478fde039a03cc15b00f100360ad800c8073160c01c4097897a025a0a0cb2d0afe089a096c91f1a49047e1f984c281fb25cca2f931b0261039e0738bd0803f13ac00f40fb871e021403dc07b0c0103e619390c2819f1a648e740a18d3631c2042c0851a9e28ec58a802909a902163588d5680f7233c367404f9d3a30d201dc1cd05be013c3e680a08037043cae7801a80731624a83401b81f203ec390816b228e006c6d88d2f0b0632b4358803b1b41006e0b5914700361f84341401ba5c605ac03d801b228e03f407c811f0072021474d812c810b03e408f89d101f61c7493d86270d2d00e64e885c101f61c742b295cd0f7249ec2f187050eae181c042803904e2033a042c5c1010a18540a0412d8b0e)) (q (ReplayFast.packedGroup 6 0x142a013c00d001e1ccc477867504d20c2a00fc675001e003439991cf0842109c285401780e2063a006c027003e015c0068016804f030c00f808f173a015c01e834f004e04ac05193b12a960e3c073412b804e007c02b808f024200f41d79452824331740908c5881cf02140908d528147532c46c8512811f007c02b803d069e009c33a847700ca08fc4a380c3077a028c04783a702f5028e0618675069e08fc4a383bd2762023caa583a70146039c62881370aea2932073c3af085d028e1c78961152900f6013801f2c46015c01e8c0a811f0e5c4fd4057883e093a01ed623007a0484032832e807b009cb118c0e804f1ac433a8027007a019420f875b00ad00f6013801f0cea00f428584250eb6301a013c01f004e00f4067850b084a360c067803d02b62e7c0618da118aa1cac1d78175219604d49e780d90109009e00f841f0d62009a03dc03f00e21502039c1812645009e0618065004e0dfc032856700ca19d44a39231069e08fc06183bd064e339c36183af10be095c03d402782b619ca00fc01f08ee107c073802700ca0c7a013c6750a020034348813501861d8c43c80650b7a009c0398c591d4636a2039c6750d2204d406187630b7a023c0d186750d22030c3b1887920d201cc307941d026e17242e9816f2b7501ce40183270cea1a446aa8c71157a028c3258072811f31547518da0804f19d434881350ec616f40478677004e432c0d88154804f19dc0618026811f19d434881350186023c62e81370c3231c452681a30147058419388030a3e01cc0b786510255023e33a8691026a1d8c2de90cb0362358c6d886190d722d1c638813521961fdc4019069064e16f4477851f02de18442e480a31f5a0864565808f02c2431c03983c12715039e33a801f083e039c3ad800d80ca0032073c065065e039a00fc67502c631c40b180c30cea4f740ad8691239e1cdc38e801f010a061c0ca80e91585065609a819500c628d455f90cb075e05d20cac0e90109061e0748a48803f058c06186750ea64f740ad8691239e1cdc38587630b7a00f40908187003e06ac8d488d90749061e2de84251572354c6d48ba318b206e4605401f8ec611a4090803d030e143ca65801f02f72ae46d48c5918160ebc4b0416f8c0a06ac034401f830e1d8c234850f26da19d49498277017a007a0b1c675002e105c21588ef2966180a004c4730011051e22880088283115c004413188b60022096c46b001104962c28008823313d4004410f88da0022074c5790011038e21d800881b315c400440d18afa0022067c685001103362cb85f2818f165c2f740258b5e0092056c5b1004902962d9802481471784012409f8352009203cc1a5004901de2dd802480e316dc01240618a520092026c2210099006600c8948808f011c063405387e205ea028c3cf25b5001e0358006809b099c11140398a5e0362018c47d0ff2002200ac87b0011004e7a88024801b00342f3400f82c6003600a8013007202ec006934105aa0a2c144828d0061003601c8015001e00342098427056a027c301403980722c8a022d47f0049003600780150a9e00e40098009001a003ca668130807f148c0124039802a0344007401599c200fc57d4013801e0194009899f19c1004e007806515f5003e007803f0071003e007800d002a004c55c40158b0e0112007c039007e0144007858300120184087400f801e013401c8079001a005414e822d01c6051a028c039007e0116006812c807707442fc8afe80730504113803915f605bc1a480a28073526402285c1019e003c2c381570b060024a8b8044803b041401d401b870e0022006c845003a1d0401c838d06662cfc00680090036226440b862d0b8e02ec0698769021e160c39e943d009e029433494a5020623aa01cc01d001a00240298038803b0e34ae7810e801b014459f87410b8e02ec00692bb04020492006cb3f00ca00341c6801b112202ec0288899102e1d0409a8671045a10dc181801d01a601c405d85c70382140c309840d171e426200ec1e9040200741e381370ada013a028c065001a0cf41c6801b1132205c4488843167e171c05d948500a204d4338822d01d210dc159807726ee23fc1dd83c9032a2504066849307f655b401240778b8e068449340518666019419e85c7290a02ec00d8899102e224442892bb03864a140cb819d004a014408c80ad032a01dc10685a109fe1222028c19d034202ec9a081b700a106560f48303015a0f1c027418f8b5a0092034cb5b0049018600e9512808b1d04237401d8402003c10081ff03d201142bf87fb009e007400d8899102e2244428873d0ac6159403085170b9200942ce8197031d011603482030ff6541c10081e9008a009428d83ad0666006c44c8817112221442ce9271032e314c0c7d25326ed01a610081ff003b0074034418d8ad600220c2d20d218d00c6018800882f714ec2ea414da01240142cc8f68828b2d5c23f800881430284a5b40ab8ec6240c05595a2826f31043548c3e823f439c04240a5814a047a092c0a50e51040e052886081fb02948f740d7814a548a069c0a520e5033e05293488193029411240ad814a0f6a050c0a507e501fe052875680e71cc41ae406580e60194951802480cb170c20c957b0b2e2c8c3348065006e14ca034c3b90921015e3598bd0809b003c02b804d028a) (q (ReplayFast.packedGroup 6 0x30c03e424f81862652126c943001d092e47c800e8483030c46c415d82ba003a11bc0c3046d08fe13a800e847b2d44007423b8eb6003a118c0c329d108ae061959c8453568c0074227a39e003a112d3dd001d088e06194ca8443030ca90421fa17a003a10dd0e7001d08660618c0c842f3e540074213a68e003a107d07f001d083643c800e84171d4c0074209a116003a102c74b001d08063a4800e83ff1d8c00741fb8e8e003a0fcc745001d07de39b800e83eb1cd400741f38e66003a0f8c0c318ad04de0618136809f030c02741ef8186308a0f2c0c31895078e0618a4683c3030c52641cd81862d620e3c0c318bd07160618c5c8367030c5da419b8ea2003a0cbc74f001d059e0618ae282bf030c62841278186318208fc00f27ba047a079c4651ac503866aa85cd1a89032e014836e818f0e5c00740b98d621acc35a8bdd179600a456b40a58186003c0cb83ab0bea23645a480790b9a031cabe9145114a2dbc42887350ac2145c2ce408781864122021c15b0102003c0618763003a0e5c1c08063010e027c05283f900860ebc2b781368087003c00e839700c60e042b78042814b003c00e839700c6021c1c08125013f030c02783af1691021e007808727ba1a6c00e83970ec60fe4031812516e5021e007801d072e018c0438125001e021c00e839700c60e043b191b50d3e1d2c38585c10c1a43c42428283013a40dc7e3856f010a1944815409d818623644af4087813a170400780c30d3e1d8c00e839700c60e045a48b6f02c218342428f5f1e920a548b98086813b003c00e839700c6022e0748b6e810f3d8479b86eb16f101de065800e80d3030c06c808118a2312c0f68bb3189a033c454872b0d860c9c30c854b1101011e06186a91495011601280a509c6096a00ec00f018602e40ad88f902ba038404e80f3010e022c00e95212aca2384a8f804500ee01a40af80250e22539200ec00f003a02e40ae88f901c2027403c401d801e007405c815d11f2038404e815b00d2011403b8228803b003c7c1801d01e602e40ae88f90d3e038404e8047203a096c2f88ffb038e07947b68f3f024e066c3e087c50c4a1fcc001827f1fca1bc47e9401d801e02e4ad2800f0172057447c80e1013a007403c8f6c803b030c00780b901c2011c46c8ffb013e3c3c47c8f3f024601ac0e684c701e6057404e819b0f8200743128fe504fe000a04fc00f018602e4079808702ba23e4070809d02b605e446c809f02be01dc03c803f02ce004a04fc09f06760e920bcd5a5001d059e27180a481e702e49da800e81c3003c05c80cb8d3e432205cc00f2122003c0bc9011026202a40538e57203a401c14c8fe5038a1a6c1438293174a000c7d3901901c202e447380cb1ff60c0417c901f1fbe0da432a887c8173003c80881311cae05e4054901d0d360a1c1498fa7014e401c5d2901901c20fb4001821105323f9405c8f83020a000c79f83d303960c04079901e8173000c108806f03063cfc1e98f0f02460c0402580b9203e1f6c0d940e1818603841a7816725920f4a0b3c0c301c20d3c26880a9203a04c472b82991fca000c16e80471f06041479f83d30aaa087c1de81e31ed90386054901d0262395c14c8fe5000605e447387df214a03847c18e6f1e7d038602381831e7e3c3c2aa816681970fb416e80e1020a3e0c0c18f3f01963c3a070d0f509a2038479f41c5815204c472b901d05323b7c7f282931f4e0a1c00182110ef206cc36c901e82f3058c80881310152029c72b901d200e4dbc48382991dbe0a1c149936d1fca000c7d389a1203d058e848800e813b011c0ca8162811f04940e29506808f011c72b81791e7d011e0238f8302ee3cfa023c00f0186011c0b6808f2b3a077c1b382870eb5023e0078047069e05b40ae874d0e064dbc14382991f4e3b7c00191631fc9011e007811302da011c0ae9589011e3cfa023cf3f008e06d4047c1731e1d011e0618edf1e7e01ac0b6959d03be3fec0f0901b2a42044cab288e11eda071c0478003050e09e413f901d1f4e3f9476a9149008e0b7c3e1878f203e3f7c04e8df3208d023e061800f02da56740ef8ffb03c2406c79f8353212205cc2a986e11e1e54d404788f917e5053624582b5074503be07780df01e2137c0a641ed9b32098435a86b3166600a466e41db9b9a003a09fc00f0ec604fa0eac7610dca17fa0e9c15b16f1051e1c0800e815b051c05640e780ee039a0b7c16f064a01dc03c83a50e2202920e8c69f001d070634d800e808321ac0204023804602020dec6b91b0d05364618016828f051c0a641bb80f202920dcc079074906be6c386a91b09030e061800e835315d404241a59e8a154c81141a38bf2408a0cac19515322aca0cac5d30329055672781311ff1051e47a814702a90686007947901a6142a0cfc5750ade541a0cecd450d62352a0cac5cd1519061e053818882f71a540074175a09e04c473e416f81da14f20b1c3252035005e01f801681db03b486c40c783ce031a0a0c8310ffd009e01388f5028205568098f6b0b32403a095c0850ba624aa073c07900490326193872b15dd023e79f817902ee395c8558f8280e34ec4007405783c2031a01ec61108d20332013d019203616647b6401f803e009c00688ef007a2334a1a403d801e007c0138675001a1ccc8e788ef0cde0324301840f0826) (ReplayFast.packedGroup 6 0x3e22026c04d05f900b601384e9001e01dc0b1815d005a017c01981d1004a3df467d8fff1e7640040bb86e9155d00f6019800f03a2057401384e900ee058c01e805700be00b47ff86e92001015e0b1800f02ba13a403b803d010a015c36c81a480af13a403b81d102ba00940b180570dd2237201ec03d1b1d015e2748abf15561ba40024033804e003c0ae802502c600cc1928057013604ac2fe8f8480af0eac00781d103361c2c1d1802702c6418c0e886d900a900ce00781d103360eac38581b8805b03b494e400f804e13a4012804102c6056c019800f005e04b40a8810f0bfa40547298299050e3f8c001806d005a062402f9013039e015c12091c3202d015e37681bd01a900b60348136804f05e4019823b02f2021c143800305260a640208025005e0544083806d069e3f8c7d282dd11ce1f743bc8edb174a403c264809903963cf2012c041011a07440168027004a0934109875500ae016c11081f70666040cafa405b81be016c00e908909ba236c0d680ac80b7052c0878e5080af07dc1439398804b00941fd802700ae02340e8805b09ba142ca8e80b080b7007404681d10296009602b8027048200b404681d101b6016c012801d21121384aa781ed01a21594684405b811a0744016805701b6009c120809100b600dc00e405b804e03c40b18041011a0744016963304e6000c216824109c212ec797805b010a019c2194091808202340e8802d00ae02440f680d12c21024612383af009e03440af80898d62079202bc0270482080c02b8027042e00b406f808d03a2010458d8089003a05440879003120e394a044d08909c213fc216954e80af080c10b8027048200b404681d1014e052c58d801d2112138480990170eb23fe2016c02d004e02340e88057049a088492b94cd0112039426e850b042a024413385270a4a1e1c0584057804e015c04a80c3029e0882061c027012a09040ed870b03560e9204ac5c50a82064438481db0441015e0138241011a07442e280e5215604f42a0870903b60592016c057011a0744016810f0296171401384c701be400c729890721560a64143816d1e1a15047f1800316c23cf4091810905ba090406281d71ff1015e04681d1005a043c013834f04823cf472982872b5500b604681d100e2009c020801d21121384016834f0482404c80b8ff91e7a1d642a983651ac500b6013801d01de138404681d12112058c0389013202e015c126810d025603cc361802c80af01c41208ff91e7a1d648d3403183ea158c2b2805700c100b635f8d5e804f009c04681d1005a080ca16402d811a074400e8087050e000c0368293004e060c04180410296054406181ff042e07f40ed870920063cf47868fa51c9200b4091804b042200c4219842d0de60f9c25185bf201e025430684c9106a033424640c381ba02340e88151010e0a1c00182930532009c0c1811302da03dc01b82e9006e3cf480b8f0d1fc60d4c0eb84cf018503de1f182cf0161021e08781511ca5009e04681d1004e085ca16801d00e2010404795dd023203445424027811a0744013821d01ee07fc12681970e16021c2e0860d019a02740dc408783be07741d2402781ee02340e8804111de04540a9951f004e088c0434027802623bc2e2801d022222d41ba811d074a1c4429f85410e7e42ac013411d83ba06ac1158314822b17140ff823d049a076c87880cd0e1601e410c411182ca574415b820681ef02340e8942d03fe07440d040eb973a552c28984dd031d0236105823b03361c2c07580f704aa058c1d283a30db2077483182c7022608ac046816f01f7082c11d825502c603ec02a808501b2026a085c6b101c103de111824107c6014447d825081d7010459140dd82c61b62061c10901ed02260a8801c808307040cd870704ba082c058403d83522afa01bc1511ff100c6061814500620a6c00e8033829600960a8900280430084020802503ee0a6c0198196805f05447c04025804a008408b802f04460222017c021006e00bc01e402580420eac012811702ca170411440db831a0364a834089811240ac05390288113052c0a89026806700840ff802f0216056c01980892b3e01f2020c02f0042045c01b8031007b0104219402f805e01c40108117004a171411480df01b617c4009402f805e0704a59402f805e476c06f8021022e171401b810b0ee61302017c021022e17140858115006214fc384829b032e1b6c0db83fc804300f406e8223006e0084017848b03ee051c1b640dd806e00bc010814d164500f60e0803c81870104b19403d81ba00dc00d8021005e122c01280db01d6391403885c5002a142c0ff82271fb200f40fb80c3037103ae088802f006603aa088c01b004a58cc8ed85c5002a05d408e8111036e02c20bac507045105260638192823705d408781511ced04362e585d303d9009608d8113006e037c0a48071028a008400a81c108621714086823903fe1304a8f80df0b8a00dc3b9807b007e06ac0124239925e052608d8113008258cc0a241218dbe25a2020c1c104720102075c1c10291030e06180ea8147030c05140ab81860482007c0ab001d0986a3c800e80bf030c02f406780ce003a12fc0c32ac903fe07f800e8137030c04d425d9d26003a026c0c3009905c6061817084b711840074255a77e003a129c0c313590946061827a80fb)))) (q (q (ReplayFast.packedGroup 6 0x73c404880710d2204c32d83c300de024a020c327114a229c45690dd100e205c1a089332a8100f62c080228007096c001403b8536000a01cc201000500de0fd8002806b0a5c0014033852a000a017c291000500b61478002805708f4086811a804f05ec00180c703e608140ff8027044208c419a8b92804f009c0ad81f3040a07fc118800f0442097c01581b50356514436f802d0e1e0942016c00303e6035c33588d104fa0b5a015c1f3040a07fc12f8221004e003c01580af11c21d540e180b5046204cc0f9820503fe08845c9402b800607cc10281ff04621d5413b8243046a08dc01a8120804f07cc102802583fe02c200fc0c7000500760ff936f215601f2007c147000500263aa81be800b2f7c09c8b4e80070024002800302ba092c0208e8d0a6a067c2c0819c8013000c0129320800b000c0e8819b0e1208243aa815d0496001400e80250082058c004961300ca14fc006915708ee3e1c81093a303261172004c00303a2066c385817902ba092c002801d004a01040b1815b0012541c00f8021001e408426f838a8043582c690400f809e003c0108be316f257c46924021809e1ac49d68bdc803f17e42e78f871a5e003e69c86771a51002600181d103361c24104875502ba092c002801d00ca14fc8ab801f0055000e002801d0012084c1268755173a142c98a800f2a9603fc016800301c6036c06c9013028607b42e98021007e03aa001c02f005a009c004824d04261d54002801d0a164c5400780ff173a552c68281430042099c289800309c203bc079939e805f14d40688027001e00241269526804f00bc004824d00820344013402f8012093402082130eaa001400e850b262a003c07f8b9d2a9600b401781430042099c289800309c203bc9cf810d021500be0078009049a0104a8386b1007100b6004824d001e058c04280db001e058c0428009049a084c3aa8005003a142c98a80ff173a552c0a180210a261384077810d20460364080400f801e1ac40078009049a01c4020802701a2247a013c6b1035d003e004824d00e2010400786fe8013009c00480410d621aa40f84027804a009c1118005003a090417880a3005e085c0ff81970e1600ca013c005003a009c10b81f5141a421c2b24027800a00740128027030e00b401b9079007900de002801d005a045c041803b006e421c0ff807e807b3fdc7f083c11efd00ee002801d0eaa068201bc005003a00b408b8163004a009c0c480a9030e0024020815b005e144c01d803d006e0a1ca714037810a007426e84e1006e000c02a80ef031e19540fc871101fa403201ec55501b2154407181ed0102433c04d80f88077001400e802d022e0094017851309c2058c0138189001201040cb82090e120a1c07580370aaa15447998f22806f0214001810b273d00be0ff8610805b00940a48027001200940c4813100820af4b0c85551e66382a013c005003a009c14c827f0416295416880fa804f0024012804103260af40aa86b1049d0026002801d0012028c0128027005e00b401b83af1efa142c020815b007a541c5bc8d250bf200ec35c8ffd045a2c2c0599086807b0024020800f81a2003c6c34037807a07b2017c009005a00bc600402d800a007400480a3004e01c40168bf101b23002016c005003a2e74aa5802d075e07b406c8d62805b00947be838f1ffa17e46a54009804e058c0ad81ff032e1c240048db1174e303c193802d0b8a15040d890d6805b058c0048217010a0634696400983fe085c020800901c6354c35b80d31991002610b8009005a07fc0cb870b004e010401b8d051aa6069c801818b085900de10b818d01d234e4542820f075e3fe4019c1e7013900b65f8818d17c500260ff81970e12085c0048bf101d2495c51c40098b8a07fc0cb87090a8204d410b802702b600240718b891d46358a004c5c503fe065c384853f000a00740128f81001205b40c090791ca500260ff81970e12056c004925700c500262e281ff032e1c242a081350a7e0fec012820b0cea009c00290cb0ffa06c44178acb0a720022013c005004a01040b1815b038a06cc0e680ab004e07fc10b8197026e1c24071818d01d2013c0f085c50a7e15040c983fb026a01d486581410011009e0938163038a001400e8b9d02be009c03881372a96038c1984027806e057a002c041004e001410b802d006607b40228089075e098a022c15f075e3002019c005049601c408c8033007b034469c4033800a092c0388033006f03440274033800a092c08c8027005a01c41d7802f81a22f8a016c005042e0104274802502c600b40178cfb025d00be0b18027000a092c10b8255004a088c120804d2386021c00182990526190401783d502a217f47ee90171fc63e9483a887c805b00b401b8163004e09048e18005042e092c0128041006605440f688af1b0d00de002824b006d00b6002824b005a0094019c5fd005d00b600282170d62003e3558d92800b13a40128041001e05740e88077007a0014aee88dd005a079433b815e805b0094013800f03a213a403b803302b601040ae819b007a1c2400295dd11ba02041048755005a2fec6a28d87064e1bd40c2402d8cee3664600815b01020104aee83270d62352c0b088d71e7601e40224005804e003c0e884e9006600f4016802502c600147c6824123860134001864f0346) (q (ReplayFast.packedGroup 5 0x2df400480a51e3d00b6005802d006f000c01e819f16dd00b60058135139a05b4015802d044e1c1c10f81ff0b8256a43218ce08057006c1128003024a022a014c693001e50aa012c003013e2df2005c00b02b6006200ec0030aea33fa00dc003011d001e00381d2802f04dc001856f009d002e005801700360074012800f0ade2faa012c1ff01a600742b780170bad0076001801b04c2541a00dc01700161604001800f0aea2f5a00bc00b002e006c001800f0b022f8a00dc017044a002c0078c00802f089400b800b0d52003c5ff40178016004e001800f0b0202e2006c0610019002e001800b009e15bc0928581026e08940af86b10d661ad40f281ef1b76059a005d0cb0fee437440188110026005c2b7858103da08946b186b10d661ad400540178006432c86e88110fee200c0098d3921961fdc40190dd1022004c00ac0030d5234d2009d541075e25f2006c1f50ac1002e6658d5500522c72001c92f0006019411f8ce08007007c001802d00664dbc16b8024800701c400f800b0eaa00e40ff8037001a000c00d8015028a005c4e680f52972014c0509629009207fc038811b002600ac00e4017828a07fc0388375007e046c00b8195297201ea01fc14500e21d540ff8325007e01eca5c81ba802f00e40ff8071002e065482d80bd1cf9007607080cf01e500560ff8755262a003401c80370029006e0068755007207fc01b850b262a005613488b4801b01c4007801f001600e40ff80150146142c49c801b001a12cc25d80f500ba093c12980d92425002e01c81ff003e05c400e8014800700e400193d88003000400786c30d92304a000c0010d92056c349400780c615bc5c44001800e0004036800b009900060058001064e1b4436186d3000e42e431a804480171ae4000c001000f1b0c36481c680030004193872700aa194c12c800b2a82015c85f88751f16432c117805b272e017c2ab81d90252551c00387b30a3a43dc09d405f82e6432a02dc00100aa015c85f8b4280af1c9c36986d10002194c0059541075e0c9c40988a7078a0f0c7d681cf060e0b1419f87f70ef6155c0948177017d002e1d7800a80ab0ebc19390b90017201440390dd10265252000c6c90d86071c19386c30da61c9c1d7804d00d6000400580c12b264594403823310261f5413583c2809b1b0c36480571ab607d41d783270da21b4c393804d21725504329805b0b92015440888830a2e158202ac3c500aa0f0a02bc3270d921b4436186d30e4e015a02dcfdb00aa4e5a02bc01f075e2b144f3804d218d01560e58092809b1e0440388ad10261d7c1e2816b0785011630c8327075e1c9c06483591482) (ReplayFast.packedGroup 4 0x11c0f04009800a3a32003c0031572078454283af000e04d43eb85c702ae4aec05d81e9004e070c1e28abf00f209244074007875e432c3fb90dd20d2200c40894431f5a55041e183c50002136c17081d9020a02dc36a400582b6003c001800b000e04e400280151a7100160018007001604e40278009000a2f8c0cc80030016001c09c804f100e204c0e44005801605f4001800b000e04e40278009001a006c112903b078a204c403813f000604e4027800513a60212006c0030012001c0058139009e004c01186b521a207ac407881520761ac48348863228607542e485cd001a007404281691601004e0018009000e002c09c804f03fe089410d8013064e010430780850b820562009c003009e00140be903a8013000c003800b0272013c1d78be304c2000c0098022800f00241128081000e003c2c080248013002c1308036800f002c0b68029069e00ac00481e9005a00c4113871d000e05fc0b9803f002e010c01e803300a2384a021c6bd11c900f6001803f02e617d401e8441008500f601f82270e12009c0f4860501ce011401e8136808b000c2b785d316ea00047b1403f80062df42b78b8a800f000c003403da076047a018c02d006e002a016c00902da089411080308013000c014834f001604d40168225041a020401e817d02e6))) (q (ReplayFast.packedGroup 3 0x4409286750016003c00f80010d62078c1278a330d6a40ec004876c800f002c007801f003228e40038aca8023000c017803500760744005800f003e192402780111a4a2f8c54286b9161610dc69c842d08021b641c280731ce10046001800b2c1e000c027800b001e007c3588a7f17ba0ebc020860e801b0744002400b83820012004c3af00021bec9e8806d0422229445390dd100e219c86595410096048c11980970fa2004475e4005803e00240028900801300140068acb02b6018c0058009001e28e40b48245064e0ebc55f911f158a016442f83031442095c16b8dbb05410036002890100120014065400b800a) (q (ReplayFast.packedGroup 1 0x1e003801f0002049447e400380060082003c00701a500160bd8004800f00e40024001800a074400c8011024a001c00086b10016007c55e400183a2) (ReplayFast.packedGroup 0 0x6815b001600140008003003e000400381251569)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34138 : (runProg 6 (evenMask 217) (s34138,get4 s34138 0) p34138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h75 h78 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R Z7740 u28 28),(R u1 Z3 1)⟩,⟨(R u78 Z796 78),Z4768,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1724,(R Z5491 u120 120),Z1724,Z1724⟩,⟨Z2482,Z6740,Z2482,Z2482⟩⟩,⟨⟨(R Z166 u20 20),Z3833,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1003 84),Z4863,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1867 u99 99),Z5673,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2674,Z6881,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z340 7),Z4278,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z5268,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,Z5756,Z2061,Z2061⟩,⟨(R u121 Z2949 121),(R (R Z7043 u28 28) u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4578 u120 120),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u84 Z1429 84),Z5383,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2255 44),(R Z5837 u127 127),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3339,(R (R Z7446 u28 28) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7766 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4792,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,(R Z5595 u120 120),Z1753,Z1753⟩,⟨(R u121 Z2535 121),(R Z6772 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1019 84),(R Z4879 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1923 u117 117),(R Z5694 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2713 u120 120),Z6899,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z387,(R Z4358 u120 120),Z387,Z387⟩,⟨(R u84 Z1225 84),Z5286,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2112 121),Z5774,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),(R (R Z7195 u75 75) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4618 u127 127),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1490 93),(R Z5404 u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5856 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,Z7809,(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z4829,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1788,(R Z5622 u120 120),Z1788,Z1788⟩,⟨(R Z2608 u118 118),Z6816,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z303 7),Z4007,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1082,Z4896,Z1082,Z1082⟩,⟨(R Z1974 u118 118),Z5718,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2827,(R Z6961 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z469,Z4470,Z469,Z469⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5308 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2185 u108 108),(R Z5793 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3071,(R (R Z7254 u28 28) u75 75),Z3071,Z3071⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4666,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1614,Z5449,Z1614,Z1614⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5978,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3445,(R Z7595 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R Z4846 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1830,(R (R Z5651 u120 120) u127 127),Z1830,Z1830⟩,⟨Z2644,Z6851,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z324 71),Z4206,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z5237,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5739 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6999 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z503,(R Z4537 u117 117),Z503,Z503⟩,⟨Z1369,(R Z5359 u117 117),Z1369,Z1369⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z5814 u120 120),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7286 u75 75),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4699 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1655 u94 94),(R Z5469 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2431,Z6314,Z2431,Z2431⟩,⟨Z3505,(R Z7689 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3577,(R Z7745 u28 28),(R u1 Z7 1)⟩,⟨(R u78 Z800 78),Z4775,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1736,(R Z5495 u117 117),Z1736,Z1736⟩,⟨Z2495,Z6746,Z2495,Z2495⟩⟩,⟨⟨(R u84 Z184 84),Z3840,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1007 84),(R Z4867 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,Z5678,Z1871,Z1871⟩,⟨Z2683,Z6886,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z344 7),Z4294,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R Z5273 u117 117),Z1197,Z1197⟩,⟨Z2074,(R Z5760 u127 127),Z2074,Z2074⟩,⟨(R u121 Z2956 121),(R Z7097 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z589,(R Z4587 u127 127),Z589,Z589⟩,⟨Z1433,(R Z5387 u120 120),Z1433,Z1433⟩,⟨(R u44 Z2259 44),Z5841,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3355,(R Z7452 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7771,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4797,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R Z5604 u117 117),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6785,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨Z1023,Z4883,Z1023,Z1023⟩,⟨Z1931,(R Z5699 u120 120),Z1931,Z1931⟩,⟨(R u62 (R u54 Z2774 54) 62),(R (R Z6910 u75 75) u99 99),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4367 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),(R Z5291 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),(R Z5778 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),(R (R Z7217 u28 28) u75 75),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4635 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5412 u117 117) u120 120),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2336,(R (R Z5861 u120 120) u127 127),Z2336,Z2336⟩,⟨Z3413,(R Z7529 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R Z7820 u99 99),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z4833,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,(R Z5629 u120 120),Z1818,Z1818⟩,⟨Z2613,(R Z6832 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z4022,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z4901 u120 120),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5722 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,(R Z6972 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z476,Z4486,Z476,Z476⟩,⟨Z1338,Z5317,Z1338,Z1338⟩,⟨Z2189,(R Z5798 u117 117),Z2189,Z2189⟩,⟨Z3115,(R Z7260 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z707 7),(R Z4679 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z5453 u127 127),Z1637,Z1637⟩,⟨Z2401,(R Z6002 u99 99),Z2401,Z2401⟩,⟨Z3470,Z7602,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),Z4850,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1834,(R Z5659 u117 117),Z1834,Z1834⟩,⟨(R Z2660 u99 99),Z6857,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 Z328 71),Z4226,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5247,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5743 u117 117),Z2030,Z2030⟩,⟨Z2884,Z7010,Z2884,Z2884⟩⟩,⟨⟨Z518,(R Z4542 u120 120),Z518,Z518⟩,⟨Z1389,Z5367,Z1389,Z1389⟩,⟨(R u44 Z2243 44),(R Z5819 u117 117),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7354 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z758,(R (R Z4710 u117 117) u120 120),Z758,Z758⟩,⟨(R u1 Z1663 1),Z5473,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u127 127),(R Z6602 u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3524,(R Z7696 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R (R Z7749 u28 28) u99 99),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4779,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R Z5502 u127 127),Z1741,Z1741⟩,⟨(R Z2503 u108 108),(R (R Z6754 u28 28) u75 75),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z194,Z3859,Z194,Z194⟩,⟨(R u84 Z1011 84),Z4871,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1898,(R Z5686 u127 127),Z1898,Z1898⟩,⟨(R u84 Z2696 84),Z6890,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4310 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,Z5277,Z1206,Z1206⟩,⟨(R Z2080 u120 120),(R Z5765 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2963 121),(R Z7134 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4598,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u84 Z1437 84),(R Z5394 u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2264 44),(R Z5846 u127 127),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3373,(R Z7461 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3658,(R Z7781 u99 99),(R u65 Z30 65)⟩,⟨Z882,Z4806,Z882,Z882⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨Z2570,Z6791,Z2570,Z2570⟩⟩,⟨⟨(R u78 Z288 78),Z3931,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1050,Z4887,Z1050,Z1050⟩,⟨(R u54 Z1943 54),(R Z5703 u117 117),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6923,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4434,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5296,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),(R (R Z5783 u117 117) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z7225 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4646 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1571,(R (R Z5416 u120 120) u127 127),Z1571,Z1571⟩,⟨(R Z2345 u125 125),(R (R Z5867 u120 120) u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7825 u99 99),(R u65 Z62 65)⟩,⟨Z909,(R Z4837 u127 127),Z909,Z909⟩,⟨Z1822,(R Z5635 u120 120),Z1822,Z1822⟩,⟨Z2623,(R Z6840 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z315 7),(R Z4034 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),(R Z5204 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),(R Z5728 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2842,Z6979,Z2842,Z2842⟩⟩,⟨⟨Z480,(R Z4502 u120 120),Z480,Z480⟩,⟨Z1355,(R Z5323 u117 117),Z1355,Z1355⟩,⟨(R u44 Z2194 44),(R Z5803 u117 117),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R Z3121 u108 108),(R (R Z7265 u75 75) u99 99),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4684 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,Z5458,Z1641,Z1641⟩,⟨Z2411,(R Z6102 u75 75),Z2411,Z2411⟩,⟨Z3488,(R Z7612 u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z4854,Z958,Z958⟩,⟨(R u44 Z1838 44),Z5663,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2664 u99 99),Z6862,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4243 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z5254 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,(R (R Z5747 u117 117) u120 120),Z2042,Z2042⟩,⟨(R u54 Z2891 54),(R Z7020 u99 99),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z548,Z4547,Z548,Z548⟩,⟨(R Z1393 u75 75),Z5375,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u44 Z2247 44),(R Z5825 u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3321,(R Z7413 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4718 u117 117) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1694 65),(R Z5478 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u127 127),Z6713,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3547,(R Z7716 u99 99),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7754 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4783 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,Z5588,Z1749,Z1749⟩,⟨(R u57 Z2509 57),(R Z6759 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1015 84),(R Z4875 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1919,(R Z5690 u120 120),Z1919,Z1919⟩,⟨Z2706,(R Z6894 u99 99),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z368 71),Z4334,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),(R Z5282 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2086 57),(R Z5770 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7156 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4608 u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1443,(R Z5400 u120 120),Z1443,Z1443⟩,⟨Z2310,(R (R Z5851 u120 120) u127 127),Z2310,Z2310⟩,⟨Z3380,(R Z7472 u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7796,(R u65 Z34 65)⟩,⟨(R u84 Z894 84),(R Z4810 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1771,Z5617,Z1771,Z1771⟩,⟨(R u54 Z2579 54),Z6810,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z292,Z3990,Z292,Z292⟩,⟨(R Z1072 u117 117),(R Z4891 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1961,Z5708,Z1961,Z1961⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6931,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z456,(R Z4458 u120 120),Z456,Z456⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5301,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5787 u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),(R Z7247 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4658 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u93 Z1590 93),Z5444,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2382 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,(R (R Z7590 u28 28) u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,Z7842,(R u65 Z66 65)⟩,⟨Z932,Z4841,Z932,Z932⟩,⟨(R u44 Z1826 44),(R Z5640 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2635,(R Z6845 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,Z5214,Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z5734 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6992 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4511 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1363 u28 28),(R Z5349 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R Z5810 u127 127),Z2207,Z2207⟩,⟨Z3231,(R (R Z7276 u75 75) u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),(R Z4691 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1651,Z5465,Z1651,Z1651⟩,⟨Z2423,(R Z6198 u75 75),Z2423,Z2423⟩,⟨Z3498,Z7621,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z4859,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1860,(R Z5669 u120 120),Z1860,Z1860⟩,⟨Z2668,(R Z6867 u99 99),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z336 7),(R Z4250 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5262,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,(R (R Z5751 u120 120) u127 127),Z2053,Z2053⟩,⟨(R u57 Z2945 57),Z7026,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4562,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u84 Z1425 84),(R Z5379 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2251 44),(R Z5831 u127 127),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3326,(R Z7427 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z787 78),(R Z4723 u120 120),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1706 u99 99),(R Z5485 u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u44 Z2461 44),Z6725,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3564,(R (R Z7734 u28 28) u99 99),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R (R Z7741 u28 28) u99 99),(R u1 Z4 1)⟩,⟨(R u78 Z797 78),Z4771,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1726,Z5492,Z1726,Z1726⟩,⟨Z2488,(R Z6741 u99 99),Z2488,Z2488⟩⟩,⟨⟨(R u84 Z181 84),Z3835,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1004 84),(R Z4864 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5674,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2677,Z6883,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z341 7),Z4286,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5269,Z1182,Z1182⟩,⟨Z2067,(R Z5757 u117 117),Z2067,Z2067⟩,⟨(R u121 Z2951 121),(R (R Z7046 u75 75) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z583,(R Z4579 u120 120),Z583,Z583⟩,⟨Z1430,Z5384,Z1430,Z1430⟩,⟨(R u44 Z2256 44),Z5838,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3351,(R Z7448 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3642,(R Z7767 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4793,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1754,Z5601,Z1754,Z1754⟩,⟨(R u121 Z2541 121),Z6782,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u84 Z1020 84),(R Z4880 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1924,(R Z5695 u120 120),Z1924,Z1924⟩,⟨(R u54 Z2722 54),Z6900,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4359 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u120 120),(R Z5288 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2115 121),(R Z5775 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R Z7199 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4619 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5405 u120 120),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2321 u61 61),(R (R Z5857 u117 117) u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3388,(R Z7494 u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,Z7810,(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z4830,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1789,Z5623,Z1789,Z1789⟩,⟨Z2610,Z6817,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z304 7),Z4010,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z4897 u127 127),Z1088,Z1088⟩,⟨(R Z1975 u118 118),Z5719,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2830,(R Z6964 u99 99),Z2830,Z2830⟩⟩,⟨⟨Z470,Z4474,Z470,Z470⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5309 u117 117) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2186 u108 108),(R Z5795 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7255 u28 28) u75 75),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4670 u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5450 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),(R Z5990 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,(R Z7596 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,Z4847,Z943,Z943⟩,⟨Z1831,Z5654,Z1831,Z1831⟩,⟨Z2646,Z6853,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z325 71),Z4210,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z5240,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5740 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7000 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z514,(R Z4539 u117 117),Z514,Z514⟩,⟨Z1372,(R Z5360 u120 120),Z1372,Z1372⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R Z5815 u120 120) u127 127),(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,⟨(R u126 Z3302 126),(R Z7291 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4702,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1656 u94 94),(R Z5470 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2434,Z6350,Z2434,Z2434⟩,⟨Z3506,(R (R Z7690 u28 28) u99 99),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R Z7746 u28 28),(R u1 Z10 1)⟩,⟨Z803,Z4776,Z803,Z803⟩,⟨Z1738,(R Z5496 u120 120),Z1738,Z1738⟩,⟨Z2500,(R Z6749 u75 75),Z2500,Z2500⟩⟩,⟨⟨(R u84 Z186 84),Z3841,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),Z4868,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,(R Z5679 u127 127),Z1879,Z1879⟩,⟨(R Z2689 u20 20),Z6887,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4302 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1202,(R Z5274 u120 120),Z1202,Z1202⟩,⟨(R Z2077 u120 120),Z5761,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2957 121),(R Z7129 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z593 u75 75),(R Z4588 u127 127),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u84 Z1434 84),(R Z5389 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2260 44),(R Z5842 u127 127),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3357,(R Z7454 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7777 u99 99),(R u65 Z27 65)⟩,⟨Z859,(R Z4798 u127 127),Z859,Z859⟩,⟨Z1758,(R Z5605 u120 120),Z1758,Z1758⟩,⟨(R Z2556 u117 117),(R Z6786 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R Z271 u14 14),Z3885,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1044 u29 29),Z4884,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u54 Z1934 54),Z5700,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6911 u75 75),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4422,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5292,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),(R Z5779 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),(R Z7218 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4637 u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1553,(R Z5413 u117 117),Z1553,Z1553⟩,⟨Z2339,(R (R Z5863 u117 117) u120 120),Z2339,Z2339⟩,⟨Z3415,(R Z7547 u99 99),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3727,(R Z7821 u99 99),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),(R Z4834 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,Z5632,Z1819,Z1819⟩,⟨Z2617,Z6834,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z309 7),Z4023,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z4902 u120 120) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R Z5724 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,Z6973,Z2838,Z2838⟩⟩,⟨⟨(R u78 Z477 78),Z4490,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1339 u94 94),Z5318,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u44 Z2190 44),(R Z5799 u120 120),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨(R Z3118 u108 108),(R Z7262 u75 75),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4680 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z5454,Z1638,Z1638⟩,⟨Z2402,Z6010,Z2402,Z2402⟩,⟨Z3471,Z7603,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),Z4851,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 Z1835 44),(R Z5660 u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2661,Z6858,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),Z4230,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2036,(R Z5744 u120 120),Z2036,Z2036⟩,⟨Z2885,(R Z7016 u99 99),Z2885,Z2885⟩⟩,⟨⟨Z519,(R Z4543 u120 120),Z519,Z519⟩,⟨(R Z1390 u75 75),(R Z5369 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u44 Z2244 44),(R Z5820 u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3317,(R (R Z7355 u28 28) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z777,(R (R Z4711 u117 117) u120 120),Z777,Z777⟩,⟨(R u1 Z1666 1),Z5474,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,(R Z6634 u99 99),Z2449,Z2449⟩,⟨Z3525,(R Z7705 u99 99),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R (R Z7751 u28 28) u99 99),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4780 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R (R Z5503 u117 117) u120 120),Z1743,Z1743⟩,⟨(R Z2505 u108 108),(R Z6755 u75 75),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1012 84),(R Z4872 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1899,Z5687,Z1899,Z1899⟩,⟨Z2700,(R Z6891 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z365 71),Z4322,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),Z5278,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2081 u120 120),(R Z5767 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7145 u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4602,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R u84 Z1438 84),(R Z5396 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2266 44),(R (R Z5847 u117 117) u120 120),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3375,Z7463,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,Z7785,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z4807,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1762,(R Z5613 u117 117),Z1762,Z1762⟩,⟨(R u54 Z2572 54),Z6798,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z289,Z3939,Z289,Z289⟩,⟨(R u93 Z1051 93),(R Z4888 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1951,(R (R Z5704 u117 117) u127 127),Z1951,Z1951⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6925 u99 99),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R Z436 u75 75),Z4442,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5297 u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2131,(R Z5784 u117 117),Z2131,Z2131⟩,⟨(R u121 Z3046 121),(R (R Z7238 u28 28) u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4648 u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u93 Z1580 93),Z5436,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2346 u125 125),(R Z5868 u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,Z7587,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R Z7830 u99 99),(R u65 Z63 65)⟩,⟨Z910,Z4838,Z910,Z910⟩,⟨(R u44 Z1823 44),(R Z5637 u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2626,(R (R Z6841 u28 28) u99 99),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z316 7),(R Z4035 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5205 u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z5730,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2843,Z6981,Z2843,Z2843⟩⟩,⟨⟨Z481,(R Z4504 u120 120),Z481,Z481⟩,⟨Z1358,(R Z5324 u120 120),Z1358,Z1358⟩,⟨(R u44 Z2196 44),(R Z5804 u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z3123 u108 108),(R (R Z7272 u75 75) u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z719 7),Z4686,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1642,(R Z5460 u117 117),Z1642,Z1642⟩,⟨Z2413,Z6134,Z2413,Z2413⟩,⟨Z3489,(R Z7613 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z4855 u117 117),Z969,Z969⟩,⟨Z1841,Z5665,Z1841,Z1841⟩,⟨(R Z2665 u99 99),(R Z6863 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4244 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R Z5255 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,(R Z5748 u117 117),Z2044,Z2044⟩,⟨(R u54 Z2894 54),Z7022,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4550 u127 127),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1421,Z5376,Z1421,Z1421⟩,⟨(R u44 Z2248 44),Z5826,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3322,(R Z7416 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4719 u117 117) u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1695 65),(R Z5480 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2453 u127 127),(R Z6721 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3550,(R Z7717 u99 99),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7760 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4786,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z5589,Z1750,Z1750⟩,⟨(R u57 Z2512 57),(R Z6761 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1016 84),Z4876,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1920 u117 117),Z5691,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u84 Z2707 84),Z6895,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z369 71),Z4342,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1219 84),Z5283,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),(R Z5771 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7191 u75 75),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4610 u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1484 93),Z5401,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5853 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,Z7481,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R Z7798 u99 99),Z35⟩,⟨Z895,Z4826,Z895,Z895⟩,⟨Z1773,Z5618,Z1773,Z1773⟩,⟨Z2596,(R Z6811 u99 99),Z2596,Z2596⟩⟩,⟨⟨(R u78 Z293 78),Z3998,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1076,Z4892,Z1076,Z1076⟩,⟨Z1963,(R Z5713 u117 117),Z1963,Z1963⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6934,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4459 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5303 u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2171,Z5789,Z2171,Z2171⟩,⟨(R u121 Z3059 121),(R (R Z7248 u28 28) u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4659 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u93 Z1591 93),Z5445,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z5872 u120 120) u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3430,(R Z7591 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7846,(R u65 Z67 65)⟩,⟨(R Z938 u20 20),Z4842,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1827 44),(R Z5643 u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2637,(R Z6846 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z320 71),(R Z4046 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5218 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5735 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6994 u28 28) u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z485 78),Z4518,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1364 u28 28),Z5353,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2215,(R (R Z5811 u117 117) u120 120),Z2215,Z2215⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7277 u75 75) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4692 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1652,Z5466,Z1652,Z1652⟩,⟨Z2425,(R (R Z6206 u75 75) u99 99),Z2425,Z2425⟩,⟨Z3500,Z7622,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3824,Z163,Z163⟩,⟨(R u84 Z1000 84),Z4860,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1863,Z5670,Z1863,Z1863⟩,⟨Z2669,(R Z6868 u99 99),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z337 7),Z4266,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5264 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,Z5753,Z2055,Z2055⟩,⟨(R u57 Z2946 57),Z7035,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,Z4566,Z557,Z557⟩,⟨Z1426,Z5380,Z1426,Z1426⟩,⟨(R u44 Z2252 44),(R (R Z5832 u117 117) u120 120),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3327,(R Z7437 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z4726 u120 120) u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1712,Z5488,Z1712,Z1712⟩,⟨Z2463,(R Z6731 u75 75),Z2463,Z2463⟩,⟨Z3566,(R Z7736 u28 28),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R Z7742 u28 28),(R u1 Z5 1)⟩,⟨(R u78 Z798 78),Z4772,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1729,(R Z5493 u127 127),Z1729,Z1729⟩,⟨Z2489,Z6743,Z2489,Z2489⟩⟩,⟨⟨Z182,Z3837,Z182,Z182⟩,⟨(R u84 Z1005 84),(R Z4865 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5676 u117 117),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2678,(R Z6884 u75 75),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z342 7),Z4288,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,Z5271,Z1184,Z1184⟩,⟨Z2069,(R Z5758 u120 120),Z2069,Z2069⟩,⟨(R u121 Z2952 121),(R Z7072 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z584,Z4582,Z584,Z584⟩,⟨(R u84 Z1431 84),Z5385,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2257 44),(R Z5839 u117 117),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3352,(R Z7450 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7768 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z4795 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z5602,Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R Z6783 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3882,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1021 84),Z4881,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1925,Z5696,Z1925,Z1925⟩,⟨Z2735,(R Z6901 u75 75),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z4362,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5289 u120 120),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z5776 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7200 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4621,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5408 u117 117),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2325,(R Z5858 u117 117),Z2325,Z2325⟩,⟨Z3390,(R (R Z7524 u28 28) u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,Z7817,(R u1 Z40 1)⟩,⟨(R u84 Z903 84),Z4831,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1790,Z5625,Z1790,Z1790⟩,⟨(R Z2611 u118 118),(R Z6822 u99 99),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z305 7),Z4014,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1089 54),(R (R Z4898 u117 117) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1976 u118 118),Z5720,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2832,Z6965,Z2832,Z2832⟩⟩,⟨⟨(R u78 Z472 78),Z4478,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1336 u94 94),(R Z5310 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨Z3102,(R (R Z7256 u28 28) u75 75),Z3102,Z3102⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4674,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5451 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5994,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3447,(R Z7598 u99 99),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨(R u84 Z944 84),(R Z4848 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u44 Z1832 44),Z5656,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2652,Z6854,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z4214,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z5243 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u54 Z2881 54),Z7003,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z515,(R Z4540 u117 117),Z515,Z515⟩,⟨Z1376,Z5361,Z1376,Z1376⟩,⟨(R (R (R Z2240 u75 75) u99 99) u108 108),Z5817,(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108)⟩,⟨(R u126 Z3303 126),(R Z7292 u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4706 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u94 94),Z5471,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2438,(R Z6410 u28 28),Z2438,Z2438⟩,⟨Z3517,(R Z7692 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7747 u28 28),(R u1 Z12 1)⟩,⟨Z809,Z4777,Z809,Z809⟩,⟨Z1739,(R Z5499 u117 117),Z1739,Z1739⟩,⟨(R Z2501 u108 108),(R Z6751 u75 75),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3854,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1009 84),Z4869,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1893,Z5680,Z1893,Z1893⟩,⟨Z2694,Z6888,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z362 71),(R Z4303 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),Z5275,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2078,Z5762,Z2078,Z2078⟩,⟨(R u121 Z2961 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4590,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u84 Z1435 84),Z5390,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2261 44),(R Z5843 u117 117),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3359,Z7456,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7779 u99 99),(R u65 Z28 65)⟩,⟨Z864,Z4802,Z864,Z864⟩,⟨Z1759,Z5608,Z1759,Z1759⟩,⟨Z2560,Z6788,Z2560,Z2560⟩⟩,⟨⟨(R Z272 u14 14),Z3886,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1046,(R Z4885 u117 117),Z1046,Z1046⟩,⟨Z1937,(R Z5701 u127 127),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6920,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4426,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5294 u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2125 121),(R Z5780 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),(R (R Z7220 u75 75) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4638 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1558,(R (R Z5414 u117 117) u127 127),Z1558,Z1558⟩,⟨(R Z2342 u125 125),(R Z5864 u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3417,(R Z7550 u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z7822 u99 99),(R u1 Z44 1)⟩,⟨Z907,(R Z4835 u120 120),Z907,Z907⟩,⟨(R u44 Z1820 44),Z5633,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2619,Z6836,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z312 7),Z4026,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1114,Z5196,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z6976,Z2839,Z2839⟩⟩,⟨⟨(R u78 Z478 78),Z4494,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1340 u94 94),Z5321,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u44 Z2191 44),Z5800,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3119,(R Z7263 u75 75),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z713 7),(R Z4682 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,Z5456,Z1639,Z1639⟩,⟨Z2404,Z6018,Z2404,Z2404⟩,⟨Z3472,Z7604,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),Z4852,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 Z1836 44),Z5661,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2662 u99 99),Z6860,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4239 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5252,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2038,Z5745,Z2038,Z2038⟩,⟨Z2888,(R Z7017 u99 99),Z2888,Z2888⟩⟩,⟨⟨Z546,(R Z4544 u120 120),Z546,Z546⟩,⟨(R Z1391 u75 75),(R Z5370 u120 120),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u44 Z2245 44),(R Z5822 u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3318,(R Z7357 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z778,(R (R Z4712 u117 117) u120 120),Z778,Z778⟩,⟨(R u1 Z1672 1),Z5475,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u127 127),(R Z6642 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3545,(R Z7713 u99 99),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R (R Z7752 u28 28) u99 99),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4781 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R (R Z5507 u120 120) u127 127),Z1744,Z1744⟩,⟨(R Z2506 u108 108),(R Z6756 u75 75),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4873 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1902,Z5688,Z1902,Z1902⟩,⟨(R u84 Z2701 84),Z6892,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z366 71),Z4326,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1208 u20 20),Z5280,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2082 u120 120),Z5768,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7153 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4606 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1439,Z5397,Z1439,Z1439⟩,⟨(R u44 Z2267 44),(R Z5848 u117 117),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3376,(R Z7468 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7788,(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z4808,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,(R Z5614 u120 120),Z1763,Z1763⟩,⟨(R u54 Z2573 54),(R Z6799 u99 99),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u78 Z290 78),Z3982,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1054 93),Z4889,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1954,(R Z5705 u120 120),Z1954,Z1954⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6926,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z440,Z4446,Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5299 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R (R Z5785 u117 117) u127 127),Z2136,Z2136⟩,⟨(R u121 Z3047 121),(R (R Z7241 u75 75) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4650,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 Z1581 93),(R Z5440 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2377 126),(R (R Z5869 u117 117) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R Z7831 u99 99),(R u65 Z64 65)⟩,⟨Z915,Z4839,Z915,Z915⟩,⟨Z1824,Z5638,Z1824,Z1824⟩,⟨Z2632,(R Z6842 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),(R Z4036 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5210,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R Z5731 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,(R Z6982 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z482,Z4506,Z482,Z482⟩,⟨Z1361,Z5343,Z1361,Z1361⟩,⟨(R u44 Z2198 44),(R Z5806 u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z3202 126),(R (R Z7273 u75 75) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4687,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R Z5461 u120 120),Z1649,Z1649⟩,⟨Z2415,(R Z6174 u75 75),Z2415,Z2415⟩,⟨Z3491,(R Z7615 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨(R u84 Z997 84),(R Z4856 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1856,Z5666,Z1856,Z1856⟩,⟨Z2666,(R Z6864 u99 99),Z2666,Z2666⟩⟩,⟨⟨Z334,Z4246,Z334,Z334⟩,⟨(R u71 Z1165 71),Z5258,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,(R (R Z5749 u117 117) u127 127),Z2047,Z2047⟩,⟨Z2897,Z7024,Z2897,Z2897⟩⟩,⟨⟨Z551,(R Z4551 u127 127),Z551,Z551⟩,⟨(R u84 Z1422 84),Z5377,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2249 44),(R Z5827 u127 127),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3323,Z7418,Z3323,Z3323⟩⟩,⟨⟨Z783,(R (R Z4720 u117 117) u127 127),Z783,Z783⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6723,Z2454,Z2454⟩,⟨Z3551,Z7732,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7761 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4788,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,Z5591,Z1751,Z1751⟩,⟨(R u57 Z2518 57),(R Z6762 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),Z4877,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1921 u117 117),(R Z5692 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u84 Z2708 84),Z6896,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z370 71),Z4346,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),(R Z5284 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2091 57),Z5772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,(R (R Z7192 u28 28) u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z4611 u120 120),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 Z1485 93),(R Z5402 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5854 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,Z7486,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R Z7800 u99 99),(R u1 Z36 1)⟩,⟨Z897,Z4827,Z897,Z897⟩,⟨Z1779,Z5619,Z1779,Z1779⟩,⟨Z2602,Z6813,Z2602,Z2602⟩⟩,⟨⟨Z296,Z4002,Z296,Z296⟩,⟨Z1077,(R Z4893 u127 127),Z1077,Z1077⟩,⟨Z1968,(R Z5714 u120 120),Z1968,Z1968⟩,⟨Z2825,(R Z6939 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z464,Z4462,Z464,Z464⟩,⟨Z1288,(R Z5304 u120 120),Z1288,Z1288⟩,⟨Z2180,Z5790,Z2180,Z2180⟩,⟨(R u121 Z3060 121),(R (R (R Z7250 u28 28) u75 75) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4662 u120 120),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1604 u127 127),Z5447,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2386 126),Z5958,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R Z7592 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,Z7848,(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z4843,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,(R Z5644 u120 120),Z1828,Z1828⟩,⟨Z2638,(R Z6847 u28 28),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z321 71),Z4190,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5219 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z5737 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6995 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z486,Z4530,Z486,Z486⟩,⟨(R Z1365 u28 28),Z5354,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5812 u117 117),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7284 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4695 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1653 u94 94),Z5467,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2428,(R Z6210 u75 75),Z2428,Z2428⟩,⟨Z3501,(R (R Z7645 u28 28) u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3825,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),Z4861,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5671 u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2671,Z6875,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z338 7),Z4270,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5265 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z5754,Z2057,Z2057⟩,⟨(R u57 Z2947 57),Z7036,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u44 Z559 44),Z4570,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1427,(R Z5381 u127 127),Z1427,Z1427⟩,⟨(R u44 Z2253 44),(R Z5835 u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3331,(R Z7444 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z791,(R (R Z4727 u120 120) u127 127),Z791,Z791⟩,⟨Z1714,Z5489,Z1714,Z1714⟩,⟨(R u44 Z2472 44),Z6733,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3568,(R Z7738 u28 28),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R Z7743 u28 28),(R u1 Z6 1)⟩,⟨(R u78 Z799 78),Z4774,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1734,Z5494,Z1734,Z1734⟩,⟨Z2490,Z6745,Z2490,Z2490⟩⟩,⟨⟨(R u84 Z183 84),Z3839,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1006 84),Z4866,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1870 u108 108),(R Z5677 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2680,Z6885,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z343 7),Z4290,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,Z5272,Z1196,Z1196⟩,⟨Z2071,Z5759,Z2071,Z2071⟩,⟨(R u121 Z2955 121),(R Z7075 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z586,(R Z4586 u127 127),Z586,Z586⟩,⟨Z1432,(R Z5386 u117 117),Z1432,Z1432⟩,⟨(R u44 Z2258 44),(R Z5840 u120 120),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3353,(R Z7451 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7769 u99 99),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4796 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z5603,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6784,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z269 u14 14),Z3883,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1022 84),(R Z4882 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1928,(R Z5698 u117 117),Z1928,Z1928⟩,⟨(R Z2745 u61 61),(R Z6905 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4366 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5290,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z5777,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R (R Z7208 u75 75) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4622,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5409 u120 120),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2332,(R Z5860 u120 120),Z2332,Z2332⟩,⟨Z3412,(R Z7526 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7818 u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z4832,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1791,Z5626,Z1791,Z1791⟩,⟨(R Z2612 u118 118),Z6831,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 Z306 7),Z4017,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R (R Z4900 u117 117) u127 127),Z1103,Z1103⟩,⟨Z1977,(R Z5721 u117 117),Z1977,Z1977⟩,⟨Z2834,Z6968,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z473 78),Z4482,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1337 u94 94),(R (R Z5311 u120 120) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2188 u108 108),Z5797,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3104,(R (R Z7258 u75 75) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z705,(R Z4678 u117 117),Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5998,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3469,Z7600,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨(R u84 Z945 84),Z4849,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1833 44),Z5658,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2657,(R Z6856 u99 99),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z4218,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5244 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5742 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u54 Z2882 54),Z7007,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z517,(R Z4541 u120 120),Z517,Z517⟩,⟨(R Z1388 u75 75),(R Z5362 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2241 u75 75) u99 99),Z5818,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨(R u126 Z3306 126),(R Z7322 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4709 u117 117) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5472 u127 127),Z1659,Z1659⟩,⟨Z2440,(R (R Z6542 u28 28) u99 99),Z2440,Z2440⟩,⟨Z3519,(R Z7695 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R (R Z7748 u28 28) u99 99),(R u1 Z13 1)⟩,⟨Z811,Z4778,Z811,Z811⟩,⟨Z1740,(R Z5500 u120 120),Z1740,Z1740⟩,⟨(R Z2502 u108 108),(R Z6753 u75 75),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z189,Z3858,Z189,Z189⟩,⟨(R u84 Z1010 84),Z4870,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1894,(R Z5684 u120 120),Z1894,Z1894⟩,⟨Z2695,Z6889,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z363 71),Z4306,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R Z5276 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2079 u120 120),Z5763,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2962 121),(R Z7132 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4594,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1436,(R Z5393 u117 117),Z1436,Z1436⟩,⟨(R u44 Z2262 44),(R Z5844 u120 120),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3372,Z7458,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7780 u99 99),(R u65 Z29 65)⟩,⟨Z881,Z4804,Z881,Z881⟩,⟨Z1760,Z5610,Z1760,Z1760⟩,⟨(R u54 Z2567 54),Z6790,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u78 Z287 78),Z3923,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1047 u29 29),(R Z4886 u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u54 Z1940 54),(R (R Z5702 u117 117) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6922 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4430,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5295 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z5782 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),(R Z7224 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4639 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1560,(R Z5415 u120 120),Z1560,Z1560⟩,⟨(R Z2344 u125 125),(R Z5866 u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3420,(R Z7568 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R Z7824 u99 99),(R u1 Z45 1)⟩,⟨Z908,Z4836,Z908,Z908⟩,⟨Z1821,(R Z5634 u117 117),Z1821,Z1821⟩,⟨Z2620,(R Z6839 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z314 7),Z4030,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5197,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z5726,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2840,Z6977,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z479 78),(R Z4498 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1341,Z5322,Z1341,Z1341⟩,⟨(R u44 Z2193 44),Z5802,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3120 u108 108),(R Z7264 u75 75),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4683 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,Z5457,Z1640,Z1640⟩,⟨Z2407,Z6030,Z2407,Z2407⟩,⟨Z3475,(R Z7605 u99 99),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3800,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),Z4853,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1837,(R Z5662 u127 127),Z1837,Z1837⟩,⟨(R Z2663 u99 99),Z6861,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4240 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5253,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R Z5746 u127 127),Z2041,Z2041⟩,⟨(R u54 Z2890 54),(R Z7019 u99 99),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z547,Z4546,Z547,Z547⟩,⟨(R Z1392 u75 75),Z5373,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u44 Z2246 44),(R Z5824 u117 117),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3319,(R Z7404 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z779 u14 14),(R Z4714 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1692 65),(R Z5477 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u127 127),(R Z6646 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3546,(R Z7715 u99 99),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R (R Z7753 u28 28) u99 99),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z4782,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,Z5587,Z1746,Z1746⟩,⟨Z2507,(R (R Z6757 u75 75) u99 99),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1014 84),Z4874,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1908,(R Z5689 u117 117),Z1908,Z1908⟩,⟨(R u84 Z2702 84),Z6893,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z367 71),Z4330,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),(R Z5281 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,Z5769,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7155 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,(R Z4607 u117 117),Z599,Z599⟩,⟨(R u84 Z1440 84),(R Z5399 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2295,(R Z5850 u120 120),Z2295,Z2295⟩,⟨Z3378,(R Z7469 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,Z7789,(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z4809 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1764,Z5615,Z1764,Z1764⟩,⟨Z2576,(R Z6808 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u78 Z291 78),Z3986,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1060 93),(R Z4890 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1957,(R (R Z5706 u120 120) u127 127),Z1957,Z1957⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6929,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z450,(R Z4455 u117 117),Z450,Z450⟩,⟨(R u121 Z1277 121),(R Z5300 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2151 44),(R Z5786 u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z3048 121),(R Z7243 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4654,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u93 Z1582 93),Z5443,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2380 126),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,Z7834,(R u65 Z65 65)⟩,⟨Z917,Z4840,Z917,Z917⟩,⟨Z1825,(R Z5639 u117 117),Z1825,Z1825⟩,⟨Z2634,(R Z6843 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z318 71),(R Z4038 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5212,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),Z5732,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,(R Z6985 u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z483 78),(R Z4510 u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1362 u28 28),(R Z5348 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2202,(R Z5808 u120 120),Z2202,Z2202⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R (R Z7275 u75 75) u99 99),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4690 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,Z5464,Z1650,Z1650⟩,⟨Z2417,(R Z6182 u75 75),Z2417,Z2417⟩,⟨Z3495,(R Z7616 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z156,Z3821,Z156,Z156⟩,⟨(R u84 Z998 84),(R Z4858 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1857,(R Z5668 u117 117),Z1857,Z1857⟩,⟨Z2667,(R Z6866 u99 99),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z335 7),Z4247,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z5261,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R Z5750 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2941 57),Z7025,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u44 Z553 44),Z4554,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1424,(R Z5378 u117 117),Z1424,Z1424⟩,⟨(R u44 Z2250 44),(R Z5829 u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3325,Z7421,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z785 78),(R Z4722 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u44 Z2459 44),(R Z6724 u99 99),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3563,(R Z7733 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7762 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4790,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,(R Z5594 u117 117),Z1752,Z1752⟩,⟨(R u57 Z2521 57),(R Z6769 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1018 84),Z4878,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1922 u117 117),Z5693,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u84 Z2712 84),Z6898,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z386,Z4350,Z386,Z386⟩,⟨Z1222,Z5285,Z1222,Z1222⟩,⟨(R u57 Z2095 57),(R Z5773 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z7193 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4614,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u93 Z1487 93),Z5403,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5855,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,Z7488,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R Z7801 u99 99),(R u1 Z37 1)⟩,⟨Z899,Z4828,Z899,Z899⟩,⟨Z1787,(R Z5621 u117 117),Z1787,Z1787⟩,⟨(R Z2607 u118 118),Z6815,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z302 7),Z4006,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R Z4895 u120 120),Z1079,Z1079⟩,⟨(R Z1971 u118 118),Z5717,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2826,Z6940,Z2826,Z2826⟩⟩,⟨⟨(R u78 Z467 78),(R Z4466 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5307 u117 117) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z5791,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3069 u127 127),(R (R Z7252 u28 28) u75 75),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4663 u120 120),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1606,Z5448,Z1606,Z1606⟩,⟨(R u126 Z2388 126),(R Z5962 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z941 u20 20),(R Z4845 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 Z1829 44),(R (R Z5647 u117 117) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2640,(R Z6849 u99 99),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z322 71),Z4194,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5235,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z5738,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6996 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z490,Z4534,Z490,Z490⟩,⟨(R Z1366 u28 28),Z5356,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R Z5813 u117 117) u127 127),(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7285 u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4698 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1654 u94 94),Z5468,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2429,Z6298,Z2429,Z2429⟩,⟨Z3503,(R Z7647 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3830,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1002 84),Z4862,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5672,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2672,Z6876,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z339 7),Z4274,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5266,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z5755,Z2058,Z2058⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7038 u75 75),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4575 u117 117),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u84 Z1428 84),Z5382,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2254 44),(R (R Z5836 u120 120) u127 127),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3333,(R Z7445 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z795 78),(R Z4730 u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1723,(R Z5490 u117 117),Z1723,Z1723⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6738 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3569,(R Z7739 u28 28),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34138 ok34138)
