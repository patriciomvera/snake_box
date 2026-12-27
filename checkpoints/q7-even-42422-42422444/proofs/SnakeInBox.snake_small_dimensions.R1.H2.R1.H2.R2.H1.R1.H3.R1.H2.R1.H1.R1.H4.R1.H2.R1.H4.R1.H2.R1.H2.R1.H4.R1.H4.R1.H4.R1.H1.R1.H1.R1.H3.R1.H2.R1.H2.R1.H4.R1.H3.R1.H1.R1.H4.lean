import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s25178 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139649520484363) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1103509461450686476) (lf 12013838499) (lf 12013838499)) (lf 1728707) (lf 974899)) (node (node (lf 6346382602072256233604) (lf 16644137080) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1103489673596534846) (lf 792728653582860428) (lf 792728653582860428)) (lf 7449862223) (lf 1153061708313116862)) (node (node (lf 10537312389) (lf 136351522422836) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 936849887629803542) (lf 1499191) (lf 1499191)) (lf 122610245066907) (lf 3309863)) (node (node (lf 103914654638221) (lf 8265123239698251857992) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244535) (lf 1044949475108126800) (lf 35738356244535) (lf 35738356244535)) (lf 15504007331) (lf 3514795))) (node (node (node (lf 873787397950750852) (lf 1008906378532012043) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 810742502000967812) (lf 1103473178505953306) (lf 810742502000967812) (lf 810742502000967812)) (lf 13826064578) (lf 2007253)) (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 101166210138120) (lf 11879702695) (lf 11879702695)) (lf 15101206735) (lf 3449251)) (node (node (lf 12282159251) (lf 9371846809433940754486) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 828759098794573850) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832803997) (lf 3424567)) (node (node (lf 4228112411) (lf 14630469718) (lf 4228112411) (lf 4228112411)) (lf 106115691372703) (lf 16577847527) (lf 3408249))) (node (node (node (lf 13221666949) (lf 12885426187) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 1103486373316771876) (lf 15637733541) (lf 15637733541)) (lf 1908937) (lf 17114783927)) (node (node (lf 11879587985) (lf 864793394579767354) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 7231790286609372577804) (lf 11879686289) (lf 11879686289)) (lf 981901281160872082) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 105565599039546) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 999900283084193824) (lf 16711622837) (lf 16711622837)) (lf 140202699612367) (lf 3547567)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 9371806279240076607646) (lf 16040681643) (lf 810733698323546123))) (node (node (node (lf 1155211) (lf 136347495612427) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 1103503965905731626) (lf 11745468587) (lf 11745468587)) (lf 14027415693) (lf 2007229)) (node (node (lf 14161240211) (lf 16644407416) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 7453250294686092181516) (lf 12282388627) (lf 12282388627)) (lf 2040021) (lf 3440925)) (node (node (lf 1286173) (lf 9371846814931498893376) (lf 1286173) (lf 1286173)) (node (lf 855787295844221098) (lf 909828291207708714) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101321425) (lf 3424597)) (node (node (lf 106113677893777) (lf 134701985955848) (lf 106113677893777) (lf 106113677893777)) (lf 141300197630113) (lf 17114718383) (lf 102266124582923)))) (node (node (node (node (lf 286731) (lf 954862082686615563) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1103478675661520916) (lf 12013887651) (lf 12013887651)) (lf 1613893) (lf 2023669)) (node (node (lf 647199) (lf 981879287236476956) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 1103496271069052996) (lf 1433647) (lf 1433647)) (lf 16040730831) (lf 17249067201)) (node (node (lf 14295408773) (lf 8264979114614571089974) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 6272613645666841002010) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 999920078253867162) (lf 3260715)) (node (node (lf 6936696433977169445004) (lf 9371954905720602493000) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356211743) (lf 1071984267011932264) (lf 35738356211743) (lf 35738356211743)) (lf 61029942616103) (lf 3285391))) (node (node (node (lf 2483101701) (lf 864793387331960843) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1103503964831989786) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15436726466) (lf 8121147495)) (node (node (lf 2214731789) (lf 119857237147676) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 122058139484168) (lf 12819226795) (lf 12819226795)) (lf 1008921229322158224) (lf 3178761)) (node (node (lf 1237141) (lf 1116992771199778870) (lf 1237141) (lf 1237141)) (node (lf 12416639157) (lf 936849887898239002) (lf 12416639157) (lf 12416639157)) (lf 53332690034767) (lf 3440955)) (node (node (lf 6375858207) (lf 1117015860944044118) (lf 6375858207) (lf 6375858207)) (lf 105015911309487) (lf 9076870068535266394278) (lf 3506553))) (node (node (node (lf 188423) (lf 13422911560) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 1103509463061299236) (lf 12416589989) (lf 12416589989)) (lf 1486230763019452426) (lf 206716307161192)) (node (node (lf 1204243) (lf 1144019870012129344) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8559955859918876213260) (lf 1466419) (lf 1466419)) (lf 186922681532436) (lf 3227925)) (node (node (lf 120407194837147) (lf 116560715481146) (lf 120407194837147) (lf 120407194837147)) (node (lf 2039993) (lf 855785095276511268) (lf 2039993) (lf 2039993)) (lf 1144037465621479582) (lf 3293509)) (node (node (lf 10625756967207516225564) (lf 136354877866086) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 175926223028256) (lf 15973564586) (lf 954848888546885643))) (node (node (node (lf 1155085) (lf 14630469643) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 1103489672657010736) (lf 12550791339) (lf 12550791339)) (lf 120960239354052) (lf 69826438225983)) (node (node (lf 46732801122323) (lf 8043618184630142189620) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856932) (lf 1044936278015803404) (lf 169328347856932) (lf 169328347856932)) (lf 136354475966664) (lf 3211553)) (node (node (lf 18143888187405) (lf 119859653066816) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 909828291610361904) (lf 855786745484361882) (lf 855786745484361882)) (lf 123710025113761) (lf 3424599)) (node (node (lf 15100813457) (lf 134703730999304) (lf 15100813457) (lf 15100813457)) (lf 9445602264933595480224) (lf 909393) (lf 116559776407636)))) (node (node (node (node (lf 1204357) (lf 12080021515) (lf 1204357) (lf 1204357)) (node (lf 160531180961796) (lf 1103469879702585366) (lf 160531180961796) (lf 160531180961796)) (lf 14295802051) (lf 2023651)) (node (node (lf 1302673) (lf 8043591149838238384156) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 1103512764146368586) (lf 7449485359) (lf 7449485359)) (lf 1827023) (lf 1157564758855778496)) (node (node (lf 117110136348821) (lf 864791189785149494) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 6272640667264605274138) (lf 101717107859607) (lf 101717107859607)) (lf 15101305051) (lf 3309873)) (node (node (lf 8117414155484147122316) (lf 14227783764) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 96111964126363120197550110) (lf 13208400242012188368934) (lf 3359091))) (node (node (node (lf 4630618117) (lf 12482723851) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 1103478676466827296) (lf 12282290339) (lf 12282290339)) (lf 57729259970569) (lf 8523800663)) (node (node (lf 3288473609) (lf 136349911810076) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 5682263784414951669772) (lf 16040583343) (lf 16040583343)) (lf 6107619411) (lf 3293449)) (node (node (lf 1319061) (lf 123157516910646) (lf 1319061) (lf 1319061)) (node (lf 1515703) (lf 7453340374375221149722) (lf 1515703) (lf 1515703)) (lf 69825364451415) (lf 3244351)) (node (node (lf 14966595743) (lf 1144040757645852758) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 66527500755017) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 14228217940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 1103486373450989606) (lf 101166882275492) (lf 101166882275492)) (lf 1695947) (lf 17249018103)) (node (node (lf 5570224147) (lf 1035944474071318612) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 7010456379322219577356) (lf 3959873587) (lf 3959873587)) (lf 9003002017000365523092) (lf 3277079)) (node (node (lf 120407194820755) (lf 119859250413626) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414164371814629402) (lf 828759099599880230) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1843297) (lf 3162443)) (node (node (lf 10805829789) (lf 134699569741832) (lf 10805829789) (lf 10805829789)) (lf 106115691389105) (lf 8523735143) (lf 10469212167))) (node (node (node (lf 9731940485) (lf 15033171975) (lf 9731940485) (lf 9731940485)) (node (lf 103915728511147) (lf 1103512762401538096) (lf 103915728511147) (lf 103915728511147)) (lf 120959836651660) (lf 141304358887647)) (node (node (lf 10182836931262867980292) (lf 109963242962996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996995733) (lf 855785094202769428) (lf 103915996995733) (lf 103915996995733)) (lf 1558297154224275482) (lf 3178789)) (node (node (lf 1279039888305586188) (lf 136352327729216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107357) (lf 936853188446388286) (lf 12685107357) (lf 12685107357)) (lf 17248821409) (lf 3440987)) (node (node (lf 1335331) (lf 134706147213320) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 7449747505) (lf 119858311290970)))) (node (node (node (node (lf 1597579) (lf 837769590141796363) (lf 1597579) (lf 1597579)) (node (lf 12148121765) (lf 134702523662358) (lf 12148121765) (lf 12148121765)) (lf 954873085387358340) (lf 1859763)) (node (node (lf 1433739) (lf 100066027552796) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 1103512766159634536) (lf 4228243495) (lf 4228243495)) (lf 6510223439) (lf 3260675)) (node (node (lf 47832447049751) (lf 900819986804178998) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7010528444612839030810) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305045) (lf 3506485)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 106115691405487) (lf 16577798375) (lf 3506547))) (node (node (node (lf 10000375941) (lf 954868679756480523) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 1103503965234642976) (lf 15503646887) (lf 15503646887)) (lf 1646789) (lf 17114800375)) (node (node (lf 5436219409) (lf 837769597792239670) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 6272559594774731063308) (lf 11879702701) (lf 11879702701)) (lf 14295916739) (lf 3244301)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 828755800662294560) (lf 12953526453) (lf 12953526453)) (lf 140202833862875) (lf 3408193)) (node (node (lf 12819095703) (lf 126458467762266) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751548590) (lf 16712016073) (lf 3441023))) (node (node (node (lf 106507) (lf 119856096297046) (lf 106507) (lf 106507)) (node (lf 127555698294948) (lf 1103509463195516966) (lf 127555698294948) (lf 127555698294948)) (lf 13893198019) (lf 2105589)) (node (node (lf 10403111059) (lf 1008926174841929818) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 828750301761896460) (lf 12148170915) (lf 12148170915)) (lf 15101239497) (lf 3277083)) (node (node (lf 8043492070650799079562) (lf 136351925076026) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399648923) (lf 936849888703545382) (lf 103916399648923) (lf 103916399648923)) (lf 1585320401457250336) (lf 3244369)) (node (node (lf 15100813471) (lf 134700912082952) (lf 15100813471) (lf 15100813471)) (lf 141300197744801) (lf 17114718439) (lf 1144000075715018763))) (node (node (node (lf 95118293049477) (lf 15435874315) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 134704134553680) (lf 97318390243469) (lf 97318390243469)) (lf 6376005711) (lf 140203773386943)) (node (node (lf 14295408787) (lf 1116991671688151092) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759956) (lf 7010456384819777716246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122610379350219) (lf 3162407)) (node (node (lf 103914386186389) (lf 981894675970048072) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 936856486981271620) (lf 12685058221) (lf 12685058221)) (lf 6913024035) (lf 3375457)) (node (node (lf 2886000675) (lf 134702523580428) (lf 2886000675) (lf 2886000675)) (lf 13624713411) (lf 7047094321) (lf 1409035))))) (node (node (node (node (node (lf 155653) (lf 819754091852234763) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1103512759985618956) (lf 15235063971) (lf 15235063971)) (lf 1859779) (lf 811059)) (node (node (lf 253969) (lf 17046683659) (lf 253969) (lf 253969)) (node (lf 846773498580123788) (lf 1103503967247908926) (lf 846773498580123788) (lf 846773498580123788)) (lf 14027448523) (lf 1148553160883421374)) (node (node (lf 12147990677) (lf 139650057355316) (lf 12147990677) (lf 12147990677)) (node (lf 34638307680279) (lf 999900282413105174) (lf 34638307680279) (lf 34638307680279)) (lf 122610245001371) (lf 3162411)) (node (node (lf 121506840682637) (lf 119860189937736) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244527) (lf 1071971072872398928) (lf 35738356244527) (lf 35738356244527)) (lf 1859779) (lf 3539297))) (node (node (node (lf 1089541) (lf 12214255627) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 134702523695130) (lf 1368103) (lf 1368103)) (lf 126457663258818) (lf 2007221)) (node (node (lf 927837191354318986) (lf 10469687324) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819243183) (lf 104465953177608) (lf 12819243183) (lf 12819243183)) (lf 15101206729) (lf 3514795)) (node (node (lf 12282224791) (lf 116560447045686) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 7453277323980437848090) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810589) (lf 3522871)) (node (node (lf 6375596059) (lf 1117012562409111638) (lf 6375596059) (lf 6375596059)) (lf 140200686117047) (lf 135805726941351) (lf 3424633))) (node (node (node (lf 13221798021) (lf 1144019866924613643) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 1103489671851704356) (lf 12416589991) (lf 12416589991)) (lf 15638012101) (lf 16577781943)) (node (node (lf 14027071633) (lf 12483657786) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 7453151215494289850380) (lf 106114751766673) (lf 106114751766673)) (lf 1744981) (lf 3260687)) (node (node (lf 85232590957989897410068490) (lf 9150449853951027707962) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581241) (lf 1044936279357980704) (lf 1581241) (lf 1581241)) (lf 140202699612319) (lf 3178821)) (node (node (lf 53330676293661) (lf 136354475212896) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 15235375275) (lf 819740897712504843))) (node (node (node (lf 1269899) (lf 139646433148939) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 1103509463463952426) (lf 11611234467) (lf 11611234467)) (lf 13624713357) (lf 1810621)) (node (node (lf 7748434236364146507923) (lf 17047060606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8191120057635816423436) (lf 12550824099) (lf 12550824099)) (lf 1843401) (lf 3490077)) (node (node (lf 18143888236565) (lf 116561118134336) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221082) (lf 936849888971980842) (lf 855787295844221082) (lf 855787295844221082)) (lf 17248821471) (lf 3490133)) (node (node (lf 123705863938193) (lf 16443179016) (lf 123705863938193) (lf 123705863938193)) (lf 7121298999747529801888) (lf 140203773452463) (lf 102266125246522)))) (node (node (node (node (lf 286739) (lf 98961818288139) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 1103486372243030036) (lf 15235113123) (lf 15235113123)) (lf 11953868501719538221060) (lf 2007267)) (node (node (lf 647215) (lf 11544002588) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 1103503967650562116) (lf 3288719403) (lf 3288719403)) (lf 1695947) (lf 17249018081)) (node (node (lf 14295670933) (lf 102266795671606) (lf 14295670933) (lf 14295670933)) (node (lf 11437512780695877238806) (lf 828750302701420570) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 999920078253801626) (lf 3309867)) (node (node (lf 8117288054694580748428) (lf 126457259802696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956087) (lf 61029808365607) (lf 3309935))) (node (node (node (lf 4630585349) (lf 954865381221548043) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1103509462390210586) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1646665) (lf 8121147479)) (node (node (lf 3288473613) (lf 123155772080156) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 127555697704968) (lf 16040452267) (lf 16040452267)) (lf 1728595) (lf 3211529)) (node (node (lf 12416458903) (lf 1144014369366655030) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 999900282681540634) (lf 12953526455) (lf 12953526455)) (lf 69825498701915) (lf 3506491)) (node (node (lf 10805829787) (lf 15435874390) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 1908841) (lf 3539321))) (node (node (node (lf 319495) (lf 116554004594699) (lf 319495) (lf 319495)) (node (lf 15637815461) (lf 1103512761596231716) (lf 15637815461) (lf 15637815461)) (lf 1486237360290619402) (lf 206716307161192)) (node (node (lf 1543675923) (lf 13423181896) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8781316788803793485836) (lf 3691421747) (lf 3691421747)) (lf 14295916741) (lf 3162391)) (node (node (lf 102814874558611) (lf 981886979388653626) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 936849888569327652) (lf 1531963) (lf 1531963)) (lf 9371954918371161129118) (lf 3408201)) (node (node (lf 87046201075363972919820304) (lf 139653412798566) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1441187619047604256) (lf 15168258218) (lf 85767678558219))) (node (node (node (lf 9887580933094851559428) (lf 14630871130) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550758563) (lf 1103496269726875696) (lf 12550758563) (lf 12550758563)) (lf 990906280788394124) (lf 1720444884563640414)) (node (node (lf 46731190509573) (lf 102266661453876) (lf 46731190509573) (lf 46731190509573)) (node (lf 169328347856916) (lf 7010456383720266088468) (lf 169328347856916) (lf 169328347856916)) (lf 1794139) (lf 3244321)) (node (node (lf 1279039888305635348) (lf 123158187999296) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559227) (lf 936849889374634032) (lf 12953559227) (lf 12953559227)) (lf 15101305041) (lf 3490135)) (node (node (lf 15101075617) (lf 134704133701640) (lf 15101075617) (lf 15101075617)) (lf 9445602264933327044768) (lf 909361) (lf 11543429131)))) (node (node (node (node (lf 1597573) (lf 12080734260) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 1103472078725873686) (lf 11611185315) (lf 11611185315)) (lf 14295834821) (lf 2023635)) (node (node (lf 1433745) (lf 98966515908636) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1103509466014089296) (lf 3154468903) (lf 3154468903)) (lf 1958095) (lf 3162371)) (node (node (lf 117110136283269) (lf 8265006136212335362102) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 828753601236353050) (lf 105015642841255) (lf 105015642841255)) (lf 14832853205) (lf 3375413)) (node (node (lf 8117414157133615890572) (lf 1117009263874195540) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 96114251527134608856825886) (lf 15638257891) (lf 3391859))) (node (node (node (lf 2483200005) (lf 1116994970222805003) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 134702523744288) (lf 15503515811) (lf 15503515811)) (lf 57729796874249) (lf 8523800631)) (node (node (lf 5435957257) (lf 139648446742556) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 5903624713299868942348) (lf 1450033) (lf 1450033)) (lf 5839151171) (lf 3326217)) (node (node (lf 1515669) (lf 9371954895824997842998) (lf 1515669) (lf 1515669)) (node (lf 16711622839) (lf 8191210137324945391642) (lf 16711622839) (lf 16711622839)) (lf 69825364418639) (lf 3309887)) (node (node (lf 10671579287) (lf 1144050653250650198) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 8121032777) (lf 3359103))) (node (node (node (lf 1188989884648439812) (lf 1117009263874179083) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 127555161342116) (lf 1103489671985922086) (lf 127555161342116) (lf 127555161342116)) (lf 14698504387) (lf 16712130793)) (node (node (lf 10403094675) (lf 1117009267364134996) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 7453178237092054122508) (lf 3959840803) (lf 3959840803)) (lf 1540295950055694418) (lf 3293463)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814563866) (lf 855785095410728998) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 53332689952801) (lf 3195211)) (node (node (lf 106113677910173) (lf 134700106678280) (lf 106113677910173) (lf 106113677910173)) (lf 106115691389089) (lf 7449927759) (lf 10469212171))) (node (node (node (lf 95118293082253) (lf 15033171979) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 134702926594110) (lf 97318390292621) (lf 97318390292621)) (lf 120960239304844) (lf 141304358887615)) (node (node (lf 10182981046450943836164) (lf 116560312827956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 99517816152213) (lf 936849887495585812) (lf 99517816152213) (lf 99517816152213)) (lf 1558297154224209946) (lf 3195173)) (node (node (lf 88521223397525) (lf 139650862661696) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559221) (lf 999903583229689918) (lf 12953559221) (lf 12953559221)) (lf 9445746397716005126304) (lf 3490139)) (node (node (lf 2617548835) (lf 1103463281961631756) (lf 2617548835) (lf 2617548835)) (lf 5570601027) (lf 860241) (lf 123156845821963)))) (node (node (node (node (lf 1335443) (lf 864791188308672523) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 1103489670912180246) (lf 11611185285) (lf 11611185285)) (lf 13893181635) (lf 1728691)) (node (node (lf 1695883) (lf 102265050841116) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 666609712007053320) (lf 7449468967) (lf 7449468967)) (lf 6510223433) (lf 3293443)) (node (node (lf 10256632915856606773254) (lf 8043681236124437119030) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 7453250302382673575962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843421) (lf 3522869)) (node (node (lf 4228128799) (lf 136353669906516) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 15638257831) (lf 3539315))) (node (node (node (lf 11074117765) (lf 105558888153099) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652258) (lf 1103509462792863776) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 15638012101) (lf 16712130791)) (node (node (lf 10805715085) (lf 864791195556511798) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 6493920523659648335884) (lf 106114751783085) (lf 106114751783085)) (lf 14295916691) (lf 3326221)) (node (node (lf 50031738724379) (lf 9372062982216054931510) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184565) (lf 855785095008075808) (lf 136902151184565) (lf 136902151184565)) (lf 123710025195679) (lf 3440961)) (node (node (lf 14966579351) (lf 136354072559706) (lf 14966579351) (lf 14966579351)) (lf 9371810785588751548574) (lf 136355080093896) (lf 3506559))) (node (node (node (lf 221195) (lf 123151745466379) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 1103512761730449446) (lf 1400875) (lf 1400875)) (lf 14698537163) (lf 2105565)) (node (node (lf 12013723795) (lf 14631141466) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7010483400919983849484) (lf 12148170899) (lf 12148170899)) (lf 16711950549) (lf 3326235)) (node (node (lf 8043618172539944263818) (lf 139650460008506) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 999900283486847014) (lf 105015911276699) (lf 105015911276699)) (lf 193520556703776) (lf 3342673)) (node (node (lf 10805813393) (lf 134701180551176) (lf 10805813393) (lf 10805813393)) (lf 106115557105825) (lf 16040911055) (lf 98967589650443))) (node (node (node (lf 10537246853) (lf 15436177510) (lf 10537246853) (lf 10537246853)) (node (lf 103915728511117) (lf 134705074077790) (lf 103915728511117) (lf 103915728511117)) (lf 7449747535) (lf 1153061708850118878)) (node (node (lf 99516339626131) (lf 119858847760436) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 8191048005539336503318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122610379350171) (lf 3211559)) (node (node (lf 103914386186381) (lf 1008916274136924232) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 1044942878038360132) (lf 12685058205) (lf 12685058205)) (lf 1594330349826490402) (lf 3408225)) (node (node (lf 3422871587) (lf 1103489670241091596) (lf 3422871587) (lf 3422871587)) (lf 14161584323) (lf 1657385142991847472) (lf 1409163))))) (node (node (node (node (node (lf 286725) (lf 837768490630152203) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1103464382010146836) (lf 11476983971) (lf 11476983971)) (lf 14161633475) (lf 679987)) (node (node (lf 647185) (lf 1144050653250650123) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 1103509464806129726) (lf 846771849111306380) (lf 846771849111306380)) (lf 1712335) (lf 17249067257)) (node (node (lf 14295474325) (lf 7379535399074901999670) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 1044936278686892054) (lf 34638307581975) (lf 34638307581975)) (lf 120410684874907) (lf 3195179)) (node (node (lf 103914386137229) (lf 9371927884122838220872) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956091) (lf 1044957171689521246) (lf 69823350956091) (lf 69823350956091)) (lf 1859747) (lf 3342691))) (node (node (node (lf 872488965) (lf 1116992771199516683) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 1103486372645683226) (lf 56628540137507) (lf 56628540137507)) (lf 15436677314) (lf 2023543)) (node (node (lf 1187857) (lf 1116978477548617756) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 107764488110088) (lf 16040468655) (lf 16040468655)) (lf 14027399313) (lf 3547567)) (node (node (lf 100066162565266) (lf 12214517814) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115288719541) (lf 855785094605422618) (lf 106115288719541) (lf 106115288719541)) (lf 1826911) (lf 3359035)) (node (node (lf 4228112407) (lf 1144034160575987798) (lf 4228112407) (lf 4228112407)) (lf 140200686117039) (lf 16040911015) (lf 3449251))) (node (node (node (lf 882795696851353733) (lf 13422362631) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 15637815463) (lf 1103496268921569316) (lf 15637815463) (lf 15637815463)) (lf 15638077641) (lf 1144050661371723958)) (node (node (lf 14027202705) (lf 1144016571477246010) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 7674512144379207122956) (lf 12953460881) (lf 12953460881)) (lf 186922681647172) (lf 3293455)) (node (node (lf 87421711769747) (lf 109963645616186) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 8191210140623480274976) (lf 16711688377) (lf 16711688377)) (lf 1144037465621479630) (lf 3195205)) (node (node (lf 10625612834976808796176) (lf 139653010145376) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738356162593) (lf 15973761226) (lf 837755296490422283))) (node (node (node (lf 1400971) (lf 139647305891926) (lf 1400971) (lf 1400971)) (node (lf 12550774955) (lf 134702523875376) (lf 12550774955) (lf 12550774955)) (lf 14027366541) (lf 140753864720572)) (node (node (lf 1220629) (lf 6863008549512073887796) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 855785093665898508) (lf 12550824083) (lf 12550824083)) (lf 2040033) (lf 3522845)) (node (node (lf 18143888236557) (lf 12885606464) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844155546) (lf 999900283755282474) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101321377) (lf 3539285)) (node (node (lf 123708011454621) (lf 134702925594632) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595545776) (lf 1144045712428351662) (lf 105564659515403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853491723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1103489670777962516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1459205866317692932) (lf 2007251)) (node (node (lf 81605370723245044590002182) (lf 1116987276057837596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1103509465208782916) (lf 3288719399) (lf 3288719399)) (lf 14966972619) (lf 17249018049)) (node (node (lf 99516339626117) (lf 9150422830154240180278) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 7010483408616565243930) (lf 105015777091751) (lf 105015777091751)) (lf 990912328639266970) (lf 3244337)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576148527) (lf 13208400242012188368994) (lf 3482023))) (node (node (node (lf 1409392645) (lf 102260353220619) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 1103472079396962336) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 57729796874309) (lf 8121147447)) (node (node (lf 5435957261) (lf 9150593952646429409308) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 999903577189629960) (lf 12819226791) (lf 12819226791)) (lf 5839167571) (lf 3227913)) (node (node (lf 1319063) (lf 8265123229802647207990) (lf 1319063) (lf 1319063)) (node (lf 12953526455) (lf 1044936278955327514) (lf 12953526455) (lf 12953526455)) (lf 69825498701911) (lf 3522875)) (node (node (lf 10805829783) (lf 16643981398) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 8121032807) (lf 3187075))) (node (node (node (lf 1188959098322862084) (lf 981901273039798283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637880997) (lf 1103478676869480486) (lf 15637880997) (lf 15637880997)) (lf 12175256455500754599946) (lf 25233924214)) (node (node (lf 1812111379) (lf 116559775973460) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 6272586616372495335436) (lf 3959857203) (lf 3959857203)) (lf 14295916693) (lf 3211543)) (node (node (lf 120407060603027) (lf 12482953274) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 999900283352629284) (lf 34638576050203) (lf 34638576050203)) (lf 1144037465621381278) (lf 3424585)) (node (node (lf 10625756967207516225552) (lf 139654620758136) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 175926222913568) (lf 130857051963562) (lf 981870486713761803))) (node (node (node (lf 9887580933094851559428) (lf 1117012562409111563) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 1103503966308384816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 114362766885004) (lf 1720444884563640382)) (node (node (lf 46732801187861) (lf 8486340042399976734772) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347742228) (lf 7010483405318030360596) (lf 169328347742228) (lf 169328347742228)) (lf 52232909840411) (lf 3277089)) (node (node (lf 1279039888305635340) (lf 9371954901322555981888) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685107381) (lf 1071957878195994672) (lf 12685107381) (lf 12685107381)) (lf 17248821457) (lf 3359067)) (node (node (lf 123708011454609) (lf 134705073340424) (lf 123708011454609) (lf 123708011454609)) (lf 9445602263833815416992) (lf 7449944145) (lf 11543863382)))) (node (node (node (node (lf 1204363) (lf 1116991671687872523) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 1103473178237517846) (lf 12148056227) (lf 12148056227)) (lf 13490495621) (lf 2023603)) (node (node (lf 1695889) (lf 8486313007608072929308) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1103512764549021776) (lf 4228243499) (lf 4228243499)) (lf 16040845519) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 105565330604086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 6494019610548032061466) (lf 105015642841239) (lf 105015642841239)) (lf 1810651) (lf 3391797)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 96114251522628260181950494) (lf 16040927463) (lf 3424627))) (node (node (node (lf 4630683653) (lf 1144016568389681163) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 1103486373048336416) (lf 12282355879) (lf 12282355879)) (lf 1477237857751474244) (lf 7986798679)) (node (node (lf 3288604689) (lf 12081004596) (lf 3288604689) (lf 3288604689)) (node (lf 4362477615) (lf 6051198665889813790732) (lf 4362477615) (lf 4362477615)) (lf 5839151123) (lf 3178765)) (node (node (lf 1515681) (lf 126456051843126) (lf 1515681) (lf 1515681)) (node (lf 16711622839) (lf 828753601639006240) (lf 16711622839) (lf 16711622839)) (lf 69825364418591) (lf 3350935)) (node (node (lf 12819095707) (lf 123159932829786) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 16712016103) (lf 3383707))) (node (node (node (lf 1188989885118226438) (lf 1144030862041055243) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 127555698213028) (lf 1103496269055787046) (lf 127555698213028) (lf 127555698213028)) (lf 1663171) (lf 17249018089)) (node (node (lf 12013707411) (lf 1144030865128407124) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 8191048000041778364428) (lf 12282405043) (lf 12282405043)) (lf 12618104422856248672278) (lf 3162395)) (node (node (lf 120409073868947) (lf 9371954898024021098554) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 882806693175001126) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 193520556818512) (lf 3244363)) (node (node (lf 123705863954589) (lf 134700240912392) (lf 123705863954589) (lf 123705863954589)) (lf 106115691323553) (lf 8523735087) (lf 10470121500))) (node (node (node (lf 10537279629) (lf 15033524320) (lf 10537279629) (lf 10537279629)) (node (lf 95119232770189) (lf 134703329247300) (lf 95119232770189) (lf 95119232770189)) (lf 1695823) (lf 140204310388959)) (node (node (lf 10537312403) (lf 981883680853770292) (lf 10537312403) (lf 10537312403)) (node (lf 103915996881045) (lf 8191210134026410508308) (lf 103915996881045) (lf 103915996881045)) (lf 1558295504352788506) (lf 3227941)) (node (node (lf 88521223397517) (lf 9372062987713613070400) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559213) (lf 1044939579503476798) (lf 12953559213) (lf 12953559213)) (lf 1859683) (lf 3539291)) (node (node (lf 2885984291) (lf 1103472078054785036) (lf 2885984291) (lf 2885984291)) (lf 6644342851) (lf 860209) (lf 123156846174304)))) (node (node (node (node (lf 1597587) (lf 100061329932299) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 1103503964563554326) (lf 12148056197) (lf 12148056197)) (lf 15503794371) (lf 1108019663920054450)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 765696601867108360) (lf 7449600047) (lf 7449600047)) (lf 12396644407632502259728) (lf 3318163)) (node (node (lf 10256777031044682629126) (lf 109963377180726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 7674611231267590848538) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101304989) (lf 3359031)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 140200686117051) (lf 16040911075) (lf 3252619))) (node (node (node (lf 13221601413) (lf 981890277923356683) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 1103473179177041956) (lf 11879637157) (lf 11879637157)) (lf 1712329) (lf 16712130743)) (node (node (lf 11879456909) (lf 12215222326) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 828743704692031500) (lf 12953460911) (lf 12953460911)) (lf 14698569923) (lf 3162383)) (node (node (lf 50031738740763) (lf 7379562422871689527354) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515701) (lf 909828290536620064) (lf 1515701) (lf 1515701)) (lf 140202833862863) (lf 3506497)) (node (node (lf 14966841503) (lf 139652607492186) (lf 14966841503) (lf 14966841503)) (lf 9371810785588751483038) (lf 16040878283) (lf 3539327))) (node (node (node (lf 352267) (lf 123154631229526) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 1103478677137915946) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14698504387) (lf 2105533)) (node (node (lf 14161207443) (lf 15033794656) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 828753600296828940) (lf 12550856883) (lf 12550856883)) (lf 1843413) (lf 3375389)) (node (node (lf 8043618171440365453450) (lf 9372062984415078187066) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 1044936279760633894) (lf 105015911211163) (lf 105015911211163)) (lf 15101321437) (lf 3375445)) (node (node (lf 12953329821) (lf 134701314785288) (lf 12953329821) (lf 12953329821)) (lf 141300197695665) (lf 16040911023) (lf 100067101294603))) (node (node (node (lf 11610988677) (lf 16643981319) (lf 11610988677) (lf 11610988677)) (node (lf 103915460010125) (lf 134705745166440) (lf 103915460010125) (lf 103915460010125)) (lf 6375989323) (lf 1153061708850118846)) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 828753600967917590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 121510733373595) (lf 3227943)) (node (node (lf 121506572230797) (lf 13422477384) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 936859785516154954) (lf 12684992669) (lf 12684992669)) (lf 1892579) (lf 3440993)) (node (node (lf 11208532131) (lf 1103496267310956556) (lf 11208532131) (lf 11208532131)) (lf 15235326147) (lf 974947) (lf 136350985551883))))) (node (node (node (node (node (lf 155659) (lf 864790088797028363) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 1103473178103300116) (lf 12013854883) (lf 12013854883)) (lf 15235375299) (lf 1666396739890462770)) (node (node (lf 253963) (lf 94568469676060) (lf 253963) (lf 253963)) (node (lf 846773498580074636) (lf 1103492972534120516) (lf 846773498580074636) (lf 846773498580074636)) (lf 14966989007) (lf 17249067233)) (node (node (lf 12147925125) (lf 7822257256844736544822) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578662) (lf 8191210135125922136086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 999920078253867210) (lf 3244331)) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356211759) (lf 1071978769453793374) (lf 35738356211759) (lf 35738356211759)) (lf 1892455) (lf 3457383))) (node (node (node (lf 1409359877) (lf 1144014369366392843) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 1103489671180615706) (lf 56628540203047) (lf 56628540203047)) (lf 15436726472) (lf 8523817079)) (node (node (lf 1140957193) (lf 8265123215508996046876) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 114361557975048) (lf 11745452199) (lf 11745452199)) (lf 15101206673) (lf 3383707)) (node (node (lf 10805764245) (lf 1035927976699150390) (lf 10805764245) (lf 10805764245)) (node (lf 12416639157) (lf 909828290133966874) (lf 12416639157) (lf 12416639157)) (lf 53332690034775) (lf 3391803)) (node (node (lf 6375596055) (lf 15033172054) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 16577781927) (lf 3473785))) (node (node (node (lf 73735) (lf 13422362635) (lf 73735) (lf 73735)) (node (lf 15637880999) (lf 1103503965503078436) (lf 15637880999) (lf 15637880999)) (lf 1663051) (lf 2039929)) (node (node (lf 936845490254913676) (lf 12886310976) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 864788446912544912) (lf 8191020978444014092300) (lf 864788446912544912) (lf 864788446912544912)) (lf 186922681647124) (lf 3195157)) (node (node (lf 102815008792731) (lf 9371846811632964010042) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 828753601907441700) (lf 16711688377) (lf 16711688377)) (lf 1008928926708908190) (lf 3227973)) (node (node (lf 10625756950164884652048) (lf 9372063005305799114848) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 175926223028272) (lf 15973761194) (lf 864776894657298443))) (node (node (node (lf 1663115) (lf 1008926169741606923) (lf 1663115) (lf 1663115)) (node (lf 11745452195) (lf 1103486374122078256) (lf 11745452195) (lf 11745452195)) (lf 14832771213) (lf 2089087)) (node (node (lf 46731190509587) (lf 100067638165556) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 909828289194442764) (lf 1482805) (lf 1482805)) (lf 2040009) (lf 3178785)) (node (node (lf 15944730714125) (lf 1116998268757917760) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 1044936280029069354) (lf 846779546229620890) (lf 846779546229620890)) (lf 141302345490641) (lf 3359063)) (node (node (lf 12953329809) (lf 134703328296968) (lf 12953329809) (lf 12953329809)) (lf 9445602264933595545760) (lf 909417) (lf 109962706092043)))) (node (node (node (node (lf 1138821) (lf 12080021511) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1103509461987557396) (lf 1351717) (lf 1351717)) (lf 13490495683) (lf 2007219)) (node (node (lf 1187979) (lf 1144008873822109724) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 1103509465611436106) (lf 4228259887) (lf 4228259887)) (lf 16040714443) (lf 17248821441)) (node (node (lf 117108525670533) (lf 7379562420672666271798) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 7453205266386399789082) (lf 105015777091735) (lf 105015777091735)) (lf 999919527894007962) (lf 3260721)) (node (node (lf 8117414157133615939724) (lf 139651399532616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705591) (lf 13208400238713586335782) (lf 3506545))) (node (node (node (lf 2483134469) (lf 981886979388424203) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1103473178908606496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535120437257) (lf 8523800679)) (node (node (lf 2214731785) (lf 126454307012636) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 5534689831825006821388) (lf 16040452263) (lf 16040452263)) (lf 6107603027) (lf 3260681)) (node (node (lf 1515671) (lf 119858981978166) (lf 1515671) (lf 1515671)) (node (lf 136902151184567) (lf 1071957876719599642) (lf 136902151184567) (lf 136902151184567)) (lf 52232909938767) (lf 3162431)) (node (node (lf 12819112095) (lf 17046683734) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 7047274569) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 14227767307) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637881009) (lf 134702523793446) (lf 15637881009) (lf 15637881009)) (lf 14698537163) (lf 25233924200)) (node (node (lf 1812127763) (lf 14228488276) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 828747003226963980) (lf 3557187619) (lf 3557187619)) (lf 14295802005) (lf 3227927)) (node (node (lf 120409073885339) (lf 1116994970223034426) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629418) (lf 828755801064947750) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1144036915530023070) (lf 3457353)) (node (node (lf 10625756967207516209168) (lf 9372063008604333998182) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 106115691421857) (lf 1957999) (lf 1008892084880637963))) (node (node (node (lf 1206973497100812292) (lf 1144034160575987723) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390292645) (lf 1103509463866605616) (lf 97318390292645) (lf 97318390292645)) (lf 120960239353996) (lf 1720444884563509310)) (node (node (lf 46732801122309) (lf 105565196386356) (lf 46732801122309) (lf 46732801122309)) (node (lf 103915996995749) (lf 828753600833699860) (lf 103915996995749) (lf 103915996995749)) (lf 1558297154224275530) (lf 3326241)) (node (node (lf 1279038238836817932) (lf 126456722931776) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107373) (lf 909831590682116158) (lf 12685107373) (lf 12685107373)) (lf 15101206689) (lf 3391835)) (node (node (lf 8265006124671624773776) (lf 134705744510984) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1597507) (lf 7449944113) (lf 119858310889483)))) (node (node (node (node (lf 1335435) (lf 1144013269854748683) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 1103478675795738646) (lf 99517413499043) (lf 99517413499043)) (lf 14295801989) (lf 1859795)) (node (node (lf 1302667) (lf 6863008536317934354460) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 1103509466953613406) (lf 7449468971) (lf 7449468971)) (lf 1712209) (lf 3227907)) (node (node (lf 1237015) (lf 9150449851752004452406) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 828755800259641370) (lf 100617327796375) (lf 100617327796375)) (lf 14832853149) (lf 3424565)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (lf 106115691405495) (lf 131407277777063) (lf 3473779))) (node (node (node (lf 4630814725) (lf 900825483422728203) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 1103489671583268896) (lf 15503581351) (lf 15503581351)) (lf 14027399365) (lf 7986667575)) (node (node (lf 5436088337) (lf 1116991675178090548) (lf 5436088337) (lf 5436088337)) (node (lf 1369129474381430800) (lf 6124985642184786214924) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 14698586323) (lf 3195149)) (node (node (lf 101165808402580) (lf 136351656640566) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953526453) (lf 7674593220167616217120) (lf 12953526453) (lf 12953526453)) (lf 123710025195727) (lf 3375425)) (node (node (lf 14966579355) (lf 9150593986731289870426) (lf 14966579355) (lf 14966579355)) (lf 7084410014100092207262) (lf 15638257865) (lf 3408255))) (node (node (node (lf 1138699) (lf 119852807929867) (lf 1138699) (lf 1138699)) (node (lf 127555698294950) (lf 1103503965637296166) (lf 127555698294950) (lf 127555698294950)) (lf 1794251) (lf 9445854497302812360888)) (node (node (lf 14161191059) (lf 1409110) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 8781343810401557757964) (lf 12550840499) (lf 12550840499)) (lf 1540295949585891350) (lf 3195163)) (node (node (lf 6862900449933387776138) (lf 126456320278586) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11584834533905444192282) (lf 909828290939273254) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 193520556818464) (lf 3342667)) (node (node (lf 12953329823) (lf 134700509380616) (lf 12953329823) (lf 12953329823)) (lf 141300197744817) (lf 13503584176538181550126) (lf 1116978477548142603))) (node (node (node (lf 11611021453) (lf 1144037459110920203) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059277) (lf 134703731900490) (lf 103915460059277) (lf 103915460059277)) (lf 5436465227) (lf 140204310388927)) (node (node (lf 12147925139) (lf 12080300084) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 6272586621870053474326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12765570287405265141786) (lf 3309861)) (node (node (lf 86322065875085) (lf 116561655005256) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 1071961177267748926) (lf 12953559197) (lf 12953559197)) (lf 6913024067) (lf 3318163)) (node (node (lf 6644080675) (lf 1103478675124649996) (lf 6644080675) (lf 6644080675)) (lf 1614019) (lf 663601) (lf 1409031)))) (node (node (node (node (lf 1597603) (lf 981884780365135883) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 1103509462121775126) (lf 99517413499013) (lf 99517413499013)) (lf 15503843529) (lf 2040053)) (node (node (lf 1695903) (lf 109961632350236) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 936836688792256520) (lf 11879702699) (lf 11879702699)) (lf 14027448521) (lf 3326211)) (node (node (lf 10671546515) (lf 9150485880549023481910) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 8191120065332397817882) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810645) (lf 3408183)) (node (node (lf 2080595991) (lf 1008926169741606998) (lf 2080595991) (lf 2080595991)) (lf 106115691372719) (lf 15504007335) (lf 3375481))) (node (node (node (lf 11074183301) (lf 1008911876090232843) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 1103478676735262756) (lf 12416508069) (lf 12416508069)) (lf 15638077641) (lf 17114783975)) (node (node (lf 14026940557) (lf 1144014372453990454) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 7010429357724455305228) (lf 12953460909) (lf 12953460909)) (lf 14698569875) (lf 3211535)) (node (node (lf 85231410240267290920763402) (lf 8265006138411358617658) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 936849888300892192) (lf 16711622837) (lf 16711622837)) (lf 140202833862815) (lf 3522881)) (node (node (lf 8191210140627843104918) (lf 9372063002007264231514) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371810785588483047582) (lf 16040878251) (lf 94568470110236))) (node (node (node (lf 614411) (lf 1138774) (lf 614411) (lf 614411)) (node (lf 1342097980609806346) (lf 1103489672254357546) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 14027415749) (lf 2007261)) (node (node (lf 12013756563) (lf 15436447846) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 828755799320117260) (lf 12282388643) (lf 12282388643)) (lf 1745097) (lf 3391773)) (node (node (lf 8043618172539877081226) (lf 109964048269376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 1071957877524906022) (lf 102816351084699) (lf 102816351084699)) (lf 123710025212113) (lf 3391829)) (node (node (lf 15100813469) (lf 134701583253512) (lf 15100813469) (lf 15100813469)) (lf 141300197695649) (lf 17114718415) (lf 100067101990966))) (node (node (node (lf 11611119757) (lf 16643981323) (lf 11611119757) (lf 11611119757)) (node (lf 846773498580123812) (lf 134706147819630) (lf 846773498580123812) (lf 846773498580123812)) (lf 7449731147) (lf 1153061708849987774)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 855785094336987158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 122610245066955) (lf 3260711)) (node (node (lf 88521223348365) (lf 1144024264971305032) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 999913478834339920) (lf 1564735) (lf 1564735)) (lf 15504007363) (lf 3490145)) (node (node (lf 11476967587) (lf 1103503963892465676) (lf 11476967587) (lf 11476967587)) (lf 1663171) (lf 974931) (lf 136350985707640))))))
set_option maxRecDepth 524288 in
private def p25178 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bce3d786f28c0f1e6c30347918f32181a3c2c7970c0d1a7e3c886068af71e142bd400d8d3e003234dc69b00191a6634c800c8d2f1a5c00646958d2a0032349c693001901360578047009931260678049189133462428cd086830db41a04bff86da2ffa5f4c06517d12f7e30f8bde8ad3030c2b442fb8c460bea17ec62305f909b6032826c974f01945d3408180c20202268c62109a10be631182f885ff188c17f42f78c460bda32bc61f0cad2e5e0318b9682b3018c0ac415780c6055a0aec06302b92f263118bc8978f0ffc5e34ca18d0e1992386c2b118d91c1637581c4809b329402646ad8b0600820c5c6ad0f3a1c3415b41898316198c0c446cf851e02d41e282b68d7f068402583051941023638387050f3a1ebc36786bf023a14bc04647338eee1cca1f5c65b0cc60f921f1c3eb0cba0f8a3abc7350ead1b563d686d499c7032c08d4ce180c606dc66d4cdf8242038a115c04b04551b0e361808c99bb031424280a299b7031466cc4870145316662c806e99af0af40514cd5814602f4060819299a7093c2d44cd1887e166c2134ccf808e0132666c6a900a9332e06286bc8ea71ebc3a946bd80ca0a7c0514051808e023435e87ad0d5201440028c36999310bc24e4cc7860a1c02662c02500dd32ee04f80911975330e2b784a8872b19a41ca4cc1808e047265fcc690eb132f635e808c986f30dc11547938f621e4c3034cbb8ade32e621e84a89967011c6594cb7815e01560238054996b04cc0c64cb380520132658c0af051a1c0263cc047189531060238c788e03011c62a87770e0208a400580051881315602386b10da63152385c7770e1532be0dc831a995b028425447478f3a1d1a655c1ff0505316662c808c99531afc04646c7804e011c0578163009e1b1c0784ca799220f32652cc6b038901ae02380a700d6013c651cc690d713286067811a993f12c429384f0993b06d464dc2a30779097602e825c99330e141e34c978f6e1c9e3d887268d771d6c39a86ba992b189c649c52b0e45318603080bd04f23182648c7a30e7530d60468c35009d1a8e3518762991f2f842ab4c8d8c4e192a645c7b70edf1ec43b747a38f4a1e8a362c6c5011932263b587810f751d7e3d8875e990f0b341754c8586620c6a39bc3c70e4b1cdc3924c83847a0c6a640cc2505d131fe318852d0cdd31f616682e898f706d41e04c79886200ac0284c778e361d043d58b9498eb1c6c3a087ab0c9931ce61983ec98e30b441c78350986702ec61946c78d8e1ebc3554c6f859a0d4439287b50f3e192a636c48901451c0e3d687028dfb1e7437e4c6b8dd631a63ce86ac98cf1ed43924c65813e0f02631cc250c95309e613864a8d6f1ebc35b4c618076020262bc05d009607e462b825f0df6317e3d7870498bb07941f64c5b8096315a62cc6bd0f5a1ad2360c6c10119315e0fc822a98ab0134001811a98a7019c628c48301451c46388808c989f1e7436747118d862f3c08d469d8d3a1c42619c06102fe30ca365c7ad0d9531360248029015e312e0268c3d811a30d661a86a88db31e2436c46f9987a1be2624c19f0235311e3d686f88daf1ebc36b4c4587aa0ef2621c6e7038d056e031815a8da31b443c486fe9883046c0268c3f8d9630f63d686a898771ebc3634c398d3a1c0261bc701011a1a74362415f80c603640af4c358f5a1af2619c039010130c65ce86489743018c0af43bb8c4e2e821dcc3bb013a0ee2391c49b0b662f92352c6a50e45300e601872497db0ddc2918bec9853131c3b1864d0d471a8c3d447b38c4e30a4353c6a70f6530be03a8472985b04ec0b54c2b8ec60b34351871905d530a6313866e97eb2fd43924c2785d630963d087158f621c52611c7a10c99306e3118c1a8d431e8c350873b078d1d9e3b386a78d4e1e7c3264c2185660f1a60fc4ad098d307631a84d298370b5417c4c1981ca0baa60bc60505d53056313864c9827070c2ab47378d4e1cda608c761098d303e25784f0981b18cc3374c0b86e2040c1a0471d8f6a1c721a0c61f05ae0d0417c4c098aaa301e3af87b10ef530163d98c038f6a1c4a600c2cb05d52ffe31082d702160be23cac7950c0d1d863d287608edb1db43da86dc97fb18e433e4bfb8ee61e043954bf98eba2fde3da876c97eb1ed43cf4bf38276222a5f8c7b50ecd2fbe37087178f4a1c5a5f6c1e100ea063a5d5c60b17552fae1bb866497d30aa41364be78a2a115c2344be58c922f8e2aa8be18f461e943be4bdf8d0a195a5eec63307160c1a5edc4ad09892f661ce836297af188c19b837305ed2f561b783668e5f1eb43974bd38d122f461ba8664979f1e243684bcd88462f2e2c985990c392f261b682d705ed080e04d802084030804101861c978f122c2104bc5892a028a5e1c0d709812f0628d846e977f06c42a34bbd803a0fec1fe811505e618725ddc51b08e515a62b48bb9890e12a25dbc09d03dd0f6e1ed8bb581820b1a5d9c0f7042e00822b3c2a50bc9157e2b3855f0cc91526242843707ee108a2a2c549013e15125d8c60d175f148c1be8664975b18345d5c3771753148c3324ba7840a09b25d2c51b0cc92e8e2d28b8c9743192c5cfc66d173b1e7c5cdc7b50f652e66315864c972f03840ac4b958c5a19325c9c4b9097600825c8c60105d12e3e1688381069d2e3610282a704752e2e29384b109dd) (q (ReplayFast.packedGroup 6 0x1e843b784dd0fea327c3f64e2d88e211bc25184189c5731d41754e2586ee01840318e2498ef31dc1754e298f421c5463e4e2780ce018c29c850a9c4b14740f2818e9c4712bc2634e1980ce018c2898e189c431c643b18c1e9c3f131c1758e1d8e361d9270dc06100ca0a0a70cc4b70a19381e344867e95d70de410c828495b72b6c5754aed8c5a386256dce0715da059c56d4b0d8f2615d42e54aeb95d62c3270bce1706113866184864d1c2f1a943d54d8b8c46362a70ac4a908dd384e29584f0994700940278ca30f1138460ee83e69c1f0184031851d03be063a706c6a3098d382e68185c89b5b0dd46d64e098cc60fb2575caeb02d22b42703c16302ca2afa702c20904161872701c5271c031dbc3bd85569bff15942a64dfd809607cc3494d1d87ee34726fdc05f08fa1d426fcc29903521b026fbc10705fd37d60da835d02ad37ce317866c9be303046f7c1af014537b60608deb8362028a6f4c493084d379e14f826f1bcb07fc1364de39baa028c03183669bc335ac5ca4ddf991613c26eec0c301762b126edc4ed089937662d2823a9baf1a2c332413f833e033c09f4dd580ca0aa40514dd38196033c5584dd181be2e826e7c027199d373602180209b971a1c33d4dc98afe190c30e4dc785860dd403b82829b8b06cc06c81249b8712442134d9d891636726e0c2d506f60be26dfc1b506ba0aa41db4dbd86ba2fa26ddc7170e7536e61cb82dd06c136de291807f0325354e1bf8d529b5f12b46d74db58a5a31fc6d9c5571b631dfc3dd4daf98fe131c3b087b89b5b0afc1f64dab82060be26d4c21905ed369e085833905f1369628c86649b47034c0ab4da18dbe1dea6cfc2a9077d36761ff84229b3701fc1434d998a56155a6cbc2d706cd13de29884f69b2b12dc2684d93870a0d4a6c8c5710319363e19c82fe9b1b145403f814f0321362e1b986649b130b5417d4d8786e60be26c2c7290e2e321a6c1c26517a936060f283e69ae314546b84d7f8ede14ac6bec77b0aa913ce29584f29af7016c02f8d4f182312bc60887709af30aa41de4d77821e13426bac4970aa935ce26384c501ca10240c984730382125c2ad4d7188ae141a6b7c4b70a0d35b61b786649ad732441e441e383c607540514d698f462e526b3c0ed02dd359630585c49ac7319c36e4d6184ca171a6afc26506c1357616683549ab70afc1f24d5980b601646abc1c302d9355664f8d510ee1354e0e083e69aa31e8c326435785a20e3c1ab4d4f895e13d263dc2a906ba31ea6a6c05f08fe1d426a5c0610176028a583c52317da0ddc0518061031d2bee28a850c95f30fdc21c84208f0b1d3c3c241a18342067c58341a183422be40d38b32834306940d081a915f52c1e0d181a1160d352624881ab1a7e14040f1854699b306c40618cd89a8f00ac0588431009d35162be85c49a8714740c94d41836603640ab4d3f8a022e5a69ec3c50336013269dc1a5060a046a69cc15702b603842834d378d52013a0c0c1810cc91ab62c286ac9a6b007406a80d7085216762ce85a10c3934ce29086648807100c200861c9a630dec17b4d2f8dee1a6a696c6f904551afe18286bf0da208a2695c485084534a621e84269a4f10f421047818f021dc42774d258a4e071a691c1f319661be41144d2185aa0bda68fc4910851347621d84229a3711e43a84d198372028a68bc025085e34560278ca300d9344e15282c69a231ad40364cf1814e33c2687c51f0cc9342e1a682950daa1c0c685800b04b9343605e8279058d342e1a681a1027d34261df82dd06cd341e1cd80a29a0b0a8c0de8cda978b06f45e246f583ea097c37a82109a071794680c57d0b951c360dc870c99ff071c67ec06d0d6e1ba267dc3fb083133e60128165009933a624a8ce8978b0ac45e24cf7997e1272674c67919d133d6166834e99e70c041db4cf1804a333a677c485084133b617487150e720f1a675c27d0cc9310e3a88c4299d30ac42f24ce787ee10a2672c5870851338e1008220999331a40274cc58926028a660c377031932f61fb843b083132c601d80bb04fa06040404c6f8cf20ac41df479189a61dac3c84c5986960f0c1db46b98f621ae262bcc6900a9313600287b0986f0fdc20c4bbd8e7e0f221fdc3fd07f618725d9c1a30ea11ed66678c3f189119ce1588673077d1ec66348cce8deb1bd438343218efe155218cc3190c2a0c82046c1a701191ebe02c8c588f5b012c61b47a58c5a31ba3cec04117791e6e0cc8c4c8f33041c5d9479781663322363c0cd0d8d01ae02c806a8f2b0664671478d833233023c5c19919611e2602c8cc48f0f0a4c62b4053808e014a027c047009d04fe02d813e8453012c114406f80b201ba12fc05d04bd050602d81408287016c0a1444980be1122117c04b045d08b6025822c823b012408e411b8092046a225c05f089501b602c806c889b017c22647818f4a1e523b4c7a50ed11d363d2874c8e431e9439046df8f621b7a34bc79d0d2d1bd63ce86f48d931e7436447518f5a32f2349c7ad0d251d063d687508e7f1d0439f472d8e821cb238dc7410e351b963a086e48eff1e043bf47738f021dca3b5c7810ed51d8e3c087628dc71e04371474f8f1a1e1a39ac78d0e9d1a7e3da869e8af71cd42bd475b8e6a1d6a3bbc7770f151bde3bb86f68ddb1e2437646958f5e1a523a2c7af0e89) (ReplayFast.packedGroup 6 0x3d561548f53836a0ef26bec76f1af93d4609c8d5c894b12940514dd78c3e375a653cca70c993d3e319838b0cd907460e880a29e930eb47a44d738a461e843d4875f0efe35ca7a6c6871c8d3d2e344867a9e9319043414f47870a32345fa8cf497f72fec6a74c25990e30946464f45980230143364f438b6619227a0c5d10b5a0eea79fc31d1e7b06cc06c81589e77193460bc7a10e2a1d7c60b4f399c3a131a79bc0c309513cd6640864e8f471e8c3274f338c5e17443354f3187560c72796c0ed1e593cbe71d8bf909893cb60e18c011e5736ec1e64f29879a32443254f17895a3c5a793c6090cc930a62568c289e4b156c5f0864e980735746018c7c9e471ea43d5877f0e7e3c862ad85f707993c7e1c289589e3b03b460f4f1b8ec61ea46464f19857e0a1a75cc0ed03863ae460f4f1781da30a63158c289d173a2c5ca4c77859603b463b4f158bce19b26f9c5d11be53c4e0d580a29e231c5c6004f0f865a0c62786c1c302d53c2e31c867e8f5f12043d74f0985820a1a783cc970cd9305e60b84c6999302cc6644cff815233fa750c1bb024937e60258df88d7f0a6435f4d35892634d2017c02f00dd39560258ea08347068c72a4e3d8a2a38f2782c0ad00d937c61518df09bff06c46ff44f7896213da6c6c3711b19345e0568d169e0700940354efb8a2e3bea76ac4771da93b3e0db8ece9e0306dc7594dab86f636aa74fc02d1d3d39e62918e789c5b146c7164da786e6369a6ecc2af1bb13bb61c58c0c98df06f4637479580921e525ecc36b17b13bae3448eec9c870b5c7754501836e140269fc1031c852ff60db8d3e974f1a145fe42a7854e2e9a77fc03b04413bf677b88309df7053c2854ef9829e142430d83669def016c02e8d5c9deb125415580a29de7124457c4ef18c2a0d82351c6a3173138fe2dc8e3e9c8b07947224eef85ba0c6a776c3a31cb53bae1b683609dd330fc0274ee7892a06f433c854a845f07e41174ee58d0e19fa4e7c5ad12ad18d631a862b0c62273a771c5af0b662722770c8f112ee03b444f4edf931a16b44c5450181c2140276ec1f3053208a276dc4b70a11368e0db8da29db316040104c318c4e30c43354ed787ee33ba76ac3f108993b4e2ca8e5c8a0b03842828ba09da300dc216840c9d9f1234281854a9d9b160c22a85c49d9707f411d4ec984ca09fa763c1dd06ee1a241f34ec5807a0202761c52303253b063a084489d7f0a346254e9d805a02a474e4ebd8a3e134275dc4af09893ae63af877b0ab51a9e353866a9d6f1bec1154eb58d42193a759c50302b13ac674d84a89d5f0c046df4ead89d61132755c3cd0ab61dfc39e4ea98dee0842753c1a70235331e14680b1198d3a960d28e889d47145423747678c561d9c26947b18f621baa74dc51b1d353a7e0b48e9e9d4301740fc86949d3f02a40364e9d82d233fa74dc56d0cc93a66182878a9d2f1aa466746b9814e009435c4e9583e608a2749c5d1071637ca62dc1f90f591e261498c5a8d731ae43c44cc7834a331a748c62d1d1f318c6004e8d829e0b741b14c7598ea321a745c7a10e2a30025d4c62317513a2614c8cc69d0f00946254e85899e1062741c7b10ea93a0635c806c9cff1a8c5ed4e7d8c4e19aa73dc4570b8939e603f84729cef07cc7314e75991e193a717ce2f0c9d2f7e31c8bde9ce70394738c1c1026d217631e832f10b933b61658cec9cdf0dfc1914e6d8cde0c8619087ba9cd70e2c6068e69878e399e39f87bc9b6f0df46db4ba986f62ea2732c5170cc91de62568c1d0aaa2fc43bc4e63851a1eb2730c6170c360832664c49d19921d623a3c7470ea9397e10184229cbb124c2114e5b8c8219f2280c501174139660408e5786e22ea272ac4ed02850e560d4829d07291b1602481a70d89394e05d81750101101e203861c845f0a4c1174e5181ba0492727cd6b0c9d39360698ba09c97078c7224db986d636e20b6c76d02d939261b586649c8f18fc33d4e1f8d1e2f422ffc5ff0c02387a722c51d0ae5390e1948dc09c0f19041d18e069c8306bc6ea4e3f868a217271ec45708e138ee29584ee9c6f0df403f82829c6b0e2c1e44d0180ce01946804d2d8c7621763468656850311ac0308065057e0864140485984320bfa3ffcd2d009d1566292855888d711ac3f147df97e21352235c46b09ca1f7a3f8c06700ca18442e547df8fbe1ffa235c7df08d61ffa3dfc37305ed11ae346846b06ee187c5d4446b8f7e21743f8834308d6026c04b806310b2151c71a485d80ce018c292885d0a2a142a42ec7f10686217403384e100c200640078e3708321fd63fa846c9c73148c1bb88658d1a187c332485d8c72216442e852b10c91fc63f8809b0132025c03181dd160d33e60cb8cf89c6b04ec59547f1868611ac3f847f58136023c25447f18136025c2a380630fea1efc3f8813b0a4e2caa235c68d068638d432b851500ce018470a8445088611aa70ac09b011e019c0308e149c6f1a342dc86569c6b026c04b806700c6184c31c854d0a1d38ce0f583ec9c632e6c3364e2d80ce018400c800f1c592c3634486648fdb148c23747e98b9e19b23efc7df0fda1fa4168862d1619389e2888e26961b019c032864d0f422c340338063095612bc57d87f08fdb1fb43ef4e2f8f421c5464347ed8a3e018403187ed0f7e0ddc08281908fdb38643f8813b172a))) (q (q (ReplayFast.packedGroup 6 0x42561b88362a127193435387a90efe17a42aa50918e4e37f2847c45715f5423609d8c9ea1170d0c7e0508981da3002843c51717d537f6166835098d712b426941c5815e0714635804e8d3f0b3434f4d37805237f469b50858a261992706ce0d0c91420e1688381060d357e1b78d5ea10335841328f92a05b0de416a832905f13f063448fc0a05701fc815502186f640b2764c517204139163478e4481570dbc764402f815600ba785c6851e15409628b9024a0870db4821471180921c42046c049011941fe0cc900ea0fb10bc015804ea0f71bfc3578ccf000a08aa795cf2b190d0aee16182bb014541e634386210cc9419e343851120cd15fe2bf84209e1718e433d82b11e1536a61bc8da88bc718fc2f1867ca0ef03b4643507586f21992839c0c318d92fbe5f78c86a0e307b48344d6b9ad6192a837c44f0a0d36963438da4a0db0f94835c2a51bd941a61d383a50145419e29c85729f830dac7e04dbb9b7640f2832c52b1819418e030806708e1418603180670a19417e090831ea0bb1864308831ca0b708c410646d78dae1aaa82cc13304ad415e0de83bc81c73f1407150139af206bc0da818e9f3314840828fc281c714845c980e30041268e256901292eb3e644d189b6927724ec4ba50558042052c7e549b181ea337a31ac6351361414e16a8dc8a0a3018c032836687f3019c1fc504f8a963b3c826c1bd06c522e61c5838511713ece3098fb2a04b0534812504b8a9a142a824c29f054a171a823c29f04d941161bf83ba9e0b00c4782504385ae0be2820c1b517413fa616b8fe887f30fe4010503f814209b2807c0cb02393f4e048900e92bb3f4c286493b92ba0e0449d503d870a0f2281dc1490a11038e07e83710296038c096818c9c2f189c70b8c14922f190c5cf861c83b7076c48b5039854216a281bc38512093a867508136a06b024c04883bc81f703ec010503385b20b6c0104b9f85be0b8401049438c4e2e7a353c6270d4d245e4a1838f122d268e29689a2992f0e143378c9706a540c62588531183930c62928c30a05f01fc3f6502d82060bfa783c3851e0e0d4a486c385069d076e1c583851219035e06a80d70c3907460ed81d0a057148c23850299c523232813c3851be5409625f8508936318a44d84d078732341a811cdc5031940860a7850ca03f024c04883bea03b08c418f501b87ee1092737c6311cdd362e3478d8aa033401c17b501787160f1a80ac0af009d404e3188c890cd5404619d83e69bbf18c429884b11bbe19aa807c0950a9d403625384a101453b662bf8ed89f3b3e740104e6f97e22e6c258853109aa19bc08b8e6ea01710442684c8999121352804c11706313d8663f8f610f711f7e3ef879ea00f085410e8020a00b14ac7098c8b1819400e3a086b49f0718b47c14fe79fce1c4a800c631096214c46ef866e9fff1a147858ff50a8d3ff603d8ec29ff704e40c64db39b6619ba696c3451a593fe6080807b032136ee6dd82ea9fef0cfc2dc8bde9feb1a145d384951e153fce2468546894b127c25245578a4e155a7f8c40308513fbe04a854c973f2e7c3264d558c5635527f6c63f0cf93fae19e8daa9c630dfc718875c9fd30ce46d54fe797ee13c27f2c52d1e651e3e3bf878e9fc70d245ef4fe18692195a6cfc3671b3e0d8a65ac13519693f7e1bf8df28e871a4c3a1840c9fbb149433f4fdb86863b1a5f1cbe30c99384e2578e129fb307741f14fd7859618b41834fd5890e113c2344fd3891a15327e8cfc506c135f664f85271af93f3e246848f1ef13f360d7818c9f970d8c1b280651f893f26031806506c93f1e04a85469f8b0b8c17280209f87018c0308190922318b4315891097b32f647db4fc1873a0f9a7dfc10509a13ef62388fbb817e12a27dcc3610b7e18727dbc689073a19fa73ec52d064239f27c3c1051f0d30662558605183139a6734866c9f6b14c473e4fb38b523ec624984209f5f3d3c1c58e689f5b14b46184c19983213427d5c44509513ea609c84f49f4f16d432b4d2d8b6a34b27d2c2dd075a0d8a7d1c2dd075a0d82797c4af1e5d3de63428f789f4300e40404f638a563d8a7cfc38b18fd3e7632185810c393e6e01c80bd01013e66298852b13513e5e28f807b082e11ca794c1c31e513e5629889a69f2718641b04f91991e19327c7c3311ddd3e3605a8e769f17187c16e863d0c391a86350864a9f132f8c64643cd85660f32617c523185d3e1e0ee81929f0b010c20c4f8385961e4c6114eef84723bba684c1591a120d927c0c52d0cd53dfe31e832f063530861bf8c208ed71dac31884ad0a5a134a7bec643063d3ce62568f39180132066408b94879b07041e64f7b8666195a7bcc6390cf53be616582e8880f145c1b88ef8880b10142034f778c1a19927bac36b05ba0e5c1b14eef8c863bba79dc0ed1aaf17fc79d43cb8dca1cfc0e1836f17aa0d8409c837f1aae0f2c03482b305052f6630a8bd89ee70eb4320867e977b2ef43de4d0982b23422778cef10cfd32061658c809ee301f41414f6f9ace358c77b4d7b81da35ea7b6cc8705d60b2c4854f1986ea3c627b5c13b113d3da62f583c69ecf03e466f4f65813e0efa5f0c55717c219227b1c52d134138060e18e009aef147c20b8d769ec3189c6a8486586ea21927afc49b0ab53d761c08de09eb71a147854f59871637827abc1dd1b6d) (ReplayFast.packedGroup 6 0x2b1c240919500522ad411e918901622aea8cac1b1158e120414e8049032a312c0589187a3162aea8c2c1bd158e12040da8ab1032a027c54d80af230e46128c8d18b2321464e6248ab0a3232aec54d8abf078a0a3c057918fa2a2438c55a518da2fa462e1218abca313016c0ca9171a2e231e28c3c09f01220a5c14e829115722afc55d8e410372090c09b518580b6460e63c802b23032be45604e978f5a1d440028e96a2ff21ec05182a322fb17bc55d517b816630d28bcc5a5003e45d28bbc5a522eb124c2145173837204928b8c02922c545be23b83f1089145b655d916b849e2af28b4cce91595459e75b8ac2a2cb0f446374c598516438c62c825ca25b06f433c85c1225a153a8b1cabd047e2ad28b0c19b051e1d428afc05d052a1b02095c12b15793736042847708f211ec5618ac71596019c75b906b0df22aea665c28d05262aec6658ab887f70fec6e6515d825a2aba005c00b0451456e059804ea2b3048c18e5157861a2af2137c095055209bc1634c5b80ba316a8aacab91b7e2ac28a9c45f158137fe2c487ff229133365628587051a1ffc43d82b313e6014423d847915962b1c37c8ab3018e2f1455f8e99155e06ec66647ff800200243ff46f98b2a2b2443d85dd19b216545648ac5153610cc2d28ab70b0e06c44f98dff157e33345578ef3060a2b0486d86f91a8d33362c391530602436c6238ccc9bff124433c8dfea2a7049472880db0b39454611f8abca29f091c55e4f1f825e2af2765cd851bf910ee21d8ed296730df403981929193154c59c48c59e3e25c2460c963070a252245fc93912e60e044ad48bb917624541c7894091770e2c1c2890a917322e445d88c1071e232245cc8b9117e0e04462493b9d9609620edc1db127524fe5ca89389227244c1c7893e97ab0dbc5ea503b8a2e40ea8a6c52308d1328e0538ca2a29700e408a514985360142692c19f179e1b64376811d1a4a050235fc1f30d7d43e601e90f897ab2f540da8360a28f083c0554909870a0e2c484514581be055a81bc38b206d450e2728544a283070c616513d822244f289fc23904ad44f61bd85211f85382e0818fc286d3019c032806306ca0da4331861b0a1921ee6808e0b0b5a21ea5facb9517ea2e3a575c06100ca2baa89dc51d194138d671a8eeca097026c04b806700c6412a89cc06100ca1974142513786d6414289ac12918350a066cb82809b770b346dd513380ca018c16e8bd4a263026404782c6a25f026404b846b076d44b62a685110a1944ae03380650b9544a60b281c6a24f019403191249ab70dd46ad512586d60d926cbc06500c60db46cb4e0b91020d240328067013602642d58bdf1c15448e6ce8d2b08dd448610c9020a23f007425e90c195f64304283511d86de09cc1518367036a028a7e5c1dd020a36da29bc02102aa3f2a227c44f0a6e141a88dc379043209fa88cc5b7178d442e217910aa22f11442e251158c3e08e42dd51138b5a23fa888c503177d443e05980b114d507ee0f981fb05d1318e3168c631df144361328db8a2172a3402190f8a2130a6c1468a70a20f07cc882c28d0455440e12689e2a203187c311890101da22c287fc23b04a143f6059907ca1eb43d447b50fb8c5a35aa87cc621186d43de30f8621133543d607688a299ab197c3308cd4a1e702f40c9506d8afa171a7fac39d1fea3d6c5d3836b0d1241b2878c3451ab541b68368fc0a1df15f42ec85c69a6718841be8d32a1db1a241ba83a31ab5368e57d8da30a0d43ae0588cb2a0d712548354f7b8c7a3dea874c4571df541360db904ca1cf18fc2ec85a8a1cb14542834a9f816202d405c8a9e8397154c0e546c3808e02c414586c2a1c7062c6594f67896e0b740aa8f66a10b18848424be58c56149c5f24c898c62322433750e18a2214740ac474787e211243a3840ca1bb0e3c168834e961709941b283610c32037c78085ca95b343745858ad8a1bf14842684d21864e3482839c065055641ca86ec16915b1436e14c822ca1b3029c02750d7890a109a39bcb8f07021cda86ac68920d219fa71ace671c692b6656c8163159d2c2e0b38b0a8e1f1bb438750d3819e0472868c0cf0281099e2ee82670b8d433e1bb818ea19b381413650cb836a0d7469c47b18f62073a026c3c3009943260cc81c4a18f38145f450c5886e3b5a861c2d106a143060db8156959b017402d8acc8d2f0a4c34b500f8b0e07cc1154eb789160ffc2144e558b5a163a2ebc4810bad0c2e024804b06151a5e72a8eb68967313c34b84b3201d42fe28885390a1142f608582fe8d471a8c5ed50bba066008407b82f8a1730db417e50b78a4a141a78dc4ad1e36131a6e0c1111b81414e31190528f0b1e142c650b58952114423850ad86e642b2859c2bf015542c622e85069fb30cb47ec50af864a306a856c3251a4139fe02183f898a339fc60a418389da2c4a061c1ab00c6030c628418183060602622c1af188942ae0bb8158986b011c61a50a9804e03340b180af02821b5c02743d9819a065c0a0420b84da082c2e243cf87b20f3c3325091a1221ce276dc5131db51d2e3af874aa14f1a241bb90a58c4234ca851ce21190d3f761bf8fdca14302c40274c8f991e2e6263ac62b18e9427e0578795004e3ba284ec2930de9426e2be8d609983077466050999cce40f284bc5f70ab512d606584b509a9)) (q (ReplayFast.packedGroup 6 0x2afa137c48d222108be6df8c7b0d12391a064c6791fa501461178051156e16942cd8acb231a2b22028ca9b045e161c06483011e3e2abc00e830500a22afc55e8083034e06640cf8ac715662ac424883d31b7e2ae43c48c470d521c42028c01d002a3c7c55780c9060a2afc774822f0b0e10a454d8bcd0602050c55e8c3915760f4466e8ac5187e316c55c8dbf1562016c3d6805103e610ac55a826f084130e654d8429045e161c774801d0a5e30e4249842108561ffc0284c39959617bc5648acb003a17c46ff8ac4979b0a8c1548abb157214bc62d4429953610a40428475003a1c4602a842b084110a623a80c906023c7c55786a9188e1c44562847b08f237345658ac718722adc1828429157e2af48b280c68e23007423a8d26885308bc2c380c91e3e2abc0a183050f122afc6ea8ab8845f007411784288da717c48b4422f890a2b1461f8f1f155e012423a8491158e069c774848b1586017c3a886a9003a109421c8ac120fa2a6a064c22f09222b1c78f8aaf08ea069c2428ac5187e0324774848b1586017c388422f803a10845e68bcf0d5e2a6c3698ab7045e2aec21c84411a8e2b0261cc47b19c908be0a1822f054231b467246d395362f345e786af0da630e42158ee92142452455d8085045d45262158ee92292013a850d0a1229300141144bcd9e3e2abc00e814313e62f3455f9149011206640cf8ab31562037c070842922da16745628ddd159610fc8bf8ac8a2db08bc55d801d13e610a42ce91538be22b2a8a4cf1f155e032408d4bcd9e3e2abc06481a5023508be78f8aaf00923ba400e8bcd05420a8c14f8ab7157e2ae40d2805d045e1b0461f8d2715892f3678f8aaf1dd2032400e8015028627cc0518cdd014a03045628a9b1566066408d8711179e016c00086af1562013c06f80e1085610cc5e68ac8a25b462c55b4ce5a25a2b2a117c6fd19ca08ba6a3cd471591169e182822883470d2c0d1459f8b3e169c30e4fab8a9e13fc281908e9dd33ba48968fab159544b600e91769f573ba414891869dd32adc1498ab905322afc7d5835d1dd20a6c565814322922b1c33c912d097e153a8a4cab705262ae414d8acb0b822b0c14c8abf1f560d74558834b0116032427681a30db61d5c2254fab956e0a3455d8143002a0a247748299157e028c1498ab905362b2c00e801b17d20b0c6bc85d922e93ba655b829b09262b2a665c29b1596050c2448cca9da719ec30885c49bff10fc6774d23988e1aa46594c6d88f611fc5628ac300ce3372188c47b053a1b02113c2a518d9050e54d822702862b1404f842f2301089e0a18ac5187e089c23c8ac7233e2a6a113ca9b02862b1461f8311156e089c02d8001000e2ac40d981b5155e2afc7748d3a844f050c562822719ef17cc56442279a462acc0a18ac5187e0c4455b809f1bfe2b2c2ca8d1d1582089c14c8abf037a2b1c83e855319ed089e0a18ac5187e089c1888ab7032a01426ffc143158a30fc1138311156e06548a44d2382862b1461f822706222adc0ca81ab035e2a6c5588abf00b60a640284c3f81662a6a113ca9b0b0e065404f82271bfe108c6ce83f715862b0402f8d22844f0c4455b8299044e2afc61f919c9bff0c4455b8195088210e45648ac11bfe00ac5658c3500ba017c8ca8ab89a4700ac61a4c41860a3b720a1ca9b06222adc025819502862b246208abf035e06d40de8ab315622b1c057805b087e348c55e824f1dae2aec560828d1ba700ac6254d23890211f45658d23158531060a18ac9188245b2691c3ff1da531066208aaf035a2acc05781431592065404f8091078a348c0e685511f55348e6208aaf035a2acc05781b31562016c0dd8ac706222adc14c804b032a1b9c376875120f6161c8c24cbb99862aca620c311156e0c1414c8143159232ec8c98ab3015e3a646918c4099771b4c61c8311156e0c140a18ac9032a3a2476e80b118832ad41258aba8287050c0578cbb156530fe61f8054828710f48c88ac3233e2b1c8a9809f028631048c0414380be0c4455b804b032a027c04886a90d5e31a436586d51bf61bb46fc8293051a2afc0d781b9036a46745598aaf156212a46e984ed0aa2050c39b81cca32310f48c84dff853637fa8c8c3ff013e10828a9c085233e2b1c23e8ac3232210c48a95191a3362b2c042919f158e4644354847d1586013c0159152a33f0c4455b8195037606f455791979d122afa8c8cc4701160c4455b91910b0e1e241168ab9232e2abc1828abf037a2b1c23e9198a32f06ec563847d232b17045615191810a0c4455b819523222afc8c28ac703763a245575191837a2b1c23e9166a30b11f4561843d1b390c468c383110a5f02c454d431186222afc1478a9b232e1ac434e9195158e31a4023919f0daa1b2c8c88ab30a5e0ada188c31103722abc8c28acb22f345e46ec452f832a06b40d581af23262abc5588dd3157e0e1c1c0811d00b6050c29786c0a33f1aa454d9197a32e2b241228241157643ac55a5197a30e027c6a391808623454455a8311230d464e0d681ab23250c4654d8029060202c466786a90d96467455e8311155e1ed48cb519d837206d48c9d193155d46560de81b12329466e23d847f158a46665619189887a2f1a8c2d189035e46145595189a312016c8cbcab1035646568c88ab2a3132a6c55f829d23222acc0d581b11562) (ReplayFast.packedGroup 6 0x5e1b990ae8013179424785ca800f01841b8807b20a9000e2288d448003000455b918b00062aea000cabd0002332c562828d1576093c67b400380020a3c55f828b15720a44565828d156e455c5d14001800600040038dcd1bb9001e00080090006031c8cc8f1f155e11fc23e80068013005c00080891e3e2abc00180a501262a6c0a180c518da2b14565847900122b1c55b8abd22ca465a00bc00101123c7c5578003014a2a6c18080170e022ada00bc009158a334456480171596169421e8de8802f000c0048ac5018a45f2004c47908f62b1c56585a5187d001e5658017158d001616b90b880033c7c557800704ba001c0048005156e000418980031bba3c7c55781a7158e067c55889f3187e35242cf40018006001c09e86a90e063c7c557819f156200240028ab70002008c55d80a501262a6c0288143010e2ae40429162810f37d40f08dbe810b07d462c40078012001455b8001000602948b88a9a80033c7c5578003014a024c54d8051028627cc02e805f00b6021c000800715722b0c5588ccf040a0d746fa86a91b7a2e8436584fd02362ce41e78cf2800b000c0528085157604ac1e1818b0006029454d8ccf027a0004002412b810a2aec004812b000a000c78f8aaf03322acc6ee81a7158e00242fc85f10dfe1b4a09ec0031e3e2abc0cc8ab31bba069c56380a5153641f47798ac0800b000c05280951536011c3a886c118961aa437e800500aa08ac2158587084d04ae78f8aaf0006029454d805d00b6021c55c8ab11d5e1c02042c0091e3e2abc00180a51536030455981990e022af418083d10046017402d915480473c7c557800301822acc0cc80a5012a460c54d40099e3e2abc00180a515362afc0d28085230e000c0528a9b1e3e2abc55f81a5010a3c7c5578abf034a2a6c0238003014a00243a886a902562b0409e802300522ad40fe8003011e01441fb8020827b3c7c5578abf034a2a6c0238003014a0024625412b953600ac09e4009957e3c7c5578001001204ac55a813d0d52311c2d39151156d04f600180a5199e2a6a095c05f15860acc78f8aaf157e069400180a51536083c1378ab31bba04ac55b8305027a094c560839388862f1a095c003157e09bc559812b1bb909be54d805b1562017c561800700023c7c55781a5000602940288143078a34f465981610d521abc0ab8f010e5e1b2c376834b158e1e340e6852d072508b62b2826e827b00ac87e842f186a1aa40048c470451000e2248003092233345634003800611241168aaf034a2afc0cf8ab100c6069c5638bc5159604f42f88ac4845b04f456283d3000630e455b828d153601440a18125060214bc3548c47045208b400285871d6e339c5618d27158114be09e8ac51536000c29790fd00aa2b04215858987ee1082224c13d158a0f4c0018c39156e0a3454d852f08922b04015842f186a1ffc02f858722cd112637c8ab900ca0f4c0018c39156e0a3454d852f008e050c1fb84490d82017c561848b01460aac56585890b0e1ffc3d6c42b178d162602f8ac3091630e455b8d1d10f21624564444988921084001813d158a124c8a946f9827a2b141e9800318722adc1468a9b0a5e011c02e8c5b0d82161c63490fd15820fdc2248e5d22a5112654d813d158a31a487e8439158104f654d80030a5e04f42c38549158200ac741843d090a04f42c3842307de462456183d3089109760cc8ab2827b46245618485028610f45e686f91baa2ae461c8ab703f20f4c001828d00a21e2437d8c5f0ea609741a5844b09d604f43d64bcda3122b0c02f8bcd000630e455b828d0a5e4624561805f1536011c1e985870a92374c5604bcd87a6000c61c8ab7051a2a6c29780471d2d1be655f81a903362b1c2b48ab287a73c7c557847500062a6c0a1919b15961be4563847908fa2b14561843d18a60f4c65d46f9a3362b2c78f8aaf000614bc7798ac1179a2b1421e80170df237a25e6ca9b005602240018c39156e11dc217915b15861aa45e68eb6987330e41578acb0006453c2f78ac8987330e45628143090a028c00c887b1592166c21f8d2a9873000c095c2b3229e30e456440039576000c0954d27885e0fc48ad8cdd9d821aa2662c1f30052456c37bc2110dee1ac2001d12d000621ec0a18589198a2b2a001cd27159621ec54d814319ba2adc6a386bd01462ae400182a300ba1e2455f86fd188e1aa402a8a9b08622b04779919b1bf22b1a66ecd2715960a8443d814319b9351e43d81430142337666e85ed1589349e43d8143198b0a946624ce585221b02666c19d034e45745594c3f9b861104564918b187317e455d431786620f8a103c207062e08ea5e6c497051a14bc02385870ffe1d44666847b0dff2b242ca8aca887716542dd429f87ee10ea095d16b1591000e54d80af156604ac557852f15760a8455b82a3157e0c141528acb0b120a7c55c8789188e1aa437f8bcf187e2b14041811b0006014c21584311dae2b023d6cba115611c460ce8dfa88530f140e64227818a089a042ce89156d005e00b8143010a0a9466d401780a2005c007801910f62b242ca843f1cbd02165598a9b15761c4455b8429157e0f1454d80850116463a214c561028610a2388c0850112022c0a1878b1d320c0455f8c6f078610a42a881cd19d21bb42c3907a885319e423a854c87a70abc1588ab71d32)))) (q (q (ReplayFast.packedGroup 6 0x410c0988fc0839314ac2784083839e020c0e44da58c4236926cac5131b293a361b88e8ca2bb0df413f4d9b86fa366a7f6c6871fd9456e73d86171ae1455e2bb8dfaa2ab09946c183650c1e186416e81bd0cca19cc6b05153896e2e5a665c36b073a3f246654da79b4e1e548a982db22aa401a6bec13b1af945561ff834310b2369c30d86190c2a2ffc31090cc8e0b41a438247e986861fa28a9c37302160ce460d8280a19b17142e582ab219945461bf8704a29f06f472383b89e27018c78951498cb219841f65147876e3d2c1e04ad380b2017c5695145938626b44cd8daf139944b609d9000a253025c6cb83bc925718ac49546bb88ee127435d806ea2432e4c26845e38d0e178a88fc61d222312fc25e8020a1e30ce41f150ed84de123c6b050e78566451a36bc3d90dae4292870c58504c6171a86dc36f04ca0a0a42cc37910b13bd60328ef49767016c5d950d9836a0d6c8a250d38122027c2544f959f2a27124bfc52b0a4e25fa714ce290c91343e3108d0ea1730dac1b04b9d972a2e747a7418981ea0622857c67d20d619fa855c1890326145c82050a99f3a145478f9032a14b009c0578ccea143017414586c0980b031425443259c0e0e8c1928c04977b2ef46f950918c2a18642d44ec588de3b14234507d97b61d2c21a507b84c6161482d507588ae3512792c1391e4941561708cdea0a71614106504f81da388a70ece1d1c4540f609d8a9c8e531ca43b08e22928f40dc4a3503b8a4a304a700ce01181d408e714864e99230e146484f25a1220f22149c49b0b663c920fcc29303f2097a648c3c919223232810c25b20d93f9e00e801302292fbe09d80ed17dd241e2ee8d4491cb04ec7f38c86912f239444b80ed120d32f60218cbca023084c10d80208e1f02d415b870f039930ae6158e2296230dfc18e4af7815e3a9254ec38121851e2e58a8b0916222bdc3c58a9ca01723f444981c311dd2fbe5f7816a9e233c443704ffb9292422444d4ff98b86187214ac299052a2d3a7f9c16320793f561c287b2917f267479d88b2917722ec45f4fbf870a37f27d9c8eb1292226c79d895881b7036c8b94f45871e3d127cec0df02b93e46258853109a53e261c78c7e9f030e3c6064f7f89be2f1c7d886190b8924ae3168627125526fe4ba89be81f303e408480209d0f065c7434f71832e42a22d3c2990b4d3cc63188f809e3f114c88f4b0b86de2c2a774c37521e11b0e02e86c29dbf02c402a4e978c2e3a5a742c60b1d091bee06286fa9daf147c8054ec1867a448275fc32b21d93af62be90e684cf16041334eaf804a4362622c2a318890f660b183d88c6b191c31a4d6f8a2635ba566c0591599057e0d9815e9d5712348274e9986e2415274bc4bd1f6518d63138634930b148c7fc49818a2a3f524bcc979130a14b44c04e89978e3b5c237493b9276095a369c5030da53a1e05491289a77067c869400b989e1bf40058d3a9d0b184430c8abc9d0715542778497088e4532733c4ad1ae5397e0e18eaa9c6b12dc1f44e118a5a39b26ffc5e91f1137ee2bc87429bf30cac3824ccd8a2a2f4a382c68919991b261af8f711f8913562928be0896b12b4315864d1f221e843cf87a90ebe2fc43bf8c1f17b6135425a8555006a066407880b70d921c12565c377159537d60e18e349bdf18c41c28c991cce19ba3efc7df0c9137ae28d8ca09bbb19047d282dd075a3cfa278c4af1c4613c46edc0e51ff5374e5e384689b9b08e47874dbd8a3635b26d0c3812186058c6f04d8f855e095a6c0ccd1171a0d820b5c0ed02d5352624d84349a8f016402380a71d0d1bee24484a8805f1bec35b802e9a7b0ca485d81071835349e22b865b0b96172430b86710a0d150e69380a30a864352693c5411a3b177c7a54d1b8bb2351267bc5cb0b8a33ce15585e499cf01047424ce584a23346156823a8d2f07e434b4c2d985a36842ab46558caa199237fc3a30dfd3336602867e99970e746028fb68fd3079c62f45fd8aea17f43f485c6997707d430b908e990738a460a4c6d870a31fa62fc2c507d9316e256862b1c1931660cc81c6987f12dc22b8da309a130e634683732021301634483e707ca41ac33e4bcd82ae05740db85069747100c2104ba1808233ea5b3c03d19f52ce63478e4895970cb4708496187020e3c4b04ac988fa376a563c03f00760642562c0471d7d07be047809703dd2b0e19f8da895830b548298f9c957f034c0ac4abd880610924e3c975138d2aee7718ede8a7714ec81d4ab98b6e096255bc01f04da0aac7664ab586ba1402559c33d20412ac6132836f05092abe8708ca0800b04340024a9b9df230147a749f382460b7479842fd86f240cc17e47ff882e3af23cac3731b1d1e3616a8329020e0bea397c37d03190d365ba8b67069a2cb2381d0351a311c061bc82191a411bfe1b982d5215a0c9464183e4800b087c00246f980ce12346f546d3836e3fca2cfc68f06ee3602297c68d10ba3dfc12283e4899303b461584c889fb1454224c62320e90fa62908fbe87a7408c09b43d1837a1532137c2650b95097671e841103fb00842c2826b03eb115c2e5418b80422e4c20890de8287196c2348471017e020209ec371214904ae30c86110635046e23c81a90ea1031e1588dee8113034c8554087816a3392042c3050f2a1b4486d405186ee0fa2011c0b71a35) (q (ReplayFast.packedGroup 6 0x154419e82e71236068459d893d01ee041c0ae8aa3164a02bc02a86af0d661bb43ad8e8715ca02047e984a716e621145b8493d95e22cec09b8aa31b8a1b1c59241a183b215bc09685650262056c5b88aa316e606845788b250166166c2ca8047004e11e402d8b5316ee0a6c625491b867a188c1bc821910b236a46808e9b169204c408381291f3a40cc5b88b3b15462bfc59283ef016e016c0678d370b362d4a487c9471236243a48fc0eb09d23fac5598215043a3b0419e810306f6147470781df217606346e8809d013e379422a8d031d99246e4a38961127924662ed8002920b248448f890f120a246c48c85311fa9251e4a38381206e24826fdcbc71a8905b60b684f4827b0d0c6ad40eb827a03ac31088cb0a3e2f4a6d3c10b1b4d1d262fa85f31cbd04f607584e112be1d2409e8dfa8d070dfc29286829bf7263444f898712fa37ec0e1862b0bea329a6fdc98d12be227c4c3864f03863c8a6fcc5d91b190ae615c82c1014536367668420976f024c5db46838c7e17643414cd7828e0aea586c68907aa42ba09ec13d06ee03ac29086211619303e1d1912f20d105ae1bb8528827b05ac0758c0f0d0a04f2607c8cb01d605ac1b88c0f0a42041403f8d8d032204e466b4d8f9df230041078cbb81ca0f32607c52120f105ae65d884902d5062e22b8d1a82d705ac607818b01d604144a2898d12be23c4166864f1e6a1eac107873f11960f366db83cd1b3505ae0c580eb020a14840b589449ae70a9c877416b931a257c4be891d11e22e641c087a10f561c9c39f816a87070df41c147a3928a26344af891d0f4623c266bccd71319062e0758feb05b20b6c0888ab3043a062a6a8c2a51b1d350e30d8ba283c7392c0f180a3017e350a3b2c1b51f991d2626e80ea82d737f43a483c881d703ac0b5839d224e1d941a28ff499af261c4be8d5513051d963b284e8955f0b1466b476582d603ac0f5908a89fb14e45574171980e155a0b5c97712be354427e8d7301d6261c44f88f11dc2070c3b286e102d605c4465813900d20dbc86d8fa505663cb448e47658ec2307c4be44fd9aa235cc27e889f130e03ac16b897d0682039460f876511960f2e13283ca9ae7139427e4d5189fa1a1430f8e5701d5349e16b833d1b511c2e3568d6089fb13f43858d270a2a26344af897d130e227c4c181c31a7b155c69e877c9a4f146c27e470b8a4613f63858d7301d626344af897d130e227c27e862b038635443be85571196260c22482651a4d35ce38580eb06e226344be8987095a232c03f8d7304ca2e547d1891c9a7b18ac6a84d398a7235c2385c0eb131a1c2c27e862306da3282385c6870e162ea4478470b9aae039438588ca8e5303b485144fd931a25f47708c2881d725dc4658d3901d61ca4342894509fa23c477090a312f934e63948cbb8d0a187c5d788ca985b34e428540c380fe36dc73c902b01860642607c5ab081a2aea5f7c3c704b60acc71b4b8f953a2e3c423c13904b632ea422c47909391ca6075872909d11e8e1c0862d059a309c3d290fb01ca1d2609c81c10e5e232a394c6870a721454465845722e235c428581f50c262ec48658ee484bf0df403f902b0322111c7d440eb92ee232c12f80eb0d0a187c1ba8baf128a1d2431c8983109223c4770889f059a04ec3948351068e45423a4c0eb04be0cec3428375057e21643a3c13107d9097e4bb80eb128a232c4c1861f0d0a097c5d7895f1dc2227c272898712fa070c616425f9196260c30f83791bd61a145d7895f113e261c09d8e010a4e25f2075c97704be03ac2d5894513061bfc47888cb0d120dd415f834307da07040ee8bef113d1bfe4658337057e086412c43258c821bfa075c25f13062514424898d11960dd407588f1059a0c9448e85298c820e8c6fc432591e218b461380e51eae3b82075c4af10921a243118325175237ac48e889f130e18b409d8e0d0c9203ac3d0875f0ede3aec6078d4f0a521d1a12fc25f12ed1c2e0ef8db6870701fc142425f930625144c6895f231a247412f898b11960e0c2e9c5ab081b08e475e43839a36111c25783830a4a13bc3d18770870717648708d1b08aa190442491670d0619741bf8d3d11e20b348c5864e84bf260c4a2918d123a19044c684af108e21142d686290706383432480e50f42232c3af876f04be3aec2e980350e8e13bc27a8525027204ec33d889f0cb6197403f8190870726344a28983108e21142e7825f8c5212bc70686490f421e9c393875f0e9e3aec01a858d0c0615e42bb840d1bf61d24066870b06a20d541c1825ea31b2634168838111962e548c5c7a10f561c9c39f8351069e0f1c09d825b056638dc44f4bf99d762fe427743258c820c928c3c57d0bb217328aac36f22a94616208841703f93e4e1328f9304dd097612e84171c79460e82480bd058d46068be835d211d45fe24a854ca2fb115c0fa85c90afa33a28bbcd7121d2185c8b94efb9df6170420351738a2a115c0fa90cb0a1542c688890b1004145c628885390c2e184428385bd1b9507f6847815503f93e3e1d68f8ea2db1ab430e516b81ee40628b4c5d92135372e29c8dca9f6f08548038583223d2f6603990da955f3edc304836b17b205540a98aaea2cf1764723516586860f8a8b1c07f1c7903ee08680fa9b171a3c0f583e698bb146c6c544f18d1e0ddc62e41cf8672) (ReplayFast.packedGroup 6 0x18845c9891695ff04d4096831e95830ecc05149cf87520eac05141ed822607b24d1c3f71f61250e2a681b70a1915fe2d484910afd246e2348b6708dd1e6607d81928d4f06f405145db81a605722c0ce07092a3baa25ac2dd072e3cfc7ba41ed81fe008200bc0170b0106260f6832b058a0f8a00bc5b3002e0624271897c8313062462585b3096a005c271890f128a1a9c4c1891b0bb51a9e25a801709c6190c11c832b0ba6312c2d585111d2e2f1c86045e78c8608e419885d30c461e3456045db8bce377a2e9c2e120bd12d625a85818c8e2aec2718016896b06246258d3f0b0106262d980170312138c4af41898b66005c19884e3121e2bfc1bf83851dde251200bc189002e16b44e08d3f0ba612d44b545d38312005c4d385d30f3227122e9c5ad13822e643cf864304722bfc1bf838512a60b747468e6f136912d662585808313005c69f81890d4e005c1bb887b0a5216b425a89cb164a26aa25ac37710f614a419683c30969160611c864306ee077419685ab227e095415f85d30c2e1864305858102560c7c6718eff0242040485545d3865a176a25ac5b302c2174c478890311ee14b425a89a28ba708e42d585d3041e09522e9c5d3135e320c4a645d38472190c5cc87a10e2a31f44ad8f610e060dfc2e790911909062635385ad002e06244e788ff12de16b44d585ad173231d43d087ab01ca1c5439f8c7d041e0f3446f41898ba606223a4c0fd2241062619882390c861a9c0c48c85063216ac11c90910b9e16cc3a48945121e257c1c289428e9316ac11c90910b9e045c43d841d09be2e7c12a821b0e92238c4a18703070a25323a4c74912e506262d9801706fe06244878aff12bd062611c887b0b56107489f818904a9268e26f88f28e9325944b1852d1345062681a82a3188a32741638d0d03124042353c0170e920e5c74683710b5a21ec2948c4b139626e4313852b0d4e17b45f147498662005c2d6874912de16b45a4837f075a2bfc4e54b4985ba3a3484a89b9027235544d54aff982a1eac39f89430f4b17bc1e347499dde0dfc2d987a51dde0dfc1d682390c860b7418f812110f616ac20e82552022238c7b088d6802f005c3a48b4915fd312e1cb832b1ddd2d262d689c1066208e4321841d05ba0c7c43d85ab0242095480888dc967719047db8ddc8e93005c3a485ad115e0cc4777837f075a33244594749802e16b43a48397065636e4777826511bd1d262d68b3b0e9225ba59dc5ab0be617d42f3840d18951e963d2890e8bb721ec2d585da964b17cc2f38e7c8bb7190c11c913f0b520af416285db164a0e840514b2590f616ac12b8319058a048c051478d843a1e3200bc6470b56005c55d82390c8615f42d485cf15fe16cc487870312f92bfe2d989868e0714b4353401789be21ec3818aff1692005c467888b1e7622d200bd0ad002e188c321857d083a035c8034aff8e0616b43808aff06560afc2d5913e8e072c9443d85ab167623745a486430afa08e42d485db0bba1c0c2f988cf111622d44638eb911ad1c0e16a8327063e1c0c18d4b3b964a191c59d87011f6616b457f8cc1116622741c28cc99ec2228a57fcaff133133065928b3b0b56190c2be82390b52173c2f985f51897397c4b98e7d12c92cee45589970e0223f40768c29134d2c9626f85ab164a2cec5a4c5ad11bd2cee6b98ebc8f3316ac3cc4b25964a16ac2d6840d13312c963808b248f3316b420689c086530de416a902d06521e6417b4b258b5616b42068aff91fe3cec4574aa386de4202482c4550285212607290de8343241455181a111962aec424836b057e0994055909b0afa172c6e3821b0bb61154578cd071fa12b961a187a2920b06845518ae5119623c407589050f421c5448e82cb05d2083c8594ae581d6243c48281a111961e7c5cd826515ca390c7ef898a95cb099484d85cf208a390a061c52301852a8e0d0891d121e2a8c4af8ab38bea179c7d74aa392be0e2c1dd85cf0ba2263e4c5909b1195001616b80051b06052c385497b877617ac350496183d645924a3c9790a5614c44bd493d86fa247e03f8523031d06860d0898c908f0e3c5cd8c67181a149486181391db506864a2891d121e0e3c0d084dd130e1e967b0897c8dff146470f4307a04233d2028c68f03ca01420d0c98d060e25140d086fe8f471a3c71946ff921e189c48e88f11dc23d142f38c24860f06844a2890f123a0e3c37f8517060e2474478838f184a1e943d180e50272330237fc91d128a243c1c7891f060f179c4a141a1931a1bfc0d08945121e189c487891d071e0c1c3db8f148dff06844a2890f191a1e84183c727123a31c442390dc834326340d083070b561bfa183c307123a25144878c8d071e1e84393891b2185248628d8448860f06844908abb128a243c48e898d066e16ac319838f05a219344a1879f0b9e1c741838223212236a44654921931a247e48e862d0c921e843b7875f12ee260c2578e231d76039420488cb04bf148c12f491b9ed6260a487c0eb131d24163258c8d0c5a24820d0c33d034203ac48783b916ea2aec4a285871236241459d82d1131a2a8c495864d015e01543d0879f0d521c9c38e8c47069e1e24183491b89d215bc2b2813109d21544075890f07722dc45518b7315e211e40138cc8834303ac48f890f0b7613a41dc81a0908b176c2ee80a28343))) (q (q (ReplayFast.packedGroup 6 0x24146874399813a0244163437382b2367a19bc2c721fd0c9604e809f04da0b1c2e3825904a2165c2f24281854e094211bc427207e2bfa0e7c8450b6a08dc848400980121a24192828100121a241b983371f0e073c3f48fa9073618546d482f907a6007c1cc43d38d1239ba1cdc5830e0a177c87743998cee2fa483484590b990bce30c90ad2065002662e80088207338c28a904b0041002619b80091792410c0818397026204a461c83e282070cdc00490431792365c78f801f1fd2349c16b8f8706760dcc311813109ce040c878839b073210746c0864515f610144e341038676139c0048d971e3e3fa47c382c51b2e0dcc19d81030836341a081c583003a007c16b862306c610743228c05080a056404f8cf680130dcc19b8009183603dc690821505aa3e1c09481030042019404c82f30472080c89542f38fe20c7a081c373066e002460d81311a420854380833b083a160c08190f117d20e7c87d4103867600241b98d211f0e1efa004c00902060f4a004c00905020cdc1b982ff10b23e1c7d487a317c500267c3837305023ea419d833700120bcc3df874685e7002417982191f0e0dcc1408fa90b06007400f833b066e188c34687bf17c61174202845902ba151432285b707ae095c5f485a30b8d1efe20e801d003e0af4742400986760dcc19b8009057e3dac77f825080130dcc7c382811f5200243df8583003e411c856400997ae185430d8f8706e63ea42c1801d06760cdc31190cd08ba11640ae854500120f5e0988129206d00262c1801f17d20f5c2e38ab90562002281bd0f1037e2aba61cc23d06311efe1b98d2106760cdc55c87be8407160c86582030bc917362c185cc97c7160c2e285cb055640da57dc44304ad25764ae8508938f050c2528c3908d926fe2be8907206d26ce5f18f6315f525d64ba89c7137e149c4d94e9784da43ea086c10d042e087c74b47f580c2019c3fa510b9c2a1ab2882c2590b3609423dfc3730f7d437e55b90ad88aa172a6f1c1072065044689e81111bc542ae03a84a8a12b1214254433b9b4e0cea81bcde50b953a166f390de98e7165c1284aff978e2bfa61ccc6118e51e8e03384551f510d065e38de91d0a171219dd03706761e540988337179242b469690ab18710cee10a833706e60cec1a087a3212a13a211bc845046e351422c80a2a12b1a3442e8d2d21290d061a0903798ba13a257fcde90b990d0610c88cb09ca0dcc7c3833b10ba0a047d48341066e34b480d903686831bec766433b866e0dcc12587a309d20dcc125833b04822bfc346833707ca34b40988341215543ee00485c6a1df11642e250e3855609b286fd0cb0ace00242c18202a197171c2e480670d590cee1b9833b0d1a0fb2859c041083133962d28de88f7f1efc16c8ce4a15741e46328426974716645d14c058c46365c16b911e9313190c6424979890a30124a3c94712f225fc4c44001804e00940004aff85aa18f457f509584ae33441f25081815e0732672cce507c940de81b9081086610b45525081955610bc5bd4c5f935a26ec29889cc986730cc62f80809bc710446f1402f83e600bc88250799b8637a47bc505f81ca0d02632c0a118c90f060de83d101420f02822c06100ce11b281bcb81154e10c45bc4fa78c760cfc7d34ff38c82372a7dfcfbf1fe6321a810c5eb202d3aee7118ebb04bf039412f4389819a1a5a08cc38902320c227f7c381153a058c87d4fdf91de227484489629bc7378c17c4f958a4e3a0a7c9c6131dc90fe673c83f9205d3e465c6825085430a8411d4de38c36378a78fc2d71f2900166cb8004981f0e746074ee98c623e4229bc42b0a6d072e05b81ca9daf0dbc7c94ce38a2a3c7a569c68d1dd11b263438ce2862b016c56940db862a036a259c4b91dad034606884b28a5f0cbc297435986b21b22562c0b1158934960678d248f6302bc3d84fd580c2447261fc515187d3f4e05a916080470674011425d9c32097229bc43322150da61b485369b4714546d14fd18162438a72ac6291ca9072e0ce81ca9f933f247e84f0980ee3c2225dc61b097612e480382fa9f9b02648944fb3843a010417f4de385b207b43ff9032875f0ec41d78de29f530cf48198fa89f5f08cc12a43d38a460f4a12fc40904bd0f4e1bb834303ba0f4a7d4d0bb003640627cac33d06da45ac8214f87843a041c3ca4f6b867a0afc10c8ab895cb0dd415f8ae49e8b228460f88a29e7f121c24491469e47005c4914673836a19ca4d2ce23183e269278acf6317c53bfe5c6827e9d73054c75c850b0c36413275cc1530a19249e31489269a63043410e82151d2d04361bd8d3105fe04348194e9786f603ec81982f895e30dac5784e8d883e151a73ec3431571249e315862d124d068632381a0850702fc1414afb937a149c4d74151a222054457d4e2181da3882738ced90b5139be098813307cd1d9e25887669cbf02541634e4ba2ea347c33d4e43876a4562719c07708dd037606e831c9c1f00ec01f819283a307440c94e0184b20c341294beb8a3a1a3c5f54db383b204da6d7c12307560c6269bc52d182526064c0854c99c719041da853f0cfd33260e08db2991314b42568c891b5e36cc07281171ce133062888664993b26ac60f899898eb22d479d88ce988b0ddc7c34be39f2a26d2105c20b0b91144e25b85131b452d9e0488fee9693) (ReplayFast.packedGroup 6 0x185c83042ef88ae085433b878d05aa188c7db9111024241746b890c722f90b9e3d4877f0f421d7c0728c9d1e8a18a40e19097194d0a0632082d50c461b2429c8ff31c4e45c42888c2d223e170410a905a83db0a0400a81ed0c460b9c1bd913a85cf002400a81ed05ce18fc2ec857d1e9a3fb46b9853f0b520edc2db8bc70552461a173c00903da005413388c71186249c32687a10e4e22f454e82d197e6236a0f6c33d03da0b4416dc37b0a46382c3df42d1801207b446188c711ba22f47ae81c311150a0600a862306da37ac0f641258c7e17646a29119024909b6168838115d9099e29c91711a7245cc7c941ed85ae3fac0f6423b8c7e100a0f6c2d71b2e0cf41b6823b06fe0d8c82180d32032002416b904301ca0db41bf836302722ffc13381ed0f422e5445e41ed8dbe1d7c7a28f0d11b9044e1b68d9702260e6c0f6423b867a08ec5ff8bc9043a410c1b680e5002a1e8c68d89270c9a1e843d5875f0e7e3d141e481c311b9099e488896512c612b470685ad0b6625bc20e81a08477002446342378a9a242448941d98a76028a092c57d0b8e0a9c2d4411f818a099a088c361077e040e1b081b506cd005619e801481ff028411d4071a0c6076200ac07109c6002400a836d06f60de403884e7024a198c08188b905de087410a82f501fe10ac1dc8443023e04dc5db83db1275040e004801506da0de4092807101fe044402080f7046e110c081412580e2138c09242339cfe08dc1b940ff81fe01c400a865d0b72195c308800906f23e9c1b681038206171c153845904a903fe03884e300e20054331812501fe0024215836d07720de41bd8111042a087417788b9023e04dc5db8cb107b624ec2228472823f191431182e71a8204b411986170132047c2a2833715ea2d1459986c7155908ce74b861d013a3942088c01506f20db4004823281ff005417a82f1024a00241b683790c4603fc32280f7020e09b400f85850222187467b8457178509b604c828081ff0bc4311811301fe1334322861d046f161404c41258afa005411b80710b6e00241b683790c460494177826d04ae0a9c2d285c684db15f46f383992092171c1ed81371ca21672092c015046e01c4004836d06f20dec17d82d905b615f42db826d04b20e6409242af96ce30b2133d049058d08de00a837905ea01c42db82f11f5e0db42be8d010b6e188c12c8255208e171c2e580f7020e168c202802084670bec30c82d9050101c6038801506f20db4102c3d3003e08da0ecc4bb09a101c600a836d06f201c45e389be80e3002400a836d055e15f468083790cc61974311820505f6186c30a82d905b643341eb845100e2117c11981d903d20bfa119cea10ae508162868009002a0db42be8d0106f20dec33190df216603dc083802104ce08cc10282508a1b1374157411f823e35044ae42af802a0abc10a837906da143411b45a199f6106430890de8a1b08541b683790afa2f1c33b43379e2a238a11bc3d30b0608da192c5cd09a10abe15782fb05b2186400a837906da00241928281866e3a5c2e3904905010c9600a837b06f2198c70a82af05f60f5c311836d0c2a186c30c90cd08ae3e7416c82c9001219747d388b90cc638541dc8071007a0c94136cbb704da0f6c3fa85c6864b2b6c09b811711622bb444c407188a20114038832505ff028c8249104855f005417f80090cc60db41bd83790216041c07b82af1c2a1ab412890491d2e081400f90b2855f2e34331910b21960abc87d42ff802a19747d3810b09d108167cd82c7018a11ca04cc0990d59049609281368223028404a90fb058e0814128401582220b5c6d580148223044400a8ec105fd0cde0e78d13066e0abc128441b829e145c25e845d0a190ff60508f648223005408882d71b55044600a81111a62148c705411182223b321fcc41d083504462d080150bb61fc47d9811107f2139c20c43f9803e00741fe840f0cee08641fc86fb1b351fc6291906320561efe69887478b06437a2edc009002a1a445d445a1802a019c22a8d308a9b25544b6838112650dce67b80a11d2d073e04980950bc9040e6a885e51cbe24ea00ac62305f200546cb8d271e3e040c1fb8143174a00546cb8f1f1d9a005416b8493039e41342a641cf802a365c78f84010206439400480151b2e3c7c31182d7003a100c2d0849306e602742f241bf8c921e843af89a511a9040e17c87a2802b0be40818aeb1f5221646d482d904321d1c27280150bb63c240048619077242b476682610f7e073c0988129228606fa3dfc4930bc91d1e17c810304321d1c6d4892122723ea416c87bf0fe216ec15047f18012040c10c88590e8e36a449082f922723ea476690a91e120ee43f888448feb31cc12c47f183b2158c09481be88370ffc20d8cf68e8f0be40818aeb1f5236a43a387bf8c321e8c20d841d19ed1d1e0818219217a13a217fc4dd05f21e8c71682ff1f5208542c1867685f308746fb42a184b20a8412a42038e8e0bfa081c2ff043a08543d186770c32160c2be82f9217603dc04cc0650132080a00ac10319c6005485d4747843a085431187a30cee1864308858305f22e843fa90ba8cef172c87185c485ff0bfc08382f70c36185430c86230f4643322e6c61722562e4a2cbc51b1bad11666f3825687af0b5c8198ab705e50f4e2118e5d1b3a0284105439b8822)) (q (ReplayFast.packedGroup 6 0x423c173841502aa2ee405f825c88271364209453b86de099420e853b08be168225dcb8f1cf61cb42e784ba83fb12cc25b87ff03f9168e10783ae8b430b9480843af86de0994558807d00ee117c0308fc51f92040c1d7815f08a2172220ec36f04ca02ac558845f00c201f47e28fc907fa1072239cab108e601f47e2411184ca0442252c26b1f91105625b918517cd025e2be851508b2105422b8ce3120e35140fa82630042025c42284a51c65050e2ec81428a9b0d0c15f837504fe39f47c8441580fa105471e453f8b9e426a22cc45704de3b5c30b84588827115c25b84131ade423c0db89808a7b12dc73d8d710b9e30c229dc26521361774088450d888e38ea27cc37f1d69135626a867a899b1e843d587150e4e1cfc7df44bb8f7a3d3a206c6870d9219040af867b1cb614f456041bf8bb206fc20644739abe3084055446d8afa245a04cd1690131110e12d890c812f004404b40c386fa030a182c2d70885002e182800a88bf160c856437b8c623222068c04901a107467e181d082a30dec3cc4097812e05421b6c36d216111668c091768887018c85442998c623842005c29900150d660318358883b02f47ea43db84ca2c2c77841d99c4a147422781d887af188437f43bd84ca3b5c8928aa3091e335a1dcc2651ac22f5442290fa87670dfc1cdc5cf15450dce6a98d9886db018c033850a86d30dc47d142d9822e0b6219fc23b1de90cf605686ba866f0dbc1d683691bb90c9e79481c3212d0c5e258869e85ff07741f642fd8a42311217dc1eb062d038e13580e285f303b42ff8c170c910bde22b8e7b0a2a09bc67b8495013e30b217ac28f078a1c3a179c4571cf633dc0e782f189123b12177c6650326077c34842e78d1e330216dc5110a110b6631587de85ab0ed456042d18ac240341d98ee4847702447e3421d8912121c340420388a2028a0afc5e10bbe028a0a1c63f1c8e19f40de8e8c80e318fc2ec80711a350496344863f0bb2346c8b3867d091a0e9c2a3407180e22f4a07bc4570a2a423c28586170ce239ea06cc9c31162070c4b8407189f23d2a00ac3a702ad0026038800906da0b5c00a832701b1005600a807100120b5c6cb862304763c7a06cc239226a3df2004c33d00e2002431180d9002a0b5432182391efa26243c685d302463f341de85e71db2028415882e70b510366038833d01b20de417c87a31a350366092807081331a1c2ec906d22ce3fb4130815e80e301c404c8c0b05b601c404c82d101b218f419f8bc9043a0b5c561904306da365c3118f1f0f46160c766879d19ee073c0a184891cb211b206ccd3f01b1026603884e705b60b6417882d10e021d1c038863d067e0bbc3c6820301ee198c17a910b04320262177c0710c7a0cfc60d8d890cba198c32b8e1505dd0bc616887010e8e01c431e82d5067e188c5ef8ff705b20b6c3c682030b42198c83182ef1b1203dc094901d02250bbe12085d3200d0b6e270807085b3139403842d180e200547fb90788503126c2aa878f0bf503661b68d21043a0c9c16b8641075a3e9414080d9063901c60388d2705a101c60388ec100e20cf416d407180e2005438082d0854319047214071867a01c4004862305a21c041bc885901ca2bac6f582f91f52338c4b88959116226ec4e182a11ac64502168c07111c10a864ac8937207a26ea119c8c51399086611882351d2d08564d68c1f133507b6247867a82bf14fc1db407180e21c0410c8379002a2bac0af85d903da0bdc42c8ecd1bc507b60388701002a057c2ec90e10afa18fc57583790432188c76681ed1d7a090c143807d05fa035c01041ed80e21c0400a815f0bb206fe2db8dfa82bf01c43808aeb06f20864323833d05ee216416c81071f521e8c179815f04e60a842dd840f087e11b20afc33d00e21c0410c8f912235026616a831f195e0262089c6ad21be0082085cf5320ae142204cc2d5063600245e48c9b04a101c60f682d5067a188c04c80710c8615f430e810b1a0212ea038c099067a01c48218bc9042a07b46e0811280e301c40f6833d0132057c10a821d037e17346e082d50216306c33183250466048466f815b013a06d482e8e96837f026425b815f042a01c40f6833d1b820b540048457211e35c433b8d410c220c7c18e823520ad057e0f68099067a042c6c4407181320cf45ff81ed0c820cf404c8dc1002e0b5432388c30a3e0bbc1788071082616ec1688b2d02be06fa178c10b01310bbe3208dc105aa386425b84571b460bbc17d41bf863a0ed40ad409983da34fc04c41b9908a171a04cc1ed05aa188c0dc8d971e3e0264321840281330cf40f6878d0372410c07b828101ca365c78f836d002e02642c186350c921e7c5cd81bf0f463b3467b85cf039e1224335808117823c5204cc33d03da1e340dc904301ee0a045e4821506da365c88880990f4635c473d849519ed0a065e4836d1b2e0b543118b3a837307b43c682d5067a002431182810c8608e44c48f7d0ba606e42be861d024a3f3481a83bd108a028473882e78b6e350a140c1ed002e0024140864f0f3e2e6c46388c311c6409c46f428183da005c19e864705020b9c364815b11860b4459684e30b750b9e14081ed002e193c46187a10ede237446d888b211a235a140c1ed002e193c32080090f1a0b5419e8281118e115c28a88dd05ce0bec10a867705de) (ReplayFast.packedGroup 6 0x122405181cf137e1fd2101c12b07422abc0c481eb15ca0e7c34781e70416146c10c418982560e840c481eb06562574347839f074640342b9848d1f55062609583a115fd04ae347832b03ce06246ad8d8b03d60bec33182bd02561c041018123155e08641058c531111086611384950ae504ae031806500ce21ec2e5812b048a0d343f142038656079c787905d1b9a08620f3c36b072e0cac6c5820303ce0dac16e91370a52312c6dc826904d60e5c29781dd0202161474c85c512c2129433884e884070cac1cb82f307c60fac0f3832b06d60b7489b8529189636e4134910d072a17143088203096a336475180bb1d890e564b081cf1d890bce886852f11c20bcc16281e706d60b7489b85291b7209a48868f75072a413466d854509f63b121cac01706563dd41cb8b85048a0c641ca8f3c85e71494195910d1eea0e5c17981ab07ca005c1ca8f3d02b23c3c00882451ca60db21cac1e706560dac16e91370a52312c1ca43e585ba14940f3832b06d644dc2948c4b0a5e25d41cac51504060bda1c8c7bf116d0bce29282c503ce0cac1b582dd226e14a46258db904d244341cb83e70cb6080c2e289611d89080e30b86110a0e12d20f3c32b06d60b7489b8529189636e48868f75072e14bc1a583c30b8617041f2865b0d1e3b3c596820303ce0f841c882f303ce080c19582dd226e3dd41cb8b0c85e70c0412288e1002e2e245ba8b4315560bcc0d48395015e3cf43998c5516090e461808b73170e2d345a0819b053a0e443988c690dfa3a545ad8245170a2aa477180292029079e7ba832b1b7209a41cb81e684070e5c7ec8f75028e0b7489b8db90b82170c1628202965b0f9432d8db9221a0dac5968b3307c2383c0ff4b33965a0e5c7ec4b2d9eea0cac6dc8269072e2cb40f3c3e303ce11447894b2d86560b7489b8f75072e08f4586c3191b5e3cf422d8aae87cb0e5c1b5832b07ce3dd41f282dd226e06ac57fc451155d043e0878b928f0312c4298878095f70dfc5694af5a13231b2576c73f0e361cb47df4aeb81963a9a000c001199d2ba605b849c95b7222c46e81c3118d2b0e3108d7708d907fe0ff8009044117f61b78689073a0ef41ed42f78a2a0bdc17945e79b06186413744438c06110c2fe455f8f7a31b2235c3710a2e115c2f390e91d72183430b855f08d51ee61a18dac89a712b4317852d1e621ee43b484d295832f1c86b901b08d12ae60498091076d2ade2ca8de8955b11dc3cb435b86b637424e3c7411da92696015804f21fa02bc59b44038806392a4c4cdc31bd219ea4c0c5e50b8d25b62e48961891217924aec65b1c11255600b83ba92772734119912d12b124ce28d900d00ee15cc5e08bbb0a4a111c2048bf8924f22a44dd8f3b11f524862958cc8922f126c3bc49138a56302471149119bfe3eb2484c51510c924164828d98920f39e478490b4920b301c71142d9895a241429682d8911f122467b45ff8c3e17fa06ec0dd0c39222624685728bff1a145d745918c563d0c3cf8bf10f4e1d3c00b8f410ba2135c2ff8590910f22244438531111d2416313852d1e3639cc5f048d38a2a115c86048c581da304417348b9881210d2446c52d0aaa36c4799476b8ed61eea42cc90f0a56260a422c8b3120603b44ce47f19c06327a3efc4091c791efe46980ed11191e8e73c902f0812111c79745ff86fe17fa3a4c5cf20e90ee616e8d5f0f1a360c1d4858307720b045ec45838b06052c356901100f22ac2178c09508a20bc4105452f85ba0e5c1b5852e85bf0b7c3a4420185be08c41008e0520a504061bb81dd02011e7624d82988f330b746af41e19c7a07848558be68f1f2f1c74484708f1b0b741d68d5e8e93084c83d41f59ae239ec0fa908f16ce06dc77a470f84723df2380c3a30b021b2455789608dff058c64f46fb88a2082a363c49b17c91aee1638bb521e519de13182a28bff088c80442d18d921904168400f801e006420c90628213048c6d9404580fa042420b8044894b0dc47cb85ff094919c622a840f229917fe2088455229917ee65f80548bbb1c5439385a080072114001446b978217142e580751de9106e20d8746889f084c10d8749202103de07b83710bce185c2ee40f78a460dc407b8f770bcd0db655586b915d103de0a780f68547145c812836c83a70ddc29186891e4e0a8c6658b0d03a50fb615f85fb0bfd03d60ee852300fe433c03183770d123b1c7e083a717620fb407a867105750976309844e83c3028422886450415074e0e981e108d60ddc5d5825d07c911ae29183770d122eac79384130e090a8e7e0846b054519c62a0906e81eb148c1bb8ec3219e03d4820464588a212248a642a38a460ddc3448fc10cca0f9c1f68bab175a0a8c1d386710c8a006c07a867708a23352338c68917562fb42098b068c93043c7fe41ed8df207b2322d0411cf619e46b846358d120afc17f4629817202c455343bd877a436a2ffc2bf22c917ee63d8e36820304047fe458586ee186482885850b06001c74c85fb00823b0a2fdc5850b06186429190b9000e170c23845e788ae3b22101c5c70b8a09a410145dd8a46115c73d90e91d7245fa2edc52308ae052428545cd8aa629e217fc37706860bfa2d0cc871bb637f2252c4a51d3110562ba841382be445a173c13b1c25097663280c71c82171a0aac4b71c3218841b584131ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x11c05b806f149e016c0678d3b189218dc04580230ea22d6c23d847716be2d5c5e28d3507fe2d4c18181070d2a07c4010803f1da22d1a083c3f307ea1e42045d0fd0d521b2c62486b30eb600ac03782890116041c5a98ae90aa62d6c24886a6820f01bc1c38295219205840b28add04e63e8206fcc57154103560ab815902522bf44be80eb02822d5406f80d5020e2a840a08b55005602bc02786ab0e8a1aa43a0818701ca102c25684c70eba2fc45e38b5703962c4c18281cd128e11f475641cd949e2d6c6358dc317fa18942ce8bcb0afd072e3a086cb18922b240e2c63718d503560c380d51fce33bc550814116aa2d6487e86a90c2a036a0c3caa1039605045aa8161039a2d640c38d1715b9061e2cf8161030a05dc0c38b1300b6065c05b8a4f1542011c01590fd038a1aa435783c30dda071c24c875105120ad45a88d0d0caa09520e6c06f2129072e06a84e882b305045aa806f0b3e42545ac415782622cd20a0c04101aa30da08dc6af015e32cc5a340d589be03545ac84cf16aa167c2618aa1005643f435587450816037e1f880db978e2d5a06ac06f087a4252064cdf104ad03060968afc811f11ec23c8b5f20d62d6a037c68f15ba2a8402380bd16a203245ad86fd166a06740378b590aa6023c23c84b50bca02940488cb705ea1aa43578b530dda0d6c0e68b13056a2eca05dc047033a11e48508c69196d023e06d80df1626023c56e816502ce2cd457780c1017600fc12840bb896a036c06f8b13011e2b740b38aef01aa032476d8700811f032425a861b01be3b6c2878b1301b6058404780bb166a058c57780d50072452c22e903281bf036c0b0806f16b203245ad8479096a024406f90d902ae2d4c1af81a9169e046c56e80bd01762a845a88b350d86154c1e286ed2101046e25a80db02c2037c048815706be2d3c02e90d916a60a540648b5b03522a840378b5901922d6c23c85e5004a45ea06dc0db15ba2a842f28f0281b701bc5ac80c916b611e425a85e5014a02f405d8aa116a22cd402385530282036c5a983e3078a0a3c0e586e70ace046c271883e828301bc5ac80c916b602ec59a8553014a2bf462c86eb18d21cc2064c4b50bca01bc5ac80a50dfa2cd43fa8ef316aa2a844d2802b0d521aac35786d50d6e1bb40ac8b1301923c140e281c715ba154405e823b16a213ac1e2814116a6033c3f140c99de62d542f2806f0dfa2a844d286af0dda12d459a87f516b202942b98add017a2d44399823b0aa217c40e68b5f078a03245a947338ae62b7437e8b3502b22c4c0b18aef007212d406a8ef316aa17940378aa1134a1aa43a0883716b2023c2758ed516ae0ffc8198f7f229505667798b550bca01bc37e8aa1134a1aa43a08837096a2d6404880df02b23c0439945739de62d542f2806f0dfa2a844d286a90e8220dc59a84b516b202440b2857316262d5c06f8159111313ac76a483782c23bcc5aa806f16b22a8468b807515b91fd60cd819916a61f8e06d8afc8ae705a42b947bf9ee22c4a37ec0950126024437e473389d63b545ab47319542179465b470182c2002408a467188ee2d5a2b9c57315dd159e1bf83c51fa60f8c41b44b5896a025452787010ace2b7405e82568acf293c04a84b50e022d74779806f16b21cc45a88aa10ce217b45af87331fe219d42b3473380de2d6403484b50bca0294527859d0e662d5c23b849d0aa217645b3473389fe2eec11d4731896a01bc5ac8a4f012a1cc4380c4411746370a25ac70109691cc62fc8b5c8e032d6c0488093012a01bc5ac8553166a1bf66a58add0d1f2a842f28ca28ce31d642f2867083ff09d40ff46778b822d7a25ac4b516b519c66348eae896b01bc5ac84790bca19c43ac8c690cee2d4405e84b515b919de2f28edf154119c62f2806f16b2029424e4663808e2a8230ac74122dd179604a85e515f22d522f2c06f16b2167e2178aa08b0b133c1fb90b28ae705840b28b1301a63aca037caa1017e2b740378cf0896b3abc550406f8d561adc55080bf15ba0094052806e894b283c33243fb893622e21cfc61f0d0a395a130c07f1c7a053422b8e7b21c2172430b86190c161844130908f073e0fec14344958322096c7a84397829e09941cb4359859a193c7178f3506b21eaa203cc870e26319c166837d0706366c12d82b306aa3cac09c81c1123d0f961c0834c829b053425f908e87430df4143827f00f219da1cfc523205e33842834397a2aa101a1cacee71d5617221acc20f0e7e32ea1a6c34d01ca321c389871518ce1ce45f78cf4869b148c03f837d1b6e06440e08f24864312dc469411186ea357c1328aa31dae2c2c22f861506ca371c24790d50ace0d62002c1111abe0ac4002425f895e2e643d0875f0ede307c12f8bda85f722d44778b990f561cfc17988e7002e0c842f583bb06fe0e1417d4321916a0f1c64c837f05f71e6447542f3a0422e7210cc52d164a2442101c52d06423cc2036c3f11592400c03641898012240a04dc1dd06860b1415e81890136167c21e8bb8813706f404d8d04839f02bc6528cb683130624779914c83130d0c033848d155e06f42cf8ec708ae151204dc06301362c1a095c12b073e0e8c0f38ae50312026c03380651a06082a0c4c1eb15ca04ac1d0839f07461a3c19581e70312080c4ae820b039e15cc24a8d030bca37943fa41cf8416) (q (ReplayFast.packedGroup 6 0xc628b8396805b238435188d6804b14e46e582b11dc9006600c8aa100622d5c21e843916b200b45aa4019804a2d640248019166a01bc661402580622d5c0128b55154210bc87e803f0d521aac2a88741011e03ac76a897f16b501260128b55154200c45ab848509222d645ad842f21fa00fc4be86a90a4e271a012c3f7009210847d8901b00322cd4035812d09222d6c55090c516b202cc5af84750b0e0094577802700622d5c02f8afd034e029c0368b51052231e2053c1a7154202cc5af804700622d5c02f8b4f052e1b1465487770ea6175c298844a80db12445ad8afd034e2a840598b5f013e02840238019166a00c45ab805f004a2bbc03686a918d21b2c36a831115d62d4c18083d5045e0edc0d18b1280db2a8405980251b9e2bba024c06d0092293c80d85990b2616d406a406da18a13740364049809243145ac404996ba2a84219897c805b43f430a86a8803300645ac802d0bd22d7a016c04916aa268c024802d16a901260188b57009200645ac8553007e2a82016c42b003200b456e804916b2154c05b80df0eb2041a00cc43d003201240188b57004a2bbc0538add01523a7c35a86630e21029e056803100de293c67784010026007424284671d6219740bd80a6815b00c45ab90c516aa0fc4024802515de2c4c27683d90db61d5c56440a7979a35b40404019954210f48628b55006200642188b5d090a109c2ca8d4480330a240128049038201bc2428cef0032028c09b803116ae06cc0c1811a809301245ad402d804a2bbc0b4802c811f1d4c76a84eb01d61512024c03116ae01bc7798b5507e201245ac84771542337487e408b92861512024c4910ac232e2018c02515de012459a803115ba05a48c4802c806311845ac8049166a00c45ad855308f202dc3d6808a8063012459a846116b202dc0128aef178e00c421584411d6e2c4c5508f7109d6029c2a88ebd0a8900c60db8030811712740458aa08093012456e846101b62d54033806f16b22a8402380b321fa1aa4245808f01461be478981af16b62c4c5a9847917660a7433b8294811f019c5ac848b178e11040968afd01b62d5455090fd18d202745ac8aa10166011c03780c916a6069412b808f0d7a457c5a7406b804a2bbc06580c080931eb401280db15de0124589816715422d5401a806a809346240968afd045a2d6c0d3802515de012402c80db16aa00d40378b59015a11e42458bc71e2610ac1448c3d0261034e00882e51b060202053c49107fe019c0128aef00de2f1c68f842b024e029c0db81b1037a1ba437386ef16262cd45a986b70eb6058c0698d0b16b22d3c2e0849d08f62d7a093c57d0146151c2a781b91baa178a08dc02515de06b40d987bf166900b65ac80ad004a2bbc0168e811541036e21c8bc681ab0fdc27484cb1efe1872069c02515de118474f8adc80db01b421c80bb0a361e3a05dc3f7007a1062053c02515de06ec0d881b715fa2cd4589816318b101b65aa855116b22a8401f813f16ad00fe87e8cbf155900c62488bc71d6e140c2208ebd0a9d009608d812701a600fc55080bb15ba0094053855101aa2d642b78561166a2d6c0ce80db16ae11f41f8806d1626055c840803102821d52018c3c316ae00c422684eb157e06d45a983c507322d420abc6eb028331a4678406d82ca01b206dc11b178d035608d8aa101aa11dc06d40d381762b7455080d30856328a069c0db01a62d6401f8aa101762b74012855108ee0cf406a842b024f16145aa40d3807e00c455080bb15ba00942a88a4f0ade15ac2b0856d087a2cd45ad819d19fe35b40b28b13178e33bc0698401179902ee037803f00622a845278fa101762d1c014812716b215bc2b084611d362cd45ad8b5704f609dc057819d08fa017c5a88b4f051631e2093c03f0a36125c09384d9099e374a093c497007e146c0938469027f138c5e3412780720fdc21c8418817700fc03780310a363e845508a4f18c209d413e812719d62d445a78e9b16b615c454f8b5908f22cd406a80bb16aa10cc2678cbd16b9049e2ae856319d5046e271803e81ab00fc2a890fd197e1e5a018c03f0aa205840188add02fe05dc59a8b13032e03545aa811b16b202dc0e386eb18d243f4550411b80622b740c2814081ab00c456e8185007e04fc550803115ba05fc59a81771626065c01f855102c22d6405b81c70dd631a406a8cb6820f118c338849c81ab00c456e817f166a05dc5898197007e15440b08b59016e071c376843316ba133c65e811a806300fc28e816100d200c45aa8aa101aa2cd40938b59020e10ac7444127824e2c4c0bc8141807e04fe5278e9a824f035459a8aa1004a029c01f81610aa233f474340d580622d540b0803f02e607540f28b1301aa049c57e40d58ade2a84053804700b22d6406a8b5d028204fc23b839316ad05065508025014e344209fc19f0d961b543a88c49027e0a241c6830106960edc5a940d5804a10cc03540318062029c5504031807e04a457e803102c215445508d1716b215bc59a8cfd18b100fe01f843d01a904c60298aa0820f02dc0128d14811702dc2fd403f96b20354215813102522cd45508afd087211045aa8b5d21fa1aa43a0810716b6022c589803f0bf22d42083d0fd0d661d6c2a984790f2d022e24886d3036e2d5c4448546807f43f435587450d521b2c43d802b0332) (ReplayFast.packedGroup 6 0x184c85f81ab1c4e057a012c1e91c4e009424980c6804b372c30985110a723adc283401583d6099c83385390d0e00540288ee50d020a94062803e802b419c00a8025181e389c1d283770d0e14e41d381e3018a037a012c0250942419a012c687013e0254050853909fa14440f28c2d091e07b43408609079d005629c84fd0d0e144406a80c9002a141c012848303d6419a012c5110a721a1c27e80d5019200542838e2706ea1994304867f004a372c2a190710b820b0c14190668193035434383750a72381c27e8e271c8a052406483a501b6078c15d80df826613c206dc51104ba3cfa00ac613097e005433f40d58d0e144485f860d17a103263438051043a0aea060c15f0e1502de2488d1c814f35fc173406b8cca183c1b0403f8c260762016c76b1f3d003625b814d0a7a35dc3564003805a000c006803f00d600244738d5701ca03b47ab889880d700b40068ebf002e00fc0f38ae500d6271406f88fd134e254c78d82f901ca029c06d406b805a003400b8ae503ce193c3d0872700d626bc4a680c110be02da060c627212502de29289b31ae2145422b8617097a172c285832904b604e46ae88f680d700b4006801715ca193c3d0875f007e316c5ed80e5081240b4035852d1366458c422406b805a03948168017191e24440e08db7108900fe016800d06ea000c42889911e46248c294899d15ca02dc4cb400d801a0024479802d0006032400b89910c5601ac3c68949059a309c072864b0f421c9c38a8c7d041e01bc45087a90efe258c428803f064e265a01fc51b081a138c03b878e801b00b400180090192005c03580c10c9e039400687a111de259439380ed0f1a18ac44e89411c52083c037400d805a000c00480c9002e01ac00688f721ea1e341ac894c801b00b400180090192005c035862b0c961e843af800d01aa01fc12f803e81ab1e344758813002e18ac32587a90efe12b4323889301aa304c47e840d0d921a1c133809303d224cc49340d59126039c4078811002e18ac32587a10ebe2f6c3cf8bf10ede12b432086470a4a035407a810711fe459c0c58687124e423447e41078c56005c32587a10f260b243cf8bf10f4e1d3c26b8e550b1a045c11185eb09f20c8a07ac03507ea1a54366810681ab0b4c3c98579037e23fa006c02d0006002406480170c56192c3d0875f17b600d43cf8bf1095a03940358f1701d203d43e987d10f1a0354714869f03ee0fd400686990af62f3c60e810795d6135a07ac0170c56192c3d0875f17b61024291837d00fe097c73383591b6e40ac0c881df0da626d44a98efb1e9103264738923124a3c5c6148899173203941be807f1cce36dc0ef893080d70024001802d0192239c49189251e2e30a444c80e500d5032601680c912c62674036837f0f322302064c017001200b406480f5108a32343d0875f21ea0bec78e889d00da0dfc1c2879901a903d600b80090181032600b8009005a01ac07280c19aae0302035c07f06fa148c3238db705de077c306860b03ea15144d9813514f5000e00480c90602000c316802d0c9a1e843d587150e4e1d7c3b7873f1fbe0bcc07a806b112623cc47b8c1f095a3684083836f04ca0ebc22f81311bc20dfc10d8fc88263116447d836f1126402c0b1851b194213d4305844704dd01ae316864d0f561cfc0168e8b1902083c1d780d5070201ac1e3410791d603547b640c9800600b4004807f0c5a19343d0875f0ede032447980ad007d0326316864d0f561cfc3d087270e2a01fc7458c811b1e0394107806f1562250201fc8f711f61f7c5ed4003819200b41ba862d0602191c004834315ca0afc70d81310166041c09f80f50d1204f43f487b920d20e9c0e081410826000c2ef8611007e13520a0cf3b1a7a323c4ca85250bbe456a07ac903108a3a2a059c34301ea02ca09fc02d019200241ba82bf1c3622cc083889311421a24256813d0fd23e0c83483a7082904c647e8997138a3a2c07a811b81da22aa064c02d01920024572811b11fa049e4cb8c771155046e10c8107932223dc79d88a281bf0cec27183390cce0dd44cb8875134e3c6c07287951b0e085c10f861907f242ea06dc8a3016e22aa06ac94901da226a064c667005a0c0405940c198b623da059c37503ba148c03f83ed031d00b63fc87fb0fee233c00488b50166222c016834311ae12b406088bd03a63e0c6408e8b11c607dc07780e918a208441fa8d2e81831fec00b816b0256238c46e80b78a5a2442016c009116a233c3fb87f9005a22f446b862d185212b407780e91f06193464081f70f4208443af86f1098a0fd4349402d918e0024059888b116a233c3fb87f90c8e005c19880b711ba355c32780ef01d21e843cf84e90856235c016862b05b212b447181bf11be455c34f879311860b3c1b88369075a1d0c733826b07de001a05bc331002e1fec27188cb0c9e1e843af88d717b612b420480b711c610341688c2e816f01b42c8837f070a237c77788c28167002463a40ad895e3aea054c4ab1ae1029e6418c15041e1e84047c72700df148c1be807f092a0e0a036c017191a1eac39f8f6912a901ae2fa85eb07760ad431682cb1d1e192c01987a10f4e1e7c37a87150e4e1d3c38e834f1fae0c2418581fb019608443788c47045601ac34988830ff20ebc418406b8aee1632024c01f0026088201fd1131201))) (q (q (ReplayFast.packedGroup 6 0x35e407d8dd10a0a3fe207dc1e91ef2077c0a4807f00b6016456a8ad703b22b42020c1e903be17047bc807f06fa015c02d805921c2148c766901300822b5456b819115a219a407280fb032d0106291837d1d9a4384048807f00ae06ac0a28ec30042010473c843d0305076633481d910ee149c43741e983d206dc0d8893c83d3052403f85ff0a96123424387ec83c70ccc57341df80fe077c02b826521da160c56641df80ae436c1328acd028e0ae20cbc83503a6205a0a4c07f03be05242ff837d00ae017c02c805d08ae09843f68ae105561224839822704c6028c5b3819683bf115c18a41d99076218c1c2882c83ab360c13282e506ca0ec406041cd80b6017c02e883f10ce254c4cb8bfb1b2506ce0d981b989ca21fa0d9c05b00be01640dc8873039a21b40ea88531a9e1dd437281b310660764004839d102a359c7ed87d683b306e443981cd110a218443981b9039a017c02d886d03aa214c6a787710ed23ba20d9c05f00b606e443981cd10da07544298d4f0eea1cb477b81b283ab06e443981cd10da016c02f805903aa221485387d703b205b4258886083b321cc0dc81cd10da017c0e081d9171621820ecc1b910e607340ea88851b4e20543ba872d1dee422c41941d5837221cc0e68da7102a21b402d805f09e614ac3ba87730e5a1eec77b883303ce209431990650cd60dfc2e78aa30ff9073600481cc83a7361477b41cd90d21384346861f00b601640e587750dca1cb44088ef7106207344258d671cae1f2a0e6c057068e1a3427081cb0eea1cb477b88311fea0dac3b7877b00b6073442a83732001073634684e103961dd43968ef710621b9402d80591ace187c72b87d28397016c02f8d4f1716212a0dcc1b910fd071e2708996837324243fc41b3801220520d6c1a308c639fc55841a384ca3b5c2f386730b9106866aa8b8b0272111c2f3419fa1c2065e1be85170742383c151400585ae00120c3c52d0c4e1c8a0c2cd590f81060e03f90b51cf105fe655828682f316ec7004173812632b20b5c419007a0a1a07fc425084e007c07f416991ce03b444c4167935a24ec4dd415d9be242ba0acc64106de3e941d68fa31ee606dc19f867c81bb002447e40a798fa254a04bc09709ce025c06e80a7123201b424d82030b9e3632053c15909c226e403689990936029a06ec0970c3e05841a586670aa2145422b80dd05ee185c30c86111ae22d9c5dc84e11235037622b85150c3e15f448c863b03ea186c25b891b0952434c157409782b208643338551139215f404b80dd0a2a115c83a81f50b9e1834309861b096e246c24b820281bb086429686310cce154406e409782b208644e4857d02c214b431886670aa2025c06ec54502ce1edc3378f8106fe05841a589bb046624dc09d8643065a2cac53d815d1f3a03720b3c2190ede42344dd40979a02025c4704159843217440ac806d09a6139c26f899a82cb1bfc2ab4163802e192a045c457011635c20acc49b1119055e70e8c00828324646fc413f85c226c2098c19f21a1038e23580f680cb01940714039807230ca08cc6370231045e07684af027623947ee8eca820f005c32740c9802e3232036c06d12be0cec47880c9123a041c4c6852f128a04fc4bb81311856045c465413180da257c19d80c9123a041c4c6832f0d1a04fc4bb890f1dc21394565897d130e0dfc1bd4107819224740988107128904c609f890f0c4e032448e80170c961e84393806d12be0cec4789029184a083c07281311dc104fe09f80c9123a243c4be863109c2263400b864b0f3e2e6c0a084dd130d05064878fad1fca173c83a898a827f260c270898d121e189c064891d002e192c3cf8b9b12fa3ed42e785d11bf6262a064c13f060206844c6806d12be0cec478815702822514064889f1dc23b2c465813b022f24244c140c980da257c064830103422634346861f022e261c8438858822f0c040d0811682af243c1c78945028301b44af836b01920c040d0898d1196165c4848859130d0326036895f067623c448786330192227c09f897721121c4c4658b9b1f02303433583b3128904fe18081a109c22632064c30100da257c19d88f1121e03244a28f810f6e1c543938f6d1df20394107813180de232a064c06d12be0c040d0898d0d1a187c72b406d80da261c064890f123a25f41c586330a5a39ac2fb8e6c80db03240d0898d00da232c07ac36f0b2d032609880f480db243c4a28385019204fc036898c827f139407a80c9928a24744878141113e04fc4c5857d0976260c09d80c912f9050646583e5001223c207ac00901e904fe48790270f7a002457688f081eb23c44878987119604fc4a2838501ea0d344c6889f038636ec2708ee0827f243c16e84590f32360c4c1837f027240044be4131919604c44a2810706de165c4c64131921e0e14036811789ca2632083c2dd020e243c00b86270c961e7c5cd837f077637cc2e7898e820f357c46540f5921e189c00b83bb0c96173c2e887a113161c9c18340e78c7238fa06fc75f0ede02b206dc4b71b2a38f461f8177211d035632e865b0d7503261c79000802b005429c868722cd00962888dd6802b14e400a85db04cd005600a8e27004a419c253815e80a311142dd40158a7200548b886871fe6372c3408613217e36fc2e3403f88ae142a012c02503d214e434386811dca) (ReplayFast.packedGroup 6 0x22405180e1132d028e43381b310fe016c02f80590986353c0e687750dca359c0b7905f11f9022605187730111028e01280070f9a016c02f84f70f95022600380410f9e21fc39580f501110106012887f000e06cc02d805f00ba154405187c70fb21f3406b84f30a5601043ba87c30e5a022416e82651abe0e5407d40a38366009402d805f00b2028c4378843038605b425888628147002402d805f0146356436e8bf709e6009443440a3804a21fc0d9805b00be0164403883d09e61dd437280c6804b028c01280e3004a21fc00381b3001200543e0880701ba23f2012c0d510fe06cc02d8059029205140128685017a20a41b790851072359c0768f10817b052405e887f004a03766ac81c30dca1b8c3c1873d07920dfc06e40bd90fe009400a81450292016c02c81750e321b8c05e4175802a42240e34025828a0524051887f0366210c0ba802510ed05d66ac86e10e2e42242708854828b0354051814508b220d2012c0d5014620d41b7802510fd051606a887f0c3e0054342814512a620841b781751ad9051643f84e1029203540d98145105220ac6ac80ed0dc21d8460f882c828b21fc342814482eb3e9427d8f728293001c05187d910fe1a1406a87c5028b187c28a8d6c81ab035409fc0070fa50386270887e81ab21fc27080d500b601640708009002a23f47b7899681c3028c02d805910aa038439586e31ace038a070c0a31dee038a06ac0a301aa21fc02d805d1ab21b746338ef706a60dfc070410f80122022070c0e101c7002440b40e19ab21b943c180dda0763d6a06ac87f000e06cc02d80590f8e002406a8806814706cc420805b00ba028c06e8d590dba319c6c984591061037622c800701c2028a06bc00706f20dbc06b80dd01c31f1404487cb0e5a157a06ec05b00ba356436e86e518ce1e0c6c98d371059035e43f80070366016c02c87c7100e20a406acef70e561b8c063cd6709c220e2051c87f0c3e001c0d9805b00b2028c3e3883f0d1614446b684491052201c77b872b0dc6359c26d88388147116443f80a309ca254a051c87f000e016c02c805d1b261cac37180a303721f3c05ecd67038d028e02d805d1b261cb43de902710f221fc06e868b0a22112440586310e923c1a044c0070366016c02e87c51b261f1a003c87f036613941a4800680830e2c020400789c2001a020c05b00be13cc6459064800f028c30f80070ca2395a003c089028a010405183710c3e02f41bf80070c2e18647dc8ba70fba0e2c40040bd8112031c0a280a3073e016c05e887710ce400442d40bd80b602f442688552002212a05ec05b00be02f46a787710ed2035441388630a4e071206ac05b2002401440e40bd903e21bc0168856800f022402d805f000e2c9c02f80591b8a2b9c0bb8175026d001e22a80a30c3e0dc406380bd05c60b9402b8021130a0b8c02c805d028e1b4c1af8fff000e26cc57140bd8c3a0d8c20280e10981022606b861f01460b7431e8089080a138406380bd0b8613047c5408980be01640f180bd0146038c1ae808904d2051402083710c3e017c0be81750cca03541998b6f167a0f145b440e380b6017c0c0805b00b2038c19a8ace81c7035c30f80a305ba18f420280bd04d6015c03d802081af028c05e804100b6017c02c814b01ae185c19a8b27159e17042308b2f1652460c2f88b2081af052c09f40898146031c06b833300b6017c02c8b2715ce051c04440d7814602f413582dd0c7a031c30f8057080a170c7c580d7021e130205ec0a3018e0ccc16e837106ce0da402f805900ba2d8456f8eab02ea2d9402e805f16c2016456f8461017a21dc433853110b5031e07180a3828a052431e80c70146010402f805900ba05ec1bf818306662b9c5b08175054e2cf418d83c50412411c5b4418380b6017c0c0417b80b6017c0bd8181866a2c9a0bdc05f00ba05ec7aa833316c105ee02f833516dd052602087e10082028c40080410146052402d805d1b261cb43de817b104231b440e417b80b601746c9872d0f7a1fcc7cf87ea8293016c4148843107e206c638872d0f7a3e2441d414580821f9207dc33316c9031e0518041018e016c02e87e50fc2200464b86310fd5031e051804110021fcc29584570fdd02f64648b628147010402b805b00ba03ec7e7814502923d6c7bc8f0b0b822c7c0518ab9018e2c24566805b00ba118458e85530fe5028e1da805701460c0402d805d159a2c5c6a580bd061e0c343c54149828a03ec02086850c3e05240bd8ba700ba016c58c8acd0b7a06048c18b0903062c520bdc0fb0082052433c85c70afa3ada0a4cfcf0c72187c2e08ba7037a431c27f8546828b03ec31c80410c3e05142e08f79174e2ad4863414581f60524369805900ba3d6c78581b5076e0ccc56f40fb8d0a010430f80fb028a05ec020805b00be017458d82a90416017c02d805d163601040bd8be90412176434286390c3e100a0bdc04101f61a1430f805b00be01745d3817b16362cc42df818123062c3c5918183878a1f920bdc04101f60526342861f028b05ec0be866481f718e430f805f00b20174570831501f63d6c5d385010b7e433207dc05900be0174570831503c636fa020c04100fe148c23790c520550106228807f00822b3402b83831c6e0ae40a2845520210106020863b1d6d01060f481df029217047bc861f0082)) (q (ReplayFast.packedGroup 6 0x279451a8a511482054e65b802903e61bda0a1c6210c1e198430f8143036241340db854503b613ac4f28a35144a1b5c8a241438c1e198430f8a8313da295c52381db005207cc1b180531b8a1aa450e8c470b4d02de30486590c1a149433f8d7113650246048809d0072197c30486590c1a02dc0d7815d1bda3c4c28489b302a502de01c86090cb202dc21e814302a619fc33e81bb13c628cc5398a19015e3a948bc801882a7183c3308a7314f6413445d41438c12183c33086590a4a19fc0a18a73046e0d8c0a989b28287173451940b7812202742158d19087a06f40da865f0c1a142430f86210c46278c5198a1914f6288c53c80af196e154c35486af11fa265c3658d25189234ec0b08f17028500e621580b709c600e205bc4e30686107c32f86090c1a3adc05b84910a0e26cc53d403986860b1415f82bd0786197c30486610cb218345578705032a075c1f383d11a3206d409b8509136628e44f68a29039e33e40b0803913fd064e1cc91310c161824062822720720b1a0c8c60b2091063e30f88e0830b182c8954183917629ca08cc51700fe114c2078470808314ac020406f81ca01ba03cc38b0e3e1ce43db8bdd02320f1c7768f4f053602d4299800680e701cc03c879905ba273c6c190ed02961ab20c0cc9103820e142d040898006266c044842b0006266c34280df1fc605f62da898882f7041c3d08715116a31f44614177866216ec1b641478386393c3418e7481833fec44b406784ca0dc40a3828521b60b0410d80c10bce019c0ea40c184ca0dc40a382850436436c16080630181051e1b8806100e601e40ea80c18296051c060416f80fe07420b1c5df0df5038e2bc85771d52038a06fc1630c7e037c28d8ac082c7138c06fc00302de18e44cd8639135a18e44708639138618e44dd81770c72190449b863901be155c0e0816301b236dc0728f3881bf1dec3af80df1e3a22c20bbc63902eb0024480416f8c22184c73d86751ae1050e4568143136d05b604f841282d7063c7268192817b02f40abc4df000502f605e815682c71a243dc415f9f0a05aa0abc15702b3137400141578c8e13a40a086890a3e18847248204817b1a241ba80bc814f029c47e414982761fc20a2cf4f1dda12041c582cb0e7e1c6c35283c707923be45ee80b5033a040a0a1c0ed02ad001e0038c42827f001c7c6413d800e2b12043c007010d008e00380228223001c63c40d1800e0342087c0071869040e0038e7681f7001c731408d800e023207ac0070ea103ae00386c081c7001c34d40e1800e1e6a06bd06d139103562898d948193388484440c7932a3cec45440a3937a236c05180eb09c603ac063805d12d226840648b990f421ea43d587150efe1cfc06a8d8f0f1a24ba06ac9b51152070c79040c989be25444ca8f3b11520f941ac8017125d031e02e80c715ca03ac4a88ebf0d120324811820f0a9903262d681431371031e1ce8689027902f6687800280b30e7402c91690221028e4de8089137501be03787250799022607586850c7216e47f0405d801223ea02dc05b16da17e45c1405b8bda17bc5b54059873a0ddc34485fd04ca3bc4551807306ca06dc0af405781ca01ba020c0df0f461dec6ba402582b6027404f8980800f001c01287a1020e00943d080bd000d009600487f90082001c02c80250f1a03240b1862b10c5009602b820f0ff2016401283c3075e107202bc05700b61c54044405b8ff2010438a80070f1a03240b18b91102d015e020800700ae1c9c38a802500b6017202bc05702c5017602e8a9d1dee028a02ec8051df2206202bc7270e2a016c02e860106aa0ba440240418012010402b87da8083031c02b80d50f3e2e6c3b786df004a0f0c0038009008223f40c2803110160684406404186de099401280071b4a202c40b862b00820dfc1c587991005031e39380c680af015c06b40598e4e016206ec4510c8a171202bc0570ff1017e30d82c905d6039425987ff1f89015e01280d50f561cfc38a805704ca117c239836f1a1e147c01282650786017c02e820f05da0ba407282c91b06357c081837f07920f1c0e082b31b6e436c8a984d108c62d8419881a281ab213c06a87f881af1c9c77e40d580be016c3b78d4f10d21c9c22c80c780120162051c0091005009600380a3004a02f65ca88228147001c01281068113208c77c881080b33bf440840258f421c9c42080250ff20164344800906ea015c4088ef710620e742fe826507b644940be806a80b31e843fc80070f3e2e6c39380571046220c31680891062099402c804106fe01fc1de40418cda37cc020408980b601741ab40598fa61e843b786df00b6017c02c80091022359c42783d710e6116427988688083173c8368878804b21043d087270012204477b81e71061001e0d98025000e1f92012c87f000e04fc0dc87f31ab21b943c181c309ce3d7c3f3400790fe13840dc8009004a001c0d9805b00be0164020880d100e1f0447e810f095e070c0b64041814606e443f8041004a06cc05e8089018e03b46bd81d3105d02f605181b9004a06cc05e80c7909a265c41c81cb0eda356205ec05b00b2359c6bd86e1103e1c5c84440a3808206e443f8025000e016c02f87cd0f92353c3b887750e2e1cb477b87c501121f0c2d18ef881131a140ac404190fe010404484e510ed022602081b9004a) (ReplayFast.packedGroup 6 0x11f452d8a91005e1184501404f8162013c5178a11034e040a027c0b1033a040c52d8a1505220382026c00f14de292451d8259153204bc148848101c2287a009c037006a003c0098e010912003c12985a51bb2007c2114043806e00e401a86610c3e1884026804f0086000c02984870ac212a478488e080a7182432c8a97002619ea027c037006a003c30f809301420aa415684a904a615842dd8a5714c2161c3c3404d806a003c700911506620942021c051001e187c021804d152e291c53685bb048e161c52b9107188e1aa4875404d837a0d0c1df4043801e452453d81bd077d00e602889ef13b2014c2b089ed0086067430f89ef0b76161c01a89db001e27844ee802f027e274423e846113d100de01c89ef088a014401c89ef088a00d44ed89e5001e278401b858713b2066c02689dd005e04fc4e88475017e118425489e90ac211f44f6404d93de010e12389e2807310f401c8043006a003c12c8135001e29bc542828f14760f147e84039808600dc2c38035009a013c02880530aa2158409b8247007201a405890eb0d521abc62386ed220e295c5178a51035210a2034c00f14ce28c45268085142d014e30f862109d1014630f86210ade13a2027c0e5001e166c01c9104809b00dc01a800f025e4412021c037006a2924520800f147e02c42cd9105147a04bc7528a12806f00dc251865f158100de32c8609006e19fc01a800f0cc2010c143846100a5010e32c8609006e19fc01a865f0cc21214021806b19e601342158445001e27bc5378a49150a2a5c54c80b100520a3c0d48481021d013601b8035001e187c25485bb014a02fc4f78a6f14922a1454b8a011532011c014828f03521eba021c74707a6182c32c8609006e19fc2428cf708c210ac22289ef1946280201bc037087a15a201bc00f008629bc4f780350162152401b8a3b009e1ac434e804c809f013c2158dc2809b003c53786cf1509010e30f8050806f027c4f3803713b500d601a80430099014e305888f0b8900e60078133025e274c5048a071416331c5024035887a00e41268053006a27bc126860b0c1208fc03485a91b3a1712034c02b025e287c0078a6f14b20a340588047066204d41a18ea5199e28ec54286a9033231bc07a8a9708fa2f1c547403580a6121401c824d00da003c330861f0c4210c455d8069047e161c4ee812f13aa416409a89d313b2032c0cc8035095202fc0018ec30093440487b4035806a188c2a88fb107de012434b8e9d13be09d44e84053807209344f38a8d00d20d0c02940698c16182430f85ab157608fc2d44053802608fc0978a1b001e29a4529828d008e02c41989059026a3a945068a371502429463786a915162f1c3888a86809b188421b8c36807300e404089e28073278c01c8a7d086210f4036403993c600ac01c8a7f001e299430f86210482006421f8bc709d229dc2b0856f08fe29ec519819d027900e6007861f0026095c2d28a7d087a2aea009c61f087e10ea007c65f0c4600e4057804d0b56004c7d8878f001e095413c8048801f00e4007806d009a02bc249858913ce197c04a878f018a004c4ee8fb107de37a42c3824902660d0c09789db13a6344c4ea803704e6032c34b89de8027003c009404d801e014a009c24313c5003e01c865f0c1618245608069001e090c669400f80d200e432f878f21f22f1c026902b0c460afc0078469090a0ae4307827317aa33bc00e8621002604544bc8ac10c121964084809d229e19ec0c14069807201b40348431178e197c3c790f908d233bc00e860d009a40ac00784850572183c1398bd5179a09e404f86210026188c08a83ef1582161c3308659156e169452c84a514560e24531406980722f1c32f878f21f211a4677801d0c1a0134815800f090a0ae4307827317aa2f3413c809f0c42004c311811507de2b042c380af14be283451385a5019a1a5c529404d80722f1c32f878f21f211a467780690c46012402640af80722f1c6b240818d7229d423289f8809b00e4677801321ae4314062806d0c3e188404f80af09d215842b780810862280454b804d1475020631080390c3e13a42b78561018a27ec51b8a8b009b02040ce8161009a064a057c03919de004c062865f049e25e43c7808102c2154405b80af03ca28ca057c0c5015d02de06287b1078602be0c882c6813f00ac0148a42813b15947504095886210b44f5405380a627ba007c0390c42197c0074039830a110401c4053849e278a01cc0530072246404f80950142197c30582c7093e104c87d845104e611ba029c4e300a5024605788e080a7188400180530572063a029c0390cbe1824307861f0c1a0274029833113e6048c1508a7d063a005c0de810b12ea29ea029c03908560acc32f86610c3e1884311860d0122090c124805306fe37c40de81b50a1202dc4d9866700060ec4051814312ce24a447c89931352253c79688a5078e177439c41438c42000c311861f0762197c30486610cb2149c47e899712a6045c456876501ca30aa05bc1bd085628e44f68a5702a6291a057c6210005014e3108003016e182430786610cb2050c0ae867f037641340db819500a6276c5098a2d15ee28f2029c05313aa275c35f89dc80a700a402986a9188e02bc50a81971db902be01480530d52311c6208a2f144202bc3da81978c3e25641c08970832b)))) (q (q (ReplayFast.packedGroup 6 0x44631886b125e041c3d0871518fa25441dc88da804726ec3138017125e23ec1c580231df10016008837d125e00d44b48067137a0014749814511f500d64dd80bd137a00d44a888db0076002447d89b51376013400b892f071e3d844d0404d937600446468c2520521e84072820f011d00ee01d812b125d00ee00881e50a3a00d44a8800911f626ec05e89bd0c4e0ddc1c785dd184500d646d82bf0022099471b40298b9e174406b401d80de101a008c01d13761394008401d80061374008c02912d2017400889b51152070c00e89bd0146126c14989bb0ab61dec38a895120ee013200ec1c312a22bd44d04011936a01744548011003a00a401d89bd12d2070c01a87152112013627080888077199c00888a9005225a44d98df4806b1ce43bd83c906fe0e2c4de80a31eb6126c2ac4011802224ba00ec011125e00a400989ba802322a40148969136a00d446d800122660dbc0e189bd05ba00a43cc8d8304ca0dfc1d483ab1a122ef45cb8011003a11b44dc40358f1a236a014c035007623640958028808700046de403b800200ec28d8e1e807726d401ac035137602f402189bc806b00a4004832f10ba14bc2d584e509ce01b401a889111d223f447a804d012e26f201ac4e5005214bc01a803b114e254c394899e80771394273806d005221742d5832f009a00ec4de404d8b02381c77583a3177e14942e783e305660a0201dc0290a5e00d401d877b11521d7c38a80ed20ee307c4a5403b89ca199c273806d093626cc2aa4029805200ec4dd404981be332a021c219134100ee00488fb017a26f406389a1043213744da402989ca002447d84e700da00a424d803b134222a43ce8203012e0dfc2e789511546236a01dc9a1068e26f431c8ccb006a22a43948950806b13844ca402989c2002447e88a7125a265c064899e802700240098965113a18b44778c7712c600a44b58b991d161e843d4876f0efe137c0b2806d12d200be25b8d710a4a1c8a014c013113a23bc63b84dd12c5004e009800309be147c2c38ac0802700a401d88e3060200a401d802f006a21ec004853b002500ee017803b006b000c32384df157500be014862d0c961e84393802f18c63a441078035115e272c7f78957075e237a01ac0350077000c26f8140806b0c04631820f1d2218b432587a10e4e00a44598fef12b61074471402f860200a40048903112623fc017814711f900be04c88b4805318b41c5897b0052405c6b4873a805317bc5ce4027804e0dbc45e40278c4e245445e82651b060d9430c837f1ac2173c1dd85f51cd1008e389871517361ce43d2866c803f0eec61290290baa00cc37a40139176240c4b9893912b616b42fa8737078e1e1c39d87211fad000601d81350001003e0b48922800300042fb801f004e004c011800f005e443c02a86b10d3a000452a828d056d008e013806d001e007c02182530b6e004c017910f00aa1aac37986a9008e00040118029042207cc2fb8a5480470ad45168a45078a17c40118034808700ec0098001049a17d42fb8a928077004c00085f714f100de77c8936805f000400985f713d5009e000801f001e187c215802713ba00dc4f3803b04a6276c2dd8587005e43e44e8403b88561884013803713ce00e61fb8f84806f004c01389eb085a27bc8818013004e27ac21689ef0c3e10ac2dd859513e211ec2c380010172007c4ee800f04a2276c097810313aa066409a89d8804f10ac000801f0026003c30f910f006e295401c8a89012a2a4c2dd858714f209340134039806e10ac01c4027804e291201cc6210026007c52a80010cbe0fdc87c8f85224627f45228587005d00de000801f085e10cc01b8a5914a60a7c2f88a5a806f10bc01b8537049a29d43108cbc806f0004146842f0856007c009800f0c3e094c12885bb006e290c87c829f1de604bc4fa8a4b148e284c23d81a71a8d00de2c3800f221e009e69191068003007c009800f0c3e188453589e1149a443c00086a9188e009c215842f086629a45378cbd053e16ec51f9109201d009e013800f02662992013c013001e29ac4f0910f004e27dc00086ab0d6e00e45324027801e282401b80490076004c0078a6b13c2007c526910f0cb20bfc0078a6502c2009c00086ab1876197c330812f142e3a940658a6701e204d465a8a311b7e427c8648a5d213a33b201dc00f0662299201bc00f13c2004c535910f00021aa4623801f149a00dc2d58253007616b43c481ff14b900de0078a6514de09346628a3e8003015400790fd14d2188421583f721f242cc000401f801e00dc021823f0cc2007c027827e8087004c53c804d006e010c027c3311719010e0078661008609fc00f404d801e17dc5324043801e08fc532823f048217e453e4037808600dc009859b0b4a2a4c2f88a98808700dc007859b14dd00de0078037002617cc5354039801e04cc09a8a091d3e28c201bc0130bde17e42d28a94806b292c5208ce9148d004e00985ab006a003c21e82530c3e2aec2d2860b006e187c036800f0cc20a1c2d988e0806f11842e2401f8c3e0242009c43d006e00d4007861f002616ec700825319a2007c69540138026010c01c8051006a003c2c3804d220a01440078247025e013c51f8a3114e2293450b848122120382027c0470162013c5168a4b147a06742408087189a03ea027c04f0902) (q (ReplayFast.packedGroup 6 0x8c32e88e104c2177c2f0807d02dd008e0138050800f26b40428007010e2562003c631004625c4004890106960e1416680070cde1edc3de87270e7e0d441e481c100e1001e0048901059a008c4b883850a2e1494003872706a204e401f40078a6a14cc0118971070a1544318816110fa1ce43db83c9078e19b405a8291000d0216011808512e1008e47083770a2e220403f804f011a0cec047811900460f740bf8150811b02340ee8db71202256403e89ac804702344ac804f11020f7c1f08d9b1c6e083c12d80230272023c6018900811f0cec08c810c8047013c1f0807f06ee05fc6cd851711022b1c011408d829e077449e408b8aae26b2043c45911c102164e18083135a31fc3de873f078e270c4d68c7f0f761dfc29685f70aa9020e47083c30cce021c11940778efe270c24d855480530f0c2758161010625641b7888104ca00a422f8087010a0acc13f90db00ee404406981391bbe26b2043c37f07161e6449b40859cd218c44d640838cce0d2c0b388b0810303b4765407d81ca0414851899a80e3256438a8c870a2e039409c872f11c1019e03388e080df00741078c7d0e261c645fb87630159015e63e8c87041e015a000c001199901ae000820080d30004236405d800245b202ac00100e1014e0008abc80a30004732404f80022eba026c0011cad00ee0008dc8806700045e9403180021992016c0010c39009e1be88e080474444847401f8f1e12147dd40138a2a0012007c00f003e2594007801f122a18b4036815912d619343cf87a70e6a004c00181050046001407b8d95128210244238973031625bc2d88d488047149c391401f80061374004802311ce007c03688bd004e019c2d983591215009e498889903860a4a011c00f002618b40b08023070219345fa826d1eba1e843cf87ab03321c9c38e873f2186420c1e380cf051a07e405a87070e12313c36c8131023a02343b3402382b2003c00f800900da18b432687ab0e7e1e8438a80130046230c6c788ea8047019c07b88dd11ae00142d986c6803f009c471802d00120564018801f0f3e1eac5cd871d004500c61c588fd1ec223da016c8bd004f003c0048003005a004c44c88e71272009c48584cd1829009e009892500020dbc009893917321e843cf876f173600cc49885190cca068c01384470272116427b8004805b003c004800300da14841be801f0f421e7c38a872717362fc401688e7127224942d98181121600c400290311f6a14fc49a403398fe1c0c1bf839b117500b603685b3000624ac1be8521001e002432587a10f3e1eac5cd873f006635ac0e0802d078e0acc01d804d120617744ad404d981a0eec29285310b9e067c002403b91ee17744a6402d8c961e7c5cd8031000a00ec481802d11ed00ee63190e70d4100ce001800f1a6600241bf88bb0716357c481861b05c60b9474881ad109100b62988c0c80473a2c6408033059618b4185873f1eb22e741c587b31c2e051480b8bdd09020a440ce858b044a02d407580d11f05007e60a893e802300045f5400f800613740078003096e145400f802d017a055404580a105e1003e03680bd002200ec016800f117e189c0118c930009003e000851b005a00ec05e80050676007c008892b009a2114007864d0f421e7c59c87150e4e2e6c0608c711f0204ec443403b89ba00ea026ce8b117900ee00f806d017a26cc495872311b900b600880bd078601b40b0837703ba148c01684c309ba04140c681391b8a0d0c01d8005136615140268b03168232047458033019603cc61d86cd0dd241fc6aa8082809b02f449c8925030e24c201dc34305fa041426e81dd01ee36542318d6f01360f041f1402d803e02f4471806d0b660004291810103ba0ddc00f8c8d0f421d7c3b78beb11ba233c0e4800501ee106c20c81e0803f0cec0088ae50166007c0368023017a22fc31382bf068600b401d845907d62574002837f124100ee00f8375057e386c0598ae5002202f419d806d005a436c132807700fa117c578815f01422464228896d08d100b605e8375004600b449c892302d2189c2d9849b0e46244c706852501520012016cc811d1622fc60a820f0f4209fc38a872704b643740604023824e24c200fc375057e386c05e8ae5002201b40118931138a16cc6468c631d221e7c10780e501562e6c4a98f81003e26ca011c51f00da008c016802f992a0012016c51f0046189c017806c804701b405980bd002224e4459862d059619347158c810f421ea4072820f0ede1dfc78c89af02ca001425b8d9508c642dc391401f908e07f44a94011867601b40088ae511ce18b405e890311fa1c8c29688f680230cec45a4005800a007c4b44005800a38e4008401f801223ec00f84e10009007e01d8023132a007c4da802d134100ee01180a3000a26f400884e51fc626d44ca85ab0b6a268424d89b91e72245c072907d0a4a102478580c311b500d62d7806c804724bc002801111b617fc4de801111b6008c4a883850699008e008886b0771007e27280058046002401a801112d223ec002801f12a2007446d401f937a004403388da800b002447d886b006a25a401d89bb002232343cf87ab1736236c00f89510772001200fc385003e3d1a01dc9bb002e24bc01a89690b662acc0514023801200d44dd820f007616cc4b48023014500ee107805d1376) (ReplayFast.packedGroup 6 0x8c0108139004e0072011c003006e005c16e801b09ba0cc400a820f020e1e8438a800911fa269c17682e90c5603943018605059e12cc01490111382048438740218042005c00d800d002a000c26e800f006e084c198821b041e041c3d4877f0f421dbc38a86df004603942599011066e3d9c00289b302ca304c4b24021802e006c00184dd002a083c01b81070f421dbc38a800f0012224c45588a305da327c072800509663d9c80840178036000c26e803709be0054109821b041e041c3d0871500da00240538021004a102400481070f421c5405387a70e6a005c6a44023801a00241768f0d11dd00860018037020e1e8438a86df001e003400480e501f20bb467188ef112623ac8a08004803b005410d82130006006c5c9803709664154808401b8006137401b8331002a083c08387a10e2a003c006800900c601843ea881305da07bc56c40158006147c26f8ac1000600dc08387a10e2a005c00680090472340400a82c900362e7c259833101ca04a412882eb06320acc27c88ee80370114001401580060114001803709be147c00a82390c860cc426e8f7d0ba638540948ed9096609445a4820d04e2343a00ac003002a000c01b800d0c8e06fc0ac8690802b137c28f8ac0801f055c00780170c8e005430986110c82190c0ac81f50a8a26cc2dd83311709005600180150996000c00a841102ae003c00b864700360df403f8f99158605da00dc00302ae003c00a8411082e041c3cf852100121fec00d8b9f01fa053401680050aea008401188b51186007446b402386e201340a58d90804300542048157001e041c3d38735002e01b46a488dc803701ac02e82dd022500560ac8015229a111c01790450006055c00783e91f2e2e4c118861b0c2e184c617904502ae003c06e82d5190900560ac801502ae434c010800302ae003c32383e9096e14840118471088e00bc0df84830cba006c30b8613001a151c33f811f02f100be001815707d212dc00284ab001e041c3d0876f136613ba011c3710006148483181570036186c309800f00f601d42308b9304620cc46428e61063e0aa4386820a8043000c290906302ae191c1f48617001a00c401080750d2205b4254402180060fa42908031097212dc23884830006055c0078521001a191c34890d31e6e05ac324806506d1006e1be807f120d00560ac80030a42418c00a844f09720fa200ac20f003623740218005000614840ab800f020e1ea43bf87a10ede1c540038c191d063e547b18015135d006e71a8002801b00340f3803e801b02f401f81590036008c02088dd11c6000c26f806d002e0034017401b809e0014011803f020e1e84671800309be1c9c195800901b60c8445a88c319ce105c00d8020809f008c0ac80bd0006137c03688dd192a238a021c03f001205ea020c1590006147c26f8e148047008c01fc0370005008e0018fcb05be010c020820f15ca041c3d087270e2a0cac00184df008a008c01f895280872b9405e800911ee062410c88fc80832b9408387a10e2a02f400480a7007e31f447b8219031100fe05e894d0432256a01dc8a301da264201bc4df001d00a6083879f17e21e9c3a78017060230742c6858f09ae0a6c11486d115d5009e07c803b1581009628f83248047321c0728021804244ac70c8617004900862598021173e2e4c0909055004a01a409c8023162237f2012c4b30a3e1ffc26e8e1500d200845cf812120aa04e40ad8d5d054206d412d905d0049008e308864105ed00763158316802b137c16e86411f1e014a003c00911690006000801512e22b94470400191c2001c00289c3135a008c4cd801d12b200544b88001139a025c7e588b0804700744ac81750002273446280411161001e4d689c3003a256400089cd000e025c458401d91c2002448089ad002a25c40f389370596021c572800504ca00044e68631138600742e785c9088e35842ba8780803b12c47988ddf0f6e04e43b7850d0bcd00560ba88e10002273400a88b1004600a4002401591c200044e68083000227344d686310046317c33787b70f7a1c5439f83c70566005444080ab21b6083c0398036802b000401183c3139a256411982cd135a317c3188def0cde0acc3db87bd0e2a1c9c5768c7d121a22c4107825b22ba2382000c0010d0e005402788e0802b000400a80050d0e22c401f8027003a256201fc4dd0001007602188e0800300044e1801d000e036401f84df00da001c24d855b0efa23843a6818b08ae116455d83fb01a900fe00388b1001224044cd80ed11c211644d690a312b1007600e8067000a00044e18009120222c406c803f133603b44d68171042900fe00e8005135a137c03688b10002270c004890112e22204293807718261c643c188e100be0f2a00ec0050002270c4ac801d116203640a489ac803b2564002800113860024480897111c200741078c7d0e321dfc01f806f133500fe0828db70382022a000c8e10002220402c40278012009c480400180020024480895906ea1a2400286351162343c013c99b01be045a011c087078627340038959046626b401189c301b22bd2011c631000e22c4004890115da1ef43378525004e0b6c09c8022804f001c458890115da1ef416684ab096e181c4cd90770e26319c2214023810213744cd40078012240428b8881135a001c4e6808712b2))) (q (q (ReplayFast.packedGroup 5 0x5c07a80eb0d52002c5808129025a2a9c57990a5167d005e0d2819b00272c040968b3e801b001c11e82411702339402d40078002001c11182550b6a0d02003c01900022d2c5538047000e194c12285b516d618a487586a91bd22f1c07f805317062df411a820706260a446a68b01034a2dc2003c001154e13840168b81005203fc5bc863b186e3f8401e865b0f1d001600083450002139c01b8007132200dc0218007132e00140108001006e010c0038997004e2b4c1bf82990035001e0008023002e07040218055000e00dc00689a7007600c4482803e801b000401180170382010c026800d138200bc57d8db4801b00042568023009a015c02285d1001a004c2638e3115a5008e0008043000a010402489c50046013c01f4049800a26ba020c04d000a272a00bc001002e1a346d680230063235c017c04d008a237a011c00511c5008646a8037119a00dc026804511a1005e000868d1b5a004e02188dc801b003402a8007006e004608d8996800b00040038017002200dc5ef868d0b72009c0028dad0382156c017877b0ebe413c0444005800200445ef85b9004e34b400b803709ca0124461808911be008446b8d7d0062004c00284091f7a11a200bc0010046016400884e500aa0104445802f002e013c4574059806e0222011c055114500460008bdf0b72139401b804912a60154455800109ca00dc4cb8639000e1a3408b84c908120044002801300463ef202bc62f0c6226aa02ace390001001e0008e39000e01462738000809b34b40004007800234b40268007001223dc47f8903008a2b9447e404d800200dc27283470092002447e8007005e01340138051112a26ac6be88ec80a30004272800911fa00bc47b804f804e149c3bc404d801200dc4794045804e2232021c4e5000101060738000807f004c432403789c20002019c5b5000100c65ed874b006a00da017c013006500b619a802d15563dec32d833509c213945e3801f170200c40208b7a805b3dec32d833509c200fc0178aa7178e00b40208aa4805f3dec32d833509c200a40178b79178e010605d846e807f3dec32d84e5003d0046009800508d1003627284dd00220024572800c804b407c1fe84a88047177c01280231da500de21a806c806310bc036402f886601b2016c42d00d900a6218806c804f126c036400588ae0012012c45b0009008e2a08004804302840b1401d890a34a200dc0891339005e02a8124802b0e2c39c80790791003e38a872700ad000e1c582988003000c000400d8722000e00184dd0006137c036801511ba003c0068adb0525005600a821b0426000c01b84df0a3e006c5c9801705ba) (ReplayFast.packedGroup 3 0x1a007c0430066008401b89971262002447e802b132e03b44e282cb002e21c443a89a70022005446e800f0052254a015c00911fa00964988f39134d00160028024800300b40004029800a14ea011d079000100865ef8000803718ec0004019800a259200bc00512d5004e32b8000801b0d24000400b800a25ba003c00109ce2a9c000801716d618a40068019051a002c00384e1005a16d465e84271b862de423a8b7f005604440d3819d0025002e00080170016003412b85b5084d005e000800709c2092c5538b81005200e45bc400b800a000423a8b6b00162dc41fe86390d0a05f45ef400b8c52003400c828d0096)) (q (ReplayFast.packedGroup 2 0x4c007805700a20024005800311fa27042568931059621c401280350ba203bc0748a9b01c61e12001c00b008a24d401380028017005c022800a8027004401b8043132e003c0288991008a2662008c01100a2003c0114011808601444e2800f004e0074003400f80a2003c01380430066006c009865b003e) (ReplayFast.packedGroup 1 0x68003000a01440198000800b01441a040038086003c00880510006199c4d589a7003224942e880270716001c0b9800512c22dda001c0430022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25178 : (runProg 6 (evenMask 217) (s25178,get4 s25178 0) p25178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h99 h102 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25178 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4251 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z6094,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u99 (R u65 Z1700 65) 99),(R u57 Z2941 57)⟩,⟨⟨Z294,(R (R Z4688 u50 50) u114 114),Z294,Z294⟩,⟨(R Z1125 u118 118),Z6570,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u7 Z1997 7),(R Z3261 u125 125)⟩,⟨⟨(R u76 Z477 76),(R (R Z5406 u50 50) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,(R Z7252 u28 28),Z1341,Z1341⟩,Z2334,Z3505⟩,⟨⟨Z692,Z5680,Z692,Z692⟩,⟨Z1554,(R Z7761 u28 28),Z1554,Z1554⟩,(R u121 Z2548 121),Z3763⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4343,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z915 u114 114),Z6242,(R Z915 u114 114),(R Z915 u114 114)⟩,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5015 u50 50) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z6808 u28 28) u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u102 Z2058 102),Z3333⟩,⟨⟨(R u76 Z522 76),Z5453,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1392,(R Z7343 u28 28),Z1392,Z1392⟩,(R u126 Z2393 126),Z3575⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1585,(R u99 Z2656 99),Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4447 u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),Z6366,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u108 (R u99 Z1852 99) 108),(R u121 Z3057 121)⟩,⟨⟨(R u71 Z368 71),(R Z5222 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),Z6893,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2131 u107 107),Z3385⟩,⟨⟨Z621,(R (R Z5515 u50 50) u114 114),Z621,Z621⟩,⟨(R u76 Z1436 76),(R Z7450 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2441,Z3620⟩,⟨⟨Z758,(R (R Z5838 u50 50) u114 114),Z758,Z758⟩,Z1605,(R u117 Z2761 117),Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4615 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),Z6482,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u102 Z1954 102),(R u126 Z3206 126)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z6976,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 (R u76 Z2284 76) 108),Z3454⟩,⟨⟨Z652,Z5597,Z652,Z652⟩,⟨(R Z1495 u125 125),(R Z7646 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u108 Z2485 108),Z3710⟩,⟨⟨Z798,(R Z5986 u68 68),Z798,Z798⟩,Z1652,(R u117 Z2866 117),(R Z4199 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4275,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z6126,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1712,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z315 7),(R Z4929 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z6610,Z1129,Z1129⟩,(R u71 Z2013 71),(R u126 Z3294 126)⟩,⟨⟨(R u76 Z481 76),Z5424,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1364 u28 28),Z7295,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2344 u125 125),Z3522⟩,⟨⟨Z699,Z5692,Z699,Z699⟩,⟨Z1559,(R Z7768 u28 28),Z1559,Z1559⟩,Z2620,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4371,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z6282,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R u57 Z3020 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z5030 u50 50) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z6845 u28 28) u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2081 u120 120),Z3351⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5479 u107 107),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u76 Z1423 76),(R Z7357 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2403,Z3593⟩,⟨⟨(R u7 Z725 7),(R Z5800 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1590,Z2661,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4492 u50 50) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),Z6394,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z1894 u38 38) u53 53),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z387,(R Z5246 u22 22),Z387,Z387⟩,⟨Z1235,Z6899,Z1235,Z1235⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3415⟩,⟨⟨Z629,(R (R Z5545 u50 50) u114 114),Z629,Z629⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z7522 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R Z2450 u107 107),Z3639⟩,⟨⟨(R Z781 u12 12),(R (R Z5855 u50 50) u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R u117 Z2769 117) u118 118) u125 125),Z4083⟩⟩,⟨⟨⟨Z247,(R (R Z4627 u50 50) u114 114),Z247,Z247⟩,⟨(R u117 Z1064 117),Z6502,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R u102 Z1971 102) u118 118),Z3231⟩,⟨⟨Z450,Z5332,Z450,Z450⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6999 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u108 (R Z2289 u107 107) 108),Z3470⟩,⟨⟨Z663,(R (R Z5626 u50 50) u114 114),Z663,Z663⟩,⟨(R Z1499 u125 125),(R Z7691 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2489,Z3719⟩,⟨⟨(R u76 Z802 76),(R Z6006 u68 68),(R u76 Z802 76),(R u76 Z802 76)⟩,Z1656,(R u56 (R u54 Z2881 54) 56),(R Z4216 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4291 u50 50) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z6174,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,(R u102 Z1743 102),(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),Z4944,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z6670,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u99 (R u71 Z2021 71) 99),(R Z3315 u120 120)⟩,⟨⟨Z485,(R Z5434 u107 107),Z485,Z485⟩,⟨Z1375,Z7320,Z1375,Z1375⟩,(R u126 Z2377 126),Z3550⟩,⟨⟨Z703,(R (R (R Z5755 u50 50) u107 107) u114 114),Z703,Z703⟩,Z1574,(R Z2638 u35 35),Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4399 u50 50) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),Z6306,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1834,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z5045 u50 50) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z6885,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2095 57),Z3357⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5488 u50 50) u114 114),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7364,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2413,Z3609⟩,⟨⟨(R u71 Z740 71),(R Z5810 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1595,Z2674,Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4568 u50 50) u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z6414,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,(R u117 (R u102 Z1900 102) 117),(R u108 Z3103 108)⟩,⟨⟨(R u1 Z402 1),(R Z5272 u22 22),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),Z6923,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2187,Z3427⟩,⟨⟨Z638,(R (R Z5560 u50 50) u114 114),Z638,Z638⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7578 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2454,Z3661⟩,⟨⟨(R u76 Z785 76),(R Z5954 u68 68),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1637,(R u56 Z2830 56),(R (R Z4097 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z4649 u50 50) u114 114),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1104,Z6530,Z1104,Z1104⟩,(R (R u102 Z1975 102) u118 118),Z3245⟩,⟨⟨(R Z461 u12 12),(R (R Z5357 u50 50) u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1320,(R Z7128 u28 28),Z1320,Z1320⟩,(R (R Z2318 u46 46) u61 61),Z3488⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5641 u50 50) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R Z7736 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u108 Z2499 108),Z3737⟩,⟨⟨Z811,(R Z6026 u68 68),Z811,Z811⟩,(R u1 Z1666 1),(R u56 Z2888 56),(R Z4224 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4315,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z901 84),(R Z6194 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1762 u114 114),(R u121 Z2962 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4960 u50 50) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z6710,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u56 Z2038 56),Z3323⟩,⟨⟨Z512,(R Z5445 u107 107),Z512,Z512⟩,⟨Z1388,Z7334,Z1388,Z1388⟩,(R u126 Z2386 126),Z3569⟩,⟨⟨(R u7 Z710 7),(R (R Z5774 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1581,(R u99 Z2647 99),Z3840⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4431,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),Z6338,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 (R u99 Z1846 99) 108),(R u121 Z3045 121)⟩,⟨⟨(R u7 Z344 7),(R Z5208 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),Z6889,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2117 121),Z3375⟩,⟨⟨Z599,(R (R Z5498 u50 50) u114 114),Z599,Z599⟩,⟨(R u76 Z1432 76),(R Z7424 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2430,Z3615⟩,⟨⟨(R u71 Z748 71),(R (R Z5823 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1601,(R u84 Z2712 84),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),Z6442,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,(R u117 Z1909 117),(R u126 Z3200 126)⟩,⟨⟨(R u65 Z424 65),(R Z5285 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z6936 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u108 Z2279 108),Z3446⟩,⟨⟨Z647,(R (R Z5575 u50 50) u114 114),Z647,Z647⟩,⟨Z1479,(R Z7592 u28 28),Z1479,Z1479⟩,(R (R Z2478 u46 46) u64 64),Z3691⟩,⟨⟨(R u76 Z791 76),(R Z5970 u68 68),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1642,(R u117 Z2862 117),Z4119⟩⟩,⟨⟨⟨Z290,(R (R Z4675 u50 50) u114 114),Z290,Z290⟩,⟨Z1114,(R Z6550 u28 28),Z1114,Z1114⟩,(R u7 Z1986 7),Z3257⟩,⟨⟨(R u76 Z470 76),(R Z5388 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1337,Z7179,Z1337,Z1337⟩,Z2323,Z3498⟩,⟨⟨Z684,(R Z5672 u107 107),Z684,Z684⟩,⟨(R u126 Z1544 126),(R Z7743 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z2522 57),Z3758⟩,⟨⟨(R u1 Z823 1),(R Z6062 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u65 Z1692 65),(R u56 Z2897 56),(R (R (R Z4231 u22 22) u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4255,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z6098,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u99 (R u65 Z1701 65) 99),(R u57 Z2946 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z4691 u50 50) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),Z6590,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u71 Z2007 71),(R Z3263 u125 125)⟩,⟨⟨(R u76 Z478 76),(R (R Z5407 u50 50) u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1353,(R Z7254 u28 28),Z1353,Z1353⟩,Z2336,Z3517⟩,⟨⟨Z693,(R (R Z5681 u50 50) u114 114),Z693,Z693⟩,⟨Z1555,(R Z7762 u28 28),Z1555,Z1555⟩,(R u121 (R u117 Z2550 117) 121),Z3764⟩⟩,⟨⟨⟨Z35,(R (R Z4347 u50 50) u114 114),Z35,Z35⟩,⟨Z917,(R Z6254 u28 28),Z917,Z917⟩,(R u99 (R Z1814 u67 67) 99),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1163 71),(R (R Z6839 u28 28) u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u102 Z2067 102),Z3337⟩,⟨⟨(R u76 Z525 76),(R (R Z5467 u50 50) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1393,Z7347,Z1393,Z1393⟩,(R u126 (R u102 Z2394 102) 126),Z3579⟩,⟨⟨(R u7 Z720 7),(R Z5794 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1586,Z2657,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),Z6370,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u108 Z1858 108),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5229 u22 22) u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z6895,Z1222,Z1222⟩,Z2136,Z3386⟩,⟨⟨Z625,Z5519,Z625,Z625⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z7451 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2443,Z3632⟩,⟨⟨Z774,(R (R Z5841 u50 50) u114 114),Z774,Z774⟩,Z1606,(R u117 Z2764 117),Z4063⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4619 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1056 117),Z6486,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u102 Z1957 102),(R u126 Z3209 126)⟩,⟨⟨Z436,(R (R (R Z5302 u22 22) u50 50) u114 114),Z436,Z436⟩,⟨(R u121 Z1279 121),Z6979,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 (R u76 Z2286 76) 108),Z3456⟩,⟨⟨Z653,(R (R Z5611 u50 50) u114 114),Z653,Z653⟩,⟨(R Z1496 u125 125),(R Z7647 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u108 Z2486 108),Z3713⟩,⟨⟨Z799,(R (R Z5990 u28 28) u68 68),Z799,Z799⟩,Z1653,Z2869,(R Z4200 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4279 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z6134,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1734 u38 38),(R u121 Z2951 121)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4931 u22 22) u50 50) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z6618,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u99 (R u71 Z2016 71) 99),(R u126 Z3302 126)⟩,⟨⟨(R u76 Z482 76),(R (R Z5425 u50 50) u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1365 u28 28),(R Z7297 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2345 u125 125),Z3524⟩,⟨⟨Z700,(R (R Z5693 u50 50) u114 114),Z700,Z700⟩,Z1560,Z2626,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4383,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z6286,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1818,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z5036 u50 50) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z6846 u28 28) u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2083,Z3352⟩,⟨⟨(R u76 Z578 76),(R Z5480 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 Z1425 84),(R Z7359 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2404,Z3595⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1591,Z2666,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4555 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1009 84),Z6398,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R (R Z1895 u38 38) u53 53),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z6900,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u108 Z2164 108),Z3422⟩,⟨⟨Z631,(R Z5551 u107 107),Z631,Z631⟩,⟨Z1447,(R Z7526 u28 28),Z1447,Z1447⟩,Z2451,Z3653⟩,⟨⟨Z782,(R (R Z5856 u50 50) u114 114),Z782,Z782⟩,(R (R Z1630 u30 30) u64 64),(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4628 u50 50) u114 114),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u117 Z1067 117),Z6514,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u102 Z1972 102),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z458,(R (R Z5334 u50 50) u114 114),Z458,Z458⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7059,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2295,Z3471⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5632 u50 50) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),(R Z7692 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u108 Z2491 108),Z3722⟩,⟨⟨(R u76 Z803 76),(R Z6010 u68 68),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1657,(R u56 (R u54 Z2882 54) 56),(R (R Z4219 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4292 u50 50) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z6178,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u102 Z1749 102),(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4946 u50 50) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z6682,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u99 (R u71 Z2022 71) 99),Z3317⟩,⟨⟨Z486,Z5436,Z486,Z486⟩,⟨Z1378,(R Z7322 u28 28),Z1378,Z1378⟩,(R u126 Z2380 126),Z3563⟩,⟨⟨Z704,(R Z5759 u107 107),Z704,Z704⟩,Z1577,(R u99 Z2642 99),Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4415,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z6310 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1837,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5046 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z6886,Z1182,Z1182⟩,(R u57 Z2097 57),Z3359⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5493,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u84 Z1429 84),Z7367,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2418,Z3611⟩,⟨⟨(R u71 Z742 71),(R Z5816 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1597,(R u56 Z2683 56),Z3880⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4583,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z6418,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,(R u102 Z1902 102),(R u108 Z3105 108)⟩,⟨⟨(R u65 Z418 65),(R Z5275 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),Z6926,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2210 u35 35) u44 44),Z3428⟩,⟨⟨Z641,(R (R Z5566 u50 50) u114 114),Z641,Z641⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7588 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2463,Z3663⟩,⟨⟨Z787,(R Z5958 u68 68),Z787,Z787⟩,Z1638,(R u56 Z2831 56),(R (R Z4099 u50 50) u114 114)⟩⟩,⟨⟨⟨Z287,(R (R Z4651 u50 50) u114 114),Z287,Z287⟩,⟨Z1105,(R Z6534 u28 28),Z1105,Z1105⟩,(R (R u102 Z1976 102) u118 118),Z3246⟩,⟨⟨(R Z462 u12 12),(R (R Z5376 u50 50) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1322,(R Z7132 u28 28),Z1322,Z1322⟩,(R (R Z2319 u46 46) u61 61),Z3489⟩,⟨⟨Z679,(R (R Z5642 u50 50) u114 114),Z679,Z679⟩,⟨(R u126 Z1539 126),(R Z7738 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2504,Z3739⟩,⟨⟨(R u1 Z814 1),Z6030,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u1 Z1668 1),(R u56 (R u54 Z2890 54) 56),(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),Z6202,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u99 Z1792 99),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z4973 u50 50) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z6713 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u56 Z2047 56),Z3325⟩,⟨⟨(R Z514 u12 12),Z5446,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,Z7337,Z1389,Z1389⟩,(R u126 (R u102 Z2388 102) 126),Z3570⟩,⟨⟨(R u7 Z713 7),(R (R Z5777 u50 50) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1582,(R u99 Z2649 99),Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4435 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z969 u67 67),Z6342,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u99 Z1847 99),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z362 71),(R Z5209 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,Z6890,Z1210,Z1210⟩,(R u121 Z2119 121),Z3380⟩,⟨⟨Z609,Z5508,Z609,Z609⟩,⟨Z1433,(R Z7444 u28 28),Z1433,Z1433⟩,Z2431,Z3616⟩,⟨⟨(R u71 Z749 71),(R (R Z5826 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1602,(R (R Z2713 u114 114) u120 120),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4595 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z6446,Z1023,Z1023⟩,(R u117 Z1911 117),(R u126 Z3202 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5286 u22 22) u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z6937,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 Z2280 108),Z3449⟩,⟨⟨Z649,(R (R Z5576 u50 50) u114 114),Z649,Z649⟩,⟨Z1485,(R Z7594 u28 28),Z1485,Z1485⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3696⟩,⟨⟨(R u76 Z795 76),(R Z5974 u68 68),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1646,(R u117 Z2863 117),(R Z4191 u22 22)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z4676 u50 50) u114 114),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1116,(R Z6558 u28 28),Z1116,Z1116⟩,(R u7 Z1987 7),(R Z3258 u125 125)⟩,⟨⟨Z472,(R (R Z5391 u50 50) u114 114),Z472,Z472⟩,⟨Z1338,Z7185,Z1338,Z1338⟩,Z2325,Z3500⟩,⟨⟨Z686,(R Z5673 u107 107),Z686,Z686⟩,⟨(R u126 Z1545 126),(R Z7746 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2530 u50 50) u53 53),Z3759⟩,⟨⟨(R u1 Z825 1),Z6070,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u65 Z1694 65),(R (R u56 Z2903 56) u64 64),(R (R (R Z4232 u22 22) u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4259,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z6102,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u65 Z1703 65),(R u57 Z2947 57)⟩,⟨⟨(R u7 Z306 7),Z4731,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),Z6594,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u99 (R u71 Z2010 71) 99),(R u126 Z3291 126)⟩,⟨⟨(R u76 Z479 76),Z5419,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1358,(R Z7255 u28 28),Z1358,Z1358⟩,Z2339,Z3519⟩,⟨⟨Z695,Z5686,Z695,Z695⟩,⟨Z1557,(R Z7766 u28 28),Z1557,Z1557⟩,(R u121 (R u117 Z2551 117) 121),Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4363,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z6258,Z932,Z932⟩,(R (R u99 (R Z1815 u67 67) 99) u107 107),Z3018⟩,⟨⟨Z334,(R Z5027 u107 107),Z334,Z334⟩,⟨(R u71 Z1165 71),(R (R Z6840 u28 28) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u102 Z2069 102),Z3339⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R (R Z5475 u50 50) u107 107) u114 114),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1421,(R Z7353 u28 28),Z1421,Z1421⟩,Z2401,Z3589⟩,⟨⟨(R u7 Z722 7),(R Z5795 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1588,(R u99 Z2658 99),Z3861⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4489 u50 50) u114 114),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 Z1003 84),Z6382,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u108 Z1861 108),(R Z3069 u107 107)⟩,⟨⟨(R u71 Z370 71),(R Z5234 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),Z6896,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3388⟩,⟨⟨Z626,(R (R Z5526 u50 50) u114 114),Z626,Z626⟩,⟨(R u84 Z1438 84),Z7458,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2448 u107 107),Z3633⟩,⟨⟨(R Z779 u12 12),(R (R Z5842 u50 50) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1614,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4620 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1058 117),(R Z6494 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u102 Z1963 102),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z440,Z5313,Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z6992 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 (R u76 Z2287 76) 108),Z3458⟩,⟨⟨Z654,(R (R (R Z5619 u50 50) u107 107) u114 114),Z654,Z654⟩,⟨(R Z1497 u125 125),(R Z7649 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u108 Z2487 108),Z3715⟩,⟨⟨Z800,(R Z5994 u68 68),Z800,Z800⟩,Z1654,(R Z2876 u120 120),(R Z4203 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4283,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z6138,Z859,Z859⟩,(R (R Z1735 u38 38) u50 50),(R u121 Z2952 121)⟩,⟨⟨(R u7 Z317 7),(R Z4935 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z6622,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u71 Z2018 71),(R u126 Z3303 126)⟩,⟨⟨Z483,Z5429,Z483,Z483⟩,⟨Z1372,Z7298,Z1372,Z1372⟩,(R Z2346 u125 125),Z3547⟩,⟨⟨Z701,(R (R Z5696 u50 50) u114 114),Z701,Z701⟩,Z1564,(R Z2634 u35 35),Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4387 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z6294,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1830,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z338 7),Z5040,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z6853 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2086 57),Z3353⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5481,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u76 Z1426 76),(R Z7360 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2407,Z3596⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1592,(R u56 Z2671 56),Z3866⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4559,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1011 84),Z6406,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R Z1897 u53 53),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z5268 u22 22) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z6920,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u108 Z2166 108),Z3424⟩,⟨⟨Z632,(R (R (R Z5553 u50 50) u107 107) u114 114),Z632,Z632⟩,⟨Z1461,(R Z7528 u28 28),Z1461,Z1461⟩,(R Z2452 u107 107),Z3654⟩,⟨⟨(R Z783 u12 12),(R (R Z5862 u50 50) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u117 Z2771 117) u125 125),Z4091⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4643,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1070,Z6522,Z1070,Z1070⟩,(R (R u102 Z1973 102) u118 118),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z459,Z5335,Z459,Z459⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7073,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2310,Z3472⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5637,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),(R Z7696 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u108 Z2497 108),Z3733⟩,⟨⟨Z804,(R Z6018 u68 68),Z804,Z804⟩,Z1658,(R u56 Z2884 56),(R (R Z4220 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4307,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),Z6182,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u102 Z1751 102),(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),Z4947,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z6686,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u71 Z2023 71),Z3319⟩,⟨⟨Z491,(R (R Z5437 u50 50) u114 114),Z491,Z491⟩,⟨Z1379,Z7332,Z1379,Z1379⟩,(R u126 (R u102 Z2382 102) 126),Z3564⟩,⟨⟨Z705,(R (R Z5762 u50 50) u114 114),Z705,Z705⟩,Z1579,(R u99 Z2645 99),Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4419,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z6314,(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z1839 u35 35) u44 44),(R u57 Z3032 57)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5202 u22 22) u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1191 56),Z6887,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u57 Z2099 57),Z3372⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5494 u50 50) u114 114),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u76 Z1430 76),(R Z7413 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2420,Z3613⟩,⟨⟨(R u71 Z745 71),(R (R Z5817 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1598,(R u84 Z2701 84),Z3881⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4587,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z6430,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,(R u117 (R u102 Z1903 102) 117),(R u108 Z3114 108)⟩,⟨⟨(R u65 Z421 65),(R Z5276 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z6929,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2212 u44 44),Z3441⟩,⟨⟨Z644,Z5571,Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7589 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3665⟩,⟨⟨Z788,(R Z5962 u68 68),Z788,Z788⟩,Z1640,(R u56 Z2834 56),(R (R Z4100 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z4652 u50 50) u114 114),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1108,(R Z6538 u28 28),Z1108,Z1108⟩,Z1977,Z3254⟩,⟨⟨(R u76 Z467 76),(R Z5382 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1331,Z7142,Z1331,Z1331⟩,(R (R Z2320 u46 46) u61 61),Z3491⟩,⟨⟨Z680,Z5652,Z680,Z680⟩,⟨(R u126 Z1541 126),(R Z7739 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2507,Z3741⟩,⟨⟨(R u1 Z817 1),Z6046,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u1 Z1669 1),(R u56 (R u54 Z2891 54) 56),(R Z4228 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4335 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z6222,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u99 Z1794 99),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z330 71),(R (R Z4985 u50 50) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z6767 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2052 u38 38),Z3326⟩,⟨⟨(R Z515 u12 12),(R (R Z5448 u50 50) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1390,Z7338,Z1390,Z1390⟩,(R u126 Z2390 126),Z3572⟩,⟨⟨(R u7 Z714 7),(R (R Z5778 u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1583,(R u99 Z2651 99),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),Z6350,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u108 (R u99 Z1849 99) 108),(R u121 Z3048 121)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R Z6891 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 Z2126 121),Z3382⟩,⟨⟨Z615,Z5509,Z615,Z615⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z7447 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2435,Z3618⟩,⟨⟨(R u71 Z751 71),(R (R Z5827 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1603,(R u117 Z2757 117),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4596 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u22 22),Z6450,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u117 Z1914 117),(R u126 Z3203 126)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R Z6961 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 (R u76 Z2281 76) 108),Z3451⟩,⟨⟨Z650,Z5586,Z650,Z650⟩,⟨Z1487,(R Z7595 u28 28),Z1487,Z1487⟩,(R u108 Z2481 108),Z3707⟩,⟨⟨(R u76 Z796 76),(R Z5978 u68 68),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1650,(R u117 Z2864 117),(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4685 u50 50) u114 114),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1119,(R Z6562 u28 28),Z1119,Z1119⟩,(R u7 Z1992 7),(R Z3259 u125 125)⟩,⟨⟨Z473,(R (R Z5397 u50 50) u114 114),Z473,Z473⟩,⟨Z1339,(R Z7217 u28 28),Z1339,Z1339⟩,Z2330,Z3501⟩,⟨⟨Z687,(R (R (R Z5674 u50 50) u107 107) u114 114),Z687,Z687⟩,⟨(R u126 Z1546 126),(R Z7754 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 (R u117 Z2544 117) 121),Z3760⟩,⟨⟨(R u65 Z840 65),Z6082,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u65 Z1695 65),(R u57 Z2939 57),(R Z4247 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4263,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z6118,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u65 Z1704 65),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z308 7),(R (R Z4928 u22 22) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u118 118),Z6606,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u71 Z2012 71),(R u126 Z3293 126)⟩,⟨⟨(R u76 Z480 76),Z5421,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1363 u28 28),Z7262,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2342 u125 125),Z3521⟩,⟨⟨Z696,(R (R Z5687 u50 50) u114 114),Z696,Z696⟩,⟨Z1558,(R Z7767 u28 28),Z1558,Z1558⟩,Z2613,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4367,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z6262,Z935,Z935⟩,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R u57 Z3019 57)⟩,⟨⟨(R u7 Z335 7),Z5029,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z6843 u28 28) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u102 Z2071 102),Z3341⟩,⟨⟨(R u76 Z573 76),(R Z5476 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1422 84),(R Z7356 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2402,Z3591⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5796 u50 50) u107 107) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1589,(R u99 Z2659 99),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4491 u50 50) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1005 84),Z6390,(R u84 Z1005 84),(R u84 Z1005 84)⟩,Z1871,Z3071⟩,⟨⟨(R Z386 u68 68),(R (R (R Z5241 u22 22) u50 50) u114 114),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1232 u120 120),Z6898,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3413⟩,⟨⟨Z628,Z5531,Z628,Z628⟩,⟨(R u76 Z1439 76),(R Z7491 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2449 u107 107),Z3635⟩,⟨⟨(R Z780 u12 12),Z5852,(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R u117 Z2767 117) u118 118) u125 125),Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4623,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1062 117),Z6498,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u102 Z1965 102),Z3211⟩,⟨⟨Z447,(R (R Z5321 u50 50) u114 114),Z447,Z447⟩,⟨Z1288,(R Z6995 u28 28),Z1288,Z1288⟩,(R u108 (R u76 Z2288 76) 108),Z3469⟩,⟨⟨Z657,(R Z5623 u107 107),Z657,Z657⟩,⟨(R Z1498 u125 125),(R Z7650 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2488,Z3716⟩,⟨⟨(R u76 Z801 76),(R Z5998 u68 68),(R u76 Z801 76),(R u76 Z801 76)⟩,Z1655,(R u56 (R u54 Z2879 54) 56),(R Z4207 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4289 u50 50) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z6162,Z864,Z864⟩,(R u102 Z1739 102),(R u121 Z2953 121)⟩,⟨⟨(R u71 Z318 71),(R Z4936 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z6666,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u71 Z2019 71),(R u126 Z3306 126)⟩,⟨⟨Z484,Z5431,Z484,Z484⟩,⟨Z1373,Z7301,Z1373,Z1373⟩,(R Z2347 u125 125),Z3548⟩,⟨⟨Z702,(R (R Z5697 u50 50) u114 114),Z702,Z702⟩,Z1566,(R Z2637 u35 35),Z3831⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4391,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,Z6298,Z943,Z943⟩,Z1831,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z5042 u50 50) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z6884,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2089 57),Z3355⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5482 u50 50) u114 114),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1427,(R Z7361 u28 28),Z1427,Z1427⟩,Z2412,Z3606⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5806 u50 50) u107 107) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1594,(R u56 Z2672 56),Z3868⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4567 u50 50) u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1014 84),(R Z6410 u28 28),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u102 Z1899 102),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z6922 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u108 Z2177 108),Z3425⟩,⟨⟨Z635,(R Z5557 u107 107),Z635,Z635⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7568 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2453 u107 107),Z3656⟩,⟨⟨(R Z784 u12 12),Z5868,(R Z784 u12 12),(R Z784 u12 12)⟩,Z1635,Z2825,Z4095⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4647,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1103,Z6526,Z1103,Z1103⟩,(R (R u102 Z1974 102) u118 118),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z460,(R (R Z5346 u50 50) u114 114),Z460,Z460⟩,⟨Z1319,(R Z7097 u28 28),Z1319,Z1319⟩,(R (R Z2316 u46 46) u61 61),Z3475⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5638 u50 50) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R Z7735 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u108 Z2498 108),Z3735⟩,⟨⟨Z808,(R Z6022 u68 68),Z808,Z808⟩,Z1659,(R u56 Z2885 56),(R Z4223 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4311,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,Z6190,Z895,Z895⟩,(R u102 Z1756 102),(R u121 Z2961 121)⟩,⟨⟨(R u71 Z324 71),Z4952,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z6702,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2030,Z3321⟩,⟨⟨Z493,Z5441,Z493,Z493⟩,⟨Z1381,(R Z7333 u28 28),Z1381,Z1381⟩,(R u126 Z2384 126),Z3566⟩,⟨⟨(R u7 Z707 7),(R (R Z5768 u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1580,Z2646,Z3839⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4423,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),Z6318,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u99 Z1845 99),(R u57 Z3034 57)⟩,⟨⟨(R u7 Z343 7),(R Z5206 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6888,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R u121 Z2115 121),Z3373⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5497 u50 50) u114 114),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u84 Z1431 84),Z7418,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2429,Z3614⟩,⟨⟨(R u71 Z746 71),Z5821,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1600,(R u84 Z2702 84),Z3882⟩⟩,⟨⟨⟨Z194,(R Z4591 u107 107),Z194,Z194⟩,⟨(R u84 (R Z1021 u68 68) 84),Z6438,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,(R u117 (R u102 Z1905 102) 117),Z3119⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5279 u22 22) u50 50) u107 107) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z6931,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2213 u35 35) u44 44),Z3443⟩,⟨⟨Z646,(R (R Z5572 u50 50) u114 114),Z646,Z646⟩,⟨(R Z1473 u61 61),(R Z7591 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3670⟩,⟨⟨(R u76 Z790 76),(R Z5966 u68 68),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1641,(R Z2851 u53 53),Z4115⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4671,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1110,(R Z6546 u28 28),Z1110,Z1110⟩,(R u7 Z1981 7),Z3255⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5384 u50 50) u107 107) u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1336,Z7176,Z1336,Z1336⟩,(R Z2321 u61 61),Z3495⟩,⟨⟨Z683,(R (R Z5666 u50 50) u114 114),Z683,Z683⟩,⟨(R u126 Z1542 126),(R Z7740 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2521 57),Z3756⟩,⟨⟨(R u1 Z821 1),Z6058,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u99 (R u65 Z1689 65) 99),(R u56 (R u54 Z2894 54) 56),(R (R (R Z4229 u22 22) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z6226,Z907,Z907⟩,(R u99 Z1797 99),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z4996 u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z6788 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u102 Z2057 102),Z3327⟩,⟨⟨(R u76 Z520 76),Z5452,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1391,Z7340,Z1391,Z1391⟩,(R u126 (R u102 Z2391 102) 126),Z3574⟩,⟨⟨(R u7 Z716 7),(R Z5789 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1584,(R u99 Z2655 99),Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4443,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z6358,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u99 Z1850 99),(R u121 Z3055 121)⟩,⟨⟨(R u71 Z364 71),(R Z5221 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1219 84),Z6892,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2128 121),Z3384⟩,⟨⟨Z620,Z5514,Z620,Z620⟩,⟨(R u84 Z1435 84),(R Z7448 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2437,Z3619⟩,⟨⟨Z754,Z5837,Z754,Z754⟩,Z1604,(R u117 Z2758 117),(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4600 u50 50) u107 107) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),Z6462,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R u102 Z1951 102),(R u126 Z3205 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z6972 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 (R u76 Z2283 76) 108),Z3452⟩,⟨⟨Z651,(R (R Z5592 u50 50) u114 114),Z651,Z651⟩,⟨Z1490,(R Z7596 u28 28),Z1490,Z1490⟩,Z2482,Z3708⟩,⟨⟨(R u76 Z797 76),(R Z5982 u68 68),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1651,(R u117 Z2865 117),(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4687 u50 50) u114 114),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1124 u118 118),(R Z6566 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u7 Z1993 7),(R Z3260 u125 125)⟩,⟨⟨Z476,(R (R Z5403 u50 50) u114 114),Z476,Z476⟩,⟨Z1340,(R Z7248 u28 28),Z1340,Z1340⟩,Z2332,Z3503⟩,⟨⟨Z689,(R Z5679 u107 107),Z689,Z689⟩,⟨Z1553,(R Z7760 u28 28),Z1553,Z1553⟩,(R u121 Z2547 121),Z3762⟩,⟨⟨(R u65 Z843 65),Z6090,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u99 (R u65 Z1698 65) 99),(R u57 Z2940 57),(R Z4248 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25178 ok25178)
