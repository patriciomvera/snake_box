import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s38294 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8560181037701221892104) (lf 90117)) (node (lf 12819095703) (lf 8456241163) (lf 7010528451209908797478) (lf 12819095703)) (node (lf 15235342531) (lf 8043744272225569259548) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 116556688949306) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9740205138888510980100) (lf 3449251) (lf 8560054939110678544396) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 1035953265466703883) (lf 8560226106682844512324) (lf 11879637129)) (node (lf 12175256455500754599946) (lf 1035922479140896812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973564586) (lf 981896874993221704) (lf 15973564586) (lf 15973564586))) (node (node (lf 11879456909) (lf 954848891969896476) (lf 936849887495585812) (lf 11879456909)) (node (lf 4228243495) (lf 100064014286872) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 981883680853655604) (lf 14027432081) (lf 14027432081)) (node (lf 16712130775) (lf 1026938371241181270) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026205551422750854) (lf 98965375664180) (lf 8560145018799807512602) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 6641602571436743295004) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 1035927976699035702) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 720660611901636616) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3293521) (lf 7231790286609372577804) (lf 1597573)) (node (lf 12013838499) (lf 8456306695) (lf 7010555475006696325162) (lf 12013838499)) (node (lf 125907840311491) (lf 1035913684658733084) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 125352782102586) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 85763786211335) (lf 8191237151226128269324) (lf 80999653353768227677749252)) (node (lf 1044936280432230564) (lf 85765799510040) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436448837) (lf 954857687458938924) (lf 5436448837) (lf 5436448837)) (node (lf 17248936169) (lf 117656200593480) (lf 17248936169) (lf 17248936169))) (node (node (lf 10403094675) (lf 85771236130844) (lf 738678309885607958) (lf 10403094675)) (node (lf 1369129474381430800) (lf 119852807749656) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569875) (lf 9150539922645040398388) (lf 14698569875) (lf 14698569875)) (node (lf 16712016057) (lf 126452293746784) (lf 16712016057) (lf 16712016057))) (node (node (lf 120407194820755) (lf 100064014286859) (lf 891803996422455334) (lf 120407194820755)) (node (lf 16711622839) (lf 8043591149838238384156) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 963870382258569270) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 855771899257929736) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 6272586616372495335436) (lf 4630585349)) (node (lf 12148056227) (lf 1035944471588290644) (lf 891820490707484740) (lf 12148056227)) (node (lf 56630687883331) (lf 819749695013699628) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 112156629106752) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 116557292929048) (lf 720660612706942996) (lf 253969)) (node (lf 3288703019) (lf 94562832187416) (lf 3288703019) (lf 3288703019)) (node (lf 990904631520952460) (lf 1116987274044571692) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 8412670172889455689804) (lf 974931) (lf 974931))) (node (node (lf 46732801122309) (lf 1116987273641295883) (lf 936849887629803542) (lf 46732801122309)) (node (lf 12148170899) (lf 963882476215304216) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 8486529193584326639668) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 5534653800828964536328) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682651) (lf 9060483130) (lf 111063023747146) (lf 121506840682651)) (node (lf 35738356244527) (lf 85766739279900) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658223678075989245982) (lf 9150620988537844842550) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457325) (lf 7010510420318724866056) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 936836692819181580) (lf 13221798021)) (node (lf 56628540137507) (lf 119853210615819) (lf 8191237178713918963774) (lf 56628540137507)) (node (lf 57729796874311) (lf 1116987273641410604) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257893) (lf 117656200593472) (lf 15638257893) (lf 15638257893))) (node (node (lf 1302663) (lf 136348770959384) (lf 7674584206371291693076) (lf 1302663)) (node (lf 97318390243469) (lf 981883680853491736) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 98962489425972) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 1035944469373648980) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 954862086377865268) (lf 765699907918315546) (lf 1237015)) (node (lf 103915996881045) (lf 1117010363385823256) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 100064014319670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 7305577260705321746440) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 112155286831115) (lf 1044943975939375174) (lf 8117414155484147122316)) (node (lf 105015575691422) (lf 1116978477548437532) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876195) (lf 119852807815226) (lf 1876195) (lf 1876195)) (node (lf 3506491) (lf 999900281473581064) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286727) (lf 3342663) (lf 8560226073697495678984) (lf 286727)) (node (lf 88521290514576) (lf 116557292929096) (lf 891813892429758502) (lf 88521290514576)) (node (lf 1613893) (lf 981870487116922908) (lf 1613893) (lf 1613893)) (node (lf 1099005867797004452) (lf 1035945568885194810) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1138699) (lf 3187075) (lf 8560081960708442816524) (lf 1138699)) (node (lf 15637733513) (lf 1117018061242564708) (lf 8560289158177139441734) (lf 15637733513)) (node (lf 14698520779) (lf 7896125292435443646508) (lf 14698520779) (lf 14698520779)) (node (lf 630829) (lf 1117004865827602504) (lf 630829) (lf 630829))) (node (node (lf 14026940553) (lf 981870486713761803) (lf 7305766418486741418004) (lf 14026940553)) (node (lf 11879702695) (lf 116553870163992) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1116991671688036404) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 1117012562409160794) (lf 16577650871) (lf 16577650871))) (node (node (lf 153933305774088) (lf 100059853537291) (lf 747687708834709540) (lf 153933305774088)) (node (lf 105015642841239) (lf 7527046286976412385308) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 918834385984782390) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 828747002958528520) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597575) (lf 3424597) (lf 8191020978444014092300) (lf 1597575)) (node (lf 15235080355) (lf 981896874993221643) (lf 1044936280029069354) (lf 15235080355)) (node (lf 125907840311429) (lf 810742495222071340) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643271) (lf 112155286896704) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95118293082253) (lf 94560952975371) (lf 8560181039900245147660) (lf 95118293082253)) (node (lf 1044936280432214152) (lf 954848888546885656) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724082885) (lf 963864886713696300) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248936113) (lf 1117012562409111624) (lf 17248936113) (lf 17248936113))) (node (node (lf 12013723795) (lf 94561892663303) (lf 855771900197453846) (lf 12013723795)) (node (lf 11879686289) (lf 136347495432216) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 8412679166894570913844) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007229) (lf 1117019159881777254) (lf 2007229) (lf 2007229))) (node (node (lf 981870491076804746) (lf 9060286522) (lf 1071947981517602854) (lf 981870491076804746)) (node (lf 34638576050203) (lf 9150395794262824747036) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 963870384271835190) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260709) (lf 936836692550746120) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 7305604284502109274124) (lf 2483200005)) (node (lf 12148121765) (lf 981902375571374166) (lf 1071964475802632260) (lf 12148121765)) (node (lf 98531217821735768226848774) (lf 8043600165833586163756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 963886874261880896) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385055) (lf 119852807421959) (lf 792721505279934484) (lf 385055)) (node (lf 26941055082509) (lf 94564442800152) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 7527091336166825705524) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 981896877409255500) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 94567329153068) (lf 8191210135125922136086) (lf 117108525670547)) (node (lf 1482805) (lf 1117004865827602456) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 1035926878798266420) (lf 14430134471) (lf 14430134471)) (node (lf 3318163) (lf 828739306377019400) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 125351036928011) (lf 891817190561988670) (lf 121506572230797)) (node (lf 35738356211743) (lf 85768349892636) (lf 35738356211743) (lf 35738356211743)) (node (lf 1004422578034032798) (lf 112155286831162) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375413) (lf 828755799051681800) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3285391) (lf 6272640659568023879692) (lf 188423)) (node (lf 10847144912192639614982) (lf 1117012563684425818) (lf 8560181067388035842110) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 954857684640202796) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 119855223881792) (lf 1908967) (lf 1908967))) (node (node (lf 1695903) (lf 774704907143184412) (lf 7453232284685629177876) (lf 1695903)) (node (lf 792728653582860428) (lf 1116991671687872536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 98960878862388) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 9150611997831264501844) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 981883684142137396) (lf 891800697484918810) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 1117012562409111576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16644751572) (lf 963870381587300406) (lf 16644751572) (lf 16644751572)) (node (lf 3162383) (lf 8781316786604770230280) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 117657073008704) (lf 1044949473497514064) (lf 4228112411)) (node (lf 175926223028272) (lf 1116978477548503068) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 136347495497786) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 5682263784414951669772) (lf 286739)) (node (lf 10805821584) (lf 119856096297032) (lf 1044936279760633894) (lf 10805821584)) (node (lf 55530505183301) (lf 1026906483659112476) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273482311) (lf 1117012562409111610) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 614411) (lf 3383707) (lf 936849886958714892) (lf 614411)) (node (lf 12416491657) (lf 1117019159478976523) (lf 8781695136252470034526) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 8486421102795223040044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648378493358686254) (lf 1035944469373550664) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7674638256168252833928) (lf 1035913685262712860) (lf 8560172037099036901396) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 125351036928024) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 918833286473154612) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161192) (lf 1026940570264436826) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50031738740763) (lf 963870384875814966) (lf 882795697656070180) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 9150359765465805717532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867162) (lf 918834387998048310) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195163) (lf 7674539163777948139528) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3424599) (lf 6272568601973985820684) (lf 1335443)) (node (lf 1351717) (lf 1117004866834595916) (lf 936849889374634032) (lf 1351717)) (node (lf 1026932878448541828) (lf 7896017206044386557996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 6443040832) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112710479093893) (lf 100059182202891) (lf 8781650055176219508748) (lf 112710479093893)) (node (lf 10994520702000933650442) (lf 1026906483658555416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 1026915279752134700) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638077617) (lf 136347495694408) (lf 15638077617) (lf 15638077617))) (node (node (lf 7748434236364146507923) (lf 94567328645164) (lf 936836693490270230) (lf 7748434236364146507923)) (node (lf 1466419) (lf 117653516124184) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 8412697181293080428596) (lf 14832804037) (lf 14832804037)) (node (lf 1720444884563640414) (lf 134702523580428) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1279038238836817932) (lf 112155286781963) (lf 855780696961564720) (lf 1279038238836817932)) (node (lf 1414164371814563866) (lf 819740898920677404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 981884782781349942) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 6125057697579801018376) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 8781343810401557757964) (lf 10000343173)) (node (lf 15369412773) (lf 117657073090646) (lf 1044943977549987910) (lf 15369412773)) (node (lf 963883583311200390) (lf 819749698637578284) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500755045) (lf 1035944469373550656) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 6442647563) (lf 891800697082265620) (lf 1187979)) (node (lf 11068262641749675245580) (lf 94566456066072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 819754094670823476) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 1026932873683042380) (lf 2007251) (lf 2007251))) (node (node (lf 117110136348821) (lf 98965106671668) (lf 7674728322658879438870) (lf 117110136348821)) (node (lf 169328347742228) (lf 1026937269984591896) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967038103) (lf 918834384642457654) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 7674476113383164837896) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 136348502523962) (lf 891820489096872004) (lf 103914654638221)) (node (lf 34638576148527) (lf 85766739329052) (lf 34638576148527) (lf 34638576148527)) (node (lf 1004422578034032798) (lf 6442975290) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506485) (lf 8191120055436793167880) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3359091) (lf 7453232280287582666764) (lf 1237127)) (node (lf 12282355879) (lf 119856096591962) (lf 8560226103384309628990) (lf 12282355879)) (node (lf 12101532526851584983048) (lf 1026915279751872556) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16712016101) (lf 8456503360) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140957193) (lf 810733704162213916) (lf 7231889370199221420052) (lf 1140957193)) (node (lf 1433647) (lf 100060390408216) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 981883680853590068) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 8412697199984778100822) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985488019) (lf 1026919680415924276) (lf 1044923084815794202) (lf 100615985488019)) (node (lf 34638307581975) (lf 136347495694360) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1035927976698970166) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 828744803935240200) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 125351036977163) (lf 7010528450110397169700) (lf 6375858207)) (node (lf 5033730115) (lf 9150503880653881835548) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 112156629106746) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 8560145008904202862600) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 6272559594774731063308) (lf 1106053)) (node (lf 2885984291) (lf 126452897726536) (lf 8560145025396877279270) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 8486529180390187106332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 136347495694394) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1663115) (lf 3539327) (lf 7453340366678639755276) (lf 1663115)) (node (lf 15637881009) (lf 136348502573176) (lf 15637881009) (lf 15637881009)) (node (lf 44535388921869) (lf 8043735273822407524396) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958119) (lf 117654187327560) (lf 1958119) (lf 1958119))) (node (node (lf 1812127763) (lf 1116978477548142603) (lf 8560226080294565445652) (lf 1812127763)) (node (lf 16040583343) (lf 4832362520) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 8043735278220454035508) (lf 14698602707) (lf 14698602707)) (node (lf 16712130793) (lf 1035953265466703968) (lf 16712130793) (lf 16712130793))) (node (node (lf 85232590957989897410068490) (lf 1035927979182309430) (lf 792724804620124198) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 810733699129049116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 8412670160794827784246) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 747685508200841224) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3440987) (lf 7674521151578461880332) (lf 1089541)) (node (lf 10773132750418740527108) (lf 112159246762060) (lf 891817192172601406) (lf 10773132750418740527108)) (node (lf 1630279) (lf 9150395803058917769260) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 8456306752) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7526974222789667537028) (lf 4295163915) (lf 828744804740546580) (lf 7526974222789667537028)) (node (lf 783720904639398026) (lf 810742494416699416) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 9150611975841031946284) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857454665904) (lf 125352782102600) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 46731190542357) (lf 1026915282369413164) (lf 7010510428015306260502) (lf 46731190542357)) (node (lf 3557187603) (lf 126450682888216) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 1026919677798645812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105593) (lf 134702926594110) (lf 2105593) (lf 2105593))) (node (node (lf 156132597465100) (lf 117657073008698) (lf 1071953479075741744) (lf 156132597465100)) (node (lf 12684992669) (lf 8486322014807327686684) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451415) (lf 100064014630966) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 7010501413119470108680) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 855771899526365196) (lf 11074117765)) (node (lf 125905692565637) (lf 1117010364392734806) (lf 999913478834339920) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 954857684640153644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598311524) (lf 117654187327552) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1695889) (lf 126452897726488) (lf 1044923084413141012) (lf 1695889)) (node (lf 103915460059301) (lf 98960878764056) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 98960878813236) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8486466160781729382484) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519248530) (lf 98965106786356) (lf 7674755344256643710998) (lf 954862087519248530)) (node (lf 99517816152213) (lf 981902372551442456) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 100062001053750) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 6124985639985762959368) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 9060728890) (lf 1071964474192019524) (lf 6936696433977169445004)) (node (lf 105015575691422) (lf 981870486714056732) (lf 105015575691422) (lf 105015575691422)) (node (lf 193520556818512) (lf 8456241210) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424567) (lf 882806691161735176) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209157) (lf 3252619) (lf 828755799320117260) (lf 40133852209157)) (node (lf 12416508069) (lf 136348502524000) (lf 8560181070686570725444) (lf 12416508069)) (node (lf 50033081278531) (lf 963864884029227052) (lf 50033081278531) (lf 50033081278531)) (node (lf 16040681643) (lf 1117019159478976576) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957257) (lf 85766202163211) (lf 855785094202769428) (lf 5435957257)) (node (lf 7449485359) (lf 100062001020952) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 1116991671687970868) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 1035945568885276758) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003734659206) (lf 1116991671687872523) (lf 909828290133966874) (lf 819742003734659206)) (node (lf 105015777091763) (lf 125352782102552) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275530) (lf 963870381587365942) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277077) (lf 7453160220494521352200) (lf 3277077) (lf 3277077))) (node (node (lf 14966595743) (lf 136347495432199) (lf 855785095276511268) (lf 14966595743)) (node (lf 14161584323) (lf 8412670146501176623132) (lf 14161584323) (lf 14161584323)) (node (lf 7047258149) (lf 981901273039798330) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 7674728314962298044424) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 7674755336560062316552) (lf 155653)) (node (lf 14966579351) (lf 9329164352) (lf 828759099599880230) (lf 14966579351)) (node (lf 14161633475) (lf 963856088607408156) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 981902372551442490) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9740205143286557491204) (lf 3473785) (lf 8781415867995595816972) (lf 9740205143286557491204)) (node (lf 15637815463) (lf 1035953267949748324) (lf 8560289157077627813956) (lf 15637815463)) (node (lf 120410416455883) (lf 1116987273641525292) (lf 120410416455883) (lf 120410416455883)) (node (lf 15168258218) (lf 112156629106760) (lf 15168258218) (lf 15168258218))) (node (node (lf 14026940557) (lf 954848888546885643) (lf 999900282278887444) (lf 14026940557)) (node (lf 7449468967) (lf 4295442456) (lf 7449468967) (lf 7449468967)) (node (lf 114912791199888) (lf 98962489540660) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130743) (lf 1035945570495938646) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 100064618299446) (lf 7674728324857902694426) (lf 13745439023113)) (node (lf 101717107859607) (lf 6715389547731715719196) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 1116992771199664182) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 6125012661583527231496) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138823) (lf 3342673) (lf 7305577262904345001996) (lf 1138823)) (node (lf 15235063971) (lf 9060728904) (lf 8560081977201117233194) (lf 15235063971)) (node (lf 125908377182403) (lf 1116978477951549468) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1117019159478976570) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000833945388945089052676) (lf 85770966892568) (lf 7453376395475658784780) (lf 81000833945388945089052676)) (node (lf 1044931881714614408) (lf 85766202163224) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388872717) (lf 8043744281021662281772) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927441) (lf 119853210615880) (lf 16040927441) (lf 16040927441))) (node (node (lf 12013707411) (lf 810742499986800684) (lf 747685509140365334) (lf 12013707411)) (node (lf 11879702701) (lf 6442975256) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 954862085505450036) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360888) (lf 9150621013826612281444) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 711654513434574986) (lf 100064887291958) (lf 909818394931970086) (lf 711654513434574986)) (node (lf 16711622837) (lf 810733701276532764) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 8412679167994082541622) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 882793497022201864) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 828747003226963980) (lf 1409392645)) (node (lf 15369281699) (lf 1035944469373550603) (lf 909834889216999492) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 7527091331768779194412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1026932871938015296) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 116557561364504) (lf 738678309751390228) (lf 647185)) (node (lf 24741897609229) (lf 918828887084204056) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989720716) (lf 819754092120686644) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974899) (lf 8043744298613848326220) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 1116987274916986924) (lf 999900282413105174) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 981896874993221656) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 9150611980239078457396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3252619) (lf 5682227753418909384712) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 6442926091) (lf 114361558630480) (lf 86322065875085)) (node (lf 35738356244511) (lf 918820090991296540) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245099727) (lf 1035927978309894198) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178801) (lf 7231871349203642138632) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 1044923083876270092) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 1026940568519524363) (lf 8560172060188781084734) (lf 56628540203047)) (node (lf 44535120453641) (lf 94566456180780) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835916005) (lf 119853210615872) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 9060728856) (lf 6494001592850987663380) (lf 1433735)) (node (lf 103915728511117) (lf 98962489376792) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 1026919677798334516) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 1117009263874277460) (lf 2007269) (lf 2007269))) (node (node (lf 30238247673875) (lf 963869285364187188) (lf 101165808435226) (lf 30238247673875)) (node (lf 9002857885867424759972) (lf 117656200593432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868629) (lf 100060390490166) (lf 16711868629) (lf 16711868629)) (node (lf 3260685) (lf 7453151213295266594824) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615890572) (lf 112159514787904) (lf 1071965573703647302) (lf 8117414157133615890572)) (node (lf 105015575691422) (lf 85770363207708) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 6443040826) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 1044936277747367944) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3424585) (lf 8560289124092278980616) (lf 155659)) (node (lf 88521290514576) (lf 117656804573256) (lf 909828290939273254) (lf 88521290514576)) (node (lf 42336097181763) (lf 8412697168098940895260) (lf 42336097181763) (lf 42336097181763)) (node (lf 1099004218327990436) (lf 117656200593466) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 3219847) (lf 855785093665898508) (lf 106507)) (node (lf 12416589989) (lf 125352782102539) (lf 8781650087062056714310) (lf 12416589989)) (node (lf 13893198019) (lf 8043699245025388494892) (lf 13893198019) (lf 13893198019)) (node (lf 200117827764268) (lf 112158642372680) (lf 200117827764268) (lf 200117827764268))) (node (node (lf 11879587985) (lf 85768349646859) (lf 8560145015501272629268) (lf 11879587985)) (node (lf 12819243183) (lf 117653516009496) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 98964502806580) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 119855223930970) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1269787) (lf 100064886784054) (lf 792723705108496420) (lf 1269787)) (node (lf 100617327796375) (lf 8043555121041219354652) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 8412634131997808754742) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 7010456377123196321800) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3490133) (lf 8559955859918876213260) (lf 1204363)) (node (lf 12013887651) (lf 1026932874287022156) (lf 8560145027595900534826) (lf 12013887651)) (node (lf 125908377182341) (lf 810742495758942252) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608643239) (lf 116553870278720) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479126669) (lf 98965106622488) (lf 8781541968785162420236) (lf 112710479126669)) (node (lf 1400875) (lf 963856087935844376) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 981879283209945132) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040730801) (lf 119855223881800) (lf 16040730801) (lf 16040730801))) (node (node (lf 14161207443) (lf 94567060160556) (lf 882793497961725974) (lf 14161207443)) (node (lf 1450157) (lf 8456241176) (lf 1450157) (lf 1450157)) (node (lf 186922681532436) (lf 8486466143189543338036) (lf 186922681532436) (lf 186922681532436)) (node (lf 1810621) (lf 134702523547656) (lf 1810621) (lf 1810621))) (node (node (lf 981871590588432522) (lf 9328721978) (lf 101166479573034) (lf 981871590588432522)) (node (lf 32439015923739) (lf 810733703289798684) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 981884780768084022) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 999887087334047752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 7453178237092054122508) (lf 4630683653)) (node (lf 11611185285) (lf 981902372551442443) (lf 909835988728627270) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 819749696624312364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 981901273039798336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647199) (lf 119855827861528) (lf 101165808386068) (lf 647199)) (node (lf 3288703013) (lf 1026915279751708696) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 7822239241346715402292) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 1117004865827766348) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283283) (lf 819754097288069172) (lf 8560145016600784257046) (lf 117110136283283)) (node (lf 169328347856932) (lf 112158642372632) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134423) (lf 1116991672091082804) (lf 14430134423) (lf 14430134423)) (node (lf 3449251) (lf 7010393326728413020168) (lf 3449251) (lf 3449251))) (node (node (lf 88521223348365) (lf 126450682773515) (lf 936853186835775550) (lf 88521223348365)) (node (lf 69823350956087) (lf 1026906483658801180) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610177982622) (lf 116553870213178) (lf 122610177982622) (lf 122610177982622)) (node (lf 3391797) (lf 7010528434717234380808) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3309935) (lf 828753600296828940) (lf 319495)) (node (lf 10847144912193109417990) (lf 119855223881735) (lf 8781541996272953114686) (lf 10847144912193109417990)) (node (lf 57729259970569) (lf 963864884029161516) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 125351037239360) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695919) (lf 810733698323546119) (lf 7674593213570546450452) (lf 1695919)) (node (lf 846773498580123788) (lf 98964502642712) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 918833285130879028) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 1026937271729553492) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517438318590189256710) (lf 98965106982964) (lf 909815095994433562) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 119855223881752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16644751572) (lf 981884780365217846) (lf 16644751572) (lf 16644751572)) (node (lf 3211535) (lf 5682272789415183171592) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 119852807749643) (lf 1044957170078908510) (lf 6375596059)) (node (lf 21475369008) (lf 85770363273244) (lf 21475369008) (lf 21475369008)) (node (lf 15504007331) (lf 8456306746) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 7453340364479616499720) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 720657313635139596) (lf 548883)) (node (lf 10805805200) (lf 9060483144) (lf 1071957877524906022) (lf 10805805200)) (node (lf 55531042054213) (lf 1035913683048071196) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 119855223881786) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 3408255) (lf 1044936278015803404) (lf 1155211)) (node (lf 15637880997) (lf 1117019160754192486) (lf 15637880997) (lf 15637880997)) (node (lf 1679437) (lf 9150503889449974857772) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 1117009263874179144) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1204243) (lf 1035913683047514123) (lf 8781532965983954173972) (lf 1204243)) (node (lf 16040452267) (lf 126450682773528) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 8412634130898297126964) (lf 14698586323) (lf 14698586323)) (node (lf 25233924214) (lf 9150621008329054142554) (lf 25233924214) (lf 25233924214))) (node (node (lf 85231410240267290920763402) (lf 100064618610742) (lf 891802896910827556) (lf 85231410240267290920763402)) (node (lf 9076653869361651925158) (lf 774704906270769180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253801626) (lf 7896161326730020814902) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244315) (lf 8191047997842755108872) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3490135) (lf 7010438364923710062604) (lf 1597587)) (node (lf 55528894275619) (lf 1117004865827602443) (lf 1044936280431722544) (lf 55528894275619)) (node (lf 1026937276495052932) (lf 8043591158634331406380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608413863) (lf 125351037042752) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552835717) (lf 100064886702104) (lf 8781695091172493295628) (lf 112711552835717)) (node (lf 11745468587) (lf 1035913683047514136) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 1035922479141093420) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248690353) (lf 8456503368) (lf 17248690353) (lf 17248690353))) (node (node (lf 1220629) (lf 94567328710700) (lf 999887088273571862) (lf 1220629)) (node (lf 3691421747) (lf 119852807815192) (lf 3691421747) (lf 3691421747)) (node (lf 14832803989) (lf 8486484157588052852788) (lf 14832803989) (lf 14832803989)) (node (lf 1720444884563640382) (lf 1103489670777962516) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 156132597514260) (lf 116553870163979) (lf 882802294725836848) (lf 156132597514260)) (node (lf 1414162721943142426) (lf 7822239228152575868956) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701903) (lf 1026920777310273590) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 6272631650169745866760) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 738678309214519308) (lf 11074084997)) (node (lf 15369281669) (lf 1026938371845161046) (lf 1071965575314260038) (lf 15369281669)) (node (lf 1035941177349128326) (lf 94562295431212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 1117009263874179136) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 125353386082328) (lf 909815095591780372) (lf 1187975)) (node (lf 97318390292645) (lf 819754091852234776) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 8412535051706494795828) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 9150621000632472748108) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 98959939239947) (lf 8560172038198548529174) (lf 117110136283269)) (node (lf 103916265447603) (lf 1035944469373550616) (lf 103916265447603) (lf 103916265447603)) (node (lf 16577650887) (lf 954863182198292534) (lf 16577650887) (lf 16577650887)) (node (lf 3211529) (lf 5534689829625983565832) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 136347495383051) (lf 936856485370658884) (lf 121506840682637)) (node (lf 69823216705591) (lf 918820090991345692) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556818512) (lf 125351036977210) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522869) (lf 828759097586614280) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3391859) (lf 8191102043237306908684) (lf 1368199)) (node (lf 15503581351) (lf 125353386082400) (lf 8560289153779092930622) (lf 15503581351)) (node (lf 12101532530700077006856) (lf 1116987273641459756) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2040041) (lf 1035953265466703936) (lf 2040041) (lf 2040041))) (node (node (lf 3288473613) (lf 819740897712504843) (lf 828759098391920660) (lf 3288473613)) (node (lf 3288719403) (lf 918834384642424856) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 98962489475124) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 8486484176279750525014) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171532435) (lf 1035926879402246196) (lf 828753601236353050) (lf 118208171532435)) (node (lf 11437512784544503578662) (lf 8456503320) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 1116992771199598646) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 7010438362724686807048) (lf 3326223) (lf 3326223))) (node (node (lf 10805829787) (lf 125353654517824) (lf 8560054952304818077732) (lf 10805829787)) (node (lf 5033746499) (lf 918820094346887196) (lf 5033746499) (lf 5033746499)) (node (lf 6778806309) (lf 1026932871938015290) (lf 6778806309) (lf 6778806309)) (node (lf 3522881) (lf 8781505937789120135176) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 6493920523659648335884) (lf 1138821)) (node (lf 2886000675) (lf 126450682888203) (lf 8191246172719034187814) (lf 2886000675)) (node (lf 97926681115943859833552900) (lf 9150611967044938924060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61029808365639) (lf 8456503354) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 9059893259) (lf 7674701295563557027852) (lf 1155085)) (node (lf 15637815433) (lf 136348771008632) (lf 15637815433) (lf 15637815433)) (node (lf 5167996997) (lf 954857685445673004) (lf 5167996997) (lf 5167996997)) (node (lf 1958095) (lf 1026938369496236104) (lf 1958095) (lf 1958095))) (node (node (lf 3422740499) (lf 1116978478823964700) (lf 720660612841160726) (lf 3422740499)) (node (lf 1450033) (lf 112155286831128) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 954862083492184116) (lf 14430134467) (lf 14430134467)) (node (lf 16712130745) (lf 1117018059967332448) (lf 16712130745) (lf 16712130745))) (node (node (lf 87421711769747) (lf 1116992772475125814) (lf 101166211137574) (lf 87421711769747)) (node (lf 9076653868811560468630) (lf 810733699665920028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 8486457137089800208438) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 765699906710355976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3490139) (lf 8781325796003048243212) (lf 872488965)) (node (lf 10773348923200854310916) (lf 112158642372619) (lf 936853188446388286) (lf 10773348923200854310916)) (node (lf 56629748359235) (lf 810742499382820908) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 954875276826345536) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 9328656408) (lf 7305586274501646270484) (lf 7527046280383705464964)) (node (lf 1417261) (lf 819749693805658136) (lf 1417261) (lf 1417261)) (node (lf 990906280989769924) (lf 1026915281496997932) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140753461969072) (lf 126452293746760) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 29138736029701) (lf 1035922481355735084) (lf 828759098526138390) (lf 29138736029701)) (node (lf 3959873587) (lf 136347495497752) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1035926877187604532) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 134704134553680) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 119852807700491) (lf 104465953980478) (lf 88521223397525)) (node (lf 103915929829532) (lf 9150404801462079504412) (lf 103915929829532) (lf 103915929829532)) (node (lf 69825364451407) (lf 8486529194683838267446) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 7453223270889304653832) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 882793497290637324) (lf 13221601413)) (node (lf 125906229436549) (lf 117656804900950) (lf 1044949475108126800) (lf 125906229436549)) (node (lf 44535120453701) (lf 981879282807029804) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 1026938369496236096) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1302667) (lf 126450682494987) (lf 1071944682177413140) (lf 1302667)) (node (lf 95119232770189) (lf 918833285130780696) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 918833285130829876) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 981901273442500692) (lf 1859763) (lf 1859763))) (node (node (lf 954862087049461892) (lf 918833289358835764) (lf 8560226081394077073430) (lf 954862087049461892)) (node (lf 103916265447589) (lf 117654187327512) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 1026920777309962294) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 6493920521460625080328) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 8456192011) (lf 909835987118014534) (lf 8117288054694580748428)) (node (lf 12819284142) (lf 85768349941788) (lf 12819284142) (lf 12819284142)) (node (lf 23623114832) (lf 112155286896698) (lf 23623114832) (lf 23623114832)) (node (lf 3359035) (lf 891813890416492552) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 7010528436916257636364) (lf 40133852274697)) (node (lf 11208532105) (lf 9060728928) (lf 7674755369545411149892) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 981879282807144492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15235375275) (lf 126452293746752) (lf 15235375275) (lf 15235375275))) (node (node (lf 5436219409) (lf 85771235622940) (lf 882806691967041556) (lf 5436219409)) (node (lf 3154468903) (lf 1026920777309929496) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 98964502741044) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 117656200675414) (lf 7986798647) (lf 7986798647))) (node (node (lf 963857191810515078) (lf 1116991672963498036) (lf 936849887898239002) (lf 963857191810515078)) (node (lf 101717107957927) (lf 1117019159478976536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 981884780365283382) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 7674521149379438624776) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 136348502523968) (lf 936849888569327652) (lf 10671579287)) (node (lf 15235326147) (lf 8486457122796149047324) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 116554675683386) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 8191237149027105013768) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 8560199052099731406856) (lf 286725)) (node (lf 14966841503) (lf 112159246352456) (lf 855785095410728998) (lf 14966841503)) (node (lf 15235375299) (lf 8412679153700431380508) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 117654187327546) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9740205143287027277830) (lf 3506553) (lf 828759097855049740) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 1117018060974129252) (lf 7674755370644922777670) (lf 12416508041)) (node (lf 13893214411) (lf 94566456295468) (lf 13893214411) (lf 13893214411)) (node (lf 827469) (lf 1026932871938015304) (lf 827469) (lf 827469))) (node (node (lf 10805715081) (lf 954848892238331932) (lf 1044936278552674324) (lf 10805715081)) (node (lf 7449600047) (lf 4832313368) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1026919677798449204) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1026940568519573594) (lf 16577781975) (lf 16577781975))) (node (node (lf 153933305790484) (lf 100059450884107) (lf 8560172040397571784730) (lf 153933305790484)) (node (lf 135802102669479) (lf 774704902110019612) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 100064014434358) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 6272586614173472079880) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3375445) (lf 7453151215494289850380) (lf 1204359)) (node (lf 11476983971) (lf 8456306699) (lf 855785095679164458) (lf 11476983971)) (node (lf 125908377247941) (lf 6715425585324827770924) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 126452293746746) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 85763786211339) (lf 7674737324360576057356) (lf 81000834017446539126980612)) (node (lf 1044936279761125512) (lf 85766739034136) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436448781) (lf 8486466138791496826924) (lf 5436448781) (lf 5436448781)) (node (lf 16040927409) (lf 1026940568519524424) (lf 16040927409) (lf 16040927409))) (node (node (lf 14161191059) (lf 810742494416699403) (lf 792721505414152214) (lf 14161191059)) (node (lf 11879702701) (lf 125351036977176) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647172) (lf 8043744285419708792884) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105565) (lf 1035953267077333092) (lf 2105565) (lf 2105565))) (node (node (lf 8043492070650799079562) (lf 4295442443) (lf 936839992696242214) (lf 8043492070650799079562)) (node (lf 136351858475188) (lf 8412526031313100505116) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826911) (lf 8486466144289054965814) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 891800696276959240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 7010456379322219577356) (lf 2483134469)) (node (lf 125905692565667) (lf 1117009265149542484) (lf 936856486981271620) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 7822239236948668891180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1117004865827602496) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253963) (lf 117656804573208) (lf 747685509006147604) (lf 253963)) (node (lf 3020251173) (lf 963864884028997656) (lf 3020251173) (lf 3020251173)) (node (lf 1695823) (lf 819754092523339828) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 8486466156383682871372) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371454885892) (lf 94566456066055) (lf 1044936278686892054) (lf 83418980840616371454885892)) (node (lf 12282388627) (lf 112156629106712) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419007622332438) (lf 1026919679543509044) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260675) (lf 720652915320127496) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 9328918586) (lf 122058140024926) (lf 103914386186389)) (node (lf 69823350956091) (lf 954848888547131420) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245099679) (lf 1116992771602710582) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211569) (lf 8191102041038283653128) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3244399) (lf 7010501415318493364236) (lf 1105927)) (node (lf 10846928735012479320070) (lf 1026940571136852058) (lf 7674737351848366751806) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 94562832351276) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257893) (lf 1026940568519524416) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695879) (lf 9329164312) (lf 828753600833699860) (lf 1695879)) (node (lf 103915460010125) (lf 1026919677798285336) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1116991671687921716) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 116556689047636) (lf 2007253) (lf 2007253))) (node (node (lf 30238650343447) (lf 963869285632622644) (lf 855771900465889306) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 119853210615832) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644751572) (lf 918834384642506806) (lf 16644751572) (lf 16644751572)) (node (lf 3293453) (lf 7674512142180183867400) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 116553870213131) (lf 1044946174962630730) (lf 1302559)) (node (lf 175926223028272) (lf 85768350007324) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 125351037042746) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 1071957875511640072) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 8781650052977196253192) (lf 286731)) (node (lf 10805821596) (lf 119855827861576) (lf 936849888703545382) (lf 10805821596)) (node (lf 46734143692867) (lf 9150566931048665137180) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099005867796758692) (lf 119853210615866) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 221195) (lf 3416479) (lf 882806691430170636) (lf 221195)) (node (lf 11879620745) (lf 125353654730852) (lf 8560226109981379395658) (lf 11879620745)) (node (lf 14698537163) (lf 918828888426643500) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 116554675683400) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 1026906483658555403) (lf 7453367392674450538516) (lf 14027071633)) (node (lf 16040468655) (lf 119852807700504) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 7822338320538517733428) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 8486529214475047567450) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 100064618414134) (lf 101166076919844) (lf 50029859676187)) (node (lf 135802505322663) (lf 8412490002516081475612) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410684874907) (lf 8486421108292781178934) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 7231817306008113594376) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3539285) (lf 8781316788803793485836) (lf 1335435)) (node (lf 15235113123) (lf 1026932874555457612) (lf 855785096081817648) (lf 15235113123)) (node (lf 1026937276964839618) (lf 7527082324569524437036) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407277777095) (lf 117653516124224) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552868493) (lf 98965375057944) (lf 8560199054298754662412) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 981870486713761816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 9150566939844758159404) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248886993) (lf 125351037239368) (lf 17248886993) (lf 17248886993))) (node (node (lf 12013756563) (lf 94561892663307) (lf 891800697216483350) (lf 12013756563)) (node (lf 11879686289) (lf 112155286896664) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 963869284760207412) (lf 14295916741) (lf 14295916741)) (node (lf 140753864720572) (lf 1103489669972656136) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1286173) (lf 112155286781959) (lf 891806195445710890) (lf 1286173)) (node (lf 1414164371814629418) (lf 819740897981153308) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034719) (lf 8412697182392592056374) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 1044923083607834632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 8191048000041778364428) (lf 4630814725)) (node (lf 15369347237) (lf 981902375839809622) (lf 936857586492899398) (lf 15369347237)) (node (lf 118211393151171) (lf 8486322023603420708908) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 116554675683392) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647215) (lf 119856096296984) (lf 855771900063236116) (lf 647215)) (node (lf 3288702989) (lf 1035922479140667416) (lf 3288702989) (lf 3288702989)) (node (lf 7449747535) (lf 7896026217641687826484) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 112158642536524) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626117) (lf 819754091852234763) (lf 7305793441184017317910) (lf 99516339626117)) (node (lf 169328347856916) (lf 981901273039798296) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967038151) (lf 100059853570102) (lf 14967038151) (lf 14967038151)) (node (lf 3514795) (lf 7231754255613330292744) (lf 3514795) (lf 3514795))) (node (node (lf 103914654638229) (lf 126453166161978) (lf 1044939577892864062) (lf 103914654638229)) (node (lf 69823350956079) (lf 1116978477548388380) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610177917086) (lf 117653516058682) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424565) (lf 7453250292487068925960) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3342703) (lf 7010510422517748121612) (lf 581639)) (node (lf 88859811120685952352403462) (lf 119855828156506) (lf 8560199081786545356862) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 981879282807078956) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 126450683084864) (lf 16712016101) (lf 16712016101))) (node (node (lf 7600842271574581133446) (lf 810733703893778460) (lf 8781397857995132813332) (lf 7600842271574581133446)) (node (lf 846771849111306380) (lf 100059450884120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 954862082686713908) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 1035944470984310868) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 98965375418420) (lf 936836693758705690) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 125351037239320) (lf 1499191) (lf 1499191)) (node (lf 2031830) (lf 100062001102902) (lf 2031830) (lf 2031830)) (node (lf 3244303) (lf 720658412878348296) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 9060483136) (lf 828753601907441700) (lf 4228112407)) (node (lf 1597507) (lf 8412634117704157593628) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 954875276826345530) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 7674701293364533772296) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 6051198665889813790732) (lf 548899)) (node (lf 1335331) (lf 125353386082376) (lf 7305766428382346068006) (lf 1335331)) (node (lf 55531042086981) (lf 1116978477548699676) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 125351037239354) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 3441023) (lf 1071957875780075532) (lf 1269899)) (node (lf 15637717129) (lf 126452293746699) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921925) (lf 918828890439909420) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 116556688949320) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1543675923) (lf 1035913685531148316) (lf 7674737328758622568468) (lf 1543675923)) (node (lf 12819226791) (lf 136347495383064) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 9150503893848021368884) (lf 14295916739) (lf 14295916739)) (node (lf 25233924200) (lf 1035947769519194202) (lf 25233924200) (lf 25233924200))) (node (node (lf 85232590831888008332066826) (lf 1026920777309929483) (lf 909817295420342308) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 6715425576528734748700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990912328639266970) (lf 8043735279319965663286) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277083) (lf 8559982879317617229832) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3359067) (lf 7231799293808627335180) (lf 1597603)) (node (lf 55528894341157) (lf 1117004867103031372) (lf 8560145030894435418160) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 810742497369554988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 126450682888256) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 9328607256) (lf 720658413683654676) (lf 112711552966797)) (node (lf 11611234467) (lf 1116978477548142616) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1116987273641721900) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753462165712) (lf 1035953265466703944) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 29139004465171) (lf 918828891312324652) (lf 1044923084547358742) (lf 29139004465171)) (node (lf 3959857203) (lf 6443040792) (lf 3959857203) (lf 3959857203)) (node (lf 14295802005) (lf 9150566944242804670516) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563509310) (lf 134702523793446) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 156132597514252) (lf 117656804573242) (lf 891809493980594224) (lf 156132597514252)) (node (lf 12685058221) (lf 8043600157037493141532) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701855) (lf 1035927976699232310) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326247) (lf 6493992579054663139336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 765699906978791436) (lf 13221568645)) (node (lf 99517413499013) (lf 1035945571099918422) (lf 936859785516154954) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 94562832302124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755017) (lf 116556688949312) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 125351036649483) (lf 936836693356052500) (lf 1302673)) (node (lf 103915728511147) (lf 98959939239960) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 819754096684089396) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1035940072937799756) (lf 2023635) (lf 2023635))) (node (node (lf 810733704834072708) (lf 98960341893131) (lf 7674737329858134196246) (lf 810733704834072708)) (node (lf 101716973740197) (lf 1117009263874179096) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430036119) (lf 963870381587251254) (lf 14430036119) (lf 14430036119)) (node (lf 3227913) (lf 5682263782215928414216) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 136348770959418) (lf 999906880153960516) (lf 103914386137229)) (node (lf 69823216672815) (lf 954848888547180572) (lf 69823216672815) (lf 69823216672815)) (node (lf 23623114846) (lf 126450682822714) (lf 23623114846) (lf 23623114846)) (node (lf 3359031) (lf 7453277314084833198088) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3424627) (lf 8560036924712169029644) (lf 1630343)) (node (lf 15503646887) (lf 126452897726560) (lf 8781695118660283990078) (lf 15503646887)) (node (lf 1663051) (lf 94566456229932) (lf 1663051) (lf 1663051)) (node (lf 16040878283) (lf 1117018059967332416) (lf 16040878283) (lf 16040878283))) (node (node (lf 5435957261) (lf 85765799510027) (lf 7231916391796985692180) (lf 5435957261)) (node (lf 3288719399) (lf 954863182198259736) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 1026919677798383668) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800663) (lf 981902374967394390) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 1035926879670681652) (lf 7010510430214329516058) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 1035953265466703896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 100064014368822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 7231799291609604079624) (lf 3178773) (lf 3178773))) (node (node (lf 10805829783) (lf 126450682822667) (lf 7010555471708161441828) (lf 10805829783)) (node (lf 13356277955) (lf 8043735265026314502172) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 1117004865827602490) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 7305793433487435923464) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 828743704692031500) (lf 1204357)) (node (lf 11208532131) (lf 136348502523976) (lf 8560289140584953397286) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 1026906485403975708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 56631493189671) (lf 1035953265466703930) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 24740957921293) (lf 9060171787) (lf 8191210129628363997196) (lf 24740957921293)) (node (lf 15637880969) (lf 810733698323546136) (lf 15637880969) (lf 15637880969)) (node (lf 42336231399437) (lf 8412670155297269645356) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958063) (lf 1035945568885194824) (lf 1958063) (lf 1958063))) (node (node (lf 5570224147) (lf 85770967695388) (lf 7010456384819777716246) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 116553870213144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 8412670159695316156468) (lf 14430134419) (lf 14430134419)) (node (lf 17249018089) (lf 125352782102624) (lf 17249018089) (lf 17249018089))) (node (node (lf 120407194837147) (lf 100064014286855) (lf 855775199403425830) (lf 120407194837147)) (node (lf 12416639157) (lf 7527082315773431414812) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 954863185017077814) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 792721504474628104) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 720660612170072076) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 981901276059746388) (lf 999903583229689918) (lf 10773348927598900822020)) (node (lf 56630151028807) (lf 819749694074175532) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 963882476215304256) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980775231620) (lf 9060286488) (lf 7674521155976508391444) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 94561892663320) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 9150620983040286703660) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140753059315888) (lf 136347898544200) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 46732801155093) (lf 1035922479140667403) (lf 855785094336987158) (lf 46732801155093)) (node (lf 12282405043) (lf 8456306712) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 1116991671688233012) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 134706147819630) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 119856096297018) (lf 107764488863812) (lf 88521223397517)) (node (lf 1564735) (lf 819740902544556060) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 9150611981338590085174) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309867) (lf 6272640657369000624136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 891800696545394700) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 117656200593419) (lf 7305793463174249873470) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 94564442914860) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598311496) (lf 1035945568885194816) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1433739) (lf 126453166161944) (lf 828752501322055700) (lf 1433739)) (node (lf 103915460059277) (lf 954862082686615576) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 954862082686664756) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 981901275455766612) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957683957892) (lf 954862086109429812) (lf 738678310154043418) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 1026938369496236056) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 1035927976698921014) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 828743704423596040) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 9329164346) (lf 936857584882286662) (lf 8117414157133615939732)) (node (lf 12819284126) (lf 1026906483658850332) (lf 12819284126) (lf 12819284126)) (node (lf 6913040483) (lf 116553870278714) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 909828288926007304) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 7305676342096147333132) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 8456503307) (lf 8560199085085080240196) (lf 15637733541)) (node (lf 12175202411205714526218) (lf 94564443029548) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973761226) (lf 136347898544192) (lf 15973761226) (lf 15973761226))) (node (node (lf 9731940489) (lf 85770967253020) (lf 891813891221798932) (lf 9731940489)) (node (lf 4228243499) (lf 1035927976698888216) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 918833285130944564) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 8486529212276024311894) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 98965107228724) (lf 7453340374375221149722) (lf 963870385950048390)) (node (lf 101717107957911) (lf 126452293746712) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224209946) (lf 100062001168438) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 8191029983444245594120) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 136347495432203) (lf 7231979450987862016036) (lf 12819095707)) (node (lf 13624729795) (lf 9150539909450900865052) (lf 13624729795) (lf 13624729795)) (node (lf 6778560549) (lf 1026937269984591930) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 8560172030501967134728) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 8191291192222633558024) (lf 548869)) (node (lf 8191210140627843104918) (lf 112159514787912) (lf 882806693175001126) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 8486466129995403804700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099005867797004484) (lf 1026938369496236090) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 79174032212100) (lf 3539321) (lf 7010555458514021908492) (lf 79174032212100)) (node (lf 15637880999) (lf 1117018059967332363) (lf 8560226107782356140102) (lf 15637880999)) (node (lf 13758980291) (lf 7822338316140471222316) (lf 13758980291) (lf 13758980291)) (node (lf 827437) (lf 1035940071326974024) (lf 827437) (lf 827437))) (node (node (lf 11879456905) (lf 963856087935844363) (lf 1071957876316946452) (lf 11879456905)) (node (lf 11879702699) (lf 112155286781976) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1035926877187407924) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 1035947767908532314) (lf 16577781943) (lf 16577781943))) (node (node (lf 153933305790472) (lf 100064886734902) (lf 8560226083593100328986) (lf 153933305790472)) (node (lf 135802102669463) (lf 774704902646890524) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 7822338321638029361206) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 6493947543058389352456) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335431) (lf 3391829) (lf 7674512144379207122956) (lf 1335431)) (node (lf 12013854883) (lf 963882479503720524) (lf 936849888971980842) (lf 12013854883)) (node (lf 117111747289221) (lf 810742494819418156) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 136347898544186) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95117487743109) (lf 85771235328024) (lf 8191246158425383026700) (lf 95117487743109)) (node (lf 1044936280432230536) (lf 918820090991050776) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5167947789) (lf 9150548925446248644652) (lf 5167947789) (lf 5167947789)) (node (lf 17248936145) (lf 1035947767908483144) (lf 17248936145) (lf 17248936145))) (node (node (lf 10403111059) (lf 819749693805658123) (lf 101165808402454) (lf 10403111059)) (node (lf 1450159) (lf 126450682822680) (lf 1450159) (lf 1450159)) (node (lf 186922681647124) (lf 963869282746941492) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105533) (lf 1117018060370149476) (lf 2105533) (lf 2105533))) (node (node (lf 981871590655615114) (lf 9328656442) (lf 1044926383753330726) (lf 981871590655615114)) (node (lf 34638576115739) (lf 8486313007608072929308) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034775) (lf 9150548930943806783542) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 909815094786473992) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 7231817308207136849932) (lf 4630618117)) (node (lf 125906229436579) (lf 116556688949259) (lf 1044942878038360132) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 7896026213243641315372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 112158642372672) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385035) (lf 117657073008664) (lf 765699907515662356) (lf 385035)) (node (lf 3020251149) (lf 981879282806915096) (lf 3020251149) (lf 3020251149)) (node (lf 5436465227) (lf 819754093060210740) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 9150566957436944203852) (lf 811059) (lf 811059))) (node (node (lf 99516339626131) (lf 94567060717612) (lf 1071957876451164182) (lf 99516339626131)) (node (lf 819754100241744018) (lf 1026932871938015256) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14967038163) (lf 9150620987438333214772) (lf 14967038163) (lf 14967038163)) (node (lf 3293443) (lf 6272523563778688778248) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186381) (lf 125351036928007) (lf 127555698163816) (lf 103914386186381)) (node (lf 35738356211759) (lf 981870486714007580) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610177982670) (lf 4832362554) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309873) (lf 6494019600652427411464) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3260783) (lf 8560027917512914272268) (lf 73735)) (node (lf 10847144907794593103878) (lf 1035947767908483083) (lf 8191246185913173721150) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 918828887084367916) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 1117012562409111616) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433759) (lf 774704900767711243) (lf 7231871355800711905300) (lf 1433759)) (node (lf 846773498580123812) (lf 1035926877187244056) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 98964502691892) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 8486529211176512684116) (lf 2007221) (lf 2007221))) (node (node (lf 47832447000599) (lf 981883683873701940) (lf 882793498230161434) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 1026940568519524376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1753300) (lf 954863182198341686) (lf 1753300) (lf 1753300)) (node (lf 3326221) (lf 8559955857719852957704) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 117653516058635) (lf 999913477223727184) (lf 2080595991)) (node (lf 21475369022) (lf 1026906483658915868) (lf 21475369022) (lf 21475369022)) (node (lf 1892579) (lf 126450682888250) (lf 1892579) (lf 1892579)) (node (lf 3309887) (lf 7231979435594699227144) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 5534689831825006821388) (lf 548875)) (node (lf 88521290514576) (lf 119852807815179) (lf 999900283486847014) (lf 88521290514576)) (node (lf 46734412161093) (lf 981870489130188828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1026940568519524410) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3359103) (lf 909828289194442764) (lf 352267)) (node (lf 15637815461) (lf 1117019160485757030) (lf 8560289163674697580624) (lf 15637815461)) (node (lf 14698504387) (lf 8412634126500250615852) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291535) (lf 1026937269984591944) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14027202705) (lf 1026906486276390940) (lf 7674728321559367811092) (lf 14027202705)) (node (lf 11745452199) (lf 6442926104) (lf 11745452199) (lf 11745452199)) (node (lf 6107586579) (lf 8043699249423435006004) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161192) (lf 9150612001129799385178) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50031738724379) (lf 918834384642424843) (lf 855774099891798052) (lf 50031738724379)) (node (lf 135802505322647) (lf 8486276978811053899804) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253867210) (lf 9150503894947532996662) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162395) (lf 7453178234893030866952) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3359063) (lf 720658413146783756) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1035940071326973963) (lf 882806693846089776) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 7822230229749414133804) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 119852807815232) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 100064618266648) (lf 8781559983183671934988) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 85768349646872) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849541) (lf 981879285223211052) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248886961) (lf 126450683084872) (lf 17248886961) (lf 17248886961))) (node (node (lf 14161240211) (lf 94567328596012) (lf 909815095725998102) (lf 14161240211)) (node (lf 1450129) (lf 116553870278680) (lf 1450129) (lf 1450129)) (node (lf 14295916693) (lf 981883681256456244) (lf 14295916693) (lf 14295916693)) (node (lf 69826438225983) (lf 1103463281961631756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 112159246352442) (lf 101166882226224) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 819740898383806492) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690001999) (lf 9150566945342316298294) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 1071944681372106760) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 8559982881516640485388) (lf 9463472261)) (node (lf 12148056197) (lf 117654187327499) (lf 999907981276201030) (lf 12148056197)) (node (lf 127008023044291) (lf 9150404810258172526636) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 1026937269984591936) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590002182) (lf 9060483096) (lf 882793497827508244) (lf 81605370723245044590002182)) (node (lf 3020201997) (lf 1116987273641295896) (lf 3020201997) (lf 3020201997)) (node (lf 5302214727) (lf 8043600170231632674868) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 9150611993433217990732) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670533) (lf 819754097556504628) (lf 7453367393773962166294) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 116554675683352) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716439) (lf 100060390441014) (lf 16577716439) (lf 16577716439)) (node (lf 3383707) (lf 7453115184498247565320) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682645) (lf 136347495383047) (lf 1071961175657136190) (lf 121506840682645)) (node (lf 69823350956063) (lf 85770363158556) (lf 69823350956063) (lf 69823350956063)) (node (lf 122609909481630) (lf 119852807749690) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473717) (lf 7674611221371986198536) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3482023) (lf 7305658327697637818380) (lf 1122439)) (node (lf 12282290339) (lf 119855223881739) (lf 8191291221909447508030) (lf 12282290339)) (node (lf 12101532530700077023300) (lf 94564442964012) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1908965) (lf 136347495694400) (lf 1908965) (lf 1908965))) (node (node (lf 1187857) (lf 810733698323546123) (lf 828755799856988180) (lf 1187857)) (node (lf 846773498580074636) (lf 100059853537304) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 963869282075672628) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 981902372954128470) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 1026919677798285323) (lf 999887088542007322) (lf 84023517546408279781031942)) (node (lf 34638307680279) (lf 126450683084824) (lf 34638307680279) (lf 34638307680279)) (node (lf 2031828) (lf 1026920777310011446) (lf 2031828) (lf 2031828)) (node (lf 3260687) (lf 6272568599774962565128) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 6442975243) (lf 7010510435711887654948) (lf 6375596055)) (node (lf 4765294659) (lf 8486421093999130017820) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 981896874993221690) (lf 1859747) (lf 1859747)) (node (lf 3440961) (lf 8191210127429340741640) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 6124985642184786214924) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 125353654517832) (lf 7453340380972290916390) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 85770363469852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427989127239) (lf 126450683084858) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1400971) (lf 3506559) (lf 7305766414088694906892) (lf 1400971)) (node (lf 12416589961) (lf 126453166358630) (lf 12416589961) (lf 12416589961)) (node (lf 5436448843) (lf 7896161321232462676012) (lf 5436448843) (lf 5436448843)) (node (lf 13503584176538181550126) (lf 981902372551442504) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812111379) (lf 1116978478555529244) (lf 7674755343157132083220) (lf 1812111379)) (node (lf 16040452263) (lf 8456192024) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 918833288486420532) (lf 14295916691) (lf 14295916691)) (node (lf 17249018103) (lf 1117012562812010586) (lf 17249018103) (lf 17249018103))) (node (node (lf 85232590957989897477251082) (lf 1035927978913873974) (lf 1044925284241702948) (lf 85232590957989897477251082)) (node (lf 9076626847213796245654) (lf 810733698726395932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 954863183003811894) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326235) (lf 738678308946083848) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7453160222693544607756) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 112158642372615) (lf 882809992917844030) (lf 55528894275589)) (node (lf 1026937276964839556) (lf 8412526040109193527340) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143526567) (lf 136347495497792) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 9060220952) (lf 6124994653782087483412) (lf 6346382602072256233604)) (node (lf 11745452195) (lf 85770362912792) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 94566456492076) (lf 121510062301325) (lf 121510062301325)) (node (lf 140753462165680) (lf 1117018059967332424) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 29139004497941) (lf 94567060471852) (lf 828753600967917590) (lf 29139004497941)) (node (lf 3557187619) (lf 125351037042712) (lf 3557187619) (lf 3557187619)) (node (lf 121510330671253) (lf 981883683269722164) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884026638398) (lf 134702523875376) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1279038238836817932) (lf 117653516009483) (lf 1044931881311469616) (lf 1279038238836817932)) (node (lf 12685058205) (lf 819740900531290140) (lf 12685058205) (lf 12685058205)) (node (lf 52232909938767) (lf 1116992771199860790) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 828752500516749320) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 101165808320524) (lf 10000375941)) (node (lf 125906229502117) (lf 1035945568885194763) (lf 1044946176573243466) (lf 125906229502117)) (node (lf 1035945575865442438) (lf 918828887084318764) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738633) (lf 981902372551442496) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 125353654517784) (lf 999887088139354132) (lf 1433745)) (node (lf 97318390292621) (lf 98960341893144) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 98960341942324) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1117004866230616140) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 98965375156276) (lf 8560181045397803286550) (lf 954848892909928580)) (node (lf 101716973740181) (lf 116556688949272) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650839) (lf 981884780365168694) (lf 16577650839) (lf 16577650839)) (node (lf 3260681) (lf 720657313366704136) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 8456192007) (lf 1044942876427747396) (lf 121506572181645)) (node (lf 96114251522628260181950494) (lf 963856087936139292) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 193520556818512) (lf 136347495432250) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408183) (lf 855785093397463048) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3506547) (lf 8781397853597086302220) (lf 1122313)) (node (lf 8486322024707295297670) (lf 126450683084811) (lf 7674737355146901635140) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 918828887084433452) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040878251) (lf 125352782102592) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288473609) (lf 85771235573788) (lf 7674638249566820237332) (lf 3288473609)) (node (lf 4228259887) (lf 981884780365135896) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1035926877187342388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 1026938369496318038) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782210711) (lf 1116991672695062580) (lf 891813891624452122) (lf 118209782210711)) (node (lf 11437512780695877238806) (lf 1117018059967332376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 918834384642572342) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195157) (lf 7305586267904576503816) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 126453166161984) (lf 8560081973902582349860) (lf 12819112095)) (node (lf 13624713411) (lf 954848889352650780) (lf 13624713411) (lf 13624713411)) (node (lf 7047258181) (lf 112158642372666) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 7453367386077380771848) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 7010429357724455305228) (lf 1335429)) (node (lf 11476967587) (lf 136348770959432) (lf 8781650069469870669862) (lf 11476967587)) (node (lf 117111747289283) (lf 9150620974244193681436) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780423) (lf 1117018059967332410) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 42334217805837) (lf 112159246352395) (lf 8560145011103226118156) (lf 42334217805837)) (node (lf 828759099600830600) (lf 819740897712504856) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996941) (lf 8486457131592242069548) (lf 5167996941) (lf 5167996941)) (node (lf 16040911023) (lf 1117010363385823304) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 85770362912779) (lf 8191048005539336503318) (lf 10134659219)) (node (lf 1369121227842879504) (lf 117653516058648) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569923) (lf 8486457135990288580660) (lf 14698569923) (lf 14698569923)) (node (lf 17249018041) (lf 1117019159478976608) (lf 17249018041) (lf 17249018041))) (node (node (lf 120407060603027) (lf 100064618856502) (lf 882796797167697958) (lf 120407060603027)) (node (lf 136901614297269) (lf 7822230220953321111580) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832804045) (lf 8043744286519220420662) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 101165808287752) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3244383) (lf 6125012663782550487052) (lf 2483101701)) (node (lf 11611185315) (lf 1026937272601968724) (lf 1044939579503476798) (lf 11611185315)) (node (lf 56630687899719) (lf 819749694476828716) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 981896874993221696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139275) (lf 9328721944) (lf 8559964871516177481748) (lf 139275)) (node (lf 26941055131661) (lf 94562295316504) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769868) (lf 1035922480751755308) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974947) (lf 954875277631717452) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 1116987274648551468) (lf 891813891356016662) (lf 46732801187861)) (node (lf 12148170915) (lf 954875276826345496) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 98964503003188) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 5460866824533992112136) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 6442926087) (lf 108864000491590) (lf 103914654638235)) (node (lf 35738356244535) (lf 85766202408988) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 1026920779055136822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326251) (lf 828753600028393480) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 909815095054909452) (lf 13221666949)) (node (lf 1368103) (lf 117657073336406) (lf 7674728344649111994430) (lf 1368103)) (node (lf 40136939708425) (lf 1026915279751823404) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598295112) (lf 1117010363385823296) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1695883) (lf 136348502523928) (lf 7305649324896429572116) (lf 1695883)) (node (lf 103915728511141) (lf 963869282075574296) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 981883680853540916) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 1026937269984690260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954862087519248516) (lf 954862082686615563) (lf 747685509408800794) (lf 954862087519248516)) (node (lf 101716973625493) (lf 1035945568885194776) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1116992771199549494) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 7010429355525432049672) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 9060286528) (lf 999907979665588294) (lf 8117414157133615939724)) (node (lf 12819218590) (lf 1035913683047809052) (lf 12819218590) (lf 12819218590)) (node (lf 15504023779) (lf 117653516124218) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 936849886690279432) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 8191120057635816423436) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 1035953267681312868) (lf 8191291225207982391364) (lf 12416589991)) (node (lf 12175256455500821782538) (lf 1026915279751938092) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15973761194) (lf 954875276826345544) (lf 15973761194) (lf 15973761194))) (node (node (lf 10805715085) (lf 85771235688476) (lf 909828289731313684) (lf 10805715085)) (node (lf 7449468971) (lf 1116992771199516696) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 963869282075738164) (lf 14027448525) (lf 14027448525)) (node (lf 16712130791) (lf 9150611998930776129622) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870386419851398) (lf 98964502642699) (lf 8191210137324945391642) (lf 963870386419851398)) (node (lf 105015777091751) (lf 136347898544152) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 1026920777310076982) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 8559964864919107715080) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 136348770959424) (lf 828755801064947750) (lf 14966579355)) (node (lf 14161600707) (lf 954848891365916700) (lf 14161600707) (lf 14161600707)) (node (lf 13134550210374361710628) (lf 1117009263874179130) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162439) (lf 7674737322161552801800) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p38294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x508604b830701d9507e03380cf0ed222243a88081000a4d7aa0cc32d01d94de624984f89007033c9bc816a8edb033c3b4876d111221e43a888032832110aa0ec073061203b2a0dc46909ed50560f4808d282950660038080a82f14ec9db536986e24da2a0ac11928270dc49db541186da0f8aa07c03b01491dc60678771108621ac34a540d81ee133ca00540b80ce118c2225363a6c6033aa04c10305dd1dce3b980cea80f033c3b488890ea20202a02c5350add500e3aa881ea80311949c9c06727254ffe3b480cea7fb0aec18f535fa6be099a9fcd3f9019d21ce44688730d954f6e9ed87b2a59f017496753fb80ce4fea042c06701094fee01f807ca707019c020846b00fd4da6033938310861ecc1328011000a4da29c1c0670eb21e0c9c15377a6ee09aa9fcc76f0fcb21a43f2536b802e033c9b5873e8f7b210c3de53f784020e4a3fdc8790ff54fd610f82ea90131fa44045397a72e033a3b5c76b019d4db61d480cf26da064a9f9c30d0d694fc69ec83eaa7df019c07880a100fe4fb63aa8760855b0ea415653eb8a16169c2bd53e983fa4f9e18583dea7cb023c15653e3878a0f929f0c8930fbb22343ee53df83fa0c541ef53dd90461fa43b353db90861d929ecc87f0fdd1d1e42187468e9b1d3441553d7a5e2175298fc6eb0e2120de44688368fb74c7c3ed487f910221fa9eac771019d4f4e419884f112d209e4468826a7a30cd41a653cf87ca4cb699687daa79b4d041a553cb8dea16c439a53c9866a0d2a9e3c7d30fea221c38953c586760f4c1d7488f9122223c9a253c3866a0ebc3ed889110f61c429e0c4e101d94efe27685cc8f5703f43d553bd80e208041c08178a76b0cd49da53bb819e4dac3dc47b791121eda9dcc21b0c4209b23d7c8790f5d1d5643c8754a74f01ac9d353b780d2033c9bc816ea76b0d2c11483aea76722443ed47438f5e1d0c432c8650d214ec607483e2a75f0d2c9d5d3410e211d7e9d5875ea75b1ee49d5d37f063d4ea602892c4a74f00f403e53a5866a4d0e9a18710a747222c3af53a18ce61ada9cfc2f927094e2e047806b04364e2c157939d8f5a4e6e44587b8a6ef4ddc3d7539980d64e2a9cbc76911121d729bac0f305920c7a3d5c093009e02da3a4cb8f174e08d460c473d8f561ecc39e87490ea2201c9ba53958eda033a9c9c0cf0ed21db439e87430ea2200c9bad37501014e4643c8802a71f1ecc4218806a71b1f1c18f538b8436099a9c4c3f30a7e112a9c3c10d04214e1606787690e7a1f0c18f538380fa000c0b453818ebe4dfe44587c4a6fb02649bdc4db01d91dfe43c877ea6f31dfc9bbc8790ed91f1e3a487c6a6eb001c222477b91121dea9acc07d019e4d643a8479590d21e529b2d3650f554dce0f38168a6e322243d5479191161e423ffc8890ffd4dbe067936d8f224dae445876aa6c74d8c3b841a7812a069a3c0c78110d21ec29b4c16900fa4d9e3bd936591121d423bbc88b0eed021e0278086a6c709949b0c7490f654d7e3d980cf0e921dc20d5c09503554d7610d82648357049c0d5535b863a033c3e1935991121da29abc0d501ae0f8a989d2a30e1d4a9e04a81aa87bb1bac95343db87ba039c1ed4229a6261f6a113c22704521b7a9aac82b0e261d363a68884a67f20d4990531d8dd64d1441ad33f111d1d3e98e874f0fb620d49a9c3af26a31b242bd534f8156130a9a6c32f0d6d4d2e37686550e1d4d260c781b2a68f20ac19a874d0fa20d329a2c6eb0e694c0698087daa6870d349a0c87d0f9722343e553378dce4cda3a5c87f0e961fbc1f2533f8e9e21ec389533d86360f9299dc73d103613e299cc5070a4d4cde19e8364a66b1b8439c86730e454cce364834ca6631bac389532fa5aa00da996c74f0fd54cae2ea850710964ca64148526a64f1d3442685d4a64b1754991c84d0e9a1fc41f353218dee1cd298fc74f263b1fac1f3531b8fd61f5644887d4a633174c98bc827111a21223e6c7cd07ce1d2c3f75315911e4c4e44887c8a6230ccc1a6530f8b361cb2986c16706e921d643a86caa6171e74414c88110514c2641a88910f311e2e3a6878aa60f20ec42787e0a60b2094981c89110694c06448887aa5ff1d2c3ec8374905f224441752fd8f3a4bee44087cca5f31bf40b38542a5ef0c4415c52f58b36122425d52f38ba64bc643f88811095181e3718606a5df1bdc1e58372a5db141c29252eb803a00cc21752e9843e0b6415c45598ab6156409852bf87fa4afa973c31f25cb1eac44487c2a5c70364074820aa5c301d4229870508a14b7e40292dd90d21e0296dc07509c64b6622986298c5218c436f52d781be039401b52d58442088c36f52d380ea138c22852d18e02171a967c35f02a9021e037810d010d4b3627680eca597137c964c1f90b914b1e2d585d6a58b0414961c06f010d4b0608f81568427034c070820e841b084c06a820ca57f02642718490a57b1b9c128860ca56f02641fb92b6a57713742e5c07507ea114a2e3c5cb01d2171a95cc06f0212021a95bc4a909b6124295ac4dd08a14ace12d8247006d4ac62d192af87721cb2956c5a30e594aae11282b890ab223442a52a98c7e4a52953c711254b1ccc951c87b25432244447529f825e069294ec6f10e254a6e28a8517006d4a6638986c306954a5e19d83bf07594a56112830f04ed4a4e2d3850b0af1) (ReplayFast.packedGroup 6 0x53be1fa8450a2ff016c05c511fa23e079ca77511fa23e44740f7917ea23f07b40f481f1223d53c6086820ea9df07ac0f49148a9db4e8c40054eb87e61194a74c44529cf4cec040543383f20434a1954e580d214fc43792df02dd538e3bd875ca9c3010407b846b0101537e2f3867ca9bb42bc31090a2809f013c05c54db824e076aa6cc5c30a32163aa6bc1fb024e068aa6ac6130d21534e09681a2a9a307b41b88168a99f03d402384a301494e36079938d0f054d8e046806b060207a49b154cd83ea0842a65c1f7042153260e8872c870f15540be8387256951162f794448c6b18d431d86dea98f183c22b54878aaa521aa62c5a10e59530e9cc83a9298352dc3d6438786fa0e1ca5fc40107fe1b7aa5ec08f05fa4eec3b9801529772024221536d811e0bf49b654b9876e0d8a9ddc08f05fa0ea49dd54b7a7360ac2a5ac4b703a602e2a59c4dd08a552c60ad85a103bd4d969b28264a95f1b4c39154ad867a0d8aa55c4e908b152a61fa85552569529e01d8469094601fca52d3ed0145528e354872ca943178430347438c421d0c9cc549f90c21a42a1cc07128711ace359872ca93b03c401d807ca9370bfc9ca549981d6140aa4bc59f0e5952561d481e90325524e1dc82eca9230c2c1029434a59b081496653ff84320abc9ff823aa91f179c341548d87de110aa45c69b01d95226030842ea90f05ec0198450a90b506c2195483871e0e2436f548185ea185434852cd86324b32a3fc5e10d0551f619a83aca8f7128c051547986961f2c3f683e4a8ef137428154758d5a1cb2172c2e50e59075e08181d7096e02e2a39c54d08a151c61fa842ea8df00d4218546d8e4e1af2a35d2e704cd51a629f816ea8cf00c412e469390861a4aa32c55102fd005e0a18779002d518e34185e10bde0972a30c3f508b1517e96a825ca8bb1d54040545b89d6172aa2cc605054d515e3a287c8a8ab0c6427580eca8a7074405b545186320f629d6c2f32759513e3028432906720cc365544d8eaa01f2a25c103096a02eaa24c60507ea10caa17d38d0eb14d9e9b3807ca84b1fcc1f3541b87f60fe436f541583d6213aa07c373281b1f543e4540b85e60af410c93ada75a0aba9ffc7a70f754fbe42685d2a7870434281538ba71605ea9dcc03b272f03cc3af80a0a59f047c967538b8e120e4a1ccc7af04c90e461c886d707314e269c784448b6f07c42db537781164e5a9afc06b26bd4b6e0359376a5b31bc49e1489180ea4b62446c0512585222e07d942e91130244a06473d80da1cf2440c3fd25b50ab604782ac90f303e4a0d48778122509243ac301282921c603693b890df13449c4486d81164fba435c4c9281521a6045940e90c70bec9c5408180ce020203ec06700f9020e033808280ff019c03f4193811a064a132c06b04c9029604580a4855f023c1574195811a06520ccc08d0331111e0368446888b01b422240a18116028223ec09108f9110e0368442889701b4225444980da11220cbc08d032d09a6035826884db01ac136426b80d609aa0b7c06902dd05ae034816a82db01a40b6416980d205a223dc09108f511fe048847e8147022c05142b1811e0ac2240c09109012176440887490b3220442c4831910220c2405c88110151f6644087d88f1322043c4479b911a1e6a3a0c8790e81216e43c885c8f4f21e43d3484f91124ffa39dc8890e75203e44488628feb222440747f38fea1fca3f1c7f50fc51f4e3fa87d28f431fd43d0478d8fea1e32426c84f109920ee427883a9067213c419482b909e20aa3cfc84f0f3d215e437885a901b21bc40647e990de215a3a2c8910e891a2e3f4868a90c31fa4436485f8fd2217a422c7e91089208e3f488228ffb1fa43fe4843908621aa420c86910811cfe445873e8ff3222c3fc47a591161e92365c8770d951d1643886ca8d17218434540178e8a005a3a0c741002d1cfe39f80168e771cec00b535d80d64d729b9c11900d24dca97bc09725ed4ba604b92e8a56b01d495a44918132124205ec093017902ee04980ba8c131b8c30443678dce0d9a1b4c6e706d14aa603992a884ef01cc13b42b9812e0ae2955c0972555114e03a845282f301c40bc417f80e205fa0c0c071030102e604980b8816f024c05b417d80e205f20bdc07102f51836371860c8c171b8c30545398dca14e21b2c6e706c90dae373836a86c71b9c1b147238dc21c8a94fc095253d069604a81a4834702540d141a9812a06a222ac07508a9115e03a845688a301d422852d387fa4b4aa23c05525894a560399294a88b17b401b47c18f9e21bc3e053a781ee4e9a0edc07103ea05e20ecc1db0e5607629bfd05f035e434a3dcd37f0f714fe602780fd25851f9e30284308b77009401984528b6f16dc9db816f0b761e0c3f383d68b6f16e42db93f907ad510e0fc820aa8831b4c341445980ea1162a1fc5cd0b9e50f628c85948fcf210c3f348198b62328a3d9c7e910311e3e444878e8e8f005c3a387b2a87702540ff9434a87307d407654378cd21ada9ddd3bb05611dbe02a92b884cf01ac13340cf8ede033aa1ac10f2867137c0765397a72e0292a18cbad07962efa3bcc8690ef150be23184f8a85b023c9db533b8ffe1d423b4c0cf26761da2a15c32701d950a63c88800a84f06b4104542587e612029bbd377019d4d7617d935ca8472004408c88b1021)) (q (ReplayFast.packedGroup 6 0x590e1a69641a5f6212ab1fd63511a54ab61db92acac7b1674396563b80ea46fab1cc8d9117a10fc4625637a3b2467c31091d0ac6b01d403996338bbe192299cc13d267158c63ab880508c6110c003807eac5f19e433d8642ac5b0bd4a7c562b85ea4d7a39ec73d04cd58a698d83e6ac4f085cb12c30304cd517627b945d103d4b5e96b8452ac4713ac229562187ee1242b0fc117035e0652b0ec2f901e64e522c4c589254d586e23e86911086205ab0cc5750331585e0f3811902dd585603481ef27a9584e20286deac230bec136560f8386057ab06c1ed02dd582e2cd848329b15826a87871492bb07140af490192022574558813d17f1257609b813f16a124065728ba502723472476c95d11da04f4480495d827204dc4ae560780e205ec01580eca6134c240da56058dda1c3ab01c5112c031c2436f55ff8d821b0caec55fd8a32163caaf8560abf707dcabb55f989121302aa9c6090c0e0184aa955f78b5615e2afac3b9016a0baa055c0ab097d57ce1e583e6abe3016c05e548f8132025ca475249a4923f9422f9252abdf3efc903845f24115726049809704ae0bb2914d22921260afc91954418132025ca2050399286026404b947f14a31a1c54448e9ab9223a2526ca4d14a216ac52f5035abde40e424a9034abdf126424e9150abdb037c06d8099012a1b542e78596abd74a8439955e98d9620ac29255e78b4612faae4c099012e57224b0c68912c1579634c86b6abc7026404b947eabc3094430455df90fa1f2c9e849358fd224d2aeec13d2ba11fa604c80970fd157469e3834c8fd31a14a3f89388f9f1fa43e755cd849a0ba28fac333026e0d32843c2c3057a421a832c87d0f964f2282ad065057e47d2516c0972b9a28b40d790c6945b024c04b905492c3026404b868714592416284852691e3026404a85992ba1230e4788905115a04fc4614905827204dc4b048f1914e23c409e8904a61b1bf498655db8a1204f4aecc5272baf0d34aeac7d3105952c6049802b00360254a5881d8aba7024c04b82eaaba3144c2ca55cf8126025c17655c7876a571aae6c097012a4582ae5d5cb13460f144c555cb877e0f4c50154eb899e53aaae4d47f0d0e243a516d47f1459571e12482ecab8b024c04a95c3a2ca416686681af20b14bfe97f8894ab83026404a943cab7f00ec03f93ed10d156f6a068374ab7700ac06d8178ab73217444a55b78b5626f2adac05b01751afe35f86c50a8156ce3e582cf06a156c6115822d0dbd56beaab83b9017156b626783f3089656aea1184808e7701ac10b873aab53134c1f986210895569e08c8802ab4b166c48955a3860207c49ca55a181e63d12acfc10105ae02eaacec1fd0345566e3798732ab33042cacbc1f701d95656085959383f203b2ac8c4eb08ad563e18382d32b1b087c15c557f83ee55fa220c11903ce01a43b59395276e1cfc3d7844104d9562e1f387ed0fde1f2c43f92989457014c9614a158d0e32f2447c88f10f5281650a8a05082628aa50ac415081e2852ac4c499092a4082ac3d50f2539561608680ff204d43b617a82f921d9560e01d849901451efe43087beab0318fc13b419383ce04640c9557f86160f62abec07f2af7500c27c5579a89a1d82abbc097062203b2abac12d254d55ce39f8752900701a4401557180c200da9f2c21905864f923dcc7070dbd0c76179831d0f724f92ab7c2f304320af4157556d85921d7c052556b8aaa07ec0938180aad31534ab3c4e908ad557e271955eaacb0cf41db8364aac707f418883d8aa63040405d533fa5f61fba974c3d3267d2a562d180b503c52a4624a85d295034a843984a77a796299e2ea8a57909a225a521c8291129286e124836293971c0c336893d8e721c8a489c5190b21057e09081a282b3057c00e815891b7272c5218a77127a244c046808b143606dc09c88da94371e84428879d10521e2449e89130bb6236c50d81390a5611a40c449cb927a244c4e58a91152a0234045856314ee295c2d885d5036a1e6c424493d927a299c53b8a95011a02442d5857d106e28be42485d4927b558c1dc893d13962a443438689150228bc244955128fe54c418992e8aac716744e58a912ac31b84aac555f87fa114aaaec0b505dd556e3388608886f0934aa8442d885a008421b55598e721cb2aabc1030175555602d84b12aa70fdc21755518cda5412aa7c5ab0ba9553643e93308b0316e42c055218a0e209c29249cbaa4221f43ee89caaa97144c29c5549878a0ec2aa3c68d0e6155162128538aa871c242b055418e120e52a9fc5b10ba954f619983cb06e954ee36c86090c0e01841fc842eaa730cf41b35537884a182aa9ac7df25f64f42a99c5a50b2154c63438a8113eb178433e49cb93962a54046808f07620f144fa552f8b3612242c7552d9092174aa95d2f10e2554a62f28036aa4f1c9c35a457d8b5615f2a92c50926534ca441c55238d920ecaa90d3311529547e18883deaa3b545c1a6551b829e14e2a8cc5e50bc600daa8bc6c30e25545627785d2aa27144c2c755118dc61cb2a0cc3252831543e9ec83e6aa1b05441b4550b8fbe21fc94e5509827e06daa83d3b30f3154162f08608aa070cd41d95501811a022c0da54ff8fbe53f643f8712a9f714242bf54f980d6201c9c89361272a003413354f7812603fc07654f58e5612eaa79c59b0b29) (q (ReplayFast.packedGroup 6 0x40843e282b921e20afc9cc93db10d13e4e24986b1095212d42599475216e487c7c947c581c2034c15d83b9041e432407b82f5063e1f149d18869202542de07080d300e601c4032802521c642dc874901701ee43b4267803b21a60aec1dc93770346083c0f3915ea1a7038c01382b90d013e4e86d8f9321a543ee7e280e501a601d40399689220243f4872850308be119424990fb220a12a435190ff220e3e4e2678f92ad13487c45b963b08be15bcb43c53523795a169798714ad075a0c235845f24a15a0e9208465248d5a06926967f88be4912a27c0290032513ab3ec00f089559ee0ea80b6acf351d435982a692bb03844ae50df8526437aabcd579014559de0d19673a2d206bc82e52ed8e2a1d34976566b8cde10c22a0c6c90d8615027e2cfc308d20b0445b80751f8a586e90f940523a13f161608fc31f8a487cad3c07500e244b40c190d0aa8b166c491549f8a22167caa251438cc21c14b1a500d8dd61cc27e3c4890cf93f167e1846d116e3ecc46f4fc380ea0b047dac06f1f630384069899784223e924a3c0b5098524fe10b962a85830b04231921f26d50b0645b856d09ea13cc278846305821a8449f8947132e0384069807300de08447cc49978a32265c2c58fb0932f038c070807500e201bc80685610c421c2438283e12286265a7d8c53b1f613ece9eb87149f6315c407080d300de08447d78fa707e656a4a11847a9f370f149a24f9386061884796c3f32c35251e27a84f108c6116c16087250d4224fc45b80e501c201bc4a385cf0a760384069807100de08447968f9306063db4796806f1f02038c070806f011a04640f38875276e0db41f08fa09f2701bc7d74f2d80e601bc7cc49479ff61644489852d0ac924fe07280e100e601c403780650b9a3f147be900d060618844918f93011a079ca4f87728583116c23184f109ea22dc07280e100de0b047ec8ffb0ade173403780711eea01cc7e188b701c6038428985990a7215b429d893f1f1a21d41ef8fe6927f01bc796802500321cb41ae81c502a924ee1f9847a9257079cad3492381c2009495342c180520064160866f0865247607180e107c124461ae83a4858314c4b3584630dca193c27884f509de22dc071806f004e1cb448883b9076e0ae414c82930cd219bc35d82c1123a1c5443d92a112460b2c1628fc692471a3449d86ed0e62251a48ec93f12ee08d454242c180de3ed403780731f621a34160887d11261c5454786230e622a62160c06f004e0ee407182b91f660edc3e582c112464f2449549178f960d2a488c8b70c9e14c4372872d09de3e6c48b871510f64a8414c86690d76244434686ed0e6224727cdc0e101a6083c29a807300e201bc03280252ce60aec0d196772cde0b8c16e8f991eda3e6c7c08f9d011e0bec0f39384acef01bc7ab5675abbe1c52b39c0e101a601bc0128019016e068cb38cf572cdf3d140d78f80acd7118cb35566d81c2034c1089646acd701bc07080d304223e7ab34c06f0116024444f8f4909623f7244dc89b1005599e03780711ee2079c7c48f9f2ccb06fc109566386060bd47f286a51fa5597ea3c8fda916f19cc45b565b8f9a4f4245bc65d2cba597cb2d8a130baa211c9508a23116e4c82b2dc0e101a60844b2d566180ea01bc7ed84611fc53d8603a806f1ec1597e07080d30422596c4c64f619ece11847b0565d87425952a74c015000a53a2b2dd36b00ea11b4b2cc46323c14dae03a806f1f5a11847d2416382ca058c9b5547988c611a4920521d8ea21ffc22151a5827a14aa502c33328f122ae1088faa8cbb039407088ab243a173c2b18a05243e19748d2964780e223b40378f9ea34b009400c8157076e056a476d0cb0306449a32ec8ab243a281490f80e501c2173c2b1853b00ea01c439088ed0cba060c896913508ca282409e83a312b1197645580e101ca48742e7853b0ac62814390921f234a23b4386807500e6434486290d908ca282450985d9109221444ef86190cba209c3f9885f0a560fac3ad94e091db469490f806f1eae487c07180e100ea01cc038806f004e3e647d68fa51eda186408a83a311da0ee415c83df1f363e8417d821b03da0dc4948c26d0f0205ba4b9c973255a24428d2c02500320d740ad4a0581ca03842e685cf0ac6153c370921f25221c8438f9659261e01d40398029003210bcb2d91e923ba474c8d296470c32282450c96351409596e0378fa8acb30394069930f0a054a4637080e501a624f48e185030b3651d290ec0e101a60844455921d25221c842b1928b2cb201d48f591df08ca282c0b383a113194a4690f91c4a43b159c38093351156487c94580250032596490e9290acb301c489952918306435a945c06f1f55487e07080d30421450e038806f1efa0dc47f751039fc2450c0c19102a43b0e8c0ad521ba516487490d8613243d4a2e94892890c2a4a2a948c6190c424a42455c6731155595e5408846916f288c1e589de915f4fbc39a48ab9156595445788cf11c622dc1e5932127df4fbc44b565581c60384039807107be0e42455c8ab11c5594e1e593212ca30f94b27c7f3113122ae039806f07460e8445588b7115e0ccc1e586f70e6a224c44c87cb0fe60d2cb2583e4952b0ee454a564d8f960d32b25c23106360a8a85dd0bb0c3242fab24c3712399591e8e9846b23d15916199813d0bb2) (ReplayFast.packedGroup 6 0x8448e94911a1c2192e390864b0ad91f1690f91bc8c9729d403a80710e4215bc29785330ac251d438489108c3b3cb488787c522210d7e2df88450f09058e1b692da8007039406980290032192c001842f0a6a058c1af846308ca140c88c435f80de00a400c842f0a6a03940698f610a063d920b1c029003259ac001c61d000614d4012801902b60d7c0148433088216940b186091e671c84a0241638a6a259c0b1871f0ad5000e7e2806f0c963d44204844100e2000c29f8f53217a11943e290be80073f14220864b09aa18747a8840900e601c47aa846521b61c843e290bd21d607bc79990270962445c1f9829921ee024417a80f708ca0194001939500f24e4408d844b002209849db4f339ea210243e284931e6603c401d807321d6019487d90b69eb720047acc81108f93d56037849309aa01cc03880651eca3d4c7ac90f3095212d40f78f631e7e0fcc7ad8f670c3221bc400881108f615c42ba89231ea93d6e03780731eb2019435186b11ed23d6cad493912c3943ce04580911e7e12c47b14fc58c96118c7e2464b81c2034c03a864b22d143761a4836d074928f610b82648c97187401480190a6a192c217474d8e9a1c524b3c07500e2257636c86d30ac1192ea02871f02c518767a88409088201d4039806f005200643259399278e10bc21984a90c3a43f44b3895d2cf1259e03780752496169403991770b2615d451e866f054a08c4128852b12ce42e641687d306a118769cc93c70c9601bc22090b91eba01bc0148019085e12a47ee84b509263d4486e8fe3289e1ac430e8fb6a1bb0fcc03780711ee207bc0398fbf09aa038403280250c3221bc400881108f615c42ba8f8912ba069435981bb1fa65684b1650b9805200649e3842f2172058c39c856ea17311949cc802900324f1c21784b509261104039807100ca42e4872901d220a07bc01d80f1289e437487d90f2a78f14d490f90caa1e71ac4879539980ea01bc9cc85351eba43f42319100a73301bc9e393db22023f7c232939924b54f6e9e3806f08c659849cc8f5ca78f01bc03a90fd1fb649342369251273300a400c842f02c61c742b7464b80ea1c9429893c72732192c87e53c780de14c4392864b1eb94e6601480190a6210bc2cd8923095e168c259872b0882169403a8071004a118c2329101228249548bd925b02ba14fc2ba944f06c629249c6c6dd0dae1582001c0f705ea213c4018751000601f29b4c02500320ed41dc8154a55b086c9af51e3abbe4d2a8ecc2fb2731467e1559296911f223c98f515f85924e1287dc2f5042e0b2487d510781a60064b3d50fba6ee029421e87610f5e099a873c6f127564c427a8c02900321b94371843282c714d40b14a75804a006437386e502b529ce801849d1ea127b69e393d092d7470c23191be926f474423191d28c9700a400c8163085d11063258441116e29e44f690e714ea1954376870f10fa215487d846308be24dc2b7921f2d0d24de53c8655280a15bc3728533220e457c012801928ea19bc1ae8a7312d605542ee89370bfd441ea0290e0a1f7110445b8a7921ce29d432a86ed0e1e22143c58189119d439e325844113da19a487388b714f201d4039806f0c8e5014876856f0ada14cc8838ffd08b643ec80450ed9fc611747ec50e78cd2439a4f6c64b1f6a43b422089eca323487cb1d49ed80ea438c45b8a790cd229d4376870f10f64a844f6919114f524de11a83b9126d464639a83c513813ed603a8fb4a20f19548834f9390fa1f2c988464b9f26192a8b4c21121a1450e25a95af28e93e4e7e2846521b63f1422f8f931e5a1f127c9c4631f25441e32b8a75228629ca86fc70f0e8a21ea7e2c06f243e3d5a220c4411f8a22dc86f50ff88ba3fe287dc6e500e601bc0128019004e1aac353872d06ba05541dc82a32942097286fc5d9109621fc3c48189150b237c389934b0e2a1ba446c864f0cae58fa53fc5df0c11188e32a865714fd1876118807300de0a7a0b1c0250032056c0ab811d8dce4ab208dc2f500ca1dac9ea962b0e7e4d84311861d02360474132874502c621ec38788de88833f1487d8a8521be43fc883845f007e22dc2b785330dca50140398071004a00648af86a30d6251d490f835d23b2467c8d9912b02aa135c181821701ee075448881c520b60db48b3808b0881457e90f91d2a20f01d48839113a43e4772883c8b70ade14cc372856d0a7601d40398071004a006435186b128ea487c1ae91e3225a46848da81550606075448881c520ba0db48b482c9271a585a87fd0fb21be43fc22f829300ea487c8c950ff950a22dca0290ff243e464287fd0fb0526437a87ac30126d143c69f78730a1cf43b445b940521ce117c87050ed88d6119487650df950a437c873846b21db22dc03a961aa1d3487c8e850e780ea438e90f91e0a1bf117c23290df21c3487c8eb50df950a22dca024a85950a192c23290dba43e4362869c7cb06a1192e03a921f21a1191e32586d30c8d2a1687d8fc5116e434c86d864f2d0a19bc54285d31096202c2fe846ea1b701d486f50d39f8a117c79687c51f2542de14990e09f270384069821121a93cce14c90f69e5b00a400c86e50dc610cc79947c581ca034c28186a31f2601cc87391130c420c0c26b84930f8a3cb488647c580e6439c35890f501ee444c181849301c6009c25584ad28ea)))) (q (q (ReplayFast.packedGroup 6 0x3140218115003210c42f8808b08c601cc037921f1f324dac30282991f2e3e7410b82f5059208ec3d193710e7610ec1334399842e0bd453a90fb0ec205941cc465d814606b4ace464b8ae21722205c2990815187634c864689730a4c7cb42c1909a176a147c84d0fe103160628003026659b2062c027000601c403780c51ee2045425c8fdf0992598416081ef0a7e18747e9828f11361abc03780c5000601c47b8811509723f7c01384c908b63f6416081ef0a7e192c3be87770cba59840398fbf00ca227ca278fb7042e1cfc1f98fdd09623d2407a96631005227e03780711ee20454871489b80de031400180711ee2045425c8fdf004e116c7ec864b0efa1ddc32e966101c2034c0148019085e10c429186051f6e0124a1381428d5f192c3be8777018a01bc01384b91fbe116c7ec800300e23dc408a808b000259a47a484931f61187603780711ee201cc7df82f501f6226a160c0c500de009c25c8fdf08c201cc03882c1116e29e4357899307220ef430e46af916e29e403780711ee201cc7df83710c39192e062806f004e12e47ef8461000601c47b8811500e63efca6890bf058222dc53c861d911e29ea147c049051e3eda25cc0e501a6140c013806f00ea12e406290ed0cba1a8c92484d701a61ac47e980731f7e598c0018fd900963cac07080650926192c7a4808b0c3a03cc25594752cce083c42781ad0eba028a325c4b70c95197603780c51f3d192ea3a81d104251876013806f018a3f742678091092612e47ec83ef21da01c47b880731f7e3cac032809b1eb2130439596630d623f147e98f8901e6079c3b544b980de01c40628f7100e63cac01382e3092612a42598fdd099e0fcc7cf8f590efa12e40f38f892cca59e225cc0c500de000c0388f71004e045407280e102d614ec29f85cf1fc10b8e07280d30a05098607280d305c5031601380e501a601d42318465018a03c4130968324b6424c171c4b50a05098606280f701e2009c231845f04c248c49179085113e46ba130c6b1018a03c4013846301a601d400c96811e7642444b582610d5e1cb4171945284c300a400c84b921790316001803d00fa009c232846301ca034c03a87510fea0314b41925b0a06124c2549257099e0fcc23e40c58ea6417406282610006009c2318071228204543bb93a3007a038401480250032192c2178fb10a4642440a18441035a1872325c0e1004a124c2589091014606b40d7861d834645ea130c003004e118c0389141022a01cc90687530eee1d4401e80650052006492a809107e61cec30e91fb244e513c30285230a6210c40a181ad0c9612fa062d05d21b61d44407802700e601c406291370d461ac48a38fb5227503167a887530eee1d443bd8003007a009c07280d3022a140c25484b328ea19740b5816d018a032c0f382612cca45e2130c4930ea21fd43ff875300e601941f9847b08961cfc2b88261124645ca32ec003022a009c231803d0a7614fc32e856521c7148c0a181ad0425438629f88c4a1b701c40138463119e449c86d85a50cba4bcc54250db80061d443bd8027022a471485fc1ef0a7e05aa82ec02708be01cc9038463248a1d44407807500de1a8c3589249245e3ed626b862105f21a427d8c0d30052006405c842f035a42fa44fcf5101a60064a5a914282d307bc0b44027a43e009a3a1c56d0b421d0a206c40d08d211ac943440da4ee11b493c440b85161822013cfb5000601d48df8027236a102c206889f00ea0394069846d0a064772206c075081a227e14c91e0881701d4038912d022a01cc8d081332b4e00f403280290032417404580f1113e3ec43b080a309260a2c8c993fb042e1d4c39f87770816050c8e88523085d3ec603a905d01e204ccad38fb0913f01d40d69673004a03840d14027800601d48df8fb501c2009401381ad2cee000c7da8075237e009c0d681332b4e01cc8d093a70eb21f1c17a80f701a600649fe80b6881b11b423591dd096a4742013c07500e244b408a81332b4e01cc8d093a70ea21d4c3d28777274603dc01e81430a46009c8ee90db23a211ac207840d23c2028c82e829323261cec048889f095a476a86dc075005200642178493096a028c82e402780e601d48d080e30052006401384ef08d211b449b91e1289e10cc8c985f1042e08ec15d82bd057246b285fc523028542f6298842ea16f166c25f4fc5aa8a51d27d8c03d2899192e069801905b602da30ec08f04361cfa220c043035e050a0ebc6d90a71000e03a806f0882000c30e8fc503ae3ec4037864b243e3e8a325c64b00de11747e4d21f1f59192e07280d30a061694390864b1ec315bc2b68f5d8b3e1d0e288853883af3f1430e8003088201d4039807100de019400c8f2b1eba3f6c7df8f711fb2135487681ef0a7e0fbc35186b12cc649247e98621089620247b08f4903ae51d4883874305ba3f227e2c0030c3a487c7bdc07500de3da67d18fa908b63e927b3c07500de3d8c7fa8fff08ce40027b1c9111ffa116c8044f6181160bd407987729eab01d403987050c913d4e038806f1eea3cb622d8f7a9223118487f461d9e5a2444235861d0882169403a8f5321c601d490f864b21a13d4e30e91909e5b2444234861d00ea444a53ac2c90149244603a80030c3a43a23e2c5df0c0d1876232846308be000c22085a50f8a187407080d31222) (q (ReplayFast.packedGroup 6 0x5346a8495071ea94126045808d20a24124a6888db0c2619c482756318dfe1932b16d3d1069a0ccc6ad562b8e0a1932a29d4530e2558960a48036ac3b4d0438a52f18baa4bc4387561b8b623bc2a8dc59f084e546a87dc0f321f558661df9586ac23000c5115603800628724efc00313bd57e61e59586abdb07f41ef428f851e0faaa96c8372a59577e0c59502ab9300cc010815aa7e34fc43895327869a4c9c3e855af86560bbaad3c6f707961ccaad1c10d03bd08a6114947cab430f1498f930128f9567698394faab334f449a0931eab0310141fb8606aadb063c5d254578666515c9885545a62a1ccaa92c1fb024e0692a78c713222321f43e58827222153a69e68714a9cb1f3498854d58cca181aa68c6630bbe51eaa5ac6712359529ea92944e8f8b198c3e2547b8dfe190aa2ec13f027a2adaa29d0d310f9513e28495f6a89b147436f53058a1257dc9828524a7fb16e477c53db8a3a05d4aa153c7827e04f455153bda6224eee99f83eaa74f16acb295399a5423eda9b6c0fb0ed14dae1f593d90e214c4e98188468d9b1b3439652e981ce0842960c5db25e21c52955d50304524f2293cc3c51c3d29de2d883c514ed495e33286089f273e4c94e524b8766339a924c1f301d948be37594fea43f04f409f8aaea3b72c7c21f8b26a3a70f149da4959800625628d6c24d0c1946461268608a2ef0f4c9da5169827e42e247ec00311f942e685c852aa28f000c50451438cde182289dc1f3041d44962659384a2474f8439951138cde1832888d3330a4d441e37586f119a9441607c945ca1ff1bdc97447e780c21f9a87bc1e926d943ce0f493baa10f03e4b185055a10e4152876c08b2c3943ae03595a2a1d307bca7250e389ae5352870c1091119222e266888a948313bc52047a383e61e8a86fc10b2999110608b844094eb011453a491188ca244286ec1eb2c31436e2cd95f8a17b1b94b01508581ea51ea82ec30b2b3140be0fc85ce8b03142c2c04fdd81ea529a156c2fd05593f4e267887690e30bfc438486f80da21ba436c03b10d9234e26388d2913707fc44d49478b46251a7e4c7012bd93f160fa817a9f870c5cac04fb787964c827dac1032b5d3ec60fc94f090d303c4434458983fe16227d3c3b52b911fa634487e89f130c3c9554f7b80b209727b8c66908a53db67aa89c89ec7188439e4f55811a023ca814f5389da3d4618980ec9e9313a42a694ee9e8b1b6c324473da9d21cf279dc4ed151f08142e64a858436584253cc3bf21992906231840c8b1304bc2c44993842e0c04132404f81fa013a4b9c0512581259e289859082bf07fc0af49238dbe506c2f5c5eb006d247637593130e6123661fa92b491a70fc424a847a919f18b4b1148c1825e16349534419809a119c2fd8418913713942c585cc906b049c9de47a98bda121c33e47a38382082a3afc21d04ed098602d80b68237015496140c58bba194486f40278c425892001c11b004e01c4037921f0006117c7b64003818a487c038806f0236009c00182611ed9188e3ae87f508f9098690f807108c644c4232803d00e2039406980730a06487c249862304c2448c89a902f05320a4c07891250ebe4482311c071243e44aa1ccc7610f4e08ea160c0711ea6117c231915082370314013839908be118c232811b05824a04390862300050b0690f82c08e771b94370856e8583000c1cc8183004e119422f811b018a04cc07280d30582140c7ae856f0e42475a21dc59f0a710e6608d8003018a009c21d83988e3f06f405c443b8e3e10ec2b6471f80de1c8490f873b08ba3e8a21dc13301ca0384069843b0ade144429c85a10b3e082c2818f7a88770394069806f0dc21c8438f8563116e3d8c2d2850312ce3d5441a4399823603140138003058210ec2b788b7073216944b3443b82660384069806f004a006428885390b42167c2cc820b1146069405c966e873301bc39085631eaa230446c860711a6104c3298ffc85831e8c2b6411b8006009c062811b0876487c1cc87210581188e0c182c08ad71424292439981ca034c039806f00ca060c7cc8fa904c20a647a28f9d008656842818493073110ee08d80c5004e000c07280d300e601bc21d81830e7615ac3d4889b243e3e647d48619151e188c212850286b70d6c1d2489b830615ac3d4807500e6226c44fc5e70c91226e382856c8ad73d440148019086610bc44d88350bbe58d47aa871b0ad5226e38f856e906b01cc037873b106a186490f8f98906b290409e813912e51ea6039806f0ac622dc29f921f07423e644c8891d06e23e8239dc06f1f9110ee013843b0e76158c3d1d0e1116d1cee062843b0e36046c204802700ea01c4014801908662304b1a9639119e22dc2d285610a0a149441384b99092176a21dc11b0583233c54282c11109051641a87308237009c2318003022a0314037843b243e4dac7a28721053215bc7ce8523028a124c2588fa701220fcc25c802708c601bc0398f9901f603149b5872108c2132400181150092085c39d811b103607bc7e184fa828b01bc0398f9905ea034c0148019086202ec05c85f10c0a0aec0d68f970092085c11d87a30f524dc43bc826521ba051221dc003004e031407a804308c601cc037843b0926487c7cc936b05320a4c7ce8f970ebf0bd4ab646af8ebe29d21ccc399097110ee0148003004e) (ReplayFast.packedGroup 6 0x101410f97caafeb5f9c6a8544d8e0a5132bf9c095006d5fc67c491508c175ee430557ef83ee5e8410852218e4e078a8f8d055244241ec16491f0afdb034406d96eeaf9b0264be657eb87960f1461e57e9878a0ebabf3d78d2c015f9626f85ceafc70efc66a51518c8e45449695755833e5d52b00c5192c015bde8a896f6afc350fc2c957df860e0c3433f57dd8bc2495c34c97dbab1e19fabecc30705715c6606a9718afaf07ec0bd57d5a45a422c16491f8afa701843035085808e4212be8c1fb024e05e2be7c1fd254d5f361fb80368c1727d42f09799003e00d430557cb81d60ae2be4c11502d55f1e2f0867f0d061a6c202c40509215f162d5891c8807100c24857c3872e0e4c100817a938317844e057c18f9a0d2abdfc7dd10e615cc1d7419b833607740fa8130af7b389c1df8dc4af770f141f357b98bc227d4341821f2f315ede19e9600a7174e2c1c857b59ad616ac6b657b392d63e7abd8d4b32c461ae2bd7d689281a54f2bd6c19d0b215eae35e978f0d6d5e1e383978d0dbd5dc6bb89786af530f146a757a787ea0d02bd2c3972f4704ac36f57a181ae03541ef579f88c211b47ed579d8a8e153c96a579b8e125132b7fc19f2dfd5e66341869d05715e5e30486db0bc617941b49795828e00da1a0c33f068200dabc6c3432f19512e02d944aaf270df436f57918a325d8a4e0c9c10cfd5e3e2708502af1b0d1401b578b89be140a952c6eb25495e2639887370de6388c1e28e78828b1bac0a25767aece5bb2bc3cdd707a635cabc2c4f30bb55e0e1e2873527c20ec253dc15106d5296e53d8a6d0b4e296abc0c7090a3a0d1436f4f1f8e663c7c398577f8b4a247278fd5a7078a35642d58d569e271cdcacd8f130b563c7abbec0b52bcd448e1e29123076135561e283cb1aa95dee1e283acaef30efc58b4b5996b22d942dc8b5aaeef2dacbbac5a716c55dce6e583d31acd5dc61e583c51abd5dbe0bb9542aedb1f6444a41258246049436f532b827a4caabb5c0d901d20842bb4c1f707bd5d9e0fc81dcaecb168c26057638b3a163abb0d3c9078a08a2bafc33506663562babc21103b127062f09757232126d64e085b113695d76832931eaeb75c14ab0859d09215d6698a8730aeaf0ee412686a505cd43ce10d90f2ae2316acb8857558a421642ba9ccc507a6335a8a8c7050c8945368a88f7508c64532ba8c231053d5d3e1fa8454ae9b0a9c51582a0ae97593c399574987965d1eb1a95a6ae8b1a1468757438d0a32522f5c7050dbe17a42f553d3883e14e22a1c6f502ce3edc9e98542ae830904127803690bb0ccc37b885cae7f4f7427b573dad1235ca9cfc0fb273d5cee37b86fd1df55ce6aea85288d971bf419986caae6f10542098e82ae6b36ac1e58f0aae670ccc09e834cae63299c39a457b8d8215eab2bd6570ba920662d58818ae5f3edcb96d3152d112d662d585b116b15b9e2d596e6ae571e34428572987ce5c9e99f834cae4b1f2c3c3572389ca1722b6ec5a70ba94fae28585a72dba4faab90c13d21715c7e19995daae3b04f4aeb571b81b2173a952d2a50e255c660748502adb704ac0be5293adb64a4ab48c84911265a42a96d52d0af15c5e28d86de84b7053412d8368ae2b0e8c39157138e461c042b35711881e13cc98cd3190ad55a4637a85b12d215c3e02d81e0a5f3142c2d392f8ae1b16942b0570b8b3a5582b84c4090ad55c1e3798e9cad3304f4b4c57058b465582b81c5a50ba55c0609e8904802f14342878016a5e74bcc38956ff83ba078407f80baadfb007c01a842eadf7015415147b98dc6177c3dc56f98cde094c30648bd800622f2b7bc4510c8d5bd637586f10dda370ab79c0d101b60844a5856f1812a024c0f056ef8422077ab76c1dd03c203fc10856eb8dd65742999d3330af55ba638382750bbe199432256e78b62395ab28d6510e655b9632486452dc713ac22856e1831615fab6fc7ed07d55b7641c883125f15b6e4188838940b08d4502561dac3a0d42b6cc4252cc1586e2d5961aadaf0f2c9e556d5826e5392b69c057020202dab68c4f30ba53bde2dc8ef6ad9f4f5c38956cd87ee5b2e02f8430ad9317941218608a9ab177ca6a56c79c8e027c63a56c58dd61bb476a56c38e0a1b7ab60c6c329d15afe2cc85132d7b018402e8538acef1ce4b3b474b8e961c42b5dd2f3263d5ae611a96b787962812b5ac31b07d54d3e2d1934ead6704f429356918e625a442e956b188261492b57c06108655ab609e94f0ad573144654816715a15aa609c8aeaad4f1a3435c55d7abae14aab52c5b10e615a8e19986fb0e895a866a186531a8d54a63068609085254a2b4fce4f0d0e31a29f9d3f30d795a762ef95fca79b4f3494e569b865e03b2b4ac7392d295a66aeb9338ad2f20b43c68188a8570cbca1556958e0619ccb49c3a10e455a46277868d0d695a3e18d84ef2d1b1a3435d568b846a5a26199834aac27100cb0956858e465a0e13f86b6ad030c6cb3dc4ef0d7959de33986b48c1710bc305566f80b202e2b31c3332cc559ae18d82e6ac0b1944b025669827e53c6aff94f0a9cb0f2ca725667820602e2b32ccf50d0a33aab31c2310695101620283f72cc319bc30352578bbe495ab1fd3330a5151ee333947aac770cac35e532b8b624caab1cc7050c8558d6a1288989427000c50953cd86664f32a83c3190d75))) (q (ReplayFast.packedGroup 6 0x300c3e587ed2f762f6a601c34906761bdc1b6834d243e2fdc5ed83a52f5e1f54a9e856318055ebe3f597baaa7b0e8c5578ba302ce54f234bc4d90d2d5b3e9fc829eabc331b46338c8f891253ca616c11f02f92e2607b942f01011016af08c2d2d9e324c63b8657191e10145c48c950dd62b0cc1b8c56aea3131c27c56eb80c20972b67d6eb19125b3caf08c2d07422b0c6218c67066632541e59729027a158c64356eb991a5b3cb7583a118855bae56181672bc230b41998c67192a0f2c44e56cfabc230b43278c950e721c8c3818701188632241998ac3191a059c44e83d318ad5786af08c930e72193caf08c93295e323c1d187230dfe32443298c76a95f0e8c12896cf06c61c9ca578608ad9f1b6c304566d827214aaaf0d5e12cda3242af0c64f2bc2323c32b8c76ad2f179c36f566d8caa31dab23c1512ac956e6adc8734a99320b441387f3109251a61f596810bb5501eb4b852aa6f71394248535b8c0e5e64254860aa5ff179c32252fd891e163a945c66f2a0944ce3279504a1af03ec265935a95330184be64a598dee5eba504c6f725fe4c824ecc1f3012a04349bd49d183a653224dac0fb09f1267e0339406932318cc2e54983899e0fcc221497d857208b433e497783de51a24b3c1092f15258e2f0867e92a361bc3f6494b8b32259a471c6e52989232e07b8080918b16942ea48a3877a613a072d87301c91f9616285f38be64ffa072d8651426000c072985f116d03963f280e51426228c54c40e5918a1f9407280e10b9e284c4658a5901c2034c03882112516435c46fc1832265232e50988b713220e84b3648c5942661840998a13116e2a644bb89d127a21f2495093cb078a27ea451c9770666059c44e83d313a1227637a92ff27951f9650988df118a22da1ebc3352dd5084e97e81b280cb019410988b72c05084e0328a132c061c04c30406593be5b3c50980650426232c2d588e284275b3c03282130dd2252c38988870fe61c34039806f07d60c6c1d2966d02665d44a2942138e122922032c94b0e1a009400c80650b3216740ae821307ae591c1d287090ad10f5e00188a32cd22822032d6cf12961ba45098713110a21342ed86d50b4a16440c586e90e26221c3f983e707d60bdc0f884cb01f6019443e87dd113a033c3f287cb07ae57e41df89d887af0f5c4c1899e87af0bdc0f8870912a20f5c9e4940b2a0525461e289b492975b3c509896312964a7444387f307ce0efc4a849638e1225f44b14983878a260ac3ac0fb07d55b3e37496cf14254e2626b8217271161ce386856cb0e311d433e586f8fba619ac36c70d0ad161ae09f9310913b3d5444e5869866660d2c33c335075d61960018a0a92fb16c44be586383164f1252dc45f250129265098a5b0b6216ac52458618006617a462c8e30b622312c2fca0b0b62288a52cca990b6229624c8c9910b62267a9ebd3d72695617609f852ab0b7482429f920eb0b3060c7d6585780e601c436d86d3072d1d1619a8744b0ab16643965573aae60202c29c6ff113d614619d83bf06e5613e03a807300e21c1cc08984d8db60e6ac25c7270d520bbac24c20507c51d1e10b87471325421e2649086aecb02d4bb2425b876e096a53ac0f314e95d562ce9754a1f701b487d54bd83d252f22dbc0690b6d4e263109389004d5b7e234804100fd24ae046892aa7774eec9e855b3859a56ccb6f5847865609241544a1b876a286ac22c13f27a1610e1da872cb083017c217583f821a4f02c1ed34930774bf49e85839aa1e1c42c1bc335306b04dcae855078616541ac19c50902724c2e293930b269160c61869594ae4f5c9cbdd55e18bbe5782c17c5ab264160b633f8f890c99603e337980f076e4af412886090db650141b457ed812a024cbf6580f880a10a42d1866f2d9215bc21297630c1a181c11886d90db61b4c29c8149305600dc03880e101c60f7cc11980eb057024c04c84c0b053025404c8594b04f557ca5984bab04b05d41cb5823872a09e41cd579baf1a5e6ababc0950126034406d9756b0431b5436b8130adf31094303442988525be2202c66f080a606e1269504af8f1c1c13a96e4aec7178c2118606adff1674bb14fb5878a3362239c473030644d2202d81b2c225f1c33796c9080a1c9c35b86bd2f561784bcc8fb505c6043430392b72f9a14d40cf81d8880b606cb798404ac2310acb7c44058b4219bc2f086070c12108c2158231048610142899611006e14d4b7f581f84fe0e6ac0ec6db0da60e52be3c327065e606c2d0866f0bc2181c304842b2b6a08c412184052f72144c246981d2c2325644ef80032c225f1c4d4581d91e21684be680ed0a6a5d540cf81f903b1606e337860ab0330e5c1ca827107bd18f631e86deb02f0f14576460b8bc2554c3055815840a0f7abb1d7630b2a53640ff80ecb027136c28158118e0e1922c07c9592c06000c9e6898cb01b144c28b92a6a5d3035c974580b83e64a9ac04c05f02b55ef6bde8e7cb00f0f2c66158058a36101ac01d7190b995c5e3849716afe7346c2b58d2e828f0edc0f181df028e5fcaaa2c3c52a8a4f22befc69d2fbe1aea476c8ed1f3d60066a486551a155ffe2b58c6caffb0af41f257fb8846145429c57f98d3219fabfbc6c30e695f2e15e947caf8f0f14bb091d327920aac0c587c90cfe1644950868d0b4a1cda202d7b92f8e) (q (ReplayFast.packedGroup 6 0x22fa46fc0990306237c897912d0aea3d2a7a1c3cb2b8523de00d802b02aa0264049809511ee265c9bf80dd012600b480990cb01e200ec1d094eb0c1e186413b90c491ef006c015815511ee037406d8f6b07b23d0a7b5c09707423d1c87783a921f13d2e2328a109e873d0c04b90c69e8f037406d83de9e8b036c0688097012a06b409b82092182431c7a1c3a921993d062328996949b1854c7a408980ce02640498089012e0254900917520da485c89c921523de0864078803b023211941f99572946b037c06d88f10ac617224ccc3b92961265eb3990d0813b578c04e493d8e721ada40bc5470acd2056049809723e120060b385b92291185e04980972b99027630b809c8c931b5c7a246178036034496143ab857a406a156d0150bf6408211cd9031525027611c809d055a5a5454942ad8472265c30b86130c220ab4b4a8a9b13aa037406d8099005e006c04b809507be27fc1e28fcb1fd63e2cacd83ab1126082c43986d90aee29a44788c8f148a10d451a84151fcd0ab6b4a8a88847302744cb82390c320ab404c80970d010ab654b89990dee1a344fb98f5139908e606e802d04ee036c04b80951f7a3e0c1f18fc10752269c4c383cb13b9082e04c80970d05027606e80db013a082c38383e28417179c3278649013a037406d827507c5065e29a8432813b265c036809901260224017801b012e025411c90552b763d2c105911f10023dac7a08f6f1efa3de42ba84d507e6027423d8493093a10c47ba409d85fa15d41d48817102a1ecc3de87950ee643740cb809d00220ab2105d0552b763d2c06f802f01b6034404c80930036025c04a88ab11e224f41058f471f9a50fc2cd8503086a50a47e7420b8752025404c88ab01be036c068943f0b3a082c7c0493d915623c406f802f01b6034404c801b012a50fc2cd8503086a24444d548ab81be036c2e648018c9e415449e95bb1e96200406d80d1115520060f6860f013200bc00d8097012a135429f8f431f1e3f341d482fd1002112c1f78ff7086623c42b18a4c9003026404b8fcd01263d3c26a806d011220049c8939b272a4f940798fbb05163f527a1c60f0126025443788010f223e147b98f430752046486e4f8590de201442092dd0a7e13540f68097012a3e1408c85752c2e3f441e985c09ee7183c437939109aa07b40368089012a0bf49c7939501e603d47c38f9104fe1aac3234f4b8c1e026404a8feb1f163d2c7b9938f1fdd3d2e04c8feb01263d2c06f802f01b6034400d8095287e17342cd88f10a0610d47f6942992221264503538f8a7e15d4ad6493d8dfe193c49e50558dfe193c1d094288473183c4cb80df01ba036c0688099012e193c54d82390e0e275413a981113fe1b6c1e2839b1fd63f2c7e09607099e0fcc8ec853b271d08e6c838a9b0c1e265c4cd89ff079608e41d24fb986560ba211cc0991fd60fcc26780971f96024c7a5899b069256ec4708f7302ce112c40088070f4a4d848ec8fc104f209fc7dc9055008a086411c59079536193cc8387072851641e4cd89ff07963f5aa14c2750c921b6c1c94fd1812e02547c28f6f1fa221bca1490dc932f036c0688996b20b2a24c81c653143d640628c8596a883510449e58ffaabe52cc25f58fd806a00cc1a358fb84ea0cac33482a327f20bbc39395e483af167c21281d72a6d63e62f282452a6d63de1da824905cd63d61e2974bae965eea09ac339026a0d32c79c6f502ce0f2c1f2989b0fdd63c61e289512f7563be0828a2ab1db1694a9758eb95a62bd409f8a9eb1d304540f7816ab1cf331c09f8bb0b1cb162c964416d822a05b29d5c6f127565a2299dd33b1305638e3428b48a71f4e3c22558e185ea099a3fbc7ff0fed637e25a917eb1bb4e8c05158db83da5f22c6cc10b05dd5b7e07c96deb1af126488258d58de260e2c69c6851d112ff65fe813d175163463428d8eb19f0f2c5045777b0621ad25accb592eee2dcac66c7070735632e2f3867e93970e7c4e558c9a42245141b8923eb18f0efc94b83e52cd70aacb3558c581520bbaa62c6e507725312c61c54d25a563063728393072e0804bd290bd02f562fea7998bd82be163aa37c01f28dd4fee07b93fab1770414105579baf3600dac18c4ed30615a4e3819692b1730e9415058b78a32100ac5ac337069962ce2898c8eb0ab1b94c2a58b18b564032c57c3d306760eb2bfcc5e72ff16266c4c9056b15b0b2407992e6b157168429c54ad873a52b2c54c69929bd629e04b8313307d629691c86192409628e73d8dd507a635c27b1c4d71ec562860788080b13f137422b589da52e0efc9e7457b8b564a84981857b0e61626e3ec883106ea15163648544a2cf593caf9505ba2ce06bc82d5899835e458a8b8c1af22e1625e1e995c2a19343248618399808a0b241cc8a74b12b0b94a255893823205aac48c1190329623ead882b8b11b1394b10510987f610c27afcf5f22121194885588b807601fac41c01d3105622619d83aeb10f080c0bf5041811e023482058858c065baa18ec219057a0c72c41c0330861620608386bcb0ff00d40198347283561f608294cc98072edc5d18c1718062f22c3dc5df0cc618220eed6ed03ea0772bebc1272fad61e60828210b0ef05fc0be80d5003a4b0ac32c4e307fa1162c30c6152c4e1ed442f865ab09f53e422297af801e54f600a935e9807) (ReplayFast.packedGroup 6 0x12bc24486750b0e1fa42b1853511ca0354101820506a61c8c374870311da2ce459e8b31166a2c1457883d306762274b48923f247214f4308887286a714d4ab0831b0dc21c6c36f83532d2a0a2c19595052b6a07644bd89752ca635fc3438c4092f738e45f58d851a162cf409b93bc92eb38a43428e3292e31ce435e85310b36159c21688d78e0254141458722881b1ce446b86bc85c71ce435e840d05c6235e083811a85c700a439c86b50d364fcc35e86992ad20b8c206802f2b2a235c4b2c46508c23ea24a7c3c51ab924ce39c969291d31a6c9f980292d35235e01487390d6a1a6c9f986bd0d3255a4171840d005e565446b84631f59235e01487390d6a1a6c9f986bd081a00bcaca91e8881b1ce435a86992ad20b8c2068911118e4a0422f9008918f118c22d8ffc881b1ce435e86b50d3255a41718297081a496c22d9246881b1174230924485c70b8c01487390d6a1a6c9f986bd118e4004206802f11ae5a6a472c5630b9d00be00d802f2bc628d421948d785c607e48f048c785c61ce435e829724a10b8e39c86bd05c6041c961829700aa4904233924c85c700a439c86b50d364fcc35e80232b2a0b8c7d248638cf212fa3f4c4890cea1a2eaa9842c895f1654a1e852d0acd0b8e01487390d6a1a6c9f986bd0046565423691dc858312bc2c1988c805301d40148019142622dc3f486ff0e020194345985f05c652bc2188f67081a218c29f82c090c7295451384f314a6104432992808fd322dc2d28a1300ea01c40018a2330be16ac2b0851914191a2e45b85a50daa1c04a978a48858f1444b61408982a202220a3c7f327c502261db85a12de100b628481390a4d008e46b88ff0112006c7a08093005a008c01788d7028e168c3f440898d16022404b82c72bc6218a163cf41058e233447288e9118e24cc1ce93369267026404b80950e56165436c8682918f233406e80db07b2571446389dd119a037406d83d92b965712490d29d26024a5a474c8ff11d12396af180972ff22482163c2c711ca235a490c08913e619444fb48ff8126025cae348e58126025cae387e891af578c3458089012e218e46b8970858f1a2c044870d058e2394431897091cb1a2c044809711af1944bfc897491871c342b742c781121c341638a110cae218c53242c79e82024c04b8095118623fc4d5818f22c240f416395c71265230e044870d012e195432b88632ff22a0a431c90f0add1a2e46b88c3026e006c0158349035a05547a088e5145a024c8659013058e127c431868b0ece21a40c48f570f0e0a4414b87cb316a4322431ca2d0126404c16380890ca217e443190c304f2431246bc089012e578c46b48e58132024c04a937f22d5230eaf188c306923d04049809511ca07642d089990a6a60ac3f448e5812e5fe447248d791ae5fe432888dc9187578c1a48f410126025400d802b02b607644618089012e5fe449086eb29e2514c2fc8a3e9243022454b86511519243e2cf8425305523c604980972925205600d802d10291fa64b087e90809239604489150ca2243a46fd1671f6d23364788023012600bc015801b005a055c0ad859d028d2056195825c9003026404984be8c93037c06d8099012a5f8211cc7250e4e5fb2044c0972ff2022204ec32b0d6d0226044802f003600b401592d6811308e4044839d067a286cb4a90388113523c11c80dd01b600b413b83d9011227544d389cd0746277446398a4811308e4044864913fd0226a4780dd005a09dc11c95bb013a036c1ec88010c92266c1df86fb102a02245268a9a902b08e412899048c93193c32448018472523c3278a930c930e8ca2046178dae1b6c3214239902a0274400897b00ee024c04b864f119a0cacae9861705d20ee454482391236275406e80db0e0e09d432482a707be608c9678f4511c12336af1809d100222ce52889428cbf00ec32f98a110be1d6a40ac09d100220541959038902b0274400864f11661c9c35e872b12f6266c4ff80dd01b60264049802b0036025c04a89d507b20efc40a82e9077208c448d93b5031e29a44788593148a05747d8813f219920561df80990036025c4a19463102922ce04e880113fe266c06e80db003600b4ae9894313aa0f641df88152bc60972455c18321f1200646680db00565a540bc88b301ba034400d809507b220040aa82091156237c463911d2b8a060c45348df803600ac0aa898113ba23947a2892091570254860480181ba036cb4a83d9119a00ac0bc88b30126006c04a8f4103b204cc0ad88f11156158c40089dd1346297c47283bf02ce4472466c02b2d2a22cc049801b012a23347a081d90266262c0ad48cd9176255c06d80d10056006c04a8155041223ec09b90c0918f0f141e589869167193c06e80db012600ac00d809511be3d04a5881d90e4e04cc0ad969307b223c44558563131620044d1898111ca297c4ee833b077e4f4437e81672b79200645980db005605e445a8987137226f41e588009167036c0158179129e22b446688b3118e4f442dc93990f91253e4b28f4b129d25961e28f4b12d220044b2498b92ae22ec4c589a714060cd49e8940d0dee0f4c1ba856302ce27a27a5c3352e4d3d0606d80d1042123de32784650819237e06d80d10412006c015815501be037406d80d111ee230c46f85632c0d237e4788093012a28d446f88a71e82))))) (q (q (q (ReplayFast.packedGroup 6 0x45748299121232a463c07984cf10e90b96172898b059617e463f42e592fa0b9432985fb0e92261e82d90ce92fb25f42e9884b0bf21e244808189133125f64ea974919a2312c11a8db292cf465c86c91b70bea418c8f091a721f6639a42ec02f0e72051c40586b7102e0a8a41cc103096e5e2a405c02f00521ce4370872d0d56043cbc584ab0cfa1a042f7832b2fb117d689a9649234d11ce4be8680838b1ce4b498473005e12bc014828f09de16942b3854d0bea071434c85e72c7117d66ce8b571a463b945ff83330ba604dcb2141c58e72071441c4473805e1ce40a39714851f137cb859705300507162e98847254211cc6b39773264100a6257802f09de169439c828f13465a542b385510a9a266c2fa8029038a20e440584731c9d20e672688df1b2d202e2398e511016194c715480b9ace1bdc2ec91e1234e211c3108a8088e71764423885125421fcc7db83eb1b360c6c37995470d6d071674a8d9d1caa3bb47758ee50ca6176489a91a710a20dc4a1240298bea268c39c8987005e12bc39185670a9a266c2a883a32d2a0a3c0e284ef0b4a00a423945f58e72261c01784af0e4654142f096c9049a0a2c9ad86b688e70b942fa88390ba6212442587cb101621745758d0b1a92104c329847290bb04f4a2e8b0107725a2c568483996e604f469f45f58bea21242e98f211d66194c86c45f58f96209c293852b0d92104c1a68d0a85cb3c745bc8dbf2c8a3512014c9a30e72261c01784af0e46159c2a6899b0a8e0e8cb4a828f038a1cac27785a500520b943b7810912ce0a5c9fc8291294260ac24986b721b61304966868d08ea226c33c81d905d217d441c890110ba5d246d6485d8a124ca42bc483990ba14242bc952d107220ec41488970ad6569c2098d7c90bb076442e8ba11e86333a42ec68718922e2c09f94e48beb26e44f985f52bc208d467845f58a1215e441c88290ad6104c2fa8d6310ba33a24cdc6990bce58c2172c739130e00bc25787230ace0e8cb4a872b09be13bc2d2802905ca0c6c087828b06560c9c4d395050b8a262c4cd89d50ba6212441389e913e735bc7328cf52e3e2c924f4c68708265ffa4eacc6f0d0e39aa4cdd6530c22266a172c739130e00bc25787230ace15341d1969513460a3c0e285a50dc21adc151868d0d3a6124bce82e4937b26f45d18ae31a06334409c83cb1ebd26f690f83512bfe5d624dcc9b9164633cc5ed8e31027242e42048413294239aa4dcc5d31092211c3e592a10e621b0c379834b19ed0b96118872b09de26f40c589d507720b944f489b91ada3744c4b8bda93d327a444b884d13e6570c2e98c0293e7174c4e649d58e560eec0ec989529423dea4dec9bd13aa174c42392a113d31cdcad38731078a1bcc6ae49d5939a1cdc44987dd13aa4f14c338cd093ab2c3c6f18ce1027a3d7a4e6c3c5079635624dec9b91ada33cc8bb8dd09373174c42392a10e6e1cc437998a293571bccc7a49a78b9a192407649a38e72261c3919683102f12bc34e8699102e1b84113969504ed0a3e08681f90421071639c9693005e1ce44c3872321c20d7425786e1038a017cc04987f024a178421941c5a9421ce44c38723095e0d740ac81d5038a0ee401785670a8e04cc39584df0dc2268c00f801d00ba0d1c14786de9347528439c89870e4612bc1ae815903aa07141dc802f0ace151c099872b09be1b840ad8031024a0974147c5e7051e1734a1f8c8f0cea4d34281428f89de1694073971904ee124c26082a308ea0c6c4c5828f13460f6c7358e4d19e639c46b68c6f1ba2104c11a83d323f9268e4d18f1d1b72386c65b8d3f077e28124d1d653133736cc3438c4a9333174c42487cb104e149c3648509069a2b82147c999051e17624ccc5d310921f2c4cc962d19e9266634395e118d2529c63a498b93161844719868718c9262e7598e312ca635f24c3c147005d25ee5588685154d25d65798689157525c61e597a891cb367470083bf1ca91fa67058da9077e3982257c02f09be158c47285c72e3207fcc5942e38d3a1ada0a3c7010daa137c96885cf2e3207fc647402f805e528417187390d6a1a6434685a5028e171c97a84af11d21cc444b884d0fd123a637a97068fd3175474186851d5914f6343868518ed12be74586851d71051e01794a105c61ce435a86990d1a1af418d85a50ac61fa40a387390d7a12bc759831b0c2238e2257c7390d6a1a6434684af0a7a2cd47578ea30de614243988893104e20dc2938579027211d44748be48a7b1ce435a86990d1a14f435e48e9a9ea5c1229ec31b14ce1cc437986111c6912be748853d1d19051e0a38e911d1a14f474a4147828e12bc4748e8b082a3ae2474c8e91d4a3a1475a86f30e62224c44b8837109a2a44a2748e9882a3a1c29ec6f32cad12beb9b8eac828f12bc29e81470e611fa601794a105c64bd43f48a170d0a281a3f4c5c50e721af447486b48c230a3c2ea4353b09a1b8436f83432f3100be39c86b50d364fcc35e8029005e0d4c0ff969a86a71ce435a86bd08120b8c34c868d063616941a985c70ac6051c29e8731112e12bc42685d51d19051e0a3853d9d663a54755856b104e28ba0a3c6f31d223a9c2b5882d1c6a051c6f344af912e213444988270ad61754751440d948615aa1a9c40d00521ce435a869b27e61af4017959505c61a64ab485a512e2) (ReplayFast.packedGroup 6 0x3ab41568f6f011a2aec8084f6f9e7e407c18281e5203a404c13f828704f207e480d902b202a40a407b803f09b21cbcb0a899f10861194235846d0d2a408c81090270c1e4aea7b5c0f720353d7e7ab901a94bf297c8154f5784fe4072756c1f720252e2e03a802301da55dc17883150616406480b901b04363d5c13387b510c25202598c0f9133d29362758458830308040c0485f821650e232dc4c707e211f232cc2810512406c32d902a875701bc156c285203901be526902b020a405c32c944700de408c7af92c5145640640108039202a0ab410d83aa80df3ab481494472042196480b8a4d2056008c082806f0c3211741f784d5088a201c9c89361103e476480c831310be403c0fa9439307e139c81390251662406c07d854690bf405c526902b0c32511c810845d07de3ab481484d5088a201c9b091d92032201496e865910be0dc480e901f05220a5c0fb90151716406a42fc269002225da1d5d6230c1e47643d687a5203a08ec14b83aa8cb3511c8169021149a40ac80b8615020a63bc80a82ad1ed6589c22e84670f6a408c813885f09ba1964281870d1ec13dae80a82ad30c13d9e2a6902e9ebf13ac082806f012e57ec189901f01da50e418081f3201e40441b88f5f0f064d8451e880e9ebf585c29d92c500425b8a5c5c313012e041403798a7204e2e2c0764f578046186430a902328aa40b2136c1ed00d20dc45619395276e1ebc008826c9587002c006929090cb03ec17883150622405c80c8865202a47649728ac29e8b0bc4184830b202e407c10d83711e8709b43c096169e8315348144f3b82525e8a789c10b202518be3ff8aa725524a54811860f0c5e1124232902a9d6b407413c9014901f203c80a469f811e0bf49ca40c38186032c26484c7099613348119025205240b404c986530621a7c80d4eafa83655c2756c1f930f13a9e2308a4d20552e2e10b82f501f613b42739029204a404c04884c900da2b2c5c5880727224d849ca826503de07ac1b6900f29b640425c5c3f31716111430c902a9d230414ac28f3f159638ae01f8b3898ef2924310880726c2589a601c29b20352e2e1f984cf130611145c5902d0c420a2480b4b8b8a762e2c63b900f03ea300a63bc53b020a14fc814944728864b242b385a12a95300e082817b2fae05fcb03801d20220db4186831906260c5c95c901b203e406480b902701f6086c9b14b8b8a7603a427690290a7e403c0bd801d25892ce607c808096630a5c80e4af381f613f2565c46308b63cfca23902095870af418f4383870640723dfc2ff055e1efc3484abb83e6404a553c37f20392a6e9699022952f01ac3b9935f0f6600542404a93811e4ab2432ca8d10c92a4600a8026951b03ec18184631ec52a0e351902a95030bd4035935f270a085410d82bb25ee4062432cf3f101f0a4480e469f8c1e07e427480750c7e18b480b902b05ea008c34f943301da409c0828f3f08da203c42dd8c32049203e04884c7283d1f0e0f287c3203e07a40f69011201e162c0d547c383ca0f7a32dc2f90c26132443282f901f61f0c18f861308c2216c343865a8f870be440787c294cb406c17c80fb08c63d8c80b8a6514d309e480e4a65a0362994815846305f203ec80a803f01021d44407c80f21c5299617c80fb08c63d8c80b8a5f850e407252ac1e52026076c093817f202207ac529c551205129460139022949b0a7480e4a498c420fbc26b844a948b54d4c334a43877202a40f14a3f865e1af408482a8907318fc275955f1072114a51ac6851a2d28be39986eb1e25285e50b8acb0d122d1a516c6872e85289e6a28eeb29e23c9a50bc6870d0a2b0a508c32b31ed281e93c8e7493ef27544fb868714052816c518e25077e370a501cdbf1cee0efc71049f78d0e27ce4f98d6f07a6374a4f9c3cb078a356a4a7d8a30796253a2a9c5530a921b7a4eac9bd187e314c1e98c74937b5fac62883bf18c526e6017977916551d7e3af82a8805f00bc58049a3aee25ef24cdd29d1b7d26666b683d31ba1262e3428c9292fb21745ab49678abe1b7a499c59d2f5920e62008682902f168c25d4815b132432a405d589221d1d263a49117093a409a3a4c4a3092a40922fac0f12b7d151e24a9750895f20541764355a7ba13e21a9c2fd0ed10b9637f828f8d324bfa0e2c0130885051e5598bfb027a2e9a017d81715dd00a63708739005e00a40a384af0e5a159c172979d1072202c35b88170d321a340e2828f1f6215342a885470e4613bc2d2835305d619dc36f969307b60a441aa8231068e63f400e824d086617d21a9c739005e051c39183a3005e1b8401481470e7212bc2b3855110161adc40b82e50d3a0d4c499979d04621a6434681c5051e3ec42a6872309de169414889672dd617d60ac897d120221743a4841331ce17dc2fa497da1b2433486790c521a242d47ab846b06e218646c049678e7200bc37082e5095e159c40586b72f3a17849ad485da8ba5aa45d54749937226f42e994c9108e149495086c10e610d4e39c82052d260f82172c02f0e72051c40586b7102e0b9408482a285cb00bc26f86e100521ce4396978b0b3617340ff81e5028e202c35b8817095e159c2a385511e7620e417784ab06a612cc24995050d321a340e2828f1f62153429d872309de169442e8077258643841d1803912ce0b948c591892326)) (q (ReplayFast.packedGroup 6 0x404a1c0c163203e11fc80e838114a911fe26282ad202e01ac0939011011a0c0400e93d5272a1dcc9b093910f66157c816847f09c6136c81190270c422a4406c886b25863cfa23fc1272022023418084c5055a405c03587730f66157c812902d098a0234180806b0ee61ecc9ea884313ea11fc2ba902909d2408c310869088ff1314019801d090211fc1f88493086240822afc4c509d613b42739023205217448124163855a405c03581272022023418081e902c615642af84c509d613b42738773204640a481287b30ba315d443b455f82c61564093901103d20ab480b808d025604a4180806f1e5e157c307863520461a5c80c85d10cf240a481284d50aea2a5a34bc3010436530a2e8c6770dbe1c142e7455f82c615640939011055a405c095812900663ec42af8fbd2049157e01981630abe3e2c8118559024e4044046830103d20ab480b806b025204ac7d887730f660fcc035806f1e5e12042b885d10dbe19dc7dd45d18aba17422afc1630ab2049c808808d060207a4156901700d600cc094812b1f621dcc3d986970f2a044c79790291f8240942ba90dd0752406433b86df09020fcc811855f14993f068088fbd80d619e47ddd0f320313ec67978fb1205213542689023204a259e526867512cd3ec60378f2f1f16408c7d884cf20493ec633a86df0aba173a7c5c55b14991a5e0b18559024e40440f482ad202e01ac046812b02520c040198f2f019e1a5c8148f8b0992131c81190250ab618d4c324f8b82c6049c80881e9011a0c04156901700d61564067802b004a01bc26288679f1e03b234bcf2f09aa408c31a96228ab30094015806f01de3e1c07684e1204d058e093901103d20ab480b830102260094015806f205a058c0778f8701da409c26e84df204640a4310872f0ab2219c34b45599f0e409c26f902909b640942ba8795032a06b4971901282c740b4093901103d20ab480b806b011a0c043208559272a4e440b1853b0aaa408c310953d0895058e0939011011a0c040f482ad202e01ac2ac93d5108600cc0b190291f16188422a90229f171cbc180869682c7156401994ab2046621c15690170c42049c808808d060207a40b145598252049c26c84d709a640a481190250ab26192320c06f0c821c14383817e8c8304ac0948f2f2d2d0ab61c182ac8c57135c32c8f3f14ca118c14193930c2640aa156c12b025200c47978277055a408c222c6390c821b7a156cf2f025604a401882770c6e40b4307812720220c047c582ad1e7e18ac26b8f8701ee409c80d84db09be0a0c812902920560fcc2ba84652b561112315c2ad0c563cfa7c5cf2f025604a401882770c6e40b4012802b00de03b47c58f3f0cb204248134f8b8056009403780ed01de04ac094803104ee049c80883010c553dbeaca8a648c573cbc31b902d09ae183c046806f02fe1c1436f862b2056119452a939286030bc47c5902d00620c047b7869904ed3e3eac290129edf0c047ab901b05ee3dba7c5c30105f23d7a753c16f25be260a31ec4631d4e3cfa31bc6370c790c0680b8301203e0bc47b9d76920253daea018af29e873c4c0764303860614fc3108f429807183c31f886b20452aee26683052729218618693c08c8b13a4a394387a6c22a12037c06f157640a2037c8611e7e01bc1c390271f0e3dcc8118f6b202e079407480d5099628ac96190150042015422990210c1e119c322893f180521860378387204e3dcc81180e908d211b4810902b0b9618b4430902c80df0e1c813806f098e409426590291ee6630c8114645870e409c7c38f7320463dac80b80e901220234063902520220ff40fd81fd201e407c136853b08a101be8098387204e3e1c3228f6b202e079403781f303ee3cfc808901f011a0c04a0f4f8781f23dd2322c60f0c8a3cfc7b9902301d203542298f8380424b0a322c60f1ee6408c0f280e90c8a114caaf83f5204a40840488f828c8b3dac32290169efb023c0488f7d20313e0e020899e9ee73e0c7b94f8588b652327c1d013070e409c2648f6b202e01bc0f981f903ee3cfc8089029203e03e429f88749f030dc44c94387870e3dd2756c3ab20250e1e1c3902b10c21a8c8164387870e03dc80d88610d5640b21c3cf811ed6405c0f2838720461864232984f0c8b0c04756901e870f3dac80b8abb20523e040f28f2f0c8a40940488861205a3ab480f90eb0f5e3e0c80785552dc600cc1c3901c9f070c041b892db04ca183c00894172b2119161fe8f6b202e193c074955f25c2183c7bd9021008211ac040875126e2476480c85e70cf219127c0c85b205a2aec81484d509a2408c81286992abd3df633c90249ed7079480983ab03e607e40fb8f3f202240a480f8861011a40b480e828704fe09e4815901b202a03dc17b803f1ed6409c7be899f09aa134481190250c7e557a7bec46b08ca4084811863f25753dae2368f6a9ef712a4b8c4f7981ee3dd680983ab1e7d0c8617c83209edf2a9c80f4f6b8996267a601cc0320552aee0fc901290c3216c7b7902b00ce404c0fa81f303f207dc80790112052407c55d901d202e0a647b583050e5e02340f280e90ee621d4430853b0a7e1a54a6390229edf3dd480b83030c2a3dbc807901303f207dc814901f0e5e0dc413587b510c21a527bacabb1ee7403c7b7c1f52025216e26b84d909a6408c42d90289577) (q (ReplayFast.packedGroup 6 0x40a2013c0cf202e04ac80781e704d6408c180862109ae009c181901b1ef219141b88635203d0c0e01380eb04d6408c06790170c4204ac80781e7022601bc183830b2032407c10d8f4507520dc4181853b10e240a43d687910c960662013c26b2046033c80b86210256403c03785c9004e0c841c0c37107b2407a013c26b2046135c06790170c4204ac80781e7011a01a418093d50ee64d8440486450d2a406c1c080271e7e0054002844b02ce4d6234ac12b201e033c80b901d04d6408c26b81e70602023403493d526c21884145962720291916135902309ae04ac80781e70602023406790170c424b6a2e4c26b2046135c06790170c4204ac80781e7011a0c041b692db064309ac811812b201e044c012802b00de03bc7c380ed204e137c26d902921d24092067c26b204604ac8078113004a00ac018806f0642033c0778f871ef2409c80d8309283a2184a1a827709b640b4814836d05064094815861321d1033e322812b201e079c046826b20460c04067902d203a0a1c142902b1e7e184ca0040cf811a04ac80781e7060201a40c583210c8a033c96e826b2046044c018806f062e09dc1b68345276e25dc098853b2052148427685c88c8b09ac8118025005601bc26b84c9205a409c18b983f20250c861908a5e88b304ac807808d03ce044c18080690ed61e44a4a81ad041a404a190c18b04d6408c0958025005601bc3278321062e1164319c4c50992219a22cc12b04d6062c3278321062e1564307812b201e079c046826b20460c0480e828528023cfa190d8210c2e190c36c813084d704ac807806906023cbc13584590c1e18cc32290170c7e40b439e9011011a079c3c093d50f8e210c34b901f1eae406c19083cb0d291a5e22c8645202e09cc34b826a8f031164322901704e60094015806f01de3e1c07684dd204d1cf6096812f08891916095900f00661cf40f7864520511cf6095900f04d60dc480f830108b2183c31986350d2f0db4320c06f07b118d61858311203640647bc8a928c6709ac1b6812b201e00c4037885b205a3f0c80b85d186e2514480f45bb8256403c012802b00de16ea22cc03308b2114a2e0d2dd0eae020a2ddd491021e407ca0e8371202d156e18092952032023c4cf445984d60db4095900f006203ac13b901706e20f6c80f426b8256403c18081130066116426284e909c613748149025204e07bc0488f87276e14ec22a845909d240a4095900f098a07bc26e90271f0e044c18084e3204a02449db80690ee6208c9ea884326c213ac81680d9003a183c9618f3f0ab640ac319826b202d156e23684fd0b621a5222cc45908ff409c037847e88b300cc2288f411f0e00cc229860f08a2147429d812b201e0c040898f2f03de132c9db808d1586404480b812d08890c764c8902a8563232c0028264855b1e0454241918f261ebc10d816386e20992095c301022600cc7978127025204ac808808d02c60ab40c8902d061a0c6418983172036407c80c90171ef20ea403586410562408c7c5902912ce409486e84d126dd0ac60b18191205a0c5c80b82b10626406410d8301061a406c133861920560c6480f935d203a0db4093901107523de4149901505d20af44de831c8563058c0c8902d062e405c09390110632407c18990190752086c18094c08323058c0c8901b060e0c2480c901705621eb422c860f23b1116615887ad02c6064480d8309202e0c1c80c821b14a2058c07585ba8563049c80881630322406c185901f060e40641d48309202e086c18094b683230ac48118191202e058c075803304e6155422c42b18322405c7568f3f00ce049c8088163062a407c18790191ef2035c089806f09ae43dc0d68209202506467bc81912052136415843819ef2188449f880e85630ab4035812720220234180939527224f549b0806f0562408c310802725b600541b6844b0a7605fa158c16301d601bca4341918066064426684d7204e174481141919ef20ab40939011011a0c040b180eb006601bc0c890230c424b6c1b69464855b058c07580d7024e4044095812900660094015806f019607ac0f490292026407c96683ab20ba0c548168f3f2036405c1569023151a4e1c81342ad80de3cbc5c5855b205618a422c4163824e404401983810b82408c0b181eb205206462ad845082c700ac012806f070203b48099585032240b442f901b099a03bc0b1901f055a405c0939011011a0ac454045d18ab64ad2158c5c120460ac4812860f0aaa61922e0c191205a00ac012806f070203b415690170602404c07783ab2b0a157e5658f631e7d120606788410b810ac60378163203e0ac40ba83e285630ac48118191205a134c015802500de0e0407680ef02c6407c1569017024e4044180803308b2183c2e885cf20510ac60c8902d055a405c3108696832300ac012806f070203b40778163203e0ab480b806b024e4044046812b02520c040198f2f0e7a409431a855f1f621b7c33b83e320320db40ba821b26ba1eb43d7939b10224e5415881910901157e03781630abe407a31acf2f00de04a40958163203e1cf4812860f0c6a1a5c811473d8cea157c36f469780560094037838101da03bc15690170602133c80983ab2b0a2b2c39e8f3e8ba302340f5941125b512062f38481149a0fcc811455f871e0f8a1c0c38100de3e1c813847fa70e) (ReplayFast.packedGroup 6 0x9ac07781db0eb21f1c18f82bb1f11076e75683011e7d01be042900f03da09ac0778ead1e7e019c427875108fe01bc180902080df021480781ed1d5a3cfc033826b01de213c3a880d901a603440138f2f09de3d5c088901d06f60e140379015007e3a444cf8191a04611b418e406f843a3aba002c36d010a403c80f81ed04d603bc06c8ead1e7e404cac2810b203601bc0c8902129de408c2318005000200349b288ca832301041808469133e1d44006937104c901be1358085201e404c12f901f03da03bc013806f0a761c2443a826d0736404430786dd03464a9c2ce81910a9a57f20c8cead1e7e09acac28085201e03bc811954308c600142c58190810b09ac789830d060e406c188901705ea0c3429d83150ea21ffc9b8830f03b602141338015088d076e186853b062a1d443ff830f20360c4480b82f51d5a09ac9b88027204e04442648443002a09941b681da861f0c543a88311202e0c3429d8ead1e7e118c81380850aa20c3c8144315804e01bc0bc901b0622405c186853b06da294c17a8ead1e7e09ac26a90132b0a2b2c0cc82b1000e52ec3da4311804e01bc1c18178861f13543ff826b1d5a3cfc22484631f1d0c36013806f02f50c1e2aa9022860301042348b3884d701bc1089012810b188430c8a8320590016033884f272a267c3b687510f5e0014042816704c906662318b3883230244812412b82f605e42a585572f25033e1fa88ce804f09ac81180272022033c26a84cf2052226c81240cf804a00ac03780cf20520c1c186902d09da03b47c79013060e0c348168f7d019e40a40c883150332405c13590230256403c0348301004a00ac1d5983115963cfc80d876d061e201c40493610eb60ac40b28084861f09ac8118acb061a40b4067902907563cfc095900f060201a418a830703223df43b689830f864092186c307019e40a4012802720220c3480d943b204e09ac8118199202e064418090130756157a186c26b2046066480b80cf20520c1c012802b20260eaca198f3f151a409a183c3150332405c13590230256403c180830f060e0c84816862104da407c18583112036406443291d9204e1ed440495a91492409495b9020860f03ac18a8199202e033c814826b204604ac807811301823e1c7bc9027203616ec186830702de40b480c87830c420e1a190c3150332405c095900f0602044c18c8313203e40640f6837128590c3e18a8199202e033c8148027202204ac80783010226162c8128091061e0c848168319203e07b4a094321804e404406790290b1640942b883150332405c13590230c4256b2187c0eb062a033c814812b201e044c0608f871ef2409c80d85bb02de1df4408830e862b09ac811853b0332405c0679029004e4044012802b20260eac1818f3f205a0c54a199027151a406cbb59594862b035c07592c9033e44ea0ccc19920250c3e013901104d6408c2b8858b1fa640920ccc19901ae0c520ccc0cf2052009c808812f025a04ac8078301022600c40378f2f03220c3c0cc902d0c6e3df413b836d276e07b41ef901e833306641908f3f04d6408c7ab8a64861f0c3c7ba432184d61964811430f8332033c8149013061e036418ac06f04210c3e29d826b20460c0c816802500563dba181c4ed205d0ab627298e48333033c81480250056409ca19901283230094015806f01de3e1c07684df204d033e067901703223de47af4191804e40440c8819906da00c40679017062a09dc797812f025a18dcab19019011e40b4307812b201e07bc135902300d20c0401287730c562024813886f204a27648094199819e405c0c883150256403c0f7826b204614fc0139011025e04b4180811300623cbc4bb8785101206649db808f0122003c80c90250896183c13b867b071a1b7a0ccc26b20463de42ac832120360ab48164191819e405c1359023004a00ac0378199032203bc7c38f79204e406c4308309205a0c84156c613050640aa0c8d01f032209ac81181130256403c0cc89770f0a20243bf80cf202e07bc29f8027202204b4034830100624edc34f800f2032112c187860f1efa09dc81695410e5e29720c8c19904d6408c089812b201e25dc3c28809019e405c0f7853f060209fc0c8901b08863de400793b68333033c80b812b201e07bc13590230a7e0c041b68f57203640747bc828504f2064479f9015007e02043ad855b133e2024307967c83230a1c142902b08ca3cfa067c191203609ac8118303205a1884156812b201e01bc067819906410ab613590230256403c08983070616406480f8371055a25da181c191203604ac80781ef04d6408c29f8301022601bc18685591efa4edc0ccc36d070106467bc80cf8256403c0f7826b204614fc18080cf0c4240b47be812b201e0c040f7826b204614fc089806f276e0db42e840cfa9f25ebc2254027819e009c8168025005601bc18685591e86009c816812b201e079c046826b204601a418084c509ce13b42708773204a40a4813880907e614fc31e8442819f406c095900f019e405c0cc8371203e0db40c886408333406c0c8826b20460094015806f0c66406c7bc8027205a04ac80781e7011a09ac8118301022601bc9db853b0a7e40a427685ce83233de4013902d019e405c095900f03ce09ac8118301022601bc18c8313203e40641d4819108b2066426a8571277e)))) (q (q (ReplayFast.packedGroup 6 0x41020d5c1fb03553ef608198de9f770edcbcb4fb1a01a5e227c7c06d29793e2e28c96fe9f0f0d14bd24f7d899a4e7a062c6ed01893de637397b69eeb0fd41ff85389ee713749e14e979d2e3aac2d88ea286bf0d7cbe44f518cfa1a0c2758f508ebf1d7c1534f6f81fe45fa38fc0ff0e3d2246271955f25a6152422288912ded0c3e2c5830e9ec701749974f5f83ce624a7abc21f25ed3d1602d83f7096210c27a1c0f322bd3d060fe95768ee307c439787709e7f597c9264f2f8da61b6c3204f1387ea10c2783c18323760a5c7d04eb5af764f649984ead87b648fa457c5b1115d3a4621297630c0e1b642f298ab2a36589268fc4132cd9329e2d88a672dad311e1dc956098071a3427790f097174cc40a288850d1a2134a8a86b896a70cec9864acb8dea0f149f1964f0e692b0e2ee86530c492a9e09f81b29537395409f8be2952f5bfc24680ed126717144994a938cde606a548c72b0e4a0e8c39186d706c92a363379190950b5ddc35e4a838a6a1f0a0cbc05f032d2a062ef96c294e3042c1084a6db1fa52fa534c25f06360a82532c1670c85297e12f92ee94ab017c29a92eb02b5294e19a834e94a307f41f04a4d8b4a252a524d31b06e526f628c952e89f3132427c49b9988e5a546534993961a62cc583499182c61b64647418780d2019c0c349779132259e3f997ba927f419499848cbad1a0512444c3c5279521dec0681d890eb0c64c0a48718aa2621a437c137027a2f5204ec739013921ae2898489317e14e2433c4f10b665aea432c6510dda4eba431d34510c3224c42dc7dd106e4d4a420c0752f4d203e0d181a903fe163a403cff909323fda3e7d035229d1f0e02f95c908651f06a5f84508f67007c01881568f5f620496147978cd65a4a0a3c1470f071e0c09c813f15cd1e0e5a981371a3d1e0602d94848edb0efc1e98e388ec7136c248473d88be1cf23acc1990992487239ed4e713051a5ec5e943c8d2b015cb334659824207cc0d2464d81fe191602b80b88c8704dc0c2972526211906a5f84548c7b5a546dc46378dce0d0436f46359aaa35a2319d7711b8918be2d596568c573b1c3448cac8bd3175498985788ba300d415c83130f51172625b94748b7719b4aa880612941157e12595ae8ab70efcc6a45598a221454be344c5b1525fe495f962e88ff5a2498a95a688b31a74a454449876a0d041b44447884e10ea1d5c72509850e560a6836884130e5410443a98f9e17fa104c6eb041234dc1d48f110dda3c543788db11d56195cb608231046a63ec65742098dd61bb478a86f11b621ba41d5820886171c540c2878b1109082619e8275071a0e746578397072652e410097a107be547c104830b235e46ac15e918c87571bac3748a6d0dde3bd43788db10dda3c54538833d075609d41ce98252e810eae2f4844f075609f432643ab8bd2113c32143a98dd61bc46d886ed2dd23c521cac6ed0dd61a6478a438d876a0924a56438785d20bbc3958862870b00cc0108154870704e409e8ba287030e045fa81371a310e0609c813d17410c8604c84e52b25003e007908920ce0af4840431da28244040c18fde862b3bcc2d88f06862307ccc5d430f83fe5c8a186c1ff254d0c1e36a86dd07290c0e4fa91090cf90b4609f93470a550ac62cd82b085870b443e0834a85631b9cc21426d876e5432135c6851be1099e3428e1484cb123c33e41db8e0a1bfc2b641918d0e32da0b1c4890d05034e01b929b083e62aa066c72509761304061c103016d0216126925680df132c0f8884e805f0c64acb4027805e26e41e583d31605001e26580f5093215d40ca87970f2a1ecc3b1847b000e028a007c00f24460b0c8fb400f85920afc8f9400b8e4a4882002c05b2f990006809800104d6042c80d82f7203e0bcc80c82f9205a0bd480b80cd010a403c7568f3f000a408c00587510c5e14ec29f83032051002e135810b20360014811800105ea405c7488eb4800b000417b901f05e6406417c902d05ea405c55392a8800309ac789800108fe132c81484ef000a408c13580d31d5a04442a680c2800b09ac2648f8e8003000413580d71ee50006135826504d603bc7568f3f00ce0214807901f03da00049ca87af0efe213c3a880d900164084002901706e243d496d82b102c611fc307807900220664b0690230a765182002c005010a403c80f81ed1d5a3cfc033826b01de00044278751001640840078039007e405410e826b01ae034c0688ead1e7e009c13b860f006e5f341fa902504fa408c444902a801f0214807901f03da3ab479f806704d603bc000884f0ea2002c8109013203a561413c81912029000680f8085201e09ac0698027011e02440069019204a000480a821f15324084005875126e2058c5349016801709ac7568f3f06023e3a000c091204a002c042900f203e09ac8098001202e0dc44c987b126e24b743a8960d1d2214ec54d400184d600148099585021a3ab479f808f2032003c000831b01de4a5480e8287205611b404087510ffe300c35c4005a03e09ac002901700de076c8108f8f004e023c80c82250122409413580d3153240540469011001600041b68085201e036475684ef1eae04440c887510ef6583429d94ef204625dc156902883233ab479f826b01de03640408e910321076e13581db04cb3c4c80d41db80de023c80c826b1f1e) (q (ReplayFast.packedGroup 6 0x4fe43ee90592fd1059653c86f7077e23bc4758a9d2f7663d48948f070fe205948d8884d1efa176a1ebc3b507720b5480b83db07ae33ec6628b9919da0f4c0ac8ad7153708347dc43d7876a0ee416a90170a321cac54d83b507720b5480b8335154e2ebc6b3813f1ada0f5c2d2932687af0f5c4de8d64954f1cac80e891303160ed41dc82d5202e083480f90251caa2f8ca2e983b154d40961e986f7278a1f8c44c873320471a3404e501d85aa4072810c13f1545407e1ed83a51cfa5dc48dd501d8ade406e3398028a02710248074a9b95362ebcb348d6695371bc438989ed10fa21ec54d87dd25420f4c9e290132641405e39390171bb2353437b8dcb19ae2efc09f833302b22c0cc1a93111bae1f446e38dd1041a264c865872121b1405e1ed888119ce2e5c66e8cc3079605641068ad51f7304e486649af979e3804b348e2691030f6c0ac820d0d2e22041d28721135e358470d8deb162e3d0698890d91463264c3e849af8d2e26bca728aec935f433486c8971079627346a989930fa20d3436494c90a4d264e3c5884d031211b42ed4881841a432a34bc697178a04f45504697827e04dc584432392ee3eda16ac5630e560ee416a86970e12146444084890b1e165440790150645220634b82d50a321cac1dc901506561c24b0598290912323ca97880f0b8a00940968881050e0e6cbd092cd1e821a02440c7270d7a1adc28084588d2f0ed41d282d50a320ee43958881317e165421d94d7041a264c476869693274fe43b790b69103122416a469787b60ca601391ba86471714096981885ab0c8c2b1832907ae14641dc83b50e56083416a8539026626bc34b88811d16345c32b91d70bfa5872440c20d266221f43e5888127a23ad4675488199b6376c1a886570bfa475a34bce431be63ad476842d586521cac1dc86970646158c28c8f4507ee10c4b5f80551f720ed439482d505520e94151870906f61f9e33d86de8d2f146434b880f0b87620c29c4323865214641dc872b110204cc29c901d0e56146444081330a720ed419485631e8a0fdc3f3843100aa0c8c3828709074a0cac14f929505d10c8e194872b0772146444081330a720fdc21880190fce3d1480a899305d20c8c2b095fd019e632a191c5c30b8a0c8a4c9c72b0a322204099853906521c9c1da83b907ae0fdc218805500323d1410685630c9e15c415582d5146216942e185c50b160acc4c989a7022213bc6c78715110a21342e98d111c8237c4ad08ecc9b1f345409b8bf094631464099853907ee10c400e9015122615840d180cf2e321aea440c72b07720ed41eb90150ac6193c28c8729135e363c38a8a3110fa1c243e587dd202e15347e189132bfa22040c585e70c5a0cc433f834d05560ecc66d50178c9e1cac1da83b907ae158c4d78715110a213443e87cb1b1e28c410690150a32550c2e185c5203614e434b838526d2407cb5f805100ae405c19182e8a02f17142e185a507ae0ed4395872905660b5433d89a72c02044419884ef069a405a80fc51907721cac34b870930521ca4393978d2fce19d433d94190d76606434a829305d1406e39583b90652146480d901db106203a80dc72b076a0ee41eb83290a6a40543278563135e363c51885192a8617142e185a50e2a2214426820d0ae21ca47a283f70b1610c43f3801900aa264c476828705320ba415986790cf6269cb15960102225b1419884ef2686405e2e98d109b1f391c67595991b9128c65188a399a2e332466d83c531a928c65188df729ca3542518c3352b324d0c3788d90935f34546fa8e451e963b5a194c3d7076a403c212872b0772158c211842b0a3260a42b887290a6a083419485a50b8a153c2f086df0662534c4c989af14722fcc68b97e7026e0e9486549af935e28c468a8bf11c8a5f9cb6a8d8e935f1bac98e89af19d660d45e949af878a0f2c4d797f493272c6c5a58993144e2d22194c72b0772405454686d32d390c8e1918329134d0f5e1eb981b0cde0f5a18bd29504ee0c5c4b1501186f20f6a807c66f2359304620482d0944f0f1498e44a783fa534a1ebcc1107720ed42538685201e2404513901107ae280a253c6851822405c1da83b902b22404249842d0e021464339849307721ca4393809d06561af4bd597190206534c00086df093e129c33a910ca02f0ee41da815912021cac28c859100521c84b4a83db13e643e280ac55129ae244a501d01b1a8927ce4f98a0298230ee41da872b1821404e0c5953298231a146088d45183a3ae45bc81371c424f4478e96412f0930462b18685202a1bac60890130b4a244c0c5901719c6406e75a8cf4a02f1a14998887d110a1f74426901720325e146f25019878a619a80bc6852f0a38ca608ce15182234e4c1b8b6ca02b306c5bb9011026e350a809c685263a4cc4442884d20265b441e28e32a0271a146f296d11c29404670f8e75140e596c6a1500f99c637f45e596691c3d06060948180901f203c2ca500d825a06a27fec3d327953fe61e99320813b19cc04e4feb8dea5a92463c461118d0b1e37282c6936b13344da4fd581125bca49dc4cf12753f4e24a865a9c5711b47154f2f8d9e3cba7c2c4c91f093d9e2748f6685cb199c1724fd183ea4e1a7e7c59f27a5088e11198849f9b03c4c454fcb807662827e1c5992a2519360e5864c8cb306ec32c4fc18116) (ReplayFast.packedGroup 6 0xde420f87b905ab1c2480681a72a4a03a40ff976f03fa0b5422947b98a22111c29c841f0f725e3424f90c321791ee64b4896d12ae1e0c4c0449faf1a00dc2f790bc86f31cac1da83b902ca1c3409990e921e2005c3dc85110a7259941bc8431003a016c0d488bb093e343c68887831a2d127e10686851a6234e4279956d207a127c8b692b722d522ee1da8d050e531a1467e4379876a43c400b870d02ca0ee4395813321d21ee4b32872b076a0ee40b2870d026643a487880170f720de45d2868517390de6099872b0a2214e41fb83fb0d060b740b283b9006606a41fa87290e12506c1da870d21d243c400b87b9041a280c384813331320de41be95c30ac20f142d28d3f1a16195c7d9486fa2e2418a3dcc9590a2214e4bfd949f085621bcaf187b890df08346688cc7199e33241d28b9509e6063c8b191c32e32069a00bd0e9026605941dc872b002e22fc43785110a725fec21588bb13be1ee45d7813715dd22ee47d813711751ee6288978d217a1ee4a8c90c3034e03a40ff84532edd21be00b886f07722322465c475055651fa437c3b9002e04fc4378aa2917f005c1dc88bf164a04dc5ee48bf8772005c465865702ca237409b8bdb17b222fc5f148dd82ca2c8c5908b2b117f0cac45f48cb97a204dc58c48c990de2c7245fc5ab2d7613bc46548a5878a25f23a6c6570e9a5ac23c1c5ab144d0b6607a9054818b25441f34017a1e20ee415d82d90f06005c75a80c5114a562cb0485f91839229675a88a50e2a307432b8bea914b0f0c1e0887d110a221c3ee878b109a1fcc7aa81871143176c2ea88a107d5031600b813d05b21e0c87882bb018a1bb438993f110fa221c3ee87f31eaa0f9c1e083c30dda1c4c442878b030e21342ed85d5114303ec89240c5877223f487481330e561ca406285110a725fec21580851772245438490f4818b0ee40428bfa802f0ee43c188fd21e20cd4874813302ca0ed43958729155a2a7c55280171562031455488a1010a051a450c655269653a443e8231104e5c2488940c58e12229c28890f70a71005e1dc8aa51142229432b871529d221f411880490bfa08cc413856b31f62acc00b80c48f070b648788165057604dc75a88c916f204cc87490f105b204fc09b82bb02ca232445f88bd07720ed4395872911d6021409988dd0f0643cc57e48eb9d6a04cc9a58885110e21343f997851696527c47548bf917a1cac39488bf166e2cbc57890f3aff6144429c8709085643d2464ceb5167a0cd432b871529d2582443e8885110e08cc1e083c30f361f7442687f32a02176c1f584f109ea4eb49c29503031e232216cd0f102ca0ee48798b65155e063c16c8b72a1ef10acbfd90f5af1a178436f50f3877243c409b8eb5182d43c61dc83b521de2e2c8788bc9026e2c3a878c3b902ca0ed487790e9171643c48798aed161a43d42d58b16a1eb17549eb884910962c4c3e5887f253208c4c7d50f3826e2f1c87985d5109621fc9988bcea1e716ac5e750f1978204dc5824b8b876a05946708cdf076a43c47d986110c9e0c6c5c58ce6a1e316ac67350e9876a0ee487490ef21e257e45e750f1876a0ee487490ef06da43c4ac395f9203d43c61da83b921d243bc1b68137004e561a877cbbf19ae04dc58148638b56218a874c3b506da1bc41dc96190e26059443d92a121d22f6c5ec8445305e2f8a874c6f10e2621f43ee833b06da43a4c4493c5004e60d467d50eba56e19f2874c18f19e260d4590421b85f6086c15750e389ce124286ec18f31e14326a8383de86330c641ef497d87ce4f6498f485d90ba25f45ff81371a45431e1598680a18b08c453f50c38db61b6485ac1750261422615597f890c7063c431508180c25122833c4452861232e39388ca953708fc1258036888b2a6c8338be2844f089c2228275068d419e1e98bae969b0e045a6813f15c141966788ad7306633b282cd0590d2e2b5282cc1370272337282ac4a5098e4dda829c1b30f3a1e6497d9303266541060c78137042540e655485090fba209c41b83ad0ad615e4155841308ea51fc558502d904e2412815c3e70fda1fbc3e5887f2a3940a669b983315d5409e9a389049a43142409f930a8427084c9e84bfda04e2ff409c81371a41409e5aa8ab5027e2ba2812c3cb078a330a80fd7e319cd407666b93c51989405e1e297f72fd13ee6a7180a49e0f4ed46f44aa7877e622254dc3c5077e2ef253cce41081e38c2475c8eb17fe5eec5ea48eb826e25f4bdd8b1c8c674a84acd43d7a1b2616489a4165a03a0592168c41305a10b66917901882cb059439583b91226535c38495fd2ff20b64c7d42d58e5211141cd416585aa0ee41da901707ae059447583bf078a2ef4472813f29e218cc6c282d10812104ca5a89f291d70ed41dc82d5202e059419a83d70a321cac1f387ed0fe21f2c3ee884d069a619c0c585910b4a1754475813f182e0c8c5db48eb9dca0c8c6cb416587ae0ed41dc82d5202e0f6c0b28cd5078a2e54665815915362b4a0b2c3d7076a0ee416a9017077e561c1eb83b507720b5480b83db02ca348c0ac885d041a29e20b2c3b507720b540ac83d7202e0efc1ed820d02ca2b8c68d8383219905961da83b905aa05641eb82bb202e0efc1ed872b202a29e40b2912911d62ba41eb86f7076a0ee416a9017204663d2475c3bf0676060cbdd8fa10fda))) (q (ReplayFast.packedGroup 6 0x13bc35d868d145e352a0c3c3b50012059469a874f1a7904d60048165076a061c3cb8d3d1a6a04d43a7c5ab1a9504d61da8009030e1e5c672813502ca34d40c78cf912da1d3a4d6c1ff034d25b66728cf912af0f146a547978012061c3cb8dd7026a0594733818f1cde39f434c98cb29be0aac23a9503260e15f23cbc165030e00244b68e111c32255c3cb8e27135a1f44426954e935b0d3419882c78bce0b1a4b6c797001205940c3896d13033d2c78b496d826a1e5cc1e4969b07a3c224abc79700120ee40b28187026a255c70c8e111bfe40b44248e112a9e26ba4abd3d10fa21f2c3cf87ed0366063cbdd8f1692a319a4af24797826a04dc0b28009030e2da458a8383831e63c45bf41878f2e0e0c09a818712a260f409f81370ac62c724a8c187026a1e5c1c1983d070604d409b813f030e1e5c0c7856331e22d5a3cbc383030e0ee41da872712a2158c3cb888092a343bc6e885631b96376448ac905262e553a1c1c135030e0ed448a8ce1070621244138ad5005a158c66e4915826a05941da89150ac6419248ac3b5026a061c39387970ac623f60c788eb15a660cc66548eb877e1f6c55341878e4e04d40b283b9076a1e5c3358085041a158c0ac8b4d030e11dc66f8d2f1a02333c57083bf21b20f9c4c987f088ef11dc7068de1161a3d046ab4477866a4f443e587ed073211dc16883531af511de6d683bf07cd0e6619a8d9506a70efcb944187876a373c6788e2f11d60b447254135801205941dc83b50e4e04d45e38c0d17b22e8419a8797176a2ab42b183bf07025ca209ac00907721c9c0c381350f2e305209ac727076a0ee40048135030e0d4c1cc88fd0ac62a845528335156e16ac1e290390fda2124449847691fb1c9c1dc8009076a04d40c3835307322ad223bc7270b560f149f187372d1e174a1ccc39907d60c6c23b8849104e5c0445d8563179a23eebdd8c2291772f14bdd8bfe88ef553c2ed8c2309de199c35e43998fda1fc4413884d2e02553c611856317fd0d4e3cb8ba8830f0ed41dc8009026a08340c38bcd17760e941df83db2375061e34c809c826b2efc5cc8be1066a2e6455195db002f158c5ea40098772005c1a98009030e04d41cc8477010a2f7432b967488ef478c5ef439982ca04d40c383530012005c1cc96750c9e195432b88bb11d6063c23b48eb810a399245dd81b1ce511de3278727010a0cac73b86bd0d6e16ac277868d0ba615ec4234399826a061c0048353002e0e6432a86571cda02147354399ab3239c209ac35300120cd400b81650e4e4f443e493b3073211dc45d959926861bb409a48bb830e19543938165002e0d4c004839908ee4f443e988870f924ecc4f69331026b08240c781351e4111de9e887d3110e1f4442687152776176c327968087330d4c00b800927a21f4c443818707724cc438a934b0cae30841dc80851839061e1a98009002e05941dc818707324f443e587ed07ce0f145f54399a7a21f2c3f687d10f3e5eec9a48eaa870f35bc3428d64830f05941dc83870012005c5e88e2f030e2c621c3ce3106a6002419a801702ca0e1c23b818f073111de1dc8be487330824ae8438786a6005c00493d10f924ecc80c8eb2826b4224a8140098012378c09a86550cae385c0428e14826b0d4c0048dd107722f2400b81351c2a1a1438a961d10fa58243cd838703720bdc185ca7527024dd209ac353001237440b28e0d0772005c2f889c3179214ec38a961d161e21f4b04830b0f361f2c41b8387036606e417b81e726220d34c5a813501e61b242db93b7073211dc2bc400986a6005c00488bb1f26353245dc3b9002e0d4c0048bbf0a760aec1b688bb1baa1bb4a29871310fa22143cd878b109a237658188bf831206140d981b90bb603e401f9617094a3ee245dc1650012373c6e388bb010a374a45dc6571f6616ac6ec46c39b921a146e9400982ca0ee41a9801700122f1c36195d10dd62f3a361c6c30e262214426954f179d00261a9801700120e1e1f593f10fda1b0cb2640098e4e0c6c1c3864f00120d443e8884d2cf6176a004d02b05ee17e445d87130d860d343e8879f109a06cc0dc95010baa176c0f484cb094a3d0c0048398917721f4442879b0f9621340dc98b50bb612941cc4387a0560bdc18d872705761c54b0e887d110a08c43cd884d036606e42ea85db03d2026c02280f309de132c2529377135a0e1c35d47b9960e1b063428b1086f325c46f5435386f205941da801706a62b545708ad7031e06cc3cf87f12f762baa1c1d54f19cd0d4e1da83531716335a1a9c37902ca0ed400b835319e634bc9a4879f0fe25eec69f435386f205941da8017030e33c475a8d36830f063c9a4879d0f321e8443f878926064ecc42887130e2a061c0c485d50bb61b04361846d01f216b42d4857f075e0ecc048849706a50de60b283b9076a2e845d18b9b07060de4442884d2a9e2eaa1c1c3b9076a195c32a8ba5010a2e9a1bcc3b9076a4c7c5d542d5835204bc01982d4802f0de400b816507720ed43dc8383169a2e823dcc3b5002e0de48788ced1d6a348a1c1c3b50772005c1bc838302ca43c43dc8ad7153a1e0c81447b9802e0ed41dc8379070643c409c8b990f062eaa1c1cd1b07062b8a1bcc165076a005c87890e906f233446678cc50f0633521bcc72b076a0ee40b2813321e2005c4ac85110a72) (q (ReplayFast.packedGroup 6 0x26a403980710722615c1de800300ea01cc1f396090fde193c43f98110e261bb450c49a9931a000c072d61913510386b2a867301c1038e2b180e481c3038c07083e113be01d40398003131a288c1e5873913f21c8c37f98a5143122deb8688b693f301cc03898c893db3f1c36c952e935f017cb8748318a264a7a35fc8310d7d262e463900914b64a1a4c0c67d0d060c4cc4748c79482231c800496d9be61a2462f49698d0e31524abcc550d12376a133c2671be123f619d833519a123ee346847e91bb126443448bf8b46130a45dd061035e4352455c095249118fe78785ab1e3518e6140805504f64b0c9fc80d907ea114c22886390c7e19fc7c4888180120bba439d0a5250a127493b48538116024482545878b0e13942014825a53614e23e7d7172f351e5e36f87898a42147c01b474fa06a1f3c81b84a322b11cfe26684fc8d2f1bcc31741e983d2079c0f6916483d3446c0f491288be722ac7eb45e99f0a53b4a6745b7812e3d4a2d6c08d282915ee07b942f29c111168338445179d14a677b8f1c8a4f16ac2d38ea08a4b1b94a4b450fa53a4a8cad3450d83de44d223cc4cd26d911deaaf85e70aa50fa604782f327290e66047808b20f90e0e49d942313050ce61ce9564866f1b7428a85172e8209b2168c4bf04c212ea116c22d1d9e1a2465c422d8d0e262a0b2c6870d0a101209ac727065650da062c4e72c4101160c580c4805b00242b640178bde08ba004c3b902ca002400b8135005a30546068bcd11f61fc4426954f184500b60048165026a00b40228e1912d204dc5b842138de616ac39a418db1a236f2022c045002e00240b28135005a06341c18b68831b04dc8208980808b059409a80091c22005c016853b05762c5410986c906660cdc19c813705a20d4402283990fe1011609b82d106a2273c4e983e707d60bdc116884910961e6c3c481b3037206140c680f3008a585c9db85b70efa17a423c873e87331e2c3cf884d117d0b463e8884d045b553c7134213826e273c1a697290fa21f2c3c5879f109a1fb40d981b907d6063407982f71bd25e142ea81890b5201e49bb41419c3e1a146fa4135802e00b41dc83b50ac608b40a08134834f29241f341418e4e08340ac8141026e432c1d081a72082354cb6a8e00834f60cc44041418282069c09f85090a4e20b43d093492d2a2bb20d3d69515e905061998141034e2c220a0c509027e576209ac22d04260ee41da81350ac6005c01682bb041a0564168839915522a845598aa50a121bec813814107d2209441687d527665a8c3e99851252e1774b44826327fd0fa6284856b2d621024a5a8ab087330cccaed8bfb178a1bec1df839907ce5ca4be087dd0fde1fc409d92970fb22134c2885d504c617ccbdf42d185a25a545d942d187d2576c19a82d087d35a5454f42d1975a1a5c16843998fda22ea17ec2d5218508b600b816507720ed42b1802d045a2f1c19a8bf5041a0564556813d2e52432c1df83a1176908b61da83b90ac6005c0168165045a37e41068159169a0e64168c3a1219508b61da83b90e4e158c0ac802d027e084c00b820d02ca432c1d0872108ee52d420494c930b9084e0b283b9076a158c016821318123b6c7068ea305a208b478242138ac6084c5e48dfb027e08340ac90cb07425d7c1f4834c8427084c5fb921f204d084e0c78d21042604dc5a74017805a00240b283b90e56005c6e88e6317b639bc0c785631c9a611409f85090f921f44981879f105653eca84852908ea026c20484c114f1005e0b283b9005a002400b8e6717b2373c2b18e4b05fa39941688e2e85fb005c0b283b90012399c2b18e4b1b9e2f64016822d982252d200bca930e9e00242928e530a221cac1dc80170576375c0c789f913fa00b473a822d0a7204cc10681b30f3a1e643d0832b25f64ecc4288a5330ce540c2ea85db0bfa0bf42d690d7236508b6004874f1cea04d473c85251ca61a147228e370ca6144439383b9002e375c0c789fb13fe05940168409084e107c286832b0d7613bc27f850125764adc340867d055608b415986d32a0600dc07687e102e62134b8185608a1b39e42ee833513f227f43468e7d0de616ac7d8857b1126225442987dd10e6216c42c85ff278a143c2868627046e1d1a3a7c5250e4e0ee42b18dcb0012005c016832b0ce61af458e84ef026e4f44b2085da802f005c5f0452585760ed41dc802d0a4a4f1c81345258a7643bc482882d104e1e344248b032e3e149441687a10fa64f1c9e8835111ba2efa292d701204224121f4d5d51209069e0c788ea830f063c553402d876a0ee40168ba3030e2e6c3938563173e05945d08509034e0e0433994c92d6214948098ba4805b1c9c1da83b9030e158c0b281a707020fa46708cdf19ba2b54016867329910fa61da81870ac605940d3818f1a3205941da8187034e063c1dc8381026a34cc04e868d135640a21c0ccf11732063c66b41a7830e04d40b283b9076a069c2b183811732419466b43818ac60e0454e8ae107d22b521c0c7010b4a04bc2b18381172e23acb4a8b94870308340ac90c1070241641f4d69511f9069e1dc8165026a061c38083e9025e08348b7412f8352069ca92812f006603a4229856087d3406c0c3c165076a0ee409a80090e4e2ea467c8d3519ca063c0c38d351a7a255c42d87ed1092224c1f485d70636) (ReplayFast.packedGroup 6 0x264c0a28ec13002212c5108ebb1d6628943768018909719545f78b7d18423c84425887f2a2e28c24c9c64f2d92008c1ce833d04a24af430483670bc63e1cc2041459bce3a14861864f2d92008c0a2899311865d8cb088a5b163a00dc386856d0e1205d467b83bd304654124c9ce290d122a4c63241458e1a379cc078e850c9e5b2401186550ade5d8cb088a5b163a00dc4c9870d0ade5d8c375856d0e1205d467b83bd078a55041cd827f2f624f6c2d281450d1a1ae427792f31c2d33de99888870fe643c24c9c65517be33dc7368b27026e4cc44c9888497df195479097851da92e3e5c7868917dd43c698e85a52a864cf4bd850ef8a5a1b7a18cc1fd063143a6b3782eaa1af00dc5d184218842181a577c60d08422bba861c70d1bce193c2b784252941430628084ff01d93b0673d86551c713a16386856d0e1a379ca6a925700c2177c37180230c9e15bcbb18511174d29065208e8497db32ec3448ed0971b2fb43448b8c993b32743448ec0a17731c43448e429f7739cc32a8e329bcf3eec32a8de721763ae200cc713110e1fcc442884d0baa176c00c93f0a17742ec7dd86551bce3ad46f250bb9f7619546f38e329f77379c7dd8e1d1bce3eec73990a59d6a3c92846c6851d89379e7dd86510cae38d475d8eb51bcd42262888560a0fb195479245298a523c12499c5191265419e2898599101e04842ca50658a321714bb75061af22535cc80505d81aa03642e6505581aa5c6a825c6990d6940e637285130dbd40de0288538a06b5484449502d80ae0bba815c6dd071615827c3c1531f0d173e2e781ff0b2940a609b90ca8f0312ec3c084bea0430cb40f150138e4a1ada806c31b0d6d400603096fa9f77193c3838275051d3ee63438c749f6308140764f8b8b723e6a7c3c14b006d3d8e9e4933f27c53d4e0c5986e9ea305240014f4f85ee01ba518c13714620d327a6c59f09753d067c397c29e772c7436f45eb8a3617aa066c48701993bde05784309db71a34118847e90c30f4cc1785ab031e2182757c5092e724f42751cdc71bd2360c75b8ebd1c6e3ac446f88eb0d0a16c42d5818b1d123a7c7548e998a32323a748c5ab11bd38be3438c849b8f3a442b78ea31b8e3ad4718933121fe21ec2d58a0b1c5d0cde74b85ab0b723a62044c089066d371e3b68e912b0e371a751cdeb2c3238e2748cd851a9e3ad46b14dff82ce0cec1e98dff2619282e1e992a12766282c9904e0d82ce22726ffc7d714121f74505c5a5141662226f9c1670b7228226f8c8df11d61694505c18b129525c62d18a0a8edb0de46b183790eda371a1bcc379077e25c46c24ddb83fa252a6bfc13727493536984857e9a5f07d40bf43838aea0e0a690cd2114e729cc24c8495211929ce92184a3211d03960728a73092a128c7a74d21a122495424e92448a1f143c0f04ce58a7214442b64b53877e58a45a94cdd813613bc85b4353866a0d4a66bd6b5135126361dc898c840308042b04cc9854a0a84662c10725850776beb81dc98235f440ee433982a20ce25ffd8fd0f81156636c8558904b0cac4d44003800620922dbc0030b6d22ae00188aa8f13000c3c447cf80061f3a24fc003093d2fde0018f62866f000c19b4a9b80062a6a5e2c0031ea12a5e0018a96950b000c5424bbf80063a425ddc0032855112600184488643000c19045eb800617aa31bc0030c6d116600184589773000c9be4005800600125d6c0031d5d2a660018a98805f000c01740d38006034a5d3c0032f0d2e8e0019518934f000c4d349d9800627625cbc00330612e2e0018f8a970f000c7dd4b4f80065f32596c0032fcd0d060018340963b000cbc64af580065d02577c0032a51248e00189229567000ca104ab180065652552c00320b92a8e00194189543000ca7b4a9f80064b3253cc003256503b600180ec806f000c01b4a5b80064a6a529cb872cd230aa20ac41516592926b6e884b0dde53f237cc5070df21774af44a418d1231fa517c1372cb5288e2448592943b0f94155831b2be928663428e2894275a546bf4a0d9d6e1a1c641496992d23792505c3b9016a5d940f084752dc1277e2f3982c931b02d4176495989de191a462d28324fa15d48c248bd817a57c402b8538916f000c3c492fd006d228e36f8807800651123cbc00304825d042f687968fa35f44afe4647a646176a287d80b03c50cb6001814d2f290c9600180b513520c9419685a3152a078445584ff090a5df21bbcf3b02f503964038f4c81c70fbc20b40e187de4e2203ac45f23b901ce0a898aa80e31664aa540658e4a1aea012c571092100661f384cb01f60bdc0f893850d121da2001c0e10006277c00c839d074626340728a1c803301cc0018a19003200940328003143a1bb43898885109a01d40388a130ada14444628560804b01cc0018a19003228744ac88bd2d5a451a00cc0e112b222f4001807500e2009400c87210e365974071898d228e056c1999733027a1f243e887d510562414506837702ce282c28c88b686ef1bec03a807121760dda039c00300ea01cc287864730a6580a287c0030cd2143c51146478cd62872287c07300ea191c346800313be143c95288a31319289e199969894070efcbfe929693ff0ee417349fb84624f324d4c3b92ab90306060807e81c30384b0189a913bd27e60a883b731561b741b249a98006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dcc1e283cb1aa50c261548309054925865e78df7013e318a49ac96112693ffe37f93349d2f20542224dc187b608348dd4c2d8d0e2b3a466c88f11992a469159235057e427a4eec3db22b1233659595871601229e1058459243d101e7948dc111be39e206fc45f237d02f610680bd01a23d1c89e8407119a037c06d820d0b9a46ec8e295cb138a56dc4ee4407ab76024c04a88ed004e570c45340bd817a0924203824922e219a4c234407a27a4fe41b2c10705dd02f605e83638ace15bc3809334867f114cb11955f01d611ca066c6692ff2179cc5486992fe102f619f824f04a209041a080cd06c602f489e828d052a04249ab86b90d3200cc2f689df0aa63a8c1fe8365247e48e4230923a86cb253c4f98653228d02f61b180bd0ad90d8eab086730a662a42066c41f019a14921acce971f3d02f62b1833f0482093c1a085ed0066296c128820d06d63a8c0d489df22aa122c24383fd017a0d641b283630dae5c648444359848209442b18ea30066093c52d86e706b2434420380d7065e0ae4088875f0d46487a4efd7990cf9154e5a797990605101e2f685530a6a101c79f848b090e140a1b5c0330b32123c407436387b6416c2228f7e867f0d8c36b833f266a15ba19fc36306d60cfc7ff9112867f0d8c1b58123067e3e1c94081a902a61b6c36b86dd0dce26042458487257e277c9438c2d0b8e44b45dd921701ae1a74900867f1f120a7a90bc277242e3322943c6e706c61b7436d86d713024afc1b581230ac63a8c84480d5250d42260bc85cd21114a1e1b1833f0dce1b7436d86d71302455490085031e7d4a163438b76a507638c5bb5281891e419a100c6d70dba0814100527d84161f3a78ac4870d05123624694d8862b0c5478a85a71e05453e18a8f20a27b28ac961805106d51cf607b873c9d0316ac74045f38be644f2420d14f1081495e5998b3d0b562cd2929d4050ade0d5c1b44007822e001a802c57520094886b2c91e8a2a712c433d82ea9eff3dfc910845f08d249927bfd25f1fce118c92e4f2da2a63dfa405c80b1e5943462f385ea9017202c7b4505b932e59c422f905b21a117aea2685eb006d4436aaf962313e9202e0c190d08e931d24405910ca1a3433c22f90d093bf1a644ef5153a2b611a48a952219fd2116c7f652178ce615b28aad14f01320fdc1a0514da4423efa7bbc183227d3cb68a691551e5a3dda1a0c341242d49262cf84c0a4871a247444b319662267c0789090a447488c30a861924a5488e90486132425488690484632419487e33f86810132201a8fbc05f086512ae25598129d2f47dc8e1498b806600840ab46318c621f0219bc3371d2e149c7594001807a00ec00048f791ee262a8aac46908be45528f9c2792dc93f668f9921f08da119c7ec521f9fc611a4923521d9dfe3c3c2dc8f26a40328ac961815306d543ee87d921c9e7f3cfc900967f1fbd1d1e10b874731c148767f1925b08c6494290bcf8706c94806a3c845b1fb147f607593b0a3ef11a48de419780be065c0198156a3e7496c7ef846b248947c6b958188a3df2e8c58e90bca3c7359c5d98d531b2a36740c797e8859b0b341f549718462075a001c1d7084a63e412c8002920b24142b5813312e112be04b8093095e0baa478c8f11546631407651ad8d0a38ea8cac2ab315d23269e388c8a317251c5a7977ca31304f4b3a518587de1d62425c84b1a7d45de870845f1fc545c619591709f4f4a5414f425b9f4e096a184c30904ed01ce0448072a2eb5b3c177517185ce0bbc94a96cea2df109488945e5aa6e243c2f281d6a0571b5c815432587720c9239fc0fb0e7d10862f1842090a702344294181871206027e7c5151f9d45ae0e7853302b122461fe88908e8f0bd4c56406b80d61d1a23cc2f908f1457e37e989a952f146454b475988c61d6239ec0410e794316378986890d7166c435400783d6001a5dfc90f177d199633290c52799451e923925108b6496a1abc6dd06ae451a21ac05f086945762098411167d45664fb923e9e87022c7a14a7b876e29ea8a7c24f00be0daa8a4c6dd228f3f3c19f8f87088e0d022a2c1670a8a4c324b8c40912e10b861709530a2732de457d83cb164944be17a9396a25b0f6c892c20d040d14a6b0d8528a2431fccc63511f8d0a364288ed3c92d12356a80ec3b9015e157a502c0a70abd253e4a78a04862b0c542d593fc87030e0480e432d9c8e0efc6fb414d829a093c120832c829b0edca5c836b029a0d02196c3b7065a0d041b2511b8d0e27523b8c4d90ee12e1e62286871b31096e5c386090db6096a88bc3b514220924195929512220bba874d0e905cd443e09f95d6a2133ef41774dc78e1a371a87fc18f07653ffe211833f1f0d3fd62ed84f509e24e12488d3f9054523de47b89111fea119c7ff50fbaf3e3f7c232924ca07314442cc858f0b2a40e42e294d2a01b1a3480650f79ade43d66df8eb59d6a356a879d75504a543c669193cd1b3943be25486b8a1871e240d094f29dab1c34760c6571b8d3a1637883332bb9379e0a28dc699ef1b8c30190ee984302b425f4bef8bbe58cc1fa96e486ff0aa41bf82a294631c2437180230c9e1784a8294a1144a4644b64825315320fe44c0425384a6090c01b45e58bc617947c34a258dc61784bc049939c761a24634484b99c20f1467941459bce1c34c078e852186) (ReplayFast.packedGroup 6 0x26c1e583c526621a146a8887d110a02d43cd884d088a553c2ea81b52a7e355c2d2818b2b4a18d2059c0ab004e27cc04d80b30e9e37646ba929d10fa22143cd87dd109a0ecc0a089a906c105060c58dd90156009c5f185d50372063c2d281391cd2252c47240b381364cc443e88850f361f744268239016a02cc22285d5036a54fc0dc81410b4a062c1d38635026604e41e995a523c63f3c2244141a6622214426887d0fba1e6c2ea81b52a7e553c2d2818b0c6a373cad28238823b01cc50882ab00ca0e8c08e81411c3236dc0c68e6e828304740398a11055605040b28e1b124236e20b2c07314220aac08e8165028339c46e88d6d0dd653fcc57411d80ca0e8c08e807314220aac19582491faa0acc1da95d307b60d740a08e271b8a06363ed929682830aec1d8818d015205041f387ed0fd61fc43ee92a1109a62bc444954f1b5e2a5c6d3418d841a0da41f387ed0fba62bc0c643b1857602d4106836907ce1fb43f587f10fba4a8442698af07622224aa78daf1b4e062c74c43699abe274c4e786f711be0f9c32391b10b6a1fac7be95ea86bb39d46b98e7d1bae1bdcc5787e3113260bc39a87331cce169434689ed0d0a391208ec07314220aac19582491faa04741ae81652b0e447c6df435d86ba39dc1b0c6851c8d0d76998887d0fba08e61c398af0d85047615580b507b6083408e81652c12561c8c785f91b7d0596a879330823b04743a78dd91aea542c1d6411da63a4a9499885a50b561a3443e89ed0fba373cc578d6a80e727dc03940ab8ad227344cc407380e601941d1822d00e60592044c5a3091202ac54b407380ca0d741d180891346033408e82391d460cfc03983610ca628521b0c9a31e4636f47938e751c3e1bec19d98f50c2a069a044c9f701110d5eb9a8e6284db0aac0c5899081130224032835d019a047411c83a31d460cfc32b8072811301941ae80cd023a08e41d18ea3067e01cc32a8fbb214a3872039c26d00ca0e8c75185a3076e0f6c896815100e602241ab8fcf24a609041488af520b6066c9c3944b204109b60328293225a0d5c136435d80ca0e8c1ae822d13ee05961b081652c123da21b0d0f72b0e42ea1aec0cd07b601941d18ea3067e0d744d183690912233410683610ade3f0c2d284070ca647321b0c20d050e0a742b78fc30b4a0d8420348cda27a24dc28c98ec86d301941d18ea306ba3a4406683db13462854329833f041a47341ed89a3142a0834143829d06c347248ce8fa10c42118c8e786a323950d76066806507460d841ae8b8309125bd4751820d07b61c4c43d88870fe60da432b856f1f86286c2d289f7119a473414e90cd1f42060c8944b839d4615bc8a486570e4e08341ed911b239a446cb7a86570e2221ec95088870fe63ccc9a285a5254a1a3410683db053215b47b084270d76030c95b867d0da604bc34395c3170a57e45c14f3387ce3ee21b0c3610b36192406696f500ca0e8c751820d07b61c4c43d88870fe60da432b912d10d6494c4fb829323990da64f990f707ce374c73b8a0b0add0d8603283a31d4615bc8a48657019a0cfc10683db223647342cf83db00ca1b9c149829d28ea3ccc1b083689e673ccc7bf514993e643dcac38dd31cd62f7473288631ced3a4678d8dbd1e4e39d47488f0e9ed31a143438c66926f36f479388df1ce901d67b4893708d201d289ecf1b1b7a3c9c73a8ca71dfd44b603283a30add323629488190d0a323288bd7bb31ea1fb434687dd233e258a3a7cdd9067635d23a4c5a50d1a27b2072c74901ca060c3a750d1aabe516c33e4ff39fe2498c23492709fab0ed41774f9da5a6537a6a9c031101d0d9eac8989f0d690cfeaaf833f006a354a1b0c6db04164522032c065076a0d847ce825122861b6c1b34d559f862d625d6c25125152cbe3738bad06cd10565978415166d0d867ea805f00ca0d846aa83b70e4e3fcc0cbc535032d3fce33796c9147e4b0c1844fd580ca0d8488983b51f3b0edc4fb8dc09aab01941da80cc8f5f01543b787ae94375f44438894a91ff27cc20988e48fd31fa41e983cb1b911fa66a883c51ac9154e3428b7687f711ac236925e829b3e748da845f2365037e7cf80df237902f6bec829e80cb02f4032814d2fda168c47f40658aa60fec03280bc8c2f49d493584651fe501962f680650cfa286c88b83fd0c2d154e1fd80bd0aa601960108033006a1ea46a9921f091e122c03245538cd21fa2032c2b92fb2035c07380bb0a0601942a94a7baed640ba200c4010cf927e630a86132429154e95396ee87f702f41fd855313f2168cbf6814d07ea047435384ba93f302f44fc814d11ff23fc49a49f9817a0fec2a98035080262a44ef87e9849245c22a9c09907fa05321fdc0bd0aa6168c3f4811d0d4e12fc40b80930162053401a803307f6277c124918b0d5626a24aec5ed0ba3174478a47e9817a154c04c84870299154e05e90d10aa64cd436b86d3143652e412089de8ad3386c73883bf1b71154e05e8569029a154c1248a7b0add15a604b801b0056034406d8fd52b765fb42b4859d277e25744534553804200cc01a80bd0ade27e41fd85528c6b1fa431a83d31aaa3732868c0bd013205341fb89f906c5422675d8ebd0ca23ae218ac315229d327664e86850d0e321a520cf3f0a7b14f4520505b9fe249c423192689aa717b44ef48e591ca)) (q (ReplayFast.packedGroup 6 0x374c19a86ef268604dc59246af8f661aba3d7c967110d1abe945801917ba0e1c0328cf5218a2c921d1c0650f5e0e8c94580190f661f6c0a288330d5e3884b3a813716f11abe0a2928b0dd64c7c43e88870f361fccbdd936b06361aba419c145089222944b647db828a00649458b8d00121f6a3d9c019251627cc3d995871b7d1eceafc801925163ad21d1c01925161ebc67183a3028a1eca1d1d28b00320e8a3edcbcb183a0f1437595a12cd61d2a1d1ccd32bf2351217ec7af251600643ed83a305f91f6e67187b3914a35123d7c0652516006467a8bdd164a04dc8628d6f028a59d46e9423780120eea00cc065046e1a1451a8a2d00322fca3b8d3012c0900663428df700321dc4c7d96c48ee30cd4c1a8b4a8d5f0024177809b037204dc3dc42378d0a1dc43438019028a4c7c44387f325161ebc11b97bb0f7108de98f88850f1621f43e5879b0dd6582445293f1079a336c09b8351031206e411b80f70d5d1ebe6758dc92b3204dc58d4771803205143b84797827e0d442fe963e8ee34c7c44387f317a65eec5e146fd826e59d22e1c5e7174d006634286fd0cae170c6c88e470de23b3451b8a3b0031170e32b864f00ca1c346bb877119fa0ccc34384050656170c12f92ef0fae1f2c2fc96888ee3195c71446fd8d0a156c03286850dce1bf4378871110f61dc41e598d48ee32f4c72096691c7637243f48a0b10c638fa37ecd651aa222946c846e7947233aa2adcd911c8e156c6fb46c399c62c44c1a8bca8d4b104c976469b968e2d442078b36882b457420a4627983a2de46bf8e208bd71c34844865720f90dae289836a89c30074270425b84ae096a2f2c5ed1e291746351935a844f019411345458dfa15122e1c065317115a6032945e8a530c143b844e181b6430a1cec39d116d10d637a88ae879306b482c43b1835a2d321d3cc51172630ecc348ad087470d244809599179659a46fe42fd9dd60bf45bc409f9756027c68b439d812a02642c943978d1a61c21c9d5e3222628941b4438d8bc21a0c062896286d310ac21191ee86c3168400e814f0a1d0bf609e82fc86bf17ac01b86dd089e15821aec39b02ea15b219cc13f05fb57fc888870e85f718d43b6843f129d0b8691c923b08c63f5a16ac0d901710a8e17d93fe85071384168425197e61a245c9424183de0d7a10dc96313ea0ae4075962082a702a4ad1414ba6ba4e7410d4141aabe588c34040738dfa01ca05ec05905c101ce41992f880cb0194b4a807280cb01cc1ce836300ca0ce4039406580e601941ce836280cb01940a9814b028215b4039870904a20e3419e839d017a1b9c459835c80cb15b40a080730e120cf41ce80bd0dce4cdca9c80651eba090417e82d5041a2cbc04988151235094612885e484e349449239177228d093e3d782a2845f57b4bb481de833309ec1c8406580ca4cdc39595c12a72093c1208709067a1b9c141879704e205d41179540828305040329695028201941c68bad03310aa65038f26854b1b642f684310a710a8628885c2833308b405ec0bd071a01ca01fc03f033102f65d680bc845f3d1c3c483c8817b02f40398141045e61cc141c24f04820cf4373870924fa0e5c1c985ed02ea3d1c57a422f817a230c0398141028a09f4b238203841a471a0abc4590cfd02f6039833d02821b9ca9c94ad29721cac05e81570e120d8c0a9814b06c2127c04b80930132034490f84bf25860aa20abc0bd00e652b43958727067a0504a5c953930da054c0a583a7080e201c137822f19920ec433c86a50d460a7c3d584be817b01cc0a09539067a02f40ab8153029642f449a880682af01cc05e8709295a1c9c19e8141297254e43d9898b06d20a8410182a5050615a434d86d904e2262c3d98369074655044b9817702ea055c00d8459147e3dc44c5843514810e8e864981510725dba141c6810ec60a0a152cf7913be19fc34d98b685430cf4a5c839727ee0e8a101c72b0a3209c41e490152a8102f603981412a720cf4c36815302960e9c40385290406174405e8035054102f687080bd054917467c4921f0ad343841544203aa72052c0a98807295a1cac19e94b90a260dac7c3826f045e0adc101452980e60504a9c986d0296054c1d38807067a52e4a56872b0e4e0514bef8569006a09bcc6086d5040614a433e849101d20f7c9c5420387924e2c1c8820329ae252a2b4c073028254e4c36814b02a60e9c40394ad0e4e5f7c19e94b9028a00dc15c9281243e14a63468449123a14a43438c8c889328b45f642a5af860a7c15286d30d4a19fa141c7270d760a0ca934407900e174401b42a18ec60a8433e42a98d461aac15442a18d461aac15043699f124bdcbec836907210f26af698150b21099690f8097100e099401b43b187625b4c358853509850ec635d90e1053d0e9e06d8f47041605ecc0e43a3867a0e4ca9c93e7072e0da64b9829e85fb0bf4bc04361883e584c92480c329e90d7640386df318209bc52d42498bba189a11ccd5313bd0596553826d252d05061ce8072823b1a1462b4073975a01ca059c687162101ce03283a300e609241da832b1422574c7ea82ab023a268c4f9835d015627cc15d80b3028205941df83c3078226844ce823886bb3b0438a4239910a221c42687f31141059605582bb13b6275c6b086f1078e0f2494e93f1110a21347fa80188283) (q (ReplayFast.packedGroup 6 0x26a425486e682a71b9413980650b425c6428193c311e2054c521827903b60484113827094a7588ca5986b4825719b4a9d87390dc25c4c2b3828b0e361af42b0971902550b8e10f82b92b1e0b8a51bca3708ba11ac7d24a4d843e019412e4a41913222221d9c5ab031e1cc444987dd106e4d441d94a3f8b62299c7f543e997fe11421cbc87d10f620dc950839681e703cc1f44879898e125443c44f988b613e226ac7f511a507163bd87ff0a7e13540e290be94733b446c583cb1c850bb615982ec87f73fcc1fd8fed08ce3f9a51bd1d108ca3e8a51ac46d08c23fa2516d76b278502de0f180b703c1288eb098490942b035ca4c4a11a1aa3ea40c19130940f115c22a80d91f0522ce459845493ef2fa459d90291a1127a659e8b7d087e2d8a4eec1ed133d002e3938725001607840f99878911f1b5444749d78062007412e49cfa412135490749c7ad2a15b24d7c14507b9269e961811b206d2676a8f93e705d5266633187228a37146cc028561131713942e64973930e265c22d88bb917645b205bc1f314e1016605b801d00b22bba28ec3450a39251ec32989f2e9e205a147c661051d20ce28c8832885319bcb64842921ad24de33796c925162894bdc8a99294120ce37185e1106524d63799730923717847e349179e5e5d3c30347cf8c0e182403087ce88471c0c370842b0a5a108c79d428f8e0e5fe47c4828e919b251cbbe840908ea4c1245bc3b92e1522ce1c28f74915f2e4409b8ace85070364242828308e51d660008758860f05dc0fc83072a8522861c28fce84df16840a789af3155005e1a1826f25aa56c400b488f8db21b747a04865a06a3faa367c009015a1b3a3dcc70704ea1ee2431c18b0b36288a41cc235196520ce24489808fef54bc7e38163191e41540ff85b68fb7121423947b98cd20a3a3a7c7f701c50ad615a86c28a3b147485a44ff8826104471d433f8b3e179420f848705b6130211fc187067e02d41dc82bb0b4606b43868065065640744d483db047e14046e3865709fe0e949618fe32466424c91f82f7277113fe351947505260a5479e8f371e563cc479c8305277108fe19f8187016a0cac4d4823f046257d480e80650772168c2f889472efa462c20484750912121c33c86b90c9e19a438a96af10fa052442a883703c217fc0c586c50d8e17742bf89171a650cfe76a833f019a01942f88dc730e61c341d284ff12ba114c1ed8501030e446c46187b92472144435186b12a364b0c7eb845f246e12a4340874f1f4d0cfe76a80650e1a0cfc1d287b8867f19a43868065074a230c0c381ad067e0f6c6e3911b247648e422d8463246e3f5c29a93f905360a5414490f921165f549169205008644ba138ca8304e11ee62f889dc8e9f097410f94628e93121c01b46e7847e092c7a88a9a8da34fb47e546c38b3a5d541ce45418a321502357d2c302124d3a324d46f3106001226bc3dd0e92223a0c3c065030d11660c7857c874f41d431090a8870349a43109218830f3b541d381870702116426b864921ce635409b97788c9336c46b090411601135e22298d5177911666ba8be30e9e1bc4c1a8b2a87031bac98f887b110a4a84426838109ae116478f44d7a63e2214426887b254221f43e584d70c9247d4aa78b208c935ed47d944d7888a2f64c178bae87034c7c44387f301560f9c6e88d6d17b6398c0c792d8830f441c38888870fe621f43ee838109ae34dc6738bab030e335226bd7bb300e25f222cc97d0e5e17521d3c3a709ae166c324848931525bd4388887d110a1e6c3ee884d0d5e144c7e18c8f0b4a062c0ff86c320aa5f9422c84bf0d02026c15586d12a061b9c0da8bce8dcf5bd444792f101551b4636885d51a7d1b4644781b508891b0e00480ad0a491abe26b83a70d5e61b4056c4890b36192428c960b287a54bc0ff86c3097e02b44d38459218d1b0e35390c721811abe38684d7074e166c32486cf00121592313d5a70e923eda1c0c38119f5147ebdd8d56874f1b0c1d384d70a3e1b0c34386270e22221c3f98885109a1abcaf98c6d2a9e31ba313c5132a5e16944ea888e8a3f1b443618711110e1fcc442884d10fa209c343851f0d5e189caf98c688c4f294c31383cb13d1189e4be89e88a3f135c2f8859b0912189c97a84bf00b610cc2f6851f0a81189e26b85f1077627dc313888f0d4e16944f646c38dd61bc436146d18d0e1b9c61d46cf8b36122498786d10d9e163ca798fc703fe1a7422c87b3a18230821d3c687074d1b9e5c9966919411b0e3438c50872f62c41cb95f68d5f312caa78c488c4f4c3c36886cf0a81156e28985419f8e54bc346977e89af019400c82310d0a135c2a08657279a35da2a0c01904624eac00c82311aca15046c697f905563544ad0855a8a83219419a8d5089af1a1426b86850dcd135e32b8cfc87470174a3381548033019400c42fdb06a2c9200cc6af05fa0e8c0a280192516351478086ef0c4d0bf637586af028a1c441d187b305fa1ebc94580190dd61c443ed887d0f36338c703854109ae223a2a0c5a50b72383c4a5818b0f7206ce09b81b289af0f341e786eb0e2221ec417887d0f961e6c48e80192516271c67187b90d8604dc2a093f103720d4426b8f428fb721ec950887d0fba2e946028bcb20323e2c7cd818b149a302a17ec6af028a0bf23d9c14500324a2c5ee8e5b19ea) (ReplayFast.packedGroup 6 0x2eb490385cb29de183c2aa91370d222eee901810b23351a463488bafa0d6210e07f919a8d232d1c906921305f2483c26680ef011658544218690975b2d1c906846917532e0c7df4ba7968e48345c680d91e921534903845108d200847df8b8fa58a466a5c6cb47229a2e0e082919a96f71edcab74b4d94ea0a548f64b47821a466a597c551226d2cb67df920d229a11a42e5920696370efc9e7816495eb5adc806847e95df08c49454aaf83c20aacaef452180ca34720cfc19f0a42323a15ac3b905de0b9c05782b4955708c48994aa98066620c0388490919761143e49303276653ec4659502954f142409f94568e6f1e743cf92fb0fe21cdc1a84a438cde528215ec2bd1c45287639283b90152636452147bf8f7e04cc9e887c90f964ecc3f68a1d28f91efe2d180b5077201140f042bd9e520af455345b38b661efa42dc5ab031e216a15ec2bd27921f2c55442bd9cf20f1415e947d0fba2aa63f68aaa857b08c4557831b05560af465e89ff06922aa2557c3491cf20f141f28f630fda08c43ee947d05560b1465e8aaf1da61a1479189c115512abe1a4898d15512aaebdd8e78955339e41e28d47183e28bc5bd42398bc2166c244851904711036206982e954f01946a34a9b934608fc4f94a918c0a10b2542cb1516fe63d45944a799dae37d468a97611c8929a62d893ef1fd5299e2c5937a94b7137c7d841318db21b6c0984a3d8a6a60224eac9d5140e5d3c22a989f006605f479649d593aa34bc8f049d58e42455a3e8c59b0fa256924cccae512cb1a1456d44338a5a10ca4b0c687157123a6047949a84a309444b291dd08da3e9245ec5710b8d21961fa94a08f2f16ac829474b846229a239bc2cb07d51c2ebe5874a845308a49e846a98dfe26621b9c6f706e65db4990463387a6383230ec5df0cc61bfc8f945c38f96209c2e1455d904e1f2c3cb438d8aba0e3471645c3869a1b24b59438d9d42377c1c688e9078a5d2c2e18e9b0d1a17844b182ab2ec208c4304955b0c9e568474f45c3871a3a7475088e91bbe38b42c28e9f0e72170c11a95451ec61a3418d93a08b8731e41c68e9d1d42377c71685851d3e5a5404e8d790d1a16364bb95a68b0b194445245839db602722aec06519fd0e3634c838d08470214066438d862e1ee475143178bce3e74a3d42df839a0eea12ccd0b279237aa123c7cb106e0d2c9e486c91bc63784afb8dea823f1c4498f811e843b2ea46118bcd2ec22f820d0ce371d523af46848be91bd2063c8e9412d9d7a38dc1e28de8823f1bb475d41118cde027e0ed9581013e1244a50950509ce0e34ac786b8813f076c08f86b90cea182404f821d2b021a6418b860700c21b8c04c8b2d0341027e0ed811f0d7219d4304860700c2560434c86bd0e720264088812d04b2144c4a5809f048e18dc53c8f870e161574c10409f83b6047c35e87250e721ae433a8259301e560433c86990282044409686090d1a2a344a585a50a2608c445e82df013e1cdc44988990fe64a943e583e72e7a33e204fc4230b06027c836909b212e118430c8eba813f027c4b083352f81160e84f8a9124e2129464a44239cf62f8c73e96c71c72195484f42df8eda253c05593d7134509660ed811f0d72560433a860729121822096c1db023e1af435c86752b021ce4303860900c21b8c04c85c28223076c08f86b90dc619d430486070b1a04b436b81112c02068635e87390ad9055e7da8ce88223076c08f86b90cea181c35e8739301e044454695f08223076c08f86bd0e7251b4c0786b92b021a6433a86090c0e554c33c820d0a6a02641758111052201948dd876d13aa253c22280272452432c32a81372ee2352a088c609022206840ab41d98fd2345a08fd505023e226cac0809921e60762122c259048a00da0ecc32b2a0a047c2c2958f0dc601941dd81d882d304540b44001800201fa128d2211f590766a51896282e31b4c36d981f3039047e2f086090bc2560404c811f0e4e1cac0ec8422813f027c61d411f83b60b7c354958109ce412cc2a86e32c7a07643468607081202f418d8099151a094c5dd828b224a05c40fa811f02e63a5cae182510b0505ee0bd8b2d02f1160e5eb8bd517c621945ed425187ca1fac5c7863304a1108e2c8852104a50b7e2f097da83b3162c2c1950503b6544435a867505be026430383f700ca2a1405e83bb04a607640a4955286b72abc5558ab710ca2aa20d0c1a104a50b06ac786b683b75284a82806107ee136cb1082c10bc20264371868b0a26252c096835b043a108c0ed831688471b8c21185c286b71b8c2f094a12a0a136cb10868b0a260b044a5812d00c20fdc04c835b0e06170e596856c86b752841fb84db0dc61784a8296210d16144c160894b025a4b8430e8503021e042450a835b0e161c6c3af435b8dc61784a50950509b6588434585130582252c09687010a06043c0848599054e2854a82981b2b1a258c353835b2a2104b636f92d5025a2a62160d4a12a0a0184371809907ee1784b8c97e50052603c16085870a9e18dc8c88a1507761cb4353958d0cfd121e0368091099e4e52139c2f5147907560ea81c70a3909c6350872c844f19a413a981107ea2eec8008ba682a71ee40a942258dca546c2e141538bce082c34c98a92ff216842f8870d0cd245441128ea3019a04d4195901d0d72296c26d8153090e)))) (q (q (ReplayFast.packedGroup 6 0x34490885fb0946011c08587a70ff6106400a841c8217466c3b09085020f06b40d7831122e503ce7e2913681a3128c023829b240629d43b0876727221fec41189b52426233c90480e31f0a148c29d8566819313342659213172e483a00ac015027a08f2050c06502b102063ad8fca807f466c08380d901aa035c550810b20d6480c23c803f0ec2035406b80d9154241ac0828fbf007602045a3920d01de533c46e80a5240e482c2499620807f028487280d501ae0364550906b020a3efc068920f020e18b49c887551f9a060c89b81291f8a060429d9209007e260c07940a181020344907865922e607ac08380a10442035406b80d9154241ac04581051f7e00ec0859203168e4834068920f099618b47e58b310ea60be417993a3242647fc15c86790576237490540a181aa035c06c8aa120d6022c0828fbf0076042c9018b47241a034490784cb0c5a47b47e58b3105921d4c17c82f32746484c8ff88dd0cf2482a040c571010202848b9884320d606bc8cd90e5020a042c064805d053d03260838571010202848b9884320d606bc872812301a2252c0ae40a1810206b408380d529a502065a3920d01a2483c083862d01de210c835808b233604140858fbf2406019c01d8081007e48240648181226e08acc489173071e085405092051e9e1d72115c8450f2508560859203020a3efc083862d094e0e3c0dd886d030643920c0c1290aaa3f12064c0d1007e4824907810703d607bc0f89173226e48141c4956a8103466c082884320d60344907818101920204348920901e703cc905418181de2d1c906862d01a2483c265884320d6466c0828fbf0216480c23b8215240e041c2df853b045644dc0c0920505ee0aba23bc845107d08ae068920f01b214ec29f94ef24110856251973f21090346068919a82f70fdc90540d182f6041c36d86d701aa3cd40828fbf042a481c0688377226e060c87285350acd034610a920701a2036406b8ab124060354550906b020a3efc08386d70dba18b45a3920d1e6a3f343a887b708ee124c24c920b07ee299c8b9838f10da06bc872812300be00dc5fb822b23da55bc8ff44778c5a3f343a993a3020e035c2fa8a75057611da10ac0d501ae0364550906b020a3efc0688ab12406041c10a847985760b2423bc2bf23da47fc11082b8842b2d1c90684a304290e3e08386d70dba035c79a82bb057e0e3a0bdcb830a7605ec9038b47241a3efc2a69209008246120bdcb47241a05ec2648f4924110e3ec4791fe82f705ecbf7919a82bb06b4032815c855f3efc01d808b0c5a03bc4cf417ba40a034406c80d723362ac490182f7108641ac0828fbf0076022c31680ef0aa2277489b41079706210c8358b47241a0abc90484c91f7e05ec4218fbf20d618b44228493020e210c8358b47241a126490584a3240e0fdc53391730b0e034406c80d7055e48248cd8ab124061324036902f1e6a153c2a886df226e19d40f390ed24250abe5dd8107168e3cd406c82af0a9a0c6cab387c10c761ae2157c54d0c62559a083cb47241a036406a80d7241e132c8cd810515423efc835810702f718b45a3920d01de55ec7e54107820e00fc90480d501ae03645a3920d23362a848358f350932128c905920708ee53ba01fc0d501ae03645a3920f23362a8483581051f7e00ec08592030c5a05ec90582af007e484c17c8b89241a128c903920305760b2415f91ed23fe018427b42af82f6482c06a80d701b22d1c906919b154241ac04581051f7e019c0859203099618b415782bf23fe19e490982f908f2222c2da869310410abe06a80d701b2466c550906b020a3efc10ac62d0da221a20bdcb47241a466c06a80d701b22a8483581051f7e132c1f98b47241a1264316847d108a204a083d20f020e4824421906b233604140798691241503ce0828fbf00760e3c5a3920d099618b4882803f8216480c0828fbf011601b45a3920d099618b407780d901aa034479a8493094619e433a920723fe0fdcb1082f301e61eec9cd87bd0eaa1dacb0a803f03d644dc0309173024e05ea079c2bf05e601b4157956f042a47b454c884501e607ac0f79173024e44da1c7d2131776022c0368b47241a132c31680ef01b2035479a82f90e7e207c40e881b23361d549d1884f00de16b4082803f03de48148b98fbf0d2244dc01d920b024e197424984a302f25f5c903838f316e4b5454c44f7a8b2293201fcfbf007e47b2083d20f0ee613dc905810720d604045394107a41e1dcc27b920b09fa3efc0838a73a4060be417992130cf247fa27ecb47241a132c31684fd103e21163aa8fca89ef2d1c90684cb09ee207c3aa8bbb0c5a0bdc17c82f3240a21148358fcb175121168ff8b47241a03f47df8845242238ac8f682db1ead21169098b47241a033c180920689ef18b45a3920d01de13dc24c906b02022bcc901477381022eba27ec62d168e483407784fc81032d1c906920f099618b407780d90116020489b806903de213c3b9881b108a13dc24984a30932481c90592bf0ae216fc29d94ee81032d1c906920f099618b407780d901ae03448cd810510be3efc901803b1ed60202348cfbf00762d1c90684cb31ae18b65a3920d0c5a48442368ba88c5b2e345a3920d01b21a44067862d240e2cb4aaf810701fa482c539920320d62d343ae87f51fa51a465c680d9174e) (q (ReplayFast.packedGroup 6 0x5401f8fbf01e205740d791730002138c1fe854d0aaa22ac907913705e2086c08a81ef25ba200c3ab84d92706484c467921080033efc29d8011240e01048728015241257bc00087510ffe1deca4680cb139e5f24597415d9f7e03c402090e50022481c025801500a60714af7815d039d0716029812700824394008920700963dcc2a68493241e028ca71821a824f010400880818ada0204106406fa5a64822017d0bf0a7e1e14404948c802301048728015002241ac01792d3241201bc906805301ea06bc8cd9173288e3efc8a680010ea2034489b81c5055a483a068c1271f89004601f84b10022604c9064011807e12c4ada805b01720fdc2178f450be2148c02090e501a23efc01e81ad03f64b4c90482bb0132005423180f900fe1d4c3bb87a50286044c0088245047647b20b5c0f12af1014e906804121ca010c01f816b063e0d5490480530236481a029c4c900a50d5607a804121ca010c00a854d0aaa483c89b821b022a1df49d18777210a028c0a192070926148c02a9470863f05ac90680f500824394021809b063e4824969920b0932131c051875d0ece1fd441184fb01a24b4c905920d002a481c25e88d30ae2171c90785a716810c7e906804121ca010c264831f240e014e251845b00a50c7e068816ba41a01048728043002a3efc0b584a5039d05ae90680151f7e3f7490380f5229a11b40b58f492422482c90795830ec21dfc10d8241ae9e199c2b6421b8082439400a853b0aaa63a489b41fb807e12c48bf95550c9203162b1980e805f14ec02090e5002a00fc017816b31861554907913703de5f2496e87571f9a046c7df402f805e4834037c4db09524f0c8cd402f805e03447df402f81ea090490484c90082439402183f70a760054843807f0ef21e543a887530eb61ffc9d188230886004c18f91370aa2483c8cd802f22e607ac0d784412c3e028c43685230ae2124c15d96fd085a031410d402f8a760fdc904824101ea005402090e5008601fc3ad882309921d443ff844300260c7c89b81fb0aa2483c036808b013200fc1aa84e701da00bc178806f24090d5690484c900da484c00a804121ca010c07a807f0eb6208c3aa90df24061cfc87685b516790c7e00a908725ba13247af90bf22e6483c9bc8a66848313bc01f811b229905aec61803f241e090408d816a8483138c969803f063e4afc2b882410a064832120c53b0082439400a803f0996155489b824109ea0abc8cd906b037a45fa18fd2d30a76138c25484b1241a41ac07a84cb055e0c462aa9136855f022c02090e5002a00fc08a81ef10060bc4455919a82d73efcc6192d30a760104872803d002a45cc1888493095212c490682af20d603d489b81af02d6028a188d55f0bce4afc4a5842d0cc2554a182c03f28ee5e2cc2d43018ae24ada179c5752c3d0afeb6f940310f10ae62b881a8855f15548a6423d83ce00543bd878f109e4dcc0c982f107a208ae1b683d92409085690982f92405073e7e680f12949072e27680ec82d7538c7af404180820d8a0aec03f09261274b8c8a151772482a071cf85008e128c3a7404182ba48340e5815d241a14d490381cf0a46005401f8b35111a3efc02096df0ea21d4c3bd87f901c6105c904801307e2482c96998c3167a14ec2aa920f0b6a05ac89b41cf807e11a44468fbe839714d4250920682bb005401f815d0a6a072ca3b978b241e3f0c87095ef24ad072e0ae803f302505ee99d8fcc82bb05748cd8525039a08320aec59f21c21c9c79a9678802b466c106919b002a48340ae8f3502f607340e7967882f7466c00a920d02ba3efc87281831fa244da0aec015241a056e8cd876f21c20834040810b8e8615ba040c363266a1b54c554015802a08348cd4015802a466c01f81cb21ca02047df8183299a44da040d3f9002900ee55282a6802b3cd400a9207010244dc08580db01d205ec7df818321ca017c29a803b07ea53bc8fb92e108a615242ef8637024a28f201dc015240e02040bd8fbf226e060c87285352336042c0f99173023207dc90281f9241e00ec06d80c903ca41ac07a808b09de48248a6853f02ba482c1fb815b23ee61041c686012b4a3e3c8ff8679242658ac182872f1d764edc7558e950c3e186c1b785732bd1056e835919b021607cc8b981f9241e48240bd84ef229a020489b853f02ba482c0fb92050076036c064806901ea022c908815b240a45cc33c8f8f23fd05ee8cd8015288e481a0aec4990705056e90992230a51042e01d8a7123350346a23919a810300ec86f919a80770054903919b288e00ea029c0f506aa028a01dc015240e0a9c14f860500c23efc029806520d6466c01f8a8321ca060c89b81f50076124c24c817b086100ee01d8b390ea64e8c07a94270145014e277919b007e3cd4ba6811b1f7e453414f83f5210214b429a90e5030644dc0c0855500a5005683580f5007e128c00a845b08d2119c9048fbf24220a54961829b23da008490182c914ea233c3b292130f8e0be418f4015a0d6128c023840909de005406880810216026490584bd07e2105c03285230056006c4ad815b027a4392085cfbf094603d48cd80c92af60c02040c0151f7e41ac3fe808081a300547df920320d6211425187611026207c43489b5057e484c8ff86790cb6482a029c62908a900568358b8f0042014c02891ed21ca) (ReplayFast.packedGroup 6 0x39340208d9705761a1c3448edf1d7e00ec771866d2aa21ce4a5097b91dca12a437b86bd0636012a01dc70d00763b92025cd971bf60efcc4e83e516360aac3f5896325423b943468f1e8077019468d80411dc6365c3438edf0bc24a2c01d82311dc25adc34c98a90d12012c75f4041808237ea025c31b0cde43bcb304041ad2a3b8c02080651a3501060a282bb066a1a1c76f828f1dc21bb4388887d0f962bbc1a5403f9dca39340209695013a00fc6cb40419c9a3b8c2c28dfa807f1a34ad388990fe65eec6fd403b80ca346c8a1823127561954746402f8796594200ac3b70729004606d81ff026200da000c04b1f7e00bc000920b0122010487280150076481c008853b007e483c268805308d611a4908920d0aaa44dc08a81ef01921ac440180f72405014e01f920f00220104872804b1f7e00f401780150b82086a01fc0110a9a00ba008c02f008200fc033920d00a601b4008920e80a7019c906802f00a611441ff84570076481c0258fbf2336010423592111ee610ec068406d808243940258fbf007a0054041838d0002482c268806d0076481c1f880150ea21fd423d85b9167901b6033920d005e00fc249947680cf0004905803b240e012c7df801508d25b7c15f87510ea61fd404d88d30a4e483a029c03b240e012c7df802f0002482c00a84dd09d2483490784692dbe0afc1c687510b4e135201dc02f07ea00ec29d845109d2483c46c920d2dc65d3c0258fbf2336000490580151e6a014c0c097d71a5e223c8b986290b2e15d4908846d1665014e017853b11b2483401784e9241e44dc0f7804b1f7e03e490980e901d6019c000920b01220104872801500a61d443aa877b157608ac0b4405380963efc07c804121ca00f400a807c80770104872804b1f7e00f4017801500a6483407c803b1e92483c9b3821a807700bc120803a80a700bc01f9477005e124c02994a9226d014e01f802f00da41ac26e8001241600ec067921309a6012c7df80530196483a029c04b1f7e03c402090e5007a00540f782af2f9245cc3be81af31b900ee0258fbf005e0004905804121ca00fc01d920d09ba2364029913700da41ac0788011241e13440f7821b055e1df48b9879105e501b625a947680a752a4017403ba422012c7df802f08da0e34188801500963efc908846d0082439401e80f900fe1d443bd875509de008c017919b007e5f247af81ef22e6483c274803b1155012e0ad919b000201048728015007e511c9fc906b1a4212f4032805315b606b40d7813f22e62cfc0f988310f46269a017d19b005e07d48cd803f042100be017804b0a76466ca2380410101012e0438001241648241f984cf01da00049059209226e021c02583f3099e112c017804121ca04540368091002a00fc0b690bf1ebe636c1b6920f22e6481404a8a9f2446484414a91ed009211f440987410432558c8ff404b8002482c1f984cf1eb500be89b92090002482c02090e5002a3efc01e804b005e03044c1402f809600bc02090e51f7e021c89b81150002482c90483f3099e00548a684652422032c90790bf01db3d643be40cba336005401f8f352f1612d42599475019241ac078892b22e606fc89d404b805e3efc04391372412466c29d853f241e07e402597e52299012e02090e5007a00049059209099e0054025920d01f255f2025d2092336000490580152596032c2b884b5127641ac40987551f9900be02090e51f7e00f40439137022a00049059209099e466c00a92072bde00bc025920f0a7603b490692cb0ae224ec4098755010503b6000920b002a5b7c07c875b1046151a065c03f2f15021e02090e5226e0454000920b2412133c8cd801501da48340659207093a41ac0438fbf2bde00bc90781f9009614ecbf2404b80965234060c80510124b743ad80c12f91021e043919a819744dc076920d092648248cd810720d603cc078804121ca0454000920b099e024400a803f2f160c14907817b03de11940658802820f44dc076920d23363cd47de81d303a2511cb3c40ed89260004905919b007e126424a906b240e016c7b795b50e3e06b48b980ed01f203cea238fbe81db079c02090e5022a48248cd8001241603b43be877f0f22121c0ca82f10aea483c0fc8aa109da484c17c82ff24060b5c8ff40ed89de010487281150002482c90484cf00da466c0488015217e483c0fc94471f7e453401e807f047a1d42068c6670ac9032e90880c98d621a8c10a409b902222f4469406f8b9e171a008c54d09d2140c22895690b8e166c7ba8fff0ac900068cd800120d6004426d84ad2785004690680cb002201ba01dc0e7241a3efc07c8067007e00ec90281ed054e0324559869f23fd004600a8011240e026c7df96df0eb6208c3aa80f900ce032c000906b01e644dc7e280d103ea00748b9808d01da07ac90784e5205d03b62648011240e026401f939505e203b4273921311d20be48ff84f92406124cacf40f38992032c07980150022481c04d8fbf2dbe1d443bd875501f2019c01f90bf241e0c3c190917305e202340f3939481e701048728113022a03ca065c011240e005406587512dbe026c7df40cb8a76004490387ff0ef63e14904854d0436483a04dc00127f241aa000c0110082439409380010136041c029409b89b64f0c7ae83628003049c29d809b01160044903804121ca))) (q (ReplayFast.packedGroup 6 0x4f243e587ed2f76358a133c2671bc90a9e0a2931e851f12dc177426784ce0a9c5098e331d720a3c3e582b78fda5eea147c2a7051e2cdc75c8fb72e663a3c2b1838d0b7237fc752428f9d720db415b889311321f2c3ee87f3223a4a5c9f1823114060a3a15bceb917ce38cc1e28a2f166d0abe81195a6855b54fc1c642a79d723adc75181452b320a9c5f38137166d0a9e7198eb91d6e1bac75181450e22221c3f9887d0fba5d7411883c52b424f8c385828f85560c6c4ff8c7e84cf01946824239824e54120edc18322b5014e413883700a5026e11c8d3b0136076c69e8145047234ec04d81db1a7a073c67988a51a7d076e38398a90d32179c37082e50cce1ce4a3d872306f6224204dc1db047234ec34c809b010a34e411f809d1a79076e68881db013508e611c8267028a5a5469e42679a7e33cc0e7826719a21becc7a4267839e23f46798cd11a7e1bec11c86150796069a124c88704831fccbdd81ce847308e469e8d3f0de633cc425983884735a543398239007633cc69f8cd10796340c39c809b0de6073c1ed809d06561a34ad38893112a2a4c3ee88591a721a1494b824908263444155825f24c61794b57824e847319cc2b18d031a4e10fc668860f04822b8a0edc685152634e204dc09b1a7a19cc67982390bc2340c1338d3b013634f469f87392d2a334414781db0636102c99a87011a4e10fcc798ae283b7528435e84a903b50a3e04d8d3d2d2a334467982390bc234fc33e868d2e9106d608481b484cf026c69e82458d321bfc39c82e50cce5a1211ccd390d0e30d204dcc350472026c52142398d0e34e204dcc35048a094c2048d3f0dd6109401d809b26aa5fca04dc2390912349cbdc809a84a71c34c0742458d12344211ec51300e2436c43581c3191d017e02f91128217042c10641cf84a6073c11e8e190076378c1228e170caa01946708339301e2f22122c23d039e099c01d825329aa603c2048bc922d209120e7c2530cda099c11e803b161e0194670813d039e42e2133c2312516094a001c59f000508f611e8e1904a6378c0328ce104ce3564378828f1c2e1954387887d0f96598c945428f80ca19946704267847a15b4129928b049a24da11ed6950479094e5878e1b1bc638540328ce104a6386432b828f1ba21c5443e8827054e221c3f988850f16220c42b868718ba099c4df89c30dd60cac1568231135263ec5e48e17026e58241f58189079e0f3407b93850d1e10f456142ad8b3e1c5443e88550d0e31744e294e92c3a1b1c09981370bfe3f3c5e484090dce0c92153c03b04d7104c8d242539c2a099cb4a8252847b08f41358e14847b158c11e8b0e84d7094c135428f847e09aa12ed46f068d094e1298dd10ce61ce40328ce11ab2386c12e8c5d046a2bd212ece1b00ca338439c86e125622f24b6a8b0e84a708fc70c424580ca3382120c16713aa4944503974f313e3f6211ece051bc61ce433696952ec6356411e8e17087e019467082410f92598caa842419c0a35643ea882f0156151211ec6a90c3a29fa115c3a72165086e4648b9883f73c1c68441eda3c2475c22f8fac83d74a4c97c41c5826e3052088c493003101b63428b0680cf2bac0f58add00da019c5728ae315b2071457486eb0e2617840438ae10222246a0e2c06715ca04ae39c866d2e261784546840b2d921adc2e886bc80cf019c2b3406d83d601b44cc866d2a0a528401485e10b764bac21783f5025501b656d8ae900da2b949458689038907ae0f581ed15b507ae0fd81eb15d107ee0fd8ae5084a085633694a083f7158c0fd8699062d08463368bbe83f72b5c56c81ed15b62b7c575859f15ce194c21f81fb128e2b541e296950ce60f6c93441fb916608348f08721237d07b65718aeb15b2124c4b28ae509e607b4574866d0ac62b7c53484350d1a0ef404f89f483db2b64375952b2f0907ae0368ae503a31784b6c411195d20744289868d00da2b9434c8ae70caa0f7448e83bd0b4a54bc0888fc283a31a345748ae30ace146434c8ae70caa4d2c48e88850b4a2134a97978515b5019e0368ae903a2167c03341d180da2ba439c86e10e5a00244b041cf88125282033cadd15b2104c5718ad72d2a159c56983cb081a019c570407f8bbe198c37f955b29aa1ce45f782790d5101b65758ad700fe25f4328806d15cd07161268ab8836b1dbc515860c835f183430385e304a50606336980e82f70194684416dafa618220b4c3db071a18d4064415d96fe1bcc542415b831e232a098cbf3173a2f0cad08bd2824f0b044b1410798c233041e28c7281e71b8c54040ed94ae1cca068d2e32785033e0328ccc819704e409b8cca8193416c51a926508ca3fb2060d8750bb5026e89992ec81130f1426b40878a120e5a041c513033e156ca8d88068103015c09081c302a901fe1e28ad480db2b5c3dc8ad32ff20aac4908ad480cf2bac28c8c8f031654bc2d280670fc2225c80b8ad480cf1464a9785a5191e062c5718489115a21340339515033e122485b977d011202c44038407056e058a033c84d0f3e2b8c54e85d719ba06d2029c509120901062d183b9016a2abc4c6403f806a008412e403b80821ce401d8c9b007e3b841958950807f00ec64d8a93007e3b7a020c0411dbe00ec5498c9a80833b8c020823f0d0a3afa025c3c5135d01067718e4d1dca05144528dfa8077) (q (ReplayFast.packedGroup 6 0x3240898715123a21f43e587dd0696492a089ca790d0a0aa207bc0a101a704b40fd40a18e2a247443e87cb04b1018e03180a1217a0b1c03287090012034c2d08599025e147412585ed0bc217bc07b40d380c6028485e85ed0bc217bc16380650e12002428886e50a721cb403082a5015a034c097851d01ef12bc01b40d38a2214e400480b52eae2a54069819b270e29c48a984be80c7028485e85ed0bc20b1c38480090a221b94ae780631146147407b853108621cb4056812f152a26a40cd8a7081ef1444070c071315604ba031c563014242f4163806500121444223811300e214e4c55810b00c64fe4ad740638032037400485ed0a76018c07082e7028228dc03a86b103d9038639285ed057619dc33d82d70d76006415e94b32026038414380df13ed03861b6963701c206847cb845f232503860b880e12332468c39e91a081c303dc8da91b9029a038207bc0f705ea4b9c13941719f323e8c7d78c771f49044e004805b2b5d0286384806501420cac00485110dca574c451814f03d10376754802f1a1237a48208be8814342f4004811301ba42f42f682c727b602840a0411380ca0b1c85e814902ea1c24aa0817107360a1c08940a1a17a17b405082b3058e4f6c22980e902ea1c2400483df02e2608c17740a18292028400e90bd0bda0b1c10293db0a66114cc1382d4840b052485e867b20ce417416b8149014242f433d82b3012e0b1c03280090dca19142cf84bb14b6172408940dd840a17b42f783df2a3e2674bd093e701ba03ac02b960f151e00dc4c8814921d1044e38486e50a2200240f48175070a1b6cc1182e70cee5ec408993da83d3574c1c28bf7205a0552089c6db0d7243843848535001208342b1853b0b4a15440af839b2a8207a413c888105ce015c33d815502260f340a282bd146e3af409689351d610f36106836d23c244d48f281ed1d4d028629a80a0877b22bc61c41cb83f2072a1dbd2d3256a12f2065d8eb01962ecc09e8b94874f2d2468a8ec7208237d21d2d3a9020a111c961439785260e421cac727071f5314106438980ca026a0f5c64f0ca60aa40644073a7d607ac2bb8072830744ac7d18183219d0e0e030856886df1ce4339963a86bf104cb9042398e724ac2108c333281e4c42093c06d04221c643818aed00ca019c11c8127162108e658b806d04221bfc38c87030e2e2c4c576806500ce177411c868d013a1adc55e831b2d722c0a11cc06d04220dbc37f87011626073c58b8b0b0dd23fac44a88590c4a10fc01742118166091403640b380da2c4c39c8383160e08e40598211162219b42108a5300da00bc3368b170de6073c1b78b03041a47843179749087e2c345768b0b0b36272c11b956084232c5c37981cf00da0844586859b2ac20d7c51f8b0a86bf00241af4211839e18bc58b40b387062c1c03687390dc2168c0598b11255e0d7a059c1cf162e02cc58685ab16260e0c58382390de61cc444b884d0ba613bc449882700da1ce41b7866d04221af4391842114a600bc58482970ad6102446340b387062c1c2d1806d188e2af40598687162220cc2b340b38b4601b46238abd042202ca11cc68d00da1ce49d0868d07062c1c58987a900da0e5c1ca94b310920e3c11c8b11005e1ce41b786b10e4600a49448297201610fc22f838916150e5e583868d071e073c2e984ef072b01b43469676871f073c58b85a50b5627b4586438980da158c58488b5104e15ac3438b0d0d9e2af21c1c06d07061a3436082398e7219b411c4383839e0e0c279802e8707073c58b8b130de629a4585802f070616943988a572da10e0e036856309260e0c3428b110cda1784aa9438380da158c58481cf162e00bcb888b0d0a3241842b08685162219b4432910c86df0dbc588806d160a194c1228b1286df01b4b4a806500ce2bb43278127aa0a08c40368739024e2c5c47d8b02810f01941d2406d810e0e0c442884d00da2c2c58b953f039d0d7e3438abc810f2c54043835f1621021e1b78b1480db2c540368b11251608c4043814515da01949e68066810f00bc1c18885109a021c5839785039d0e0e58b931f1629021e0368b11162a021c1b7c02f0caa108c589408780da2c442f0836f16122c5c58a931f039e021c2a08b0c86df01b40e88b1080db2c5c58a835f263e221442688b50d0e2af403681cf0d9e553c586435f8cae00ba1aac1450e290d1e37892fb10fe5a24555871084b7158c4e3402f84b60194033811f00ca096c133928b0462019c01793cd167500be12d82670cda2cf439c8b1900ca5a540338af1005e1a3411c425b9632019412d8b3d160a019c19a83c52f81096e12d8b3b167a0194033823515820274b4a8b050d1a1634578425b84b62cf44528b0484b71c346f3402f8dee0ccc23f95a7005e08c444a831b22261f6452f824e8303060412d43398dfe1c6c48b90fa864b1bbc3878885109a54fa190c82b0d950c7e51b81ec81c7116c071431782722452188c3f908650c1e0fb8306861f0434bc541e783ce6242001c90f00050c1601884e085ff1c141af42a58bc20a9217cc6f7222d04be4d6812e85e70ee447842479c1a1b242a1411f857e099c33796952a0a1ee4118824d2f7224dc23a838d05ca051408f887d0f96091c9e4848912ad0b967588ebd1bd229dc71b42c1acd2377215fc2671b0a19bc6a795050462) (ReplayFast.packedGroup 6 0x62ac0578430815b16842b186e500121cb4c078005010e02b405a8a9500164ba40f9938707c255d4af38a9b1d460b1caaf82e08167021c10140a987e6133c22540a7a7ea0bba050c6851e1d018e0a292c080bf3bdcc55401bb01e055402e805e800b1c24288806500c61b6c1a18345000a04cc00d80a7016602645a78037091e0ff42458563017208c405093a9278602a42b081f90a3502a6198816106fa3cfc01781850f0e1e343e58887069e0d5468440a18172006c0318343068a02cc0328005013200dc1fe81550b42144424780e50db6002437281df05b602a433f80d301421694bb788a681a71c24a4188750ac1028603186db01721444059801b06860d1404c803707fa123c0728065000a055400485a103be0b6c05480a102ee229a050c0630db602e428880b300360d0c1a28099006e0ff424780e500ca00140aa80090b42077c16d867f0d1a029c5a7848b0152140c9fc82310ac604cc19880dd06f63cfc05080d281bb4fe41c88231052623dc069814501b9034e71b812d2f82342205cc5110036018c1a28065000a0d0c0598b4f013200dc1fe81550ac6168424780e509161b6c05383310e120024372839301c202e433f82b301a60df42b085a501ee0b5c55881de81ef04cc00482ef0c9a02a428186b90c9e01d406e8e371bd234247a58ebc81bb1c549a0834d1a16055c98e40d3855604cc00480dd05de193405485031e7e099c06985fd2379037600482d703be0c1c53840b9801219e4a5182e68167001429a80b28143051405040b380ca018c36d8343068a001400d80a70cfa1a0c04b803702aa531435398050a9a3f0c2aa85630b42113415982ab0d1a04cc00486e5301e528c13880b304620b6c11780d301720a440cc40b987f602e415481450e2a5874442809b1a262134bc240b98172051438a887d110a434c426809b2f0a345cbe280f681a7099c05c81452c3a1ca205cc68514f102ce1a2815501c20bccc2580810c9a0dfc10340a780ae1a0c04b8037070a107cbb2405781321d2200dc00500ae034a002c063068a0d0c36d8709001202cc057801b207201c4002855e8037006c03186db0a2202cc22392bf0cfa13ac0108709119e1314229401b8166092c03186db0166008428884470172042c1598563015e006c032801901fe029c027805b01ba044c33e978f0e123cfc1be8561039601d2089d37b0ec64e341be8f3e821719fc871868281ff02cc069c0090abd02e603180b3015e006c1a283430db61c24004859920724194038848d2d7e001455182ee815f006c00494c5015e0d84b5f8a1d05da2a5a059c063068a0d0c36d80090a2202ccae7803701722d3c1fa86830566034c2d094c5143a2e2c07297672ede5bb2072c345061a5dbc95340d380c60d0c1a280090166573c01b80b907ea158c36d8b4f0cfa3f3c032801906d6083406e80e501c2034a072c6ab2211034e069825081c34fe41b292c281a71b9429882708173018c1a18345001202ccae780371f9e0e4c032851100e262ac2b180d300120d0c1a295cf006e1b6c07083fd089e155433e868d00320af406e832b05de4fe405c80ff02ba060c0728411074e2fc2072cf271e361a5c78740e18012573c36d98052ede4e34815848b15460df48ba40d380320374004834503520d0cae780370db61c242a6855120ba4b0cc0284e50a36600c82e81f9101602e44b98ab48167018c36d820b00c61b6c1a1834501a603940328037067e02cc1b581310ac6403c2a6810b06861b6c1a28037300a0fb41188331001214ec4c580d52e324b0cb37811301c20aac19590e8826314c403186db06860d145a7868305b60aac059803701a603941b5867d09da01941b483f5067e0fb411883310a76158ca1f980320ba07e496180e1022759c445d8759132d039600485110b4262ac07281e08167034c031834506861b6c0048511129602cc2d098ab0a1e03965a782db0d0502ce0318343068a00dc19f80d306620194059838b06fa158c000811306d20834072411380c602cc1c5837d0002158c1a18345006e0cfc069833100ca083480780e584620db415d814b01c2205416d91aa81c308740a28715026221f434287cb06962e92059c0e101a6252c0318343068a00dc19f82310db60cc403287090a221b942b082ff0ac60fd41fe8f75089a2f1433e868305560b4c16d951f0166193c0a294a1057a0374b5086531cea0aa4be040b38e4a08c407293c30d460424a5083d700ce02cc955897b23ae063c9bf849b1685039635e827d072d0386069894b00c60d0c1a28037067e08c436d833100ca1c2428886e501aa05dcbb792c32cde0bfc2b183f507fa3dd4341872505a61a0c155867d0d1a5c6435e864f01c2044c0b881a101ca37d468a8bf120823b1a0d0c2bd0de602cc5b88ab507662da20b8ced701ca2dfa089c71510fa1f2c08981a102e224720d0c7dd0f960d2c5d58ce721fe34da0b8c715110a21342d5978501ed044e1a5809a81ef343cbae8dee81c300bc06e80e501423a2c7408e8281a7018c1a283430db61c2428886e5012a00dc06981ff02ee5dbc17f83f501c1034e0318343068a025401b833f031608c436d833100ca002428886e503464a9c2d098ab0d86158c24682650b165fec7ba85a50d1a1a0c15582db03c60c3cc3c97ef044e09c407b8145057a07ac06940f781ee))))) (q (q (q (ReplayFast.packedGroup 6 0x374046809101164134828904501ea1cbc2b18a0113b629bc52383bf29f6268441e87e320863d541cf897e806719e401983b92e09038e07e80f68067039445b80dd0dc2022c20192bf2c421244511803301de06acbe780b901ee03f485390a101fe038c4f740ff818a211c2e9845b01fe128451d40ff818a211caa78a0e81fb038404580f5215614fc81d40f78116427484b90330a7e293c52e85ab149503be07288b701ba0234045904d20a2412482380ef01ea4114808904281eb1cbc0708a7d0b4e29ba077c08d0116158c100976f208a23fc3b640e581ba023404580e503fe07e481e40e5916e03744c592d10dc2214caba85890dbe1734045809109da13a42f390af2146236ca6e861320e242b4143908e81c729f41e281ce81c3279c52e83c5136d03761dc970b0e72531405a808d012203744ed8a6f1476291ca7d883d0d0a1f8c5458f55030225fa06ec3b92e161ce4a6280b501a60314423954f14521a1453189c105b65542069c08d0122023c4f78a61039e00ecace9548818b023404793b3018a27ac5379549137503169d99303011a0244047857d0afe548c4ed40b983564afc3708701271a158451180e9118102be83990b10c42429a056c927014f1bdcbc1405d9eaa0172052c08b0c2a186485586790731017e2f0860705c65ee40b1809f0d16376c1f1405d80ca25e202dc13900cd015e3428687047e015c6218c672c32315a02bc70d00ae08fc2f880430ad9015e11f80a500ae1a146c495f91d99015e3428dc700be104c3a686c50cae1c5443e88550bfe08c405288870fe61f7402b823f030e1a1c02d83b900ba631cafc8df680bb01746c8405b80b6322202fc0a5047e061c34386851cfe361c32b929d10fa221c3f980a704624eac02f40a78fba321c1dc8d87318e37b2052c23f0d0e46b411f81870d0a319c4f18d651c520ee437886570e9a13fc02b87130d8a142471e887d1c7e21543ee859d1266123472385ff15463724118919505cd02560328cec80d31a1471e405f80ca343202ed331110e1fccbdd8d5080b732542028c43263e0f2c43e931d0fba16942d58c8b0b3a244cc318c5680af195c352405581d61f6a027d50111dd011e08f8d088087010c005820c808700140438043009e002c002804700aa099c342805680ab5b348de90570016001415d805509b6140c0848f9f01be11acaaf8669238d015629d80552385011e02790570086002c002853b0576470402391c30932015c02ac055237e17a40cb91bc80ab470c07a808b00aa46f41ac94cf08ce1d748e3888d0aaa153414d9357224e47148d791bb00d23d3a02ac3f52d95011e0278043000a002415d86e5008e46fca3b810f26ae04248d782ef23763e7c17b805d1e2646f42bd91c70a6651d2023d1c1009e415c021800b000a002415d8055008e5a1a02ad719142a0f848dd90e108721b947cf80550a6e46f406f849d00af099c0c38e8880ab1acca3a91af238e0bdc2328b888087013c00580050012144429d820d010e432c82b8057237e01548e0805b0086166440740438a760024002800b010e0834865804f20ae015c8df80552382016c1f984cf00860aec291805f237a02548e180f50932188c0524095810e0834b8c8a150ede05e41f088ed0651017e82b849d01c6470cb8c8a1507c206948dd88151472061c5f8405b810e08342918031005600740199883068246f424e80e323865c6450a83e1237628e40c38d8f16910156002800b041a021c0278057237e415c29d852300b6015401998830ec646f407191c280ab0014005805b041a021c0278057237e415c288853b0a46015429c91bd01c6470c255810901be3a8a02ad46f169e4adc02a97b31d45016e043820d0b32286c03882a128de2d3c54c8055003223b494140578016083400280090a760aec2aa854d00ae026427192bf2abe2aa416380711082097202bd127238a07bc865811520ae022c8e084d100ae51dc077810f26ae04248d791bb11da0bdc4014057a382449c8e281ef2196045403490570086001c8e180f505b2126417880a50ec21dfc0b7805714a246ea02bc3d5078e391a003c8152196470c8e2905722c6001c8e0404f8016013c00280570c9a1a5402d853506b23a8a02dc005010d015e002808700160014027820d00ae3a8c1ac80df020651da02bc20d009e024cc41946f1f7a016c8bf803701aa4d5c1fa817911da00bc01382e08017001400485110b42002c02b98ab03c202d404a870518225d9c2b080c507ea017a04ac00b0b42002402b81e1016a144413798ab015a158c00286e50e5a0a948688087018a5bb47a297190cfa3a8c35090fa80af00141ed853500121684005851104de006c0a881330ac6001437280870e5a603c7518057134627cc54d86570d0a07643f496751bed015e91b8fd708d211ac91d86ad247d006e9d492c301fa077a005c32b001605240a881c3029e001400480a705de238c39c801b010e02bc54c8095006e0ff402b848f1d464a9c06a9719111a3cfa057c00b02a2070c004814f02920254053803705d6001447187390b42021c28886e5100e0accc54867d31fa1b7c13b86a12e9a0354953854f073902b6a2392c301fa078a005c5a10ac60014043851131560024372872d301e02b4057802107ee0fd418186a70d423a8c87d80e1145603f400540af8a22) (q (ReplayFast.packedGroup 6 0x34c1a480a50fba000c118809122de022a048c0a501a6007c386823f000a15b2001c4930fba3d5400f83490a4620dc3e58855011a02441a8834b2d1204cc36386c9130a000c0a2808b0bfe102411e857f1375034e3ee8f55069226c4344892d0d0a2a4c04540b9803e08fc4ca40a5814a029e03287dd009e023404789532a9225fa052c01f014a1f747aa96ad003e1c3403640a58fba01944d98f5512bd022e7b6896e80bb4a2c49688370f960234048823106961a2436489b10afe5ee424489ba800726c400189b2809f007c0278aef13e2015c0328aef13e2007c3dc88db0ee202e2027c05d10fa01944aa801f279a013a02ec7dd00ca02e2027c715028a262200fc01f117201944aa80a700ba013c3ce92fb23ea5a544c4404f803e22e403289550116029c09b808d036d007e052801f009e0194492404f803e0294454801f014a029c02e808d011604dc0d8879d25f647d4b4a8926803f0194053805d003e019ca8096950f3a22c497d86872d122bbc46a401f80ca017400f80d30136013c39c86730f421e7c42887f128d1034e053808d011604dc39b81b0818b4cb49f140af8d0e099a053c01f014e23ccb4a805c814f007c03288ef014a239c046808f014e0b2c95588f4814f007c05288e700ca23bc199805d0116023c1618231046a554448640a5814a007c04680910116029c537891f015e291c2848d4c815f0174053801f123e0294537808d0122022c2b18a5d0a163532053c0af014a0174046809114c2031401d80a70f324c0c2c08563149d029ea8080a6818b148c06940b992aa3d544d240a7814e0174052801f1212023404894fb0b02240c2b18906815f029400f808d012202bc48f89090afa029e41e87e3014d02be0529501018a1e62052c0a513b6007c052891f014a54043cc93b31eaa02b6032897e814b007c05288f9015a02bc02e86e1011a022c39c9855261e27944f089a50d0a27c4aa8825729a22552052c08d011e02e4a8087992766552405289b10d0a272405680af00ba023404780b92a021e649d995490e7261543ce882925f655443368257136652844a98409079258fa052c0ad015e029205cc01f11ea029c3ee82b6815f007c1da8009015e02e447a80a7120e1f8c52040b9811a023ca8087990f424ecc42895492a7e26da057c01f011a23e44aa89a51eaa1f843cf81b3117102b64f781cf078a0e2400f890b145e2342053c01f011a023c47a954911f1029602e859b2ac1017600f89192a021e649d9805d13a5007e00f89d3003e27f40328979014a2504046808f1eaa4aac3ee82310fda335c5198685301e2a1a052c01f011a023c032897913a64aac118823525162a1a01ac13d29c900ce09e803a803f00cc00f83a1011a0244045908f014a45e2019c01f011a024404583db0066029c4ed8985079600d2053c01f00660f6c370808d0122022c05389a1077e45f484c81c703925562053c01f00660f6c046809101160f1401ad17d014a4262019c08d0122269450089ef13120f4c9e287e10fc620ec44c857d26423ff44f585a52f22279a00fc08d003e169401a9695006626944c493c527c23fe2019c0652d2a00d400f85a5011a023c0198953014e2532019c033003e169401a9695015a02bc46f8984815f0234047978325561bcc37b8231046a236cc3d8994815b023404780ad125900d600f889b2d2a276c50086e1011a022c1ed89a1077e411439c89d122c9007e0478035015e007c04580a520fd02be01a80af2ff2236a057c01f014a007c01a80dd0172183c045808f015e41ec1ed81fd118241e441a955f2a8502be07180af01c1038e1e583d3134903864c483c5130902be045808f015d02e6045808f014a0384071907b015e02e2071c08b011e02bc1ed40e193b62804045808f21060c6483d83bf015e268206ec60f006a007c045808f30ca038406e80e514ba0294071839881cb023404785b10de626dc89189e681c300d400f860f30ca0384052c1c901490386045808f0732188483480e127be41ea070c08b011e0384071c53f2fae40c205cc72f1402276c1df89a0814b071cab04035803e029407280b9006619e40458739048a236c9d084db0cf23e24bec810f0d6200d4559975b033a1cac3b198ff04561854309906e817319e4b3b40a58cf2038c00f808b006602e433c808b048a236caaf80a521661c8484a40e58cf2038a05cc6791f1241dc0de91a8803f02e433c801e81c7038cb3b401f817200cc7c4808d011659dc07297d9003e091433988db01de40fc8288615209d03be256955681cb24f4071808d01161c8482140e389b612b4081850281731ce47e086e1011a023c05c40dd811a023c4f78a7d039e448c379824511b502e64e89160815f0e8483c403381ba00cc048808b10a60ee4ab081c120bd00ce07288b701ba1b84045803301d603a427384e307be038c07781ab2aea2304242867b0dbe02e438186ff01ee236c94a80fd015d00ce07288b701ba00cc07183b91f82022c047831920f65c14047808b1f8206ac818907f257e02e41cc853f01c1038e06e8fc10772038c9f482ea81c7022c06e808f2106039483f8fc1116e0ee483d80f52e0a02e2019c0e5116e0374045867900661c0438186ff07b6236cc32929501de02bc0d580e2806722dc33c86e10066547c077957511821f9a077c0e5116e) (ReplayFast.packedGroup 6 0x29405c8267008e0d5444387f3011e011c1aa8887018e03241208e308193011c1aa88870fe62214426806501925eec66c80dd000a0ab2064c04706aa21f40a2806519d215740428005064a0e32063c06517362f945e88bc100970d5443d92a110fa1f2c0a293c91f3656840258585046616ca05cc091008e02bc64280a517d6099c1aa887d00ca342c2ae8e95000a38e444387f3110a21340a28685071a1bbc5108eb307ce17549b585db03e216bc17b80fb0171029604880af0ade011c133814502a602341338047190a320405289688123011c2f88065018e0db4048980f023e032206ec2c11781032615d835510fa20dc5cd868919fa4a2c04d8d0b2f72336423a848908b23402048c047018e0d5443e87cb028a0194549928b04620242063c04700ca17c406385e10cde18240648231279a011cafc8d0a8193011c03285f1018e33a42f089fb0c11011e6f480c9008e02346414047815e03741b680650be2011a06ecde9019303247548d831d463ac475e980f10c22fa2064c17b0192320c057980f0192320c92180e11b0603745f480e30f924c44c359689026625c474940e39bd203846c193b31d7a62bc13693c481c303742f8834906da011a06eca0d01932a4c13398d3143e1b3c172838c817b248450182a330a102ee18d8231056901fe0e2809a80bf076c80440598dc60eec9874007800e19b4014400781c61ce433688d701c6019421b87390cda1b8c003955105161c8c7e48059261e10a4baa83ba80b35544b4a80dc800f19b439c80e300fe554414587230da6598402c828d06ce001c9278339066d016635590ea800f554407196950cda1ce4193843700be038cb4a866d0e72001cabf828d2d920c9c03f8277065e10dc38685f1017a02ec371809313a2016205ec66d01c60a34b6483272d2a01fc13b84370e1a17c405e83db0175001e003969507b5001e07180070516554205dc2fb087202ea003c0070acd02ee05d80c90d56185c04a831501c902ee19b80e0800f038c33687390e461b4caad828d046259840b6969500fe0cbc03284370a6a5be405d809f1f8603bc47697d702fe5c6400340ef80ce00bc5ac89e923b65cbc4ba40e59fde119493940e3ad2a038c07280e30cda1ce435e84a90429039639c866d2f564d5c04f40e3886e5ee494540e1a13a3fbc32f927281bb10dc33680d387b6027cbdc40c7857e331a020c0411dfa2a4c063404181a62d7c06e82bd06aa21f43e58e5d00ca34ac0638e0927924f441188133026e301c020908c81bb5a54069cf031df2369484680d322ce3972069ce5d0796189cc178ef2818f329406e80d316be32940328d2b1cba5a540638da481bb1a1c77e40d3857a01940698d2a818f0ccc06e834b069a5a2cb99823102663bf476c81d7018d03763e587ed07ce0efc70440d381a636941aa887d0f964a2c11893c91c11034e57793cc818f1a24762409593f20e02042c56f010a394472a86f30076031c04a836f1806027204ac065012a08c46768c69046a554472740c7ad2a025411880851caa00ec2d285ab0b62392c72487010fa2264c060c6730e720cac1b7800928125eaa04ac0950256393a04ac0951ace015c7298e550e721b8401d86870d0a31a471d92b117aa030467682b11b96218472540c1810a39442ee80951ace015c7298e550d0a38ec3438c690df600ecb4487c925425a8c2828673013a00a4346952f0e6216ac7254095812a5a54729409586aa21f43e58dcb27920252042c24531521a6472980c11c9e1984a6a97dd0d7212a4042899281831ee402b40bd817a0404ada860c817f064478e406bad2a31840328c2718aa104c63182a710fa209c8d281268007000c03540b980061da2056c0032709029e476804e814b1614632409198560964bae8c54811f319464297bb18a902362b680050add022e0329744808301049968cd680db3aac734808b00da3c5c0328b6b1a6e3c2c04685a1011e08c49e68db1028a1c54b0e94e910fa221409986c710aa2134672978508123b242ff84251e21023e9458f110cae1a1c38a8caf110e1a143f98cd71d9102366078137218a36c40a296751c25022e0368f1700ca2dac69b96ad1db901b6734806d1dea2dacb4a8db116a6384a036cb6b000614ec0328d3714d639a478585631dba04f402e87870fda21240c283eb07ce03042ed85d503de0bdc278848080bb04f42e140538a965b6a027cb29009e2d242a985e1009e2d243448a8d159d013e093804f16d201940338053301e2ad40e8815b16a9014e5bf8127009e2da4032806700a6437455a4053824e0f145bb806500ce1efc616404f96fe01b40278acf00a6603c9424053809e2b3c029928500ca019c4b3889911c258443378b712d925d8c4448f4b31e237c401b8b610266062c28e8afe80a7019402e8066809f0f140328067009e014c02ecbfd1e95014e03280670f7e2d243428a9316ed013e4b3889916e222246f88b61000a2bfa00fc053119a2124a8a400d824228f2001c01f000621f41aa805d13b602b4047804f01164a5c3ef92fb003e6274001887d0de21f5cc2880bf001a031c04696052d1651aa046c08f003e013c04592970fbe0d1c545408b800621f400f871500ca2534047808d255608c489980b9132a1a144c7405d803e5534001c0a70fba0d247aa8003125a1a1c02e808a8007))) (q (ReplayFast.packedGroup 6 0x21f443d882725420382045c5e12a0a00bc35c840b01410166045805881c315ac01d98b121e1034ea50950509525ee2066c0a5251603240668a91049a182a066ca43014903260528a93014a19bc2f0928b2df2034a05cc24d0199029602b80a5017235bc3788e6b0e2621ec442884d019201b4aa78e76819335bc6e98a0b1ced02f639d96bd0ad102e603290f50192351437880b9279a3e4c43e887b110e01243ee87d50fe602f471040c9abf243d2052c0e1018e038405280e12bf20322070c0e101ca2becafc8b2481cb02e444387f301ca0214af98d9881cb02e402e887c81c336fc5bc8e851dd502e6998899a815f03ac14140a1851a43ea045c7250bc205b4a8295e30842122448d81630626087c3c480372a5e0c142db87b313bd01b60508007011639940458b2100da02bc032808b19e2028401780b90ac602141af8687046231b441280c0815f02bc0458d6b1642395c0328cf1066602bc0458d6b1cc618cc6e740dd9e7e00ba05ac50706424ce2045c08b016a028403280071a61022e39d80a10172037439c92b1016a022a06ec0b50d0e019461940b5816a1a1c07e80e500da02840708333079603ec706856301b9038605780e081cb039407a80a081c3038405040e58d0e02d603680a10172039407780b5001603ec08181012d2a36aa081c0af1b59040607e80ef017202d4005806d01f6028401787392d2a19cc6ca94c904d502d6057810100da02d411880ff1b3e29dc6ab40ff86660f2cbe040b58172040407f85a101de0ee4072806d0206367c77894e5026602d2081c10100da16c453b88df1aad040607e8eef015e36ac1ab83332c524c3205bc7ef07cd02d63428ec3016a02dc4d440ff80da03f407d8d952656367a077c06d01fa32ac0778ca310324cac46f8c991892096c05040ef80da02842b1969501dd03f603680ff158e03f43448b4281fb028407e80af16ce2bdc2f080fb0ce25be207fc0b9014203fc2d08c4681ff01b407d80af15ed03f639d80a101721a1c3428ac704722d0a07dc0fb079602841f387eb2542569c346864709de59da07dc3cb00762d943e6973281eb001c78240ef9892326401a8ac681cb001c05040afad2a028603680a1017203d4c0780e5263e03bc0578f0c81df028407a80ef0172603c6d68e0f067639941e597f9055648bc1d640f581de015c05040ef8142051404680ef18da229462d40ef81420d5405c980f0d0e039673287af1c1d02860728ec701422a4c31580e581720394c078f0e81cb38440368e67078a02e43438cad0f7e019469a40e3882600ba070c0071b5902e603280b9000e03bc0708ba1013634c403680e5199e038caf98ca70fda3494413802f0ac6347c68c40e380ca019c070c0b92d2a03bc05c806d01c230245da8aad06660f2ca728e0d01c6158c60040e180da03ec05c80fd1b562bdc0708d9f0ac636542ae87ed01e9038609b80e081fb01b407780b900ca5b54a7288df16b2158c1d840fb81de02e40038c0b16ce5b546d640f580da147c077cb2101de03946b580b917b201946788a650ac6395a077c0e51ad601b45ec806519e2021409f820d02b20f6c6e783d321990396b4a80b980ca03946788bd91cce03bc05c81451b9e1bf459040ef80ca33c4036928b046224fc6e740e580da039478482090e260924072c0e51c22039407780f501720d54442884d178e383cb3486871bf2316c0028e032a7e01b207ac0ef01ca17840368bc72cd237e4945823126624f3443e88851aae1f2c426834b2a7e0cc485e8e0281df03940328cde81cb01940778d3501ca019403688a505f2051466740ef81de08c49e487cb0fda5eec03640ef81de03d207bc3bf0c8d03d6606806d078a28bc02740ef81ca44cc452806c81cb02e41aa87af00d902e605c81871b59018e031818681c704dc09e8bf481c32994a9f88490f964f446ab40dd800e3bc205cc0b906da061c0328cf506662f7437882fc8193019467a40b9abf20db40c380b90c1e1bc44f985eb307102e61b681872bf202e41b697f9055627cc0c68e20818f01946a240b986da061c79240af8caa00ba052c06519a5024607d85da811f062402e8786808f0bd4185401584aa005200fc5ab003d00be048802f048a011a017c02f1b0238d4047826700ca341c3438c81005e3aec02386851d0e160c057402f805e0246b4a8046805f02946c28e390122019468580b907722fac6f58379145e00ba05cc0a50df602e413385dd00ca342c02386e10e7255843428e8b0b464c3c2cf8beb00da2a9c74a40b9812210dc02340a5817208c4023800704ce1ce404886e100ca19cc04e969500521a34063876d2b36224c3ee80a5256203245cd809b198e336443081651a0103263ee847f1afa353c5d8885b066a5fa44318d7a814b1a1405240c7817208c402380912d2a358c0328ce9013a1a343b6972d2b3502e6023800704ce024430780b9015e286205cc047000e099c048860f013a5a543468685015e02960528d76815f011cb4a809d065619cc39c80af0e5602e417492950cf2093c26040b9813a1a74b4a832b06de19cc16e84ad0d0617bc13b8910815f0cac1b7828f2ac10246023800704ce38bc0488047015e14f439c86732d2a00a462080a50d1a1adc4f6831b18fa4e9c63d40a5879658d4acd409198ca02bc047c007008f02447518091015e) (q (ReplayFast.packedGroup 6 0x14d43848489093e04bc28e40559186003c015801900b20194450842701322c7410681450e1a183c38382750cd2469c2ac919720c603342b685350e8e05d428e91b727d26332024c409001e0834461802b024a220c4068059028a0db4017870d00aa183c13a8669234e465c8f282170ada14d4134853b21b21ed49b8804910121d44054846f08e2478407c807700fa15541eb40559186003c0158019084e08340258125110a213402c8145002e01548cb808309de030c83185db059e32c2041c8c3001e00ac00c802f0b3e005c25f82d10f5603642e5825080ab230c007802b0032167c00b80650776032408782d101ae11ca015c02b00aa0292030c7cb0f36012c00b800f00ca0d445d28cf5186e0b340dc40558056005c007806507460154032802b002e5bac1a1822300c20c44c3987090141015601588c300aa3d74c39405586aa005c041402b8cde5284461860300b219bcbb182432c22578c58e810330e5005e386808d00b100468c092730aea49b2007c059001e1c24c39400f918602fc29680590e1a023405f8253009600440078c708023230c02c8089017e109c0328253002e5bac01580ad033e01b4025800f196232ec3c18c5e801f230c044842700b2005c20f806504a65bac0158225015a2c7405080930282067c0a485a10e1a003c008819b00aa4f6c2b640558b9a4efc02a401191860524044841f084e01642d0987303aa4f6c0ba84bf09ca00442e6409391860224213806504a65bac015808911860164213841f163a1c34049400f8112230c213806504a65bac0158059083e2c740a2870d095212d400780939f124bdc1ae400f801e1a02015c08904a6230c02c81450b42012c04b802b012624e4400921f001f1aac351800e817f022446180590b4261cc0058f5d0a221c240a78149305602b600b84068123144c0364089918601641aa98730016094c041c04b010611243d790ba8107012c4b64071937a01b202bc07100d9012e02b804b0e1a0232035c58f00d9018e4a5806c80970194035818706aa221c3f986870106012c61497bb1875012e035814b030e020c3438063170a012c5c9406380d6061c1aa887d0f96020c9e8814b005e1a1c09b8abf030e0d5444387f3110a2134343896707ce17544a283eb00c60f0c1e084cb09ea02b2041c06b030e0d5444387f302961a1c62983e707d60bdc4948885109a051463183cf005e219c04880ac80d701ac343811d00d63da402b815106a901ae343806b1292318c035868718ea17c402b868700d602fc041808900da1224c548cbf00ca1774376819f0912168c3438355110a213443d85f118761d1428280172a5e03bc20385a50db6546ca8a80fc811325141aa88870fe6221442681452c120fac2ea83c3078202442d480ac81071b5436987090fee32a4524806c80d71a1c02b8355110a21340a28089039e24bc035808318b10226032868700ae05140a9809b18521e0c044806c82a717c4343805706aa221442681450f5e31bc4988abf23125a7c041c0832a9e01b20a8c5f10f5e11220a5c68718de073c0c38355110e1fccbdd8cb68263130c3d58f3e805b0db43f4832c803f103c01740159cea04c400f8f271c3e0aa400a8eff243a1bd44bb8734802b387c00f806d1e4e005486e8c1a802b007c78d8e1f066a0aa40368f27005a005465c87b9057a084c44987cb0fba4f24162977a803f0aa470f801f183604c45178b76803f007c28c80651a86052c1168f27191e387c154818b02a5052e00f8e75002a3c9a00fcf271dfe387c37a8e75078a007c080d6350e69007e0328d43066a39d41e2859d035a15c42d285bd003e1f2c3ee834d06965dec1d78117009208640c581950b261e4c3d3823b0576122411640bbab661cdc0dc401f8fda054200ac01f1d9e002c7748e1f005a3c6cbdd87ed0fe220dc426801500da18fc2848579092e4b1a00ac00b0e1214645bb8ee91e362a242ea805d0b4a350cbaa833d002a040200fc00b1c3e3c6c5bb97bb003e1fb43f5806d0fba4a840a5402d9b7a387c03292791e36350c05d85ab305e594cb978893113208c416587dd197200b489040bb9a8649e403683230b3a14642d285910316055c06293b5017608b20abcd430316387c0a9ce75018a1efc9da82cb1971007e7748317003e306a0a8d7bb1ce9052e28c8c8f2a5e062c2d29016818b031480c413180ca350a096c12d23ae11848e8412d88ce116c8f0412b800e10b2093d1f7147a1784069411f9f1a15d47fb40699cc2047cb4a8d6900ca33bc33980690e72049c72d868718d6091404e80e500823964014868d17ae177409587c923ea2c7a095c6f725425a8c39885052a5e5b9a034c069024f001c08f412586aa016208fce5f023e2c7a034c0691cb5047e08f81251cb5047e129811e824b1c3472f868700ae0234635411f97ae0164032814519de04dcb3a8dcc822b1cec1c141138e7629b2087c73b04e1042e39d83e8802f1cec00b41038e761f3a080c73b114503f639d878081f71cec32040f58e760dda077c73b130103ae39d988e81cb1cec95840e18e762742069c73b0249033639d892281931ceca3a40b98e761cb2050c73b0dbd022e2cd806c80b302942f08a8d014a19bc052950501720294a5080cd0bc21c34064980f00ca4344069808b0d1a5bd4a8282312942102402c871300da) (ReplayFast.packedGroup 6 0x14d42ab85f280fb609c03ad23702c648e202cc0050ac6021c01b806500b2003c288809707b648fc8fc8075001619a4043807d01ae46ecbb583a51fae05740b092370b9648e203ec0cd030501d62b1800500c3021c04b8dc080b301942b1805900aa167c00c8005016608dc06440598ac6002c002801900aa1444a8d804f0a024b0c043809707b648fc8fc8fd70d6201ec916829f1f12502c9124019800a158c043801880ab00dc2b18098809b461c9478575251901167b2911902ae445201bc66f2942158cc07804d293e00140278037008a011c0da80d107ad0116c07804f010e083402490cb00ca011201bc037000a155c0bc812919ee541201bc42b2ec6158c002851101b601542ab8173174600dc30482210141015606a811b301e012a026c66f0a6a5282024c087005708348e1401987b6025c91d4015a00615d480340058ac60054b088015301e005400c949f009e0194002802b017e1a2403e402b802a0064106802b0cde5d8c86c802323dd011603e80cd00fd006600c802b944a005200cc01500ca603c0aa4017a48a3f7c0b1924c802b01942b180150b3e006200ac563002e003c00a8149029e0064002895d01f2127a00cc0050149005600b8005002a04cc0158075009260f405280af026a04b40af8125287d005e2b1800f0d0e158c00280a50ac6001401580171f9e1444a8d8563000a0124026849f0a3a01640568044802f158c0028055005601840268075002e03340498fcf0a22111c2b1804f093e14740c58019036604d43d085a510a2175200bc00500ca01d40158061009a144402785db014a21242238fcf0f36005c24f41838d0e0182053c0a724a905ee029806c826b04b40464107820e1a6a088c0e30df10236087806a80fb023409b807c8187402c8028f94816f02dc8ee91e902ae3ea205bc0b702c200bc7d640b79f4a056c8f040a9a12248c416491fa814f49642ba917a813f3fbc0ab9266808f020c12280468107011c04184db3151020e041842b084e011c28180a5140a1a6409a409980860292041c083008e02640078423008d02662f8988328de2d3cc544089822201aa041c047095262a2025c20d010e14d40534047808e02dc0b884251526012c3448054808f011c05b8171084a020c549868900c1011e03280b702e21094c078a93008e01f40468093011204dc0274047816e05c4212971901862a4c04f80a9257602645188689008d0266bf280990b62052c8ef40998d12026204fc36d016e193c0b88425142a5c641f096c9013e2a4c2f089de82ef16c41e58246816f193c39c8563000e05dc1b684ef00ca1dbc0bd8183016e2d745bc913900ce2c945b683330b620dccb97965304be592a05bc0b719ea351404d8d2907965b5c0a5816722be225205bc6fb066602dc0348f010796069c30a9748816f052c05b8e7716a6388205bc167030a39ac1e5915f016d06160b3833306da27cc44e418380823c9478c8d4116ea39cc2d8833302ce633a0bdc013008205ec73d8b7d03032d4c712417b82f639b404d8b6f2daa059c6098a59298a20e20bdc5b106da253c9f793ca82ef5a540bb817b0ac6001c0c08d6f1b7e368c53b8d5a8303004c0bb417b800e004c6d941778c9e5a546da8dc30e72158c02085b109de35c42ec884710a24a843f98feb201a0faa0bacafb00262bf20b8c0a90026003a0b6c16124b505960fc864a805f1184017416388be00ba0b0c463005d0576234802e80f701ec017407980f200ba0adc46d005d055e232802e82a7119c017415188ba00ba0a6c46b005d052e21f802e828b15c4953406d8b2201b20a0c59300d904c62ca806c825f120c036412d891201b2092c5c500d904762ce806c82231664036410f8a3201b2083c5f1082902ee2ed93172cd90226046807d01760222081c411005d037e017872101bd03f618f802e81f31a1c02640ef911a14e42b340d7811a08d404940cd89e600ba061c10d301e083a00ac687001f003c00a407f801e01fa05fc00f0779029e00780a6809f003c02740ad801e041a054c00f05790296007822c8133003c4dc4097801e268a049c00f192502360078d148113003c7224083801e3b2a03ec00f17e101d60078b9080c3003c65a4059801e31ca02ac00f1981013600789428097003c76b4049801e3182023c00f189d00ae0078c38803304dc3cb40178a3a062c0d940138ca600ba007c8c3001e00ac00c916f1186003c015801900b20514017859f002e0194450820d0026471c3348049084e011c7cf804b12d6172cc7f80d904c1012e007820d0026230c015801900b205148e3859f002e01941dd80c8808f003c0158059028a471c8c68111002e1eac662828920ae46bc02380008093230c007802b003201640a2820d238e19a403288a1005e167c00b870d1ec2609c09890e101bd004e007820d0096230c015801900ca228402c814506da167c08885230e1a012402a98270c1e09d433491a7232e475c10b82690ada153402687ad0f6214ec2aa91eb0ff24b7489a850d0836004c0b740558092003c106802b003201640a2802f0e1a0154096831f23d243847b04055801e00ac00c8049041a012c09288870fe62214426887d005e005c386829d0532053403a84ef1ec204cc2ed8061059632c2024c00f118600ac00c8065114201643868427009202647a280550ada)))) (q (q (ReplayFast.packedGroup 6 0x17745f18073023a02d40428091029601ac89f409986660f2cb9796530e960dca026c0990099016e42e80cb0796232410d805b010901d603a8fd6816701b4013807d247902c6920811b1fb502a69ab94ca80d74b4cab3806a803b007480f8cfa806700cc0e7809b1d5e00ea016c02d0fd23642053c5a70b720322051c0b317f5015680d8054813b030402a408d848a0152044d33500a901ee623805480f3027402a402980520152028c71b00a900e63808054805717e4044400780aa00ac39c80071b321a1c3428039188900f60598bf8807303946c3402b81662eca011d1f10bb500768129752803702141e58cca803301541d097d110e205ea006c0b3173d000e39c80548003470c1068055000619cc02a924523860034000925b004605440a6924d1fbe4fe4962801d004206bc08383ab076e1c043914003a38600340019101288e3f7c01e8055288e3f7c0d6800100321c74338842d092603840b590908033511c7ef81ad0002020c7b38019212255540e981bd0071006602a80f1293a1d4c9d180a3092604aa006c003000a006400680568033015400b801b249a0014291800322020004298802b0e3a1c6400c8fdf007a470c10681ad00f2052c5b78b27009245ec08b81430eea1de43bd878f0eae01448a0937301ee064a028c20d2eae4ba4bb5800100ca014203cc20d2eae06b4974976b220200f4002852300ca0004024917b022e050c3ba87790ef61d5c7af914100a307d442f81dd01ea48c41dc822327f647ea024c1bf017100ae00b801b249a002c00cd4472385005e7ff8054801b000403e804880070004001801724b60034002853525a649140a68fdf27f222347a68d2120aa2d2c5a28b410b624962006c055002e496c001800100ca0564ae4800d0dfe1c8c2b38549003249143e2814d020e3f7c1d580b10d5d006651e8a83024603ca006c055002e496c00180652ad2557c00c845501b21c0444687231fbe1c940a6808d248a0034053401b800a4b4c00095691aaa496200bc05500ca005c9228003000219c433595692abe496400d80051aa9006e0ac8817020d006622b8453000a5722001c065249a000c00b80dd2752470a00bca3d00f22a0a001c0550002019492d800b02a2014444692450a6a28f452a81590242168c00d87272d26009c9ab923a800301940008fdf00060c74015801925a6005c51e8a83010601e602a87190c02034a01cc0a70281006601580652386000c000831d22d6159c106976b0a5e00640dd8165026100ae02a80652386000c000831d22d600ac0e680390e3a02e201cc0550002000c18e8065000a57243808fdf24b605340939244800701548e181f500064ba4bb58aa1212229c49188005005606b438080011fbe01e403d854b0aaa005c041871d007210b424980e501460454075875d23f62dec913403980aa000400185551fbe19c4041400380aa470c697825b0acd00068e193f9020a000401c92c280034244c3c81f7247608340d68003000209ec140923101520bdc9cb4003b0fa4504c3c81f724765dac08292e9115645ec08c81e5288e49140018a2b23f5000e1b880031f020fb41f787b1249a4b74228853b02dd035602a80df01f90346ab08054819301540038f1d0192004c1228f20819301540648065013618f402a8b73000a3bec0038f1d0e721a1c0b38cb70c86531460b40c980aa001c78e803b01c60194b4a867301560f6c93187c316e600cc88540b3816602bc064803b010a329ca9f884725423fac3468055000e02745c340c980ca348c0578d9d016629945ab40b380aa032405980592d2a3662064c0b300aa021406280c92daa001c77540c980aa001c5a840c580aa001c29040b3816600ea061c3a100a902ce05980bf80ca02bc0428d231b3a21741a98e0081670154b4a80b3017e1a1c64b40bf8be202143438c9d188a02f601b88de8167015405980bd2d2a364a05ec0bf0d0a02f205fc085006e4c9402a969511c902f602a96951b0d02ce02a80852be61fac95082ae815f5a5402a408f82ba023a056c987132e054443790d8814b038caeb4081824202040a2812f0979028602a8fff06ce494204cc5ab021d013602a87010b4a16ac2b0811d2abe01aa019c033013500c601889d7061100560268097013202840a680151f21028693d8575230502660ad8153023d025e04b815b02a63fea04bd007029a49fa026c0c3118a057402640838016020c928409382b612e2047c13d011d02262fb90b8810f2dbc5be85b1008101f603e977516e501f62dc807c8107056c926407f82a205347ed407d8b562d6a038c67300a901861b7805480b3001c02ac56f000a15b2027c6f50e6a16942dc806280972b2c06285a50b72062c0314049917a4962021c59f000a0244096806f025a00fe0488088806f16942d58070803314bc0dd80a70111003e0b08f7721f9002e0058157005e3f7a005c16d1fc500162b18005001e002c030400f80aa167c2b18037007e05c4382864f001e0014288808707b6025c05e91f90bf648dc21380830032056c0178fd7247218e4664403f8ac600fc004800b00b200dc0028087041a010c059859f052a03247cf804902c205748df91bd0aaa012a01fc0050ac6021c2b18005007e025c756403f80b2144401b80650ac60a5433480550b3e02f4027803f000a025c1ed8fd700fa) (q (ReplayFast.packedGroup 6 0x8600b8067013602bc0bb8cd3147e1a1c34680791849005e00b8c2900b21a1c67a4017800a0214033809b00b233d400b807919f61a34534806900da02ec5cc800b0b564c6200bc4ef00c1005600280be8023023c2ed4005815e00141ed80290022023400a976b25d240bc22b801700e200842d885ab00c600fc0f989d930f205a200bc011005208342d080052ed640bc00a808d07b6000c22b80170042169c0248062804301c4017926724e6511c0a89260802f00a40088065000a5dac8178015011a01a40208b631b52382c69683e706761bec47581a706a61fb43f897c10316098c09d87dd109a018c1d685d50fca5efa00ac01500b227ca00ac011002a00b4106800301ca446a00ac011011a253c014800509260054bb58d2f004e518403893c30a6a511c00980cd00be011200ac4930052004404680052ed60bec0668103145a115c93b4011805200542778005002201a431a86468023001400a801102124b0c01092b500e21dbc8708057002e00a42d391df23d605448ea4011802e0054002807100520f6c01285350a62011c01883d700025f4418080110c6a169c8f54031802a0094023807107b6009c8e64025802a0014012402f813e49ca012c05100ca013c06a4017800a005445e84df20aa010cbc5401580aa0014028807100520f6c00a86d90dba14b429780530a2e024428a80170c6a009c2d3802f27f201ac01296e50572111407d80ac805f025c1eb4025800a0f6c014807100a2005436c86dd0a5a14bc0488515002e4fe40358877117e5b940748025005a03ec17d80cd10e5005e00b806b2dca03ec01891cc802b01c4032802907b6000c00a85a10b3e14cc2988037005e005a01bc01d004e11140168137019a435200ac071002a02dc01b801500e20144035889e802b0144038800500ca0f6c969803f02160364074817f002a00e429a811b0096284403e926e809747340ad8fa0807301c400280ef002d0056002805100ca4b4c08580e902fe036401f8071005218d401385a723ce033401680390a7203bc0408014807301c429a811b07ae056c7d5403780a2001403280370226115201bc071016e01c4001802f80721af2014c0ab011a0014014804100d2073c6d08efb2e7600dcc7a40298052073c1ed800500ca032404d807100a200bc025813300ae22f4053926124e60544933804f89ba042a025ca4527a2062c3e492a1009d00be00285310a5a23640239269005e49cc053853f0002452a017c4df2fca3dec0374029871200a4baf81cf07b601c406486f500ee012c03d86f50a16029cadc927324de1cd401786bf112901ee18d80c900e2073c031818b30ce1f8c44c96a70e6501de6b68b231be64c340318f530fad00a62d2975f005239c46b68a0902ce2c8a014c5a501921bd4080401980e2006200fc01f2e390066057868d0006183c0148018806f000c1b6860f0d1a015403880198d6a1adc00c803724361cbc1ed809480eb0ea4b44406d800a038c042401989ba557c200845280030064000406b850a0002028c051000100e614b8000806f09fc00040318062054c0a892648063497c017925c802f005c018815302ba3fc2018cfed029a49c200bd25f1fce056c931400f8002030c343800f189600040618687001e30fc0388003002e1a3435a86b709de0c6c323872f0c21005e00086870186003c61f808d189a1bccc7a8c3c801f000403084ef00f21a340388003018617c40468017070e35c40728d6d00aa004c1068a69001e01a200bc685002e000404680790d1a030c0188d8d13563542018c00100c213bc00180c300ca0394018864701362edc5178af88063191c0e740178002023403084ef00f21a34038800301861a141e28d5d1aa203944e6801314d201541068635001f00dc8f54001815e005c02c800100ca01c4044803930ee05fc0be803101ce0cac3af400180b20002005c11d00f5000605a856700ca0004033800500d601c40058b5d15f62c945b685b10131002e03880650002019c002806b002e002c0ba8013164e021c04c400b80e2471c00b80052ed6115c10685a10002003c036807500ee002a03ac005000208342d0806d002e5dac22b800f000a115c0388083001501b6054976b14f64ba4086808911561b54059400f8152019454193a9004e01d2000c00500d6005c032807f2ed6115c036800115064ea406e400180020014bb58457041a003c005c00508ae000c03880890d7a1b5419798ab0812046c00580b080db08342d080a92ed6001453d92e900ca28b40868003011222ac36686d500da0e5416f83a50be6440c2d580aa80ff001400b807f140e02843b791bf237a054403891c68143001400b807f140e000403891bf005e471a03fc065000a01ac00b88ed150646f403f800101ba0574ab484572b223f847f291fd0e5e46ea03fc06511da2a0c8de8005002e627c038807f238d01ae03580170142034c29d814b018236fc0098071238e02e492840d380d6000c038808906c600e478080130d0e45148e3838f2d550286050808900722d8a050c06b0a76052c5bc8013000601c405040c18a76052c0b3913f224e02e6bb5845680d701ac00b8b7c80d701ac00b80651b863c946a48333030201040028eed01c65c72035c06b00d202d601c808880d72cac6ba801700ca059c29d8e7b1ce233ec73b833314ca) (ReplayFast.packedGroup 4 0x2600880070002006c00980190022001c07186870bba1bec02c8009158a2afc56480bd142d002600280010666443caf4850900160d6c004897b01160342009c0110026000400380e30d0e1774199801d16c62b441958075221e08c455b89a90139007600880070002006e09e83330149005e002800d01090046008800700b202bc5bc8b2522720064ba34011800a001c02c8011010a003477540118002001c199813d002e0324aeb805d1092004200bc00100ba016400c80af002d001e00280af00b2001c6df80011b322bec00c805d002f224c4f9959a800f001405780070002005c057800f1601005e07180af027a469441687d327a2003c6b0400d80325d22000c071015e000402c80c7002e026c00e864709de1a1c0308c3a8003003404d80590042006c08e8001004602340264023802e026c05785d5108e214495087f31f6e5eec661401b8036005c04d80af00b216acaa78849108e209c950856b1f6e038c669401b800a003404d80af018a348c665801b0dee1a1cb988c2f0b56002a006c00500ce026c006820d02b2009486c8027029a054c01140278a56501c4138092804b00140068067013602bc02c890110ba032c09c805b0d0e1bdc5c0806100f213bc34680ed0bb5008600b809b015e00840678d2907961a1c618895900c1))) (q (ReplayFast.packedGroup 3 0x3b9a008c0051dd90036003800d0022023460c4011815e0014006803d000204fc003800900220234a728f248023001c0468dba801b0234038820d000a001c0518001028e056401590d8801300140048085000e0004006808d17be02bc09f8b271ae20ccc513801100d100360d6808d00190046002808500da575a006c005010a001c0008dd5015e0cd473d8b271ae2253c37b813d2e66291410882290f9247643ea87ad06ea1e4481381e68013001c0468e72800f000400383330022002408880050bba0ccc00b868716ae0054650800b00e600ea004c011000e002400280850d0e02bc0068ca100c200ec27788e50c8d) (q (ReplayFast.packedGroup 2 0x640018b75006a36ea001c019001e0064000800901fe00041998007046a000c0028c91003e2b32002c00900320f2c071800d000e002c206800516dd000e0008235001200640068003000e000401a8acc803300040038f251b86006c5be4005800a00ca001c00301c9005e0028d9a802b001464f4013800a) (ReplayFast.packedGroup 1 0x19402c808d0002001c0088013001202bc00b97490d1a01e43438014800302bc0008009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38294 : (runProg 6 (evenMask 217) (s38294,get4 s38294 0) p38294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h93 h96 h100 h108 h112 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38294 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z6867,(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R (R Z4467 u96 96) u127 127),Z7569,(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5021,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R (R Z5550 u93 93) u127 127),Z2589,Z2589⟩⟩,⟨⟨(R Z164 u20 20),Z3861,Z6980,(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),Z4675,Z7810,(R u84 Z1002 84)⟩,⟨(R Z1897 u53 53),(R Z5253 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z5655 u100 100),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4082,(R Z7132 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R Z4812 u76 76) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2072 120),(R Z5355 u100 100),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3047 121),(R Z5806 u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z545,(R Z4312 u127 127),Z7368,Z545⟩,⟨Z1373,Z4921,Z1373,Z1373⟩,⟨(R Z2321 u61 61),(R Z5449 u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,(R Z6764 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3694,Z6893,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z4509 u100 100) u127 127),Z7634,(R u65 Z845 65)⟩,⟨Z1744,(R Z5050 u127 127),Z1744,Z1744⟩,⟨Z2632,(R (R Z5576 u93 93) u127 127),Z2632,Z2632⟩⟩,⟨⟨Z268,(R Z3973 u76 76),Z7013,Z268⟩,⟨(R u84 Z1018 84),(R (R Z4737 u76 76) u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u54 Z1936 54),(R Z5276 u127 127),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u120 Z2909 120),(R (R Z5679 u100 100) u127 127),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4120 u127 127),(R Z7188 u16 16),(R u65 Z418 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z4830 u76 76) u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2128 121),Z5380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3117 108),(R (R Z5846 u112 112) u127 127),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z638,(R Z4367 u127 127),(R Z7416 u16 16),Z638⟩,⟨(R u84 Z1429 84),Z4944,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2393 126),(R Z5474 u112 112),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,(R Z6784 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,Z6920,(R u1 Z39 1)⟩,⟨(R u84 Z892 84),Z4570,(R Z7741 u28 28),(R u84 Z892 84)⟩,⟨Z1779,(R Z5210 u100 100),Z1779,Z1779⟩,⟨Z2659,(R (R Z5601 u96 96) u112 112),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),(R Z4010 u76 76),(R Z7053 u16 16),(R u7 Z304 7)⟩,⟨(R u54 Z1080 54),(R (R Z4772 u76 76) u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1975 u118 118),(R Z5312 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2940 57),Z5711,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z460,Z4247,(R Z7252 u28 28),Z460⟩,⟨(R u121 Z1271 121),(R Z4850 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),Z5403,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,Z6714,Z3321,Z3321⟩⟩,⟨⟨Z682,(R (R Z4394 u93 93) u112 112),(R (R Z7447 u16 16) u28 28),Z682⟩,⟨Z1555,(R (R Z4967 u93 93) u100 100),Z1555,Z1555⟩,⟨Z2427,Z5501,Z2427,Z2427⟩,⟨Z3531,Z6809,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R Z6941 u16 16),(R u65 Z71 65)⟩,⟨Z932,(R Z4623 u112 112),Z7773,Z932⟩,⟨Z1824,(R Z5233 u93 93),Z1824,Z1824⟩,⟨(R u120 Z2693 120),(R (R Z5624 u96 96) u127 127),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4044 u76 76),Z7090,(R u71 Z327 71)⟩,⟨Z1114,(R Z4791 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R (R Z5333 u93 93) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5769 u112 112),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,Z4276,(R Z7295 u16 16),Z493⟩,⟨Z1331,(R Z4874 u76 76),Z1331,Z1331⟩,⟨Z2241,(R (R Z5430 u93 93) u127 127),Z2241,Z2241⟩,⟨Z3375,Z6741,Z3375,Z3375⟩⟩,⟨⟨Z703,(R Z4427 u96 96),(R Z7472 u16 16),Z703⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z4989 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5524 u93 93) u100 100),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3595,(R Z6845 u28 28),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3651,Z6876,(R u1 Z10 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4474 u100 100),(R Z7590 u28 28),(R (R Z805 u76 76) u96 96)⟩,⟨Z1712,(R Z5029 u112 112),Z1712,Z1712⟩,⟨(R Z2608 u118 118),(R Z5554 u93 93),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z194,Z3866,Z6990,Z194⟩,⟨(R u84 Z1006 84),Z4688,Z7830,(R u84 Z1006 84)⟩,⟨(R u117 Z1905 117),Z5259,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5661 u100 100),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4091,Z7138,(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R (R Z4816 u76 76) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z5361 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),(R Z5821 u112 112),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4319 u96 96),(R Z7398 u16 16),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1379,Z4926,Z1379,Z1379⟩,⟨Z2334,(R Z5457 u112 112),Z2334,Z2334⟩,⟨Z3434,(R Z6769 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,Z6898,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4523,(R Z7650 u28 28),(R u65 Z853 65)⟩,⟨Z1757,(R Z5195 u96 96),Z1757,Z1757⟩,⟨Z2642,(R (R Z5587 u96 96) u100 100),Z2642,Z2642⟩⟩,⟨⟨Z287,(R Z3983 u76 76),Z7020,Z287⟩,⟨(R u84 Z1022 84),(R Z4741 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1951,(R Z5284 u127 127),Z1951,Z1951⟩,⟨(R u120 Z2913 120),(R Z5685 u100 100),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4197 u93 93),(R Z7193 u16 16),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R (R Z4836 u76 76) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5384,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),(R Z5868 u127 127),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4374 u93 93) u100 100),(R Z7422 u16 16),(R Z650 u93 93)⟩,⟨Z1461,Z4950,Z1461,Z1461⟩,⟨Z2403,(R Z5480 u127 127),Z2403,Z2403⟩,⟨Z3493,(R Z6788 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z6925,(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z4590,(R Z7747 u28 28),(R u84 Z901 84)⟩,⟨Z1790,Z5214,Z1790,Z1790⟩,⟨Z2663,(R Z5608 u96 96),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z314 7),(R Z4017 u76 76),(R Z7071 u16 16),(R u7 Z314 7)⟩,⟨Z1088,(R (R Z4777 u76 76) u112 112),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5316,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z5731 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,(R Z4252 u127 127),Z7262,Z473⟩,⟨Z1288,(R Z4857 u76 76),Z1288,Z1288⟩,⟨(R u108 Z2217 108),(R Z5411 u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3326,(R Z6721 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z687,(R Z4399 u93 93),(R Z7454 u16 16),Z687⟩,⟨Z1559,(R (R Z4972 u93 93) u112 112),Z1559,Z1559⟩,⟨(R Z2449 u112 112),(R (R Z5510 u93 93) u96 96),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3563,(R Z6819 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,Z6959,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),Z4644,Z7780,(R Z941 u20 20)⟩,⟨Z1831,(R Z5237 u96 96),Z1831,Z1831⟩,⟨(R u120 (R u84 Z2699 84) 120),(R (R Z5631 u96 96) u127 127),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4056,Z7101,(R u71 Z331 71)⟩,⟨(R Z1125 u118 118),(R Z4797 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),(R (R Z5340 u96 96) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z5777,Z3018,Z3018⟩⟩,⟨⟨Z514,Z4284,(R Z7300 u16 16),Z514⟩,⟨Z1339,(R Z4881 u76 76),Z1339,Z1339⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z5434 u96 96),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3382,Z6747,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R Z4436 u96 96),(R Z7481 u16 16),(R u7 Z719 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5000 u100 100),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z5530 u93 93) u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z6849,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z6885,(R u1 Z15 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4484 u100 100),(R Z7595 u28 28),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1724,(R Z5036 u112 112),Z1724,Z1724⟩,⟨Z2616,(R Z5564 u93 93),Z2616,Z2616⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R Z6996 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),Z4703,Z7852,(R u84 Z1010 84)⟩,⟨Z1919,Z5263,Z1919,Z1919⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z5667 u100 100),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z386,Z4102,Z7150,Z386⟩,⟨(R u71 Z1169 71),(R (R Z4820 u76 76) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z5366 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5827 u127 127),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z615,Z4334,(R Z7403 u16 16),Z615⟩,⟨Z1388,Z4935,Z1388,Z1388⟩,⟨(R Z2344 u125 125),(R Z5463 u127 127),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3443,Z6774,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z6905,(R u65 Z31 65)⟩,⟨Z864,Z4546,(R Z7692 u28 28),Z864⟩,⟨(R Z1761 u100 100),Z5199,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2647,(R (R (R Z5591 u96 96) u100 100) u112 112),Z2647,Z2647⟩⟩,⟨⟨Z291,(R Z3991 u76 76),Z7035,Z291⟩,⟨(R Z1049 u53 53),(R Z4745 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,(R Z5292 u112 112),Z1957,Z1957⟩,⟨(R u120 Z2923 120),(R (R Z5691 u100 100) u112 112),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨Z436,(R Z4204 u96 96),(R Z7197 u16 16),Z436⟩,⟨Z1235,(R (R Z4840 u76 76) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2173 108),Z5391,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6062 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4379 u93 93),(R Z7435 u16 16),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4954 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2407,(R Z5487 u127 127),Z2407,Z2407⟩,⟨Z3503,Z6793,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,Z6931,(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R Z4596 u112 112),(R Z7752 u28 28),(R u84 Z905 84)⟩,⟨(R Z1813 u100 100),(R Z5221 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2668,(R Z5612 u96 96),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4023 u76 76) u112 112),(R Z7075 u16 16),(R u71 Z318 71)⟩,⟨(R Z1097 u30 30),(R (R Z4783 u76 76) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5320 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z5742 u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z485,(R Z4258 u93 93),Z7267,Z485⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4862 u76 76),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2222 108),(R Z5420 u93 93),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3351,Z6726,Z3351,Z3351⟩⟩,⟨⟨Z692,(R Z4414 u93 93),(R Z7461 u16 16),Z692⟩,⟨Z1564,(R (R Z4979 u96 96) u100 100),Z1564,Z1564⟩,⟨(R Z2453 u127 127),(R (R (R Z5514 u93 93) u96 96) u112 112),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3569,Z6826,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,Z6965,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z4648 u127 127),Z7789,(R u84 Z948 84)⟩,⟨(R Z1842 u44 44),(R Z5241 u96 96),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u84 Z2707 84),(R (R (R Z5637 u96 96) u112 112) u127 127),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z335 7),Z4060,Z7110,(R u7 Z335 7)⟩,⟨Z1129,(R (R Z4801 u76 76) u100 100),Z1129,Z1129⟩,⟨Z2035,(R Z5344 u96 96),Z2035,Z2035⟩,⟨(R u57 Z3022 57),Z5790,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z531,Z4292,(R Z7305 u16 16),Z531⟩,⟨Z1358,(R (R Z4887 u76 76) u112 112),Z1358,Z1358⟩,⟨Z2295,(R Z5438 u96 96),Z2295,Z2295⟩,⟨Z3388,(R Z6754 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R Z4447 u96 96),Z7503,(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5010,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R (R Z5535 u93 93) u112 112),Z2560,Z2560⟩,⟨Z3618,Z6854,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z6889,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4494 u100 100),Z7603,(R u1 Z817 1)⟩,⟨Z1735,Z5042,Z1735,Z1735⟩,⟨Z2623,(R (R Z5570 u93 93) u112 112),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,Z7003,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1014 84),(R Z4730 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1928,Z5269,Z1928,Z1928⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z5673 u100 100) u112 112),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4115,Z7165,(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z4826 u76 76) u96 96) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z5374,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u108 Z3105 108),(R Z5838 u112 112),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z625,Z4352,(R Z7412 u16 16),Z625⟩,⟨Z1392,(R Z4939 u96 96),Z1392,Z1392⟩,⟨(R u126 Z2380 126),Z5467,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3451,(R Z6780 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z6912,Z35⟩,⟨(R Z885 u20 20),(R Z4550 u127 127),(R Z7734 u28 28),(R Z885 u20 20)⟩,⟨Z1765,Z5206,Z1765,Z1765⟩,⟨Z2655,(R (R (R Z5597 u96 96) u100 100) u127 127),Z2655,Z2655⟩⟩,⟨⟨Z295,(R (R Z3999 u76 76) u96 96),(R Z7043 u28 28),Z295⟩,⟨(R Z1070 u93 93),(R Z4768 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1968,Z5301,Z1968,Z1968⟩,⟨(R u120 (R Z2927 u118 118) 120),(R (R Z5697 u100 100) u127 127),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨Z453,Z4232,Z7218,Z453⟩,⟨(R u57 Z1245 57),(R (R Z4844 u76 76) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,(R Z5397 u112 112),Z2187,Z2187⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6534 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4388 u93 93),(R Z7443 u16 16),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z4961,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2413,(R (R Z5493 u112 112) u127 127),Z2413,Z2413⟩,⟨Z3519,Z6797,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R Z6937 u16 16),(R u65 Z67 65)⟩,⟨Z909,Z4614,(R Z7760 u28 28),Z909⟩,⟨Z1817,(R Z5225 u93 93),Z1817,Z1817⟩,⟨(R (R Z2688 u20 20) u56 56),(R (R Z5618 u96 96) u112 112),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4030 u76 76),(R Z7080 u16 16),(R u71 Z322 71)⟩,⟨Z1107,(R (R Z4787 u76 76) u100 100),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R (R Z5328 u93 93) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z5756,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4266 u100 100),Z7278,(R Z489 u76 76)⟩,⟨Z1322,(R Z4868 u76 76),Z1322,Z1322⟩,⟨Z2226,(R (R Z5424 u93 93) u112 112),Z2226,Z2226⟩,⟨Z3357,Z6735,Z3357,Z3357⟩⟩,⟨⟨Z699,(R (R Z4418 u93 93) u127 127),(R Z7467 u16 16),Z699⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z4983 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z5520 u93 93) u96 96) u127 127),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3575,(R Z6840 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z156,Z3854,(R Z6972 u28 28),Z156⟩,⟨(R u84 Z998 84),(R Z4666 u112 112),Z7801,(R u84 Z998 84)⟩,⟨Z1882,(R Z5249 u100 100),Z1882,Z1882⟩,⟨(R u117 Z2761 117),(R Z5645 u96 96),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4071 u96 96),(R Z7128 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),(R (R Z4806 u76 76) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R Z5350 u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3032 57),(R Z5797 u112 112),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4307,(R Z7356 u28 28),(R Z540 u76 76)⟩,⟨Z1368,(R (R Z4893 u76 76) u127 127),Z1368,Z1368⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5445 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3417,Z6758,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z740 71),(R Z4461 u96 96),(R Z7522 u28 28),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5015,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2573 54),(R Z5543 u93 93),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3633,Z6858,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z6869,(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R (R Z4468 u96 96) u127 127),(R Z7578 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5022 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z5551 u93 93),Z2596,Z2596⟩⟩,⟨⟨(R Z165 u20 20),Z3862,Z6981,(R Z165 u20 20)⟩,⟨(R u84 Z1003 84),Z4676,Z7815,(R u84 Z1003 84)⟩,⟨Z1899,(R Z5256 u100 100),Z1899,Z1899⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z5656 u100 100) u112 112),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4083,(R Z7134 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z5356 u100 100) u112 112),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z3048 121),(R Z5810 u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z4314 u93 93),Z7372,Z548⟩,⟨Z1375,Z4922,Z1375,Z1375⟩,⟨Z2323,(R Z5452 u100 100),Z2323,Z2323⟩,⟨Z3428,Z6766,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,Z6894,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R Z4510 u100 100) u127 127),Z7641,(R u65 Z847 65)⟩,⟨Z1746,(R Z5056 u127 127),Z1746,Z1746⟩,⟨Z2633,(R Z5579 u93 93),Z2633,Z2633⟩⟩,⟨⟨Z269,(R Z3974 u76 76),Z7016,Z269⟩,⟨(R u84 Z1019 84),(R (R Z4738 u76 76) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1937,Z5277,Z1937,Z1937⟩,⟨(R u120 Z2910 120),(R (R Z5680 u100 100) u112 112),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4190,(R Z7189 u16 16),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R (R (R Z4831 u76 76) u96 96) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2136,(R Z5381 u127 127),Z2136,Z2136⟩,⟨Z3119,Z5855,Z3119,Z3119⟩⟩,⟨⟨(R Z646 u93 93),(R Z4368 u127 127),(R Z7417 u16 16),(R Z646 u93 93)⟩,⟨(R u84 Z1435 84),(R Z4945 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2394 126),Z5475,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3488,(R Z6785 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z6922 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),Z4571,(R Z7742 u28 28),(R u84 Z894 84)⟩,⟨Z1787,Z5211,Z1787,Z1787⟩,⟨Z2660,(R Z5602 u96 96),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),(R Z4012 u76 76),(R Z7068 u16 16),(R u7 Z306 7)⟩,⟨Z1082,(R Z4773 u76 76),Z1082,Z1082⟩,⟨(R Z1976 u118 118),(R Z5313 u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2941 57),Z5717,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z462,Z4248,(R Z7254 u28 28),Z462⟩,⟨(R u121 Z1276 121),(R Z4851 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),Z5406,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3322,Z6715,Z3322,Z3322⟩⟩,⟨⟨Z683,(R (R Z4395 u93 93) u112 112),(R (R Z7448 u16 16) u28 28),Z683⟩,⟨Z1556,(R Z4968 u93 93),Z1556,Z1556⟩,⟨Z2438,(R Z5502 u127 127),Z2438,Z2438⟩,⟨Z3545,Z6810,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3818,(R Z6944 u16 16),Z87⟩,⟨Z935,Z4627,Z7774,Z935⟩,⟨Z1825,(R (R Z5234 u93 93) u127 127),Z1825,Z1825⟩,⟨Z2694,(R (R Z5625 u96 96) u112 112),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4046 u76 76) u127 127),Z7096,(R u71 Z328 71)⟩,⟨Z1116,(R (R Z4792 u76 76) u112 112),Z1116,Z1116⟩,⟨(R u71 Z2016 71),(R Z5334 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5772 u112 112),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z496,Z4278,(R (R Z7297 u16 16) u28 28),Z496⟩,⟨Z1336,(R (R Z4875 u76 76) u127 127),Z1336,Z1336⟩,⟨(R u108 Z2271 108),(R (R Z5431 u96 96) u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3376,Z6742,Z3376,Z3376⟩⟩,⟨⟨Z704,(R Z4428 u96 96),(R Z7473 u16 16),Z704⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z4990 u96 96) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z6846 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,Z6881,(R u1 Z12 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z4478 u100 100),(R Z7591 u28 28),(R (R Z806 u76 76) u112 112)⟩,⟨Z1713,Z5030,Z1713,Z1713⟩,⟨(R Z2611 u118 118),(R (R Z5558 u93 93) u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R Z6992 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4691 u127 127),Z7831,(R u84 Z1007 84)⟩,⟨(R u117 Z1909 117),Z5260,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R Z5662 u100 100) u127 127),(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R u54 (R Z2795 u53 53) 54) u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4095 u112 112),Z7143,(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R (R Z4817 u76 76) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R (R Z5362 u100 100) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),(R (R Z5822 u112 112) u127 127),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z599,(R Z4320 u96 96),(R Z7400 u16 16),Z599⟩,⟨Z1381,Z4929,Z1381,Z1381⟩,⟨Z2336,Z5458,Z2336,Z2336⟩,⟨Z3437,Z6770,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,Z6899,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4530,Z7658,(R u65 Z854 65)⟩,⟨Z1758,(R Z5196 u100 100),Z1758,Z1758⟩,⟨Z2643,(R (R Z5588 u96 96) u100 100),Z2643,Z2643⟩⟩,⟨⟨Z288,(R Z3986 u76 76),Z7021,Z288⟩,⟨Z1023,(R Z4742 u76 76),Z1023,Z1023⟩,⟨Z1952,(R Z5285 u112 112),Z1952,Z1952⟩,⟨(R u120 Z2914 120),(R (R Z5686 u100 100) u127 127),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4198 u93 93),(R Z7194 u16 16),(R u65 Z428 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R Z4837 u76 76) u96 96) u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5385,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R Z5990 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4376 u93 93) u100 100),(R (R Z7424 u16 16) u28 28),(R Z651 u93 93)⟩,⟨Z1464,(R Z4951 u127 127),Z1464,Z1464⟩,⟨Z2404,(R Z5481 u112 112),Z2404,Z2404⟩,⟨Z3498,(R Z6790 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z6926,(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z4591,(R Z7748 u28 28),(R u84 Z902 84)⟩,⟨Z1791,(R Z5215 u112 112),Z1791,Z1791⟩,⟨Z2664,(R Z5609 u96 96),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z315 7),(R Z4018 u76 76),(R (R Z7072 u16 16) u28 28),(R u7 Z315 7)⟩,⟨(R u54 Z1089 54),(R Z4778 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1986 7),Z5317,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5736 u112 112),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z476,Z4254,Z7263,Z476⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4858 u76 76) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2219 108),(R Z5417 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3333,Z6722,Z3333,Z3333⟩⟩,⟨⟨Z689,(R Z4403 u93 93),(R Z7456 u16 16),Z689⟩,⟨Z1560,(R Z4973 u93 93),Z1560,Z1560⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R Z5511 u93 93) u96 96),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3564,Z6820,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R Z6961 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),(R Z4645 u127 127),Z7781,(R Z942 u20 20)⟩,⟨Z1834,(R Z5238 u96 96),Z1834,Z1834⟩,⟨(R u84 Z2701 84),(R (R Z5632 u96 96) u112 112),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z332 71),Z4057,Z7102,(R u71 Z332 71)⟩,⟨(R Z1126 u118 118),(R (R Z4798 u76 76) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),(R Z5341 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z5778 u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z515,(R Z4286 u112 112),(R Z7301 u16 16),Z515⟩,⟨Z1340,(R (R Z4882 u76 76) u127 127),Z1340,Z1340⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5435 u96 96),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3384,Z6748,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R Z4439 u96 96),(R Z7486 u16 16),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5001 u100 100) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z6850,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R Z6886 u16 16),(R u1 Z16 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4486 u100 100) u112 112),(R Z7596 u28 28),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1726,(R Z5037 u112 112),Z1726,Z1726⟩,⟨Z2619,(R (R Z5565 u93 93) u127 127),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R Z6999 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1011 84),Z4704,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1924,Z5266,Z1924,Z1924⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z5670 u100 100),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z387,Z4103,Z7151,Z387⟩,⟨(R u71 Z1171 71),(R (R Z4821 u76 76) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z5367,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5830,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R Z4342 u112 112),(R Z7404 u16 16),Z620⟩,⟨Z1389,(R Z4936 u127 127),Z1389,Z1389⟩,⟨(R Z2345 u125 125),Z5464,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3445,Z6776,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z6908,(R u65 Z32 65)⟩,⟨Z873,Z4547,(R Z7695 u28 28),Z873⟩,⟨(R Z1762 u100 100),Z5200,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2649,(R (R Z5592 u96 96) u100 100),Z2649,Z2649⟩⟩,⟨⟨Z292,(R Z3992 u76 76),Z7036,Z292⟩,⟨(R u117 Z1053 117),(R Z4746 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,(R Z5293 u112 112),Z1961,Z1961⟩,⟨(R u120 Z2924 120),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z440,(R Z4208 u100 100),(R Z7199 u16 16),Z440⟩,⟨(R u57 Z1239 57),(R (R Z4841 u76 76) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2175 108),Z5392,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6138,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4383 u93 93),(R Z7436 u16 16),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z4956,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2409,(R Z5488 u112 112),Z2409,Z2409⟩,⟨Z3505,Z6794,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R Z6932 u16 16),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z4598,(R Z7753 u28 28),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),(R (R Z5222 u93 93) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,(R Z5615 u96 96),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),(R Z4026 u76 76),(R Z7076 u16 16),(R u71 Z319 71)⟩,⟨Z1103,(R Z4784 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z5321,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z5745,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,(R Z4259 u93 93),Z7270,Z486⟩,⟨Z1315,(R Z4863 u76 76),Z1315,Z1315⟩,⟨(R u108 Z2223 108),(R Z5421 u93 93),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3352,Z6731,Z3352,Z3352⟩⟩,⟨⟨Z693,(R Z4415 u93 93),(R Z7463 u16 16),Z693⟩,⟨Z1566,(R Z4980 u96 96),Z1566,Z1566⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5515 u93 93) u96 96),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3570,(R Z6829 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,Z6968,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z4650 u112 112),Z7794,(R u84 Z950 84)⟩,⟨(R Z1844 u44 44),(R Z5245 u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z5638 u96 96),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4063,(R Z7118 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z4802 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R (R Z5345 u96 96) u112 112),Z2041,Z2041⟩,⟨(R u57 Z3029 57),Z5791,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z532,Z4294,(R Z7322 u28 28),Z532⟩,⟨(R Z1363 u28 28),(R (R (R Z4888 u76 76) u112 112) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,(R Z5441 u96 96),Z2308,Z2308⟩,⟨Z3390,Z6755,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z733 71),(R Z4448 u96 96),Z7510,(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5011 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2567 54),(R Z5536 u93 93),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3619,Z6855,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z6890,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4495 u100 100),Z7615,(R u1 Z823 1)⟩,⟨Z1737,Z5045,Z1737,Z1737⟩,⟨Z2625,(R (R (R Z5571 u93 93) u112 112) u127 127),Z2625,Z2625⟩⟩,⟨⟨Z247,(R Z3895 u76 76),Z7004,Z247⟩,⟨(R u84 Z1015 84),(R Z4732 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1930 54),(R Z5270 u112 112),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z5674 u100 100),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4116,(R Z7173 u16 16),(R u1 Z401 1)⟩,⟨Z1182,(R (R Z4827 u76 76) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z5375 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u108 Z3107 108),(R Z5841 u112 112),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z626,Z4364,(R (R Z7413 u16 16) u28 28),Z626⟩,⟨Z1393,(R Z4940 u100 100),Z1393,Z1393⟩,⟨(R u126 Z2382 126),Z5468,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,(R Z6781 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,Z6916,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z4551 u127 127),(R Z7736 u28 28),(R Z887 u20 20)⟩,⟨Z1768,(R Z5207 u127 127),Z1768,Z1768⟩,⟨Z2656,(R Z5598 u96 96),Z2656,Z2656⟩⟩,⟨⟨Z296,(R (R Z4000 u76 76) u96 96),Z7046,Z296⟩,⟨Z1076,(R Z4769 u76 76),Z1076,Z1076⟩,⟨(R Z1971 u118 118),(R Z5302 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z5701 u100 100) u127 127),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z454,Z4234,(R Z7238 u28 28),Z454⟩,⟨(R u57 Z1248 57),(R (R Z4847 u76 76) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z5398 u112 112),Z2189,Z2189⟩,⟨Z3317,(R Z6550 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z4391 u93 93),(R (R Z7444 u16 16) u28 28),Z679⟩,⟨(R (R Z1547 u93 93) u96 96),Z4964,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨Z2415,Z5494,Z2415,Z2415⟩,⟨Z3521,Z6800,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R Z6938 u16 16),(R u65 Z68 65)⟩,⟨Z910,(R Z4618 u127 127),(R Z7761 u28 28),Z910⟩,⟨Z1819,(R Z5227 u93 93),Z1819,Z1819⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5619 u96 96),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4031 u76 76),(R Z7081 u16 16),(R u71 Z324 71)⟩,⟨Z1108,(R Z4788 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z5329 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z5761 u112 112),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4272,Z7285,(R Z490 u76 76)⟩,⟨Z1325,(R (R Z4869 u76 76) u112 112),Z1325,Z1325⟩,⟨Z2233,(R Z5425 u93 93),Z2233,Z2233⟩,⟨Z3359,Z6737,Z3359,Z3359⟩⟩,⟨⟨Z700,(R (R Z4419 u93 93) u127 127),(R Z7468 u16 16),Z700⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z4984 u96 96) u112 112),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R Z5521 u93 93) u100 100),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3589,(R Z6841 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3858,Z6973,Z159⟩,⟨(R u84 Z999 84),(R (R Z4670 u112 112) u127 127),Z7803,(R u84 Z999 84)⟩,⟨Z1893,(R Z5250 u100 100),Z1893,Z1893⟩,⟨(R u117 Z2764 117),(R (R Z5646 u96 96) u127 127),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4072 u96 96),(R Z7129 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R Z4807 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u56 56),(R (R Z5351 u96 96) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3033 57),(R (R Z5801 u112 112) u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4308,(R Z7357 u28 28),(R Z541 u76 76)⟩,⟨Z1369,(R Z4896 u76 76),Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5446 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,Z6759,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4462 u96 96),(R Z7526 u28 28),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5016,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,(R (R Z5544 u93 93) u112 112),Z2576,Z2576⟩,⟨Z3635,Z6860,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z6872,(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R Z4470 u100 100),(R Z7588 u28 28),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5023,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R (R Z5552 u93 93) u112 112),Z2602,Z2602⟩⟩,⟨⟨(R Z166 u20 20),Z3863,(R Z6982 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z1004 84),Z4686,Z7818,(R u84 Z1004 84)⟩,⟨(R u117 Z1900 117),(R (R Z5257 u100 100) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5657 u100 100),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4084,(R Z7135 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5357 u100 100),Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R Z5817 u112 112),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4315 u93 93),Z7375,(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1376,(R Z4924 u96 96),Z1376,Z1376⟩,⟨Z2330,(R (R Z5453 u100 100) u127 127),Z2330,Z2330⟩,⟨Z3430,Z6767,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,Z6895,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4511 u100 100) u127 127),(R Z7643 u28 28),(R u65 Z849 65)⟩,⟨Z1755,Z5193,Z1755,Z1755⟩,⟨Z2634,(R (R Z5580 u93 93) u127 127),Z2634,Z2634⟩⟩,⟨⟨Z270,(R Z3975 u76 76),Z7017,Z270⟩,⟨(R u84 Z1020 84),(R (R Z4739 u76 76) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u54 Z1940 54),Z5280,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u120 Z2911 120),(R Z5681 u100 100),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4191,(R Z7191 u16 16),(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),(R (R Z4832 u76 76) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5382,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3202 126),(R Z5856 u127 127),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z647,(R (R Z4371 u93 93) u96 96),(R Z7418 u16 16),Z647⟩,⟨(R (R Z1443 u76 76) u96 96),Z4946,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2401,Z5476,Z2401,Z2401⟩,⟨Z3489,(R Z6786 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,Z6923,(R u1 Z41 1)⟩,⟨Z897,Z4584,(R Z7743 u28 28),Z897⟩,⟨Z1788,Z5212,Z1788,Z1788⟩,⟨Z2661,(R Z5606 u96 96),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z308 7),(R Z4014 u76 76),(R Z7069 u16 16),(R u7 Z308 7)⟩,⟨(R u54 Z1083 54),(R Z4775 u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1977,(R Z5314 u96 96),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z5720,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z465,(R Z4249 u127 127),(R Z7255 u28 28),Z465⟩,⟨(R u121 Z1277 121),(R (R Z4852 u76 76) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2213 u44 44),(R Z5407 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3323,(R Z6716 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z684,(R (R Z4396 u93 93) u112 112),(R (R Z7450 u16 16) u28 28),Z684⟩,⟨Z1557,(R Z4969 u93 93),Z1557,Z1557⟩,⟨Z2440,(R Z5508 u127 127),Z2440,Z2440⟩,⟨Z3546,Z6815,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3821,Z6950,Z88⟩,⟨(R Z938 u20 20),Z4628,Z7777,(R Z938 u20 20)⟩,⟨Z1828,(R (R Z5235 u96 96) u100 100),Z1828,Z1828⟩,⟨(R u84 Z2696 84),(R Z5626 u96 96),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4048 u76 76) u127 127),(R Z7097 u28 28),(R u71 Z329 71)⟩,⟨Z1119,(R Z4793 u76 76),Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z5338 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z5773 u112 112) u127 127),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z499,Z4280,(R Z7298 u16 16),Z499⟩,⟨Z1337,(R (R Z4876 u76 76) u112 112),Z1337,Z1337⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z5432 u96 96),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3378,Z6743,Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z4431 u96 96),(R Z7477 u16 16),Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z4995 u100 100) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z5526 u93 93) u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z6847 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,Z6882,(R u1 Z13 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z4482 u100 100),(R Z7592 u28 28),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1714,Z5034,Z1714,Z1714⟩,⟨(R Z2612 u118 118),(R (R Z5559 u93 93) u112 112),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R Z6993 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4692 u127 127),Z7835,(R u84 Z1008 84)⟩,⟨(R u117 Z1911 117),(R Z5261 u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2825,(R (R Z5665 u100 100) u112 112),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4099,Z7146,(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),(R (R Z4818 u76 76) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),Z5363,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z5823,Z3071,Z3071⟩⟩,⟨⟨Z603,(R Z4322 u100 100),(R (R Z7401 u16 16) u28 28),Z603⟩,⟨Z1385,Z4931,Z1385,Z1385⟩,⟨Z2339,Z5459,Z2339,Z2339⟩,⟨Z3439,Z6771,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,Z6900,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4532,(R Z7688 u28 28),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),Z5197,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2645,(R (R Z5589 u96 96) u100 100),Z2645,Z2645⟩⟩,⟨⟨Z289,(R Z3988 u76 76),Z7025,Z289⟩,⟨Z1044,(R Z4743 u76 76),Z1044,Z1044⟩,⟨Z1954,Z5290,Z1954,Z1954⟩,⟨(R u120 Z2921 120),(R (R Z5687 u100 100) u112 112),(R u120 Z2921 120),(R u120 Z2921 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4199 u93 93),(R Z7195 u16 16),(R u65 Z430 65)⟩,⟨(R u120 Z1224 120),(R (R Z4838 u76 76) u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2164 108),(R Z5389 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z5998,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z652,(R Z4377 u93 93),(R Z7427 u16 16),Z652⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4952 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2405,Z5482,Z2405,Z2405⟩,⟨Z3500,(R Z6791 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z6929,(R u1 Z45 1)⟩,⟨(R u84 Z903 84),Z4592,(R Z7749 u28 28),(R u84 Z903 84)⟩,⟨Z1802,Z5217,Z1802,Z1802⟩,⟨Z2665,(R (R Z5610 u96 96) u112 112),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z316 7),(R Z4020 u76 76),(R Z7073 u16 16),(R u7 Z316 7)⟩,⟨(R u54 Z1092 54),(R Z4779 u76 76),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1987 7),Z5318,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R (R Z5737 u112 112) u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z483,Z4255,Z7265,Z483⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4860 u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2220 108),(R (R Z5418 u93 93) u96 96),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3337,Z6723,Z3337,Z3337⟩⟩,⟨⟨Z690,(R Z4404 u93 93),(R Z7459 u16 16),Z690⟩,⟨Z1562,(R Z4977 u93 93),Z1562,Z1562⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z5512 u93 93) u96 96),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3566,Z6823,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,Z6962,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z4646 u127 127),Z7785,Z943⟩,⟨Z1837,(R Z5239 u96 96),Z1837,Z1837⟩,⟨(R u120 Z2703 120),(R (R Z5633 u96 96) u112 112),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4058,Z7106,(R u71 Z333 71)⟩,⟨(R Z1127 u118 118),(R (R Z4799 u76 76) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),(R Z5342 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z5782 u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z517,(R Z4288 u112 112),(R Z7302 u16 16),Z517⟩,⟨Z1341,(R (R Z4883 u76 76) u112 112),Z1341,Z1341⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R Z5436 u96 96) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨Z3385,(R Z6749 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4442 u96 96) u112 112),(R Z7491 u28 28),(R u7 Z722 7)⟩,⟨Z1659,Z5006,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5532 u93 93),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,Z6851,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,Z6887,(R u1 Z17 1)⟩,⟨Z811,(R Z4490 u100 100),Z7598,Z811⟩,⟨Z1729,(R Z5040 u112 112),Z1729,Z1729⟩,⟨Z2620,(R (R Z5566 u93 93) u112 112),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R Z7000 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1012 84),(R Z4707 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1925,(R Z5267 u127 127),Z1925,Z1925⟩,⟨(R Z2850 u56 56),(R (R Z5671 u100 100) u127 127),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4104,Z7153,(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R (R Z4824 u76 76) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z5371,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z5831 u127 127),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4347,(R Z7405 u16 16),Z621⟩,⟨Z1390,Z4937,Z1390,Z1390⟩,⟨(R Z2346 u125 125),Z5465,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3446,Z6777,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,Z6909,(R u65 Z33 65)⟩,⟨Z882,Z4548,Z7703,Z882⟩,⟨Z1763,(R Z5201 u112 112),Z1763,Z1763⟩,⟨Z2651,(R (R Z5593 u96 96) u100 100),Z2651,Z2651⟩⟩,⟨⟨Z293,(R (R Z3996 u76 76) u93 93),(R Z7038 u16 16),Z293⟩,⟨(R u117 Z1056 117),(R Z4749 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R Z5296 u112 112),Z1963,Z1963⟩,⟨(R u120 (R Z2925 u118 118) 120),(R Z5693 u100 100),(R u120 (R Z2925 u118 118) 120),(R u120 (R Z2925 u118 118) 120)⟩⟩,⟨⟨Z446,Z4212,(R Z7200 u16 16),Z446⟩,⟨(R u57 Z1242 57),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2177 108),Z5395,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6410 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4386 u93 93),(R Z7437 u16 16),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z4958,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2411,(R Z5489 u112 112),Z2411,Z2411⟩,⟨Z3506,Z6795,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R Z6934 u16 16),(R u65 Z65 65)⟩,⟨Z907,Z4602,(R Z7754 u28 28),Z907⟩,⟨(R Z1815 u100 100),(R (R Z5223 u93 93) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2674,(R (R Z5616 u96 96) u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),(R Z4027 u76 76),(R Z7077 u16 16),(R u71 Z320 71)⟩,⟨Z1104,(R (R Z4785 u76 76) u93 93),Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z5326 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z5746 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4263 u96 96),Z7273,(R Z487 u76 76)⟩,⟨Z1316,(R Z4866 u76 76),Z1316,Z1316⟩,⟨(R u108 Z2224 108),(R Z5422 u93 93),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3353,Z6732,Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z4416 u93 93),(R Z7465 u16 16),Z695⟩,⟨Z1571,(R Z4981 u96 96),Z1571,Z1571⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R Z5516 u93 93) u96 96),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3572,Z6833,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,Z6969,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R Z4654 u112 112),Z7796,(R u84 Z952 84)⟩,⟨Z1871,(R (R Z5246 u96 96) u127 127),Z1871,Z1871⟩,⟨(R u117 Z2757 117),(R Z5641 u96 96),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4067 u93 93),Z7120,(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z4803 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R Z5346 u96 96),Z2048,Z2048⟩,⟨(R u57 Z3030 57),(R Z5795 u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z535,Z4296,Z7323,Z535⟩,⟨(R Z1364 u28 28),(R Z4889 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R (R Z5442 u96 96) u127 127),Z2310,Z2310⟩,⟨Z3412,Z6756,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z736 71),(R Z4451 u96 96),Z7513,(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5013,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,(R Z5540 u93 93),Z2570,Z2570⟩,⟨Z3620,Z6856,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z6891 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4506 u100 100),Z7630,(R u65 Z840 65)⟩,⟨Z1738,(R Z5046 u127 127),Z1738,Z1738⟩,⟨Z2629,(R Z5572 u93 93),Z2629,Z2629⟩⟩,⟨⟨Z261,(R Z3919 u93 93),Z7006,Z261⟩,⟨(R u84 Z1016 84),(R Z4735 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1931,Z5271,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z5675 u100 100),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4118 u127 127),Z7179,(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R (R Z4828 u76 76) u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2125 121),Z5376,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u108 Z3114 108),(R (R Z5842 u112 112) u127 127),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z629,(R Z4365 u127 127),(R Z7414 u16 16),Z629⟩,⟨(R u84 Z1422 84),Z4941,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2384 126),(R Z5472 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,(R Z6782 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R Z6917 u16 16),(R u1 Z37 1)⟩,⟨(R Z888 u20 20),Z4558,(R Z7738 u28 28),(R Z888 u20 20)⟩,⟨Z1771,(R Z5208 u93 93),Z1771,Z1771⟩,⟨Z2657,(R Z5599 u96 96),Z2657,Z2657⟩⟩,⟨⟨Z298,(R (R Z4002 u76 76) u100 100),Z7048,Z298⟩,⟨Z1077,(R (R Z4770 u76 76) u93 93),Z1077,Z1077⟩,⟨(R Z1973 u118 118),Z5305,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 (R Z2930 u118 118) 120),(R (R Z5707 u100 100) u127 127),(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩⟩,⟨⟨Z456,Z4235,(R Z7248 u28 28),Z456⟩,⟨(R u121 Z1265 121),(R (R (R Z4848 u76 76) u100 100) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2204,(R Z5401 u112 112),Z2204,Z2204⟩,⟨Z3318,(R Z6566 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z680,(R Z4392 u93 93),(R (R Z7445 u16 16) u28 28),Z680⟩,⟨Z1553,(R Z4965 u127 127),Z1553,Z1553⟩,⟨Z2420,Z5497,Z2420,Z2420⟩,⟨Z3524,Z6806,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R Z6939 u16 16),(R u65 Z69 65)⟩,⟨Z915,(R Z4619 u127 127),Z7769,Z915⟩,⟨Z1821,(R (R Z5228 u93 93) u112 112),Z1821,Z1821⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z5620 u96 96),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4032 u76 76),(R Z7085 u28 28),(R u71 Z325 71)⟩,⟨Z1110,(R Z4789 u76 76),Z1110,Z1110⟩,⟨(R u71 Z2010 71),(R Z5330 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z5767 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z491,Z4274,(R Z7293 u16 16),Z491⟩,⟨Z1326,(R Z4870 u76 76),Z1326,Z1326⟩,⟨Z2234,(R Z5426 u93 93),Z2234,Z2234⟩,⟨Z3372,(R Z6738 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z701,(R (R Z4420 u93 93) u127 127),(R Z7469 u16 16),Z701⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z4985 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z5522 u93 93) u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z6842 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,Z6975,(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),(R (R Z4671 u112 112) u127 127),Z7806,(R u84 Z1000 84)⟩,⟨(R Z1894 u53 53),(R (R Z5251 u100 100) u112 112),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z5652 u96 96) u127 127),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4074 u100 100),(R Z7130 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z4808 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),(R Z5352 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3034 57),Z5802,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4310 u127 127),Z7364,(R Z543 u76 76)⟩,⟨Z1370,(R (R Z4897 u76 76) u127 127),Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5447 u100 100) u112 112),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,Z6761,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R Z4463 u96 96),Z7531,(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5019,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2579 54),(R Z5545 u93 93),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3641,Z6861,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z6875,(R u1 Z7 1)⟩,⟨Z754,(R Z4472 u100 100),(R Z7589 u28 28),Z754⟩,⟨Z1706,Z5024,Z1706,Z1706⟩,⟨(R Z2607 u118 118),(R Z5553 u93 93),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3864,Z6983,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1005 84),Z4687,Z7825,(R u84 Z1005 84)⟩,⟨(R u117 Z1903 117),Z5258,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z5658 u100 100),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4087,(R Z7136 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R (R Z4815 u76 76) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5358 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z5818 u112 112),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4316 u93 93),Z7390,(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1377,(R Z4925 u100 100),Z1377,Z1377⟩,⟨Z2332,Z5454,Z2332,Z2332⟩,⟨Z3433,Z6768,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,Z6896,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4518,(R Z7647 u28 28),(R u65 Z851 65)⟩,⟨Z1756,(R Z5194 u93 93),Z1756,Z1756⟩,⟨Z2635,(R (R Z5586 u93 93) u127 127),Z2635,Z2635⟩⟩,⟨⟨Z285,(R Z3976 u76 76),Z7019,Z285⟩,⟨(R u84 Z1021 84),(R Z4740 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u54 Z1943 54),Z5283,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u120 Z2912 120),(R Z5682 u100 100),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4195,(R (R Z7192 u16 16) u28 28),(R u65 Z424 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z4833 u76 76) u96 96),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5383 u112 112),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3203 126),(R Z5862 u127 127),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4372 u93 93) u96 96),(R Z7421 u16 16),(R Z649 u93 93)⟩,⟨Z1459,Z4947,Z1459,Z1459⟩,⟨Z2402,Z5479,Z2402,Z2402⟩,⟨Z3491,(R Z6787 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z6924,(R u1 Z42 1)⟩,⟨Z899,(R Z4587 u127 127),(R Z7746 u28 28),Z899⟩,⟨Z1789,Z5213,Z1789,Z1789⟩,⟨Z2662,(R (R Z5607 u96 96) u127 127),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z309 7),(R Z4016 u76 76),(R Z7070 u16 16),(R u7 Z309 7)⟩,⟨(R u54 Z1086 54),(R Z4776 u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u7 Z1981 7),(R Z5315 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z5730,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z472,(R Z4250 u127 127),(R Z7256 u28 28),Z472⟩,⟨(R Z1282 u93 93),(R Z4853 u76 76),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2216 108),Z5410,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3325,Z6719,Z3325,Z3325⟩⟩,⟨⟨Z686,(R Z4397 u93 93),(R (R Z7451 u16 16) u28 28),Z686⟩,⟨Z1558,(R Z4971 u93 93),Z1558,Z1558⟩,⟨(R (R Z2448 u112 112) u127 127),(R (R (R Z5509 u93 93) u96 96) u100 100),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3550,Z6818,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,Z6957,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z4631,Z7779,(R Z940 u20 20)⟩,⟨Z1830,(R Z5236 u96 96),Z1830,Z1830⟩,⟨(R u120 Z2697 120),(R Z5630 u96 96),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4055,Z7099,(R u71 Z330 71)⟩,⟨(R Z1124 u118 118),(R Z4794 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5339 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5774,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z503,Z4282,(R Z7299 u16 16),Z503⟩,⟨Z1338,(R Z4877 u76 76),Z1338,Z1338⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z5433 u96 96),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨Z3380,Z6746,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),(R Z4435 u96 96),(R Z7480 u16 16),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z4996 u100 100),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5527 u93 93) u100 100),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3611,Z6848,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,Z6884,(R u1 Z14 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4483 u100 100),(R Z7594 u28 28),(R (R Z808 u96 96) u112 112)⟩,⟨Z1723,(R Z5035 u127 127),Z1723,Z1723⟩,⟨Z2613,(R Z5560 u93 93),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R Z6995 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1009 84),Z4702,Z7846,(R u84 Z1009 84)⟩,⟨(R u117 Z1914 117),Z5262,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2842,(R Z5666 u100 100),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z370 71),Z4100,Z7147,(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4819 u76 76) u93 93) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2102 57),Z5365,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z5826,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4327,(R Z7402 u16 16),Z609⟩,⟨Z1386,Z4932,Z1386,Z1386⟩,⟨(R Z2342 u125 125),Z5462,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3441,Z6773,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z6902 u16 16),(R u65 Z30 65)⟩,⟨Z859,Z4535,(R Z7689 u28 28),Z859⟩,⟨(R Z1760 u100 100),Z5198,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2646,(R (R Z5590 u96 96) u100 100),Z2646,Z2646⟩⟩,⟨⟨Z290,(R Z3990 u76 76),Z7026,Z290⟩,⟨(R Z1046 u53 53),(R (R Z4744 u76 76) u112 112),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1955,(R Z5291 u127 127),Z1955,Z1955⟩,⟨(R u120 Z2922 120),(R (R Z5688 u100 100) u112 112),(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4200 u93 93),(R Z7196 u16 16),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z4839 u76 76) u100 100),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2166 108),(R Z5390 u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3231,Z6030,Z3231,Z3231⟩⟩,⟨⟨Z657,(R Z4378 u93 93),(R (R Z7434 u16 16) u28 28),Z657⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4953 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2406,Z5486,Z2406,Z2406⟩,⟨Z3501,(R Z6792 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z6930,(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R Z4595 u112 112),(R Z7751 u28 28),(R u84 Z904 84)⟩,⟨Z1805,Z5220,Z1805,Z1805⟩,⟨Z2666,(R Z5611 u96 96),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4022 u76 76) u112 112),(R Z7074 u16 16),(R u7 Z317 7)⟩,⟨(R u54 Z1095 54),(R Z4782 u76 76),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1990 7),Z5319,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z5741,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z484,Z4256,Z7266,Z484⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4861 u76 76) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2221 108),(R (R Z5419 u93 93) u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3341,Z6725,Z3341,Z3341⟩⟩,⟨⟨Z691,(R Z4413 u93 93),(R Z7460 u16 16),Z691⟩,⟨Z1563,(R (R Z4978 u93 93) u127 127),Z1563,Z1563⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z5513 u93 93) u96 96),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3568,Z6824,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,Z6964,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R Z4647 u127 127),Z7788,(R u84 Z945 84)⟩,⟨(R Z1839 u44 44),(R (R Z5240 u96 96) u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R (R Z5636 u96 96) u112 112),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z334,Z4059,(R Z7108 u28 28),Z334⟩,⟨(R Z1128 u118 118),(R (R Z4800 u76 76) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,(R Z5343 u96 96),Z2030,Z2030⟩,⟨(R u57 Z3021 57),(R Z5789 u112 112),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,Z4291,(R Z7304 u16 16),Z519⟩,⟨Z1353,(R (R Z4884 u76 76) u112 112),Z1353,Z1353⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z5437 u96 96),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨Z3386,Z6752,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4443 u96 96) u112 112),Z7492,(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5007,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5534 u93 93),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3616,Z6853,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,Z6888,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4492 u100 100),Z7599,(R u1 Z814 1)⟩,⟨Z1734,(R (R Z5041 u112 112) u127 127),Z1734,Z1734⟩,⟨Z2621,(R (R Z5567 u93 93) u112 112),Z2621,Z2621⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,Z7002,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4708 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u54 Z1927 54),Z5268,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2851 u53 53),(R Z5672 u100 100),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4114,Z7158,(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z5372 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3103 108),(R Z5837 u127 127),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z623,Z4350,(R Z7409 u16 16),Z623⟩,⟨Z1391,(R Z4938 u93 93),Z1391,Z1391⟩,⟨(R Z2347 u125 125),(R Z5466 u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3449,(R Z6779 u16 16),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z6911,(R u65 Z34 65)⟩,⟨Z884,(R Z4549 u127 127),(R Z7733 u28 28),Z884⟩,⟨(R Z1764 u100 100),Z5202,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2652,(R (R Z5596 u96 96) u100 100),Z2652,Z2652⟩⟩,⟨⟨Z294,(R (R Z3998 u76 76) u96 96),Z7040,Z294⟩,⟨(R u117 Z1062 117),(R (R Z4750 u76 76) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R (R Z5297 u112 112) u127 127),Z1965,Z1965⟩,⟨(R u120 (R Z2926 u118 118) 120),(R Z5696 u100 100),(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨Z452,(R Z4226 u112 112),(R Z7217 u28 28),Z452⟩,⟨(R u57 Z1244 57),(R (R Z4843 u76 76) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2180,(R Z5396 u127 127),Z2180,Z2180⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6494 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4387 u93 93),(R Z7442 u16 16),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z4959 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2412,(R Z5492 u112 112),Z2412,Z2412⟩,⟨Z3517,(R Z6796 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R (R Z6936 u16 16) u28 28),(R u65 Z66 65)⟩,⟨Z908,Z4603,(R Z7757 u28 28),Z908⟩,⟨(R Z1816 u100 100),(R Z5224 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2680,(R Z5617 u96 96),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),(R Z4028 u76 76),(R Z7079 u16 16),(R u71 Z321 71)⟩,⟨Z1105,(R (R Z4786 u76 76) u96 96),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R (R Z5327 u93 93) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z5752 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4264 u96 96),Z7276,(R Z488 u76 76)⟩,⟨Z1317,(R (R Z4867 u76 76) u127 127),Z1317,Z1317⟩,⟨(R u108 Z2225 108),(R Z5423 u93 93),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3355,(R Z6733 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z696,(R (R Z4417 u93 93) u127 127),(R Z7466 u16 16),Z696⟩,⟨Z1579,(R Z4982 u96 96),Z1579,Z1579⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5519 u93 93) u96 96),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3574,(R Z6839 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3840,Z6970,Z141⟩,⟨Z969,(R Z4655 u112 112),Z7798,Z969⟩,⟨Z1873,(R Z5247 u100 100),Z1873,Z1873⟩,⟨(R u117 Z2758 117),(R (R Z5642 u96 96) u127 127),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4068 u93 93),Z7123,(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R Z4805 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5347 u96 96),Z2052,Z2052⟩,⟨(R u57 Z3031 57),(R Z5796 u112 112),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z538,Z4306,(R Z7355 u28 28),Z538⟩,⟨(R Z1365 u28 28),(R Z4892 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,(R Z5443 u100 100),Z2313,Z2313⟩,⟨Z3413,Z6757,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R Z4452 u96 96),Z7520,(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5014 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2572 54),(R (R Z5541 u93 93) u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3632,Z6857,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z6892,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4508 u100 100),Z7631,(R u65 Z843 65)⟩,⟨Z1743,Z5049,Z1743,Z1743⟩,⟨Z2630,(R Z5575 u93 93),Z2630,Z2630⟩⟩,⟨⟨Z267,Z3931,Z7007,Z267⟩,⟨(R u84 Z1017 84),(R Z4736 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u54 Z1934 54),Z5272,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u120 Z2858 120),(R Z5678 u100 100),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4119 u127 127),Z7185,(R u65 Z415 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4829 u76 76) u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z5377,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3116 108),(R Z5845 u112 112),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z632,(R Z4366 u127 127),(R Z7415 u16 16),Z632⟩,⟨Z1424,Z4942,Z1424,Z1424⟩,⟨(R u126 Z2391 126),Z5473,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3456,(R (R Z6783 u16 16) u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,Z6919,(R u1 Z38 1)⟩,⟨(R u84 Z891 84),Z4568,(R Z7739 u28 28),(R u84 Z891 84)⟩,⟨Z1773,(R Z5209 u96 96),Z1773,Z1773⟩,⟨Z2658,(R Z5600 u96 96),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4004 u76 76) u100 100),Z7051,(R u7 Z302 7)⟩,⟨Z1079,(R (R Z4771 u76 76) u96 96),Z1079,Z1079⟩,⟨(R Z1974 u118 118),(R Z5306 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2939 57),(R Z5710 u112 112),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,Z4246,(R Z7250 u28 28),Z459⟩,⟨(R u121 Z1270 121),(R Z4849 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R (R Z5402 u112 112) u127 127),Z2207,Z2207⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩,⟨⟨Z681,(R (R Z4393 u93 93) u112 112),(R (R Z7446 u16 16) u28 28),Z681⟩,⟨Z1554,(R (R Z4966 u93 93) u96 96),Z1554,Z1554⟩,⟨Z2423,(R Z5498 u127 127),Z2423,Z2423⟩,⟨Z3525,(R Z6808 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R Z6940 u16 16),(R u65 Z70 65)⟩,⟨Z917,(R Z4620 u127 127),Z7771,Z917⟩,⟨Z1822,(R Z5229 u93 93),Z1822,Z1822⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5623 u96 96),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4042 u76 76),Z7088,(R u71 Z326 71)⟩,⟨Z1113,(R Z4790 u76 76),Z1113,Z1113⟩,⟨(R u71 Z2012 71),(R Z5332 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z5768 u112 112),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z492 u76 76),Z4275,(R Z7294 u16 16),(R Z492 u76 76)⟩,⟨Z1328,(R Z4871 u76 76),Z1328,Z1328⟩,⟨Z2235,(R Z5429 u93 93),Z2235,Z2235⟩,⟨Z3373,Z6739,Z3373,Z3373⟩⟩,⟨⟨Z702,(R (R Z4422 u96 96) u100 100),(R Z7471 u16 16),Z702⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z4986 u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z5523 u93 93) u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z6843 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3860,Z6979,Z163⟩,⟨(R u84 Z1001 84),Z4674,Z7809,(R u84 Z1001 84)⟩,⟨(R Z1895 u53 53),(R Z5252 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z5653 u100 100),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4076 u100 100),(R Z7131 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z4811 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2059 120),(R Z5354 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3046 121),Z5805,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4311 u127 127),Z7367,(R Z544 u76 76)⟩,⟨Z1372,(R (R Z4903 u76 76) u127 127),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5448 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z6762,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z4464 u96 96),(R Z7568 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5020 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u58 58),(R Z5549 u93 93),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3642,Z6864,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38294 ok38294)
