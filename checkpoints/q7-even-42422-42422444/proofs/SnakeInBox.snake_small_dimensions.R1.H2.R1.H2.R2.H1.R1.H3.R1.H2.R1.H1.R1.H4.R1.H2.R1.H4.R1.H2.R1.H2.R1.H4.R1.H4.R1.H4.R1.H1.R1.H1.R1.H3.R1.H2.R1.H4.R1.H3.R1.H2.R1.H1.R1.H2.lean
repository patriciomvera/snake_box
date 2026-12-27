import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s25802 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1117009263874179096) (lf 286725) (lf 286725)) (node (lf 1581233) (lf 954863182332723254) (lf 1581233) (lf 1581233)) (node (lf 12765570287405265141786) (lf 738667311682322444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375425)) (node (node (lf 3288473613) (lf 9371810766343270563868) (lf 3288473613) (lf 3288473613)) (node (lf 1548461) (lf 1053947873035288640) (lf 1548461) (lf 1548461)) (node (lf 108203214782563847118798918) (lf 999892586502799402) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391859)) (node (node (lf 156132597514252) (lf 864785692227010604) (lf 156132597514252) (lf 156132597514252)) (node (lf 125907571875973) (lf 9150621005030519259220) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023635) (lf 8781650087062056714310) (lf 2023635) (lf 2023635)) (lf 981883680853491723)) (node (node (lf 10847144907794593103878) (lf 8486367063997741006900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120960239304844) (lf 6272523563778688778248) (lf 120960239304844) (lf 120960239304844)) (lf 3318163) (lf 900805692213133336))) (node (node (node (lf 872488965) (lf 128649974775832) (lf 872488965) (lf 872488965)) (node (lf 169328347856932) (lf 8412697182392592056374) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701915) (lf 855771900063236116) (lf 69825498701915) (lf 69825498701915)) (lf 3162443)) (node (node (lf 7748434236364146507923) (lf 9371900838335818137628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575607) (lf 9150539933640156676168) (lf 12953575607) (lf 12953575607)) (node (lf 66527500738633) (lf 936857584882286662) (lf 66527500738633) (lf 66527500738633)) (lf 3408255)) (node (node (lf 1319067) (lf 8043735273822407524396) (lf 1319067) (lf 1319067)) (node (lf 126457260597442) (lf 1053967664244621398) (lf 126457260597442) (lf 126457260597442)) (lf 8523800663) (lf 105558888153099)) (node (node (lf 12416491657) (lf 8486457135990288580660) (lf 12416491657) (lf 12416491657)) (node (lf 1728595) (lf 855785093397463048) (lf 1728595) (lf 1728595)) (lf 3211535) (lf 1053936877918584856))) (node (node (node (lf 11074183301) (lf 8043555121041219354652) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669479) (lf 9371999931821271629878) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181475939) (lf 891800697216483350) (lf 7181475939) (lf 7181475939)) (lf 3490135)) (node (node (lf 117110136283269) (lf 1144000075715575836) (lf 117110136283269) (lf 117110136283269)) (node (lf 9445602263833815416992) (lf 1053952271081799752) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438324327) (lf 891813892429758502) (lf 69826438324327) (lf 69826438324327)) (lf 128649974185995)) (node (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 12101532526851584983048) (lf 9371972930014716657754) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 25233924200) (lf 126450683002891)) (node (node (lf 3288703013) (lf 9371927873127721943092) (lf 3288703013) (lf 3288703013)) (node (lf 1531270608053633044) (lf 6124985642184786214924) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195163) (lf 954863182198259736))) (node (node (node (lf 352267) (lf 9371756723147742019612) (lf 352267) (lf 352267)) (node (lf 16711688377) (lf 9371900858127027437632) (lf 16711688377) (lf 16711688377)) (node (lf 7047258181) (lf 7453223280784909303834) (lf 7047258181) (lf 7047258181)) (lf 3457381)) (node (node (lf 153933305790472) (lf 8412526040109193527340) (lf 153933305790472) (lf 153933305790472)) (node (lf 55531042054213) (lf 1117009263874195540) (lf 55531042054213) (lf 55531042054213)) (node (lf 17181819056) (lf 936853188446388286) (lf 17181819056) (lf 17181819056)) (lf 810742494416699403)) (node (node (lf 125905692565667) (lf 7084369478396991160372) (lf 125905692565667) (lf 125905692565667)) (node (lf 15772246211) (lf 9150621013826612281444) (lf 15772246211) (lf 15772246211)) (lf 1153061708850118878) (lf 136347495694347)) (node (node (lf 846773498580074636) (lf 7379562420672666271798) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12618104422856248573974) (lf 720660612170072076) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211569) (lf 1116998268757737496)))) (node (node (node (node (lf 286739) (lf 125351037157400) (lf 286739) (lf 286739)) (node (lf 3557187603) (lf 8486457137089800208438) (lf 3557187603) (lf 3557187603)) (node (lf 999920078253867162) (lf 8191120057635816423436) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522881)) (node (node (lf 5436219409) (lf 900805693824106524) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 9150611986836148224064) (lf 12953559197) (lf 12953559197)) (node (lf 131407143526567) (lf 107764488863812) (lf 131407143526567) (lf 131407143526567)) (lf 3375481)) (node (node (lf 88521223397517) (lf 8486367059599694495788) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 9372062998708729348180) (lf 125908377182341) (lf 125908377182341)) (lf 1728691) (lf 864791188308672523)) (node (node (lf 15503515811) (lf 7822320306140008218676) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 101165808287752) (lf 7449747535) (lf 7449747535)) (lf 3547567) (lf 1035913683047514136))) (node (node (node (lf 1409392645) (lf 1053967664244621336) (lf 1409392645) (lf 1409392645)) (node (lf 101716973625493) (lf 1026920777310273590) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 936836693356052500) (lf 69825364451415) (lf 69825364451415)) (lf 3211601)) (node (node (lf 46732801122323) (lf 1035913683047989276) (lf 46732801122323) (lf 46732801122323)) (node (lf 17114325175) (lf 1035937872303800392) (lf 17114325175) (lf 17114325175)) (node (lf 1925227) (lf 114359947558992) (lf 1925227) (lf 1925227)) (lf 85763786211339)) (node (node (lf 1269911) (lf 9150539918246993887276) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 1117019159478976598) (lf 1646665) (lf 1646665)) (lf 7986667575) (lf 1035933474257109003)) (node (node (lf 101166211170440) (lf 981883680853770292) (lf 101166211170440) (lf 101166211170440)) (node (lf 6107619411) (lf 7305793433487435923464) (lf 6107619411) (lf 6107619411)) (lf 3490065) (lf 864790088797028376))) (node (node (node (lf 188423) (lf 8633850931400998748188) (lf 188423) (lf 188423)) (node (lf 9076653869361651925142) (lf 8412616123096857378880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772459235) (lf 828753600967917590) (lf 15772459235) (lf 15772459235)) (lf 3473755)) (node (node (lf 954862087049461892) (lf 9371972895929856196636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033746499) (lf 9150611991234194735176) (lf 5033746499) (lf 5033746499)) (node (lf 13503584176538449985582) (lf 101166210678822) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 819740897712504843)) (node (node (lf 15235113123) (lf 1053936877919010860) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 9371999951612480929882) (lf 14027399367) (lf 14027399367)) (lf 2105565) (lf 139646433148939)) (node (node (lf 97318390292645) (lf 1116991671688233012) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916741) (lf 7010429357724455305228) (lf 14295916741) (lf 14295916741)) (lf 3440925) (lf 1026920777309929496))) (node (node (node (lf 80999653353768227677749252) (lf 819740900531290140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12684976283) (lf 1035933474257289280) (lf 12684976283) (lf 12684976283)) (node (lf 13134550210374361710628) (lf 909828290133966874) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539303)) (node (node (lf 1270064574753816586) (lf 7084369473998944649260) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11953940565910847266820) (lf 8634058127770183745620) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 974947) (lf 108864000032838) (lf 974947) (lf 974947)) (lf 981879282806915083)) (node (node (lf 15369347237) (lf 8043600170231632674868) (lf 15369347237) (lf 15369347237)) (node (lf 14027415749) (lf 9372063007504822370404) (lf 14027415749) (lf 14027415749)) (lf 1148553160883421374) (lf 1053967664244621323)) (node (node (lf 3154468903) (lf 864791190456238134) (lf 3154468903) (lf 3154468903)) (node (lf 1736904) (lf 828747003226963980) (lf 1736904) (lf 1736904)) (lf 3391797) (lf 981894675969933336)))) (node (node (node (node (lf 1204357) (lf 139646433148952) (lf 1204357) (lf 1204357)) (node (lf 12148170899) (lf 981884780365398070) (lf 12148170899) (lf 12148170899)) (node (lf 14832853205) (lf 936849886958714892) (lf 14832853205) (lf 14832853205)) (lf 3227973)) (node (node (lf 1812111379) (lf 9150485866255372320796) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 9150639008433912496192) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 122058140024926) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473785)) (node (node (lf 121506840682645) (lf 8043681230626878980140) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687899719) (lf 1117012562409111638) (lf 56630687899719) (lf 56630687899719)) (lf 2007253) (lf 981884780365135883)) (node (node (lf 11879637157) (lf 8412616116499787612212) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 87970057879560) (lf 6375989319) (lf 6375989319)) (lf 3227913) (lf 810742494416699416))) (node (node (node (lf 4630814725) (lf 1144040757645852696) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424645268) (lf 1144014369366736950) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17047478490) (lf 828753600833699860) (lf 17047478490) (lf 17047478490)) (lf 3391829)) (node (node (lf 46732801187861) (lf 8412697168098940895260) (lf 46732801187861) (lf 46732801187861)) (node (lf 21475369022) (lf 981894676372734024) (lf 21475369022) (lf 21475369022)) (node (lf 129207851638955) (lf 7453250307880231714852) (lf 129207851638955) (lf 129207851638955)) (lf 109955994812423)) (node (node (lf 1826967) (lf 1026915279752052780) (lf 1826967) (lf 1826967)) (node (lf 57729796874311) (lf 1144050653250650198) (lf 57729796874311) (lf 57729796874311)) (lf 17114783975) (lf 1144024264971190279)) (node (node (lf 15772000427) (lf 1053941275965440052) (lf 15772000427) (lf 15772000427)) (node (lf 14698586323) (lf 891787499989942280) (lf 14698586323) (lf 14698586323)) (lf 3227927) (lf 981883680853491736))) (node (node (node (lf 40133852274697) (lf 7084360458003596869660) (lf 40133852274697) (lf 40133852274697)) (node (lf 106115288719541) (lf 9371846814931498893376) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007363) (lf 999900282413105174) (lf 15504007363) (lf 15504007363)) (lf 3342687)) (node (node (lf 47832447000599) (lf 9371999917527620468764) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235326147) (lf 9150639012831959007304) (lf 15235326147) (lf 15235326147)) (node (lf 17114718439) (lf 8191246172719034187814) (lf 17114718439) (lf 17114718439)) (lf 85767678558219)) (node (node (lf 29140078338053) (lf 9150611975841031946284) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455598217) (lf 1117018059967332448) (lf 114912455598217) (lf 114912455598217)) (lf 140753864720572) (lf 1053962166686400523)) (node (node (lf 103915460059277) (lf 9150611980239078457396) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295802005) (lf 7674512144379207122956) (lf 14295802005) (lf 14295802005)) (lf 3227941) (lf 900825483422728216))) (node (node (node (lf 11610988677) (lf 7822284264148849655836) (lf 11610988677) (lf 11610988677)) (node (lf 12013887643) (lf 981890278326222912) (lf 12013887643) (lf 12013887643)) (node (lf 134155788124324) (lf 999889287967916068) (lf 134155788124324) (lf 134155788124324)) (lf 3391851)) (node (node (lf 14698127515) (lf 8043600165833586163756) (lf 14698127515) (lf 14698127515)) (node (lf 14295802051) (lf 1035944469373648980) (lf 14295802051) (lf 14295802051)) (node (lf 811059) (lf 114361558171728) (lf 811059) (lf 811059)) (lf 1116987273641295883)) (node (node (lf 99517413499013) (lf 9150404814656219037748) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832722061) (lf 9372063010803357253738) (lf 14832722061) (lf 14832722061)) (lf 2105593) (lf 1053968763756265483)) (node (node (lf 7449600047) (lf 9371810780636921724982) (lf 7449600047) (lf 7449600047)) (node (lf 16644735176) (lf 101165808320524) (lf 16644735176) (lf 16644735176)) (lf 3522869) (lf 1053952271081603096)))) (node (node (node (node (lf 1597587) (lf 1117012562409111576) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 1053942375477067830) (lf 1466531) (lf 1466531)) (node (lf 14832803997) (lf 747685509006147604) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 10403094675) (lf 954848889352650780) (lf 10403094675) (lf 10403094675)) (node (lf 1432213954964668462) (lf 954873078608461896) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1108016365720617126) (lf 891820489096872004) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 8633977040986658373676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217785703672605851654) (lf 128649974775894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147495) (lf 1035927976698888199)) (node (node (lf 11879637129) (lf 9371846808334429126708) (lf 11879637129) (lf 11879637129)) (node (lf 1513262256791076936) (lf 7305658325498614562824) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3195149) (lf 954857684640038936))) (node (node (node (lf 13221568645) (lf 6641602571436743295004) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578662) (lf 9371972910223507357750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520556818512) (lf 828747003898052630) (lf 193520556818512) (lf 193520556818512)) (lf 3539285)) (node (node (lf 117110136283283) (lf 1026906483659112476) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288670369) (lf 9150566955237920948296) (lf 106115288670369) (lf 106115288670369)) (node (lf 876645) (lf 828755801064947750) (lf 876645) (lf 876645)) (lf 119852807421963)) (node (node (lf 2617548835) (lf 1144008871808516140) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1144034160576036954) (lf 44535120437257) (lf 44535120437257)) (lf 2039929) (lf 1053958868151468043)) (node (node (lf 26941055131685) (lf 8412697181293080428596) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 5534689831825006821388) (lf 14698569875) (lf 14698569875)) (lf 3424537) (lf 1053941275965161496))) (node (node (node (lf 13490004101) (lf 8412526031313100505116) (lf 13490004101) (lf 13490004101)) (node (lf 16711622839) (lf 8412670166292385923136) (lf 16711622839) (lf 16711622839)) (node (lf 8634112179769926238370) (lf 882793498230161434) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490145)) (node (node (lf 12215050386) (lf 7822230229749414133804) (lf 12215050386) (lf 12215050386)) (node (lf 14161633475) (lf 116554675699796) (lf 14161633475) (lf 14161633475)) (node (lf 17248936113) (lf 936849889374634032) (lf 17248936113) (lf 17248936113)) (lf 1035913683047514123)) (node (node (lf 11611185315) (lf 9371981911925203976236) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1144040757645852768) (lf 1663051) (lf 1663051)) (lf 1720444884563640382) (lf 125351037239303)) (node (node (lf 846773498580123812) (lf 9371981916323250487348) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641372183) (lf 720658413146783756) (lf 52232641372183) (lf 52232641372183)) (lf 3309863) (lf 105559559241752))) (node (node (node (lf 647185) (lf 8412580074508629049372) (lf 647185) (lf 647185)) (node (lf 103366039781530) (lf 9150566950839874437184) (lf 103366039781530) (lf 103366039781530)) (node (lf 61029942616103) (lf 936839992696242214) (lf 61029942616103) (lf 61029942616103)) (lf 3309935)) (node (node (lf 1286173) (lf 9150404810258172526636) (lf 1286173) (lf 1286173)) (node (lf 15369576645) (lf 8634103163766457532500) (lf 15369576645) (lf 15369576645)) (node (lf 2007267) (lf 891820485338775620) (lf 2007267) (lf 2007267)) (lf 900818886352863239)) (node (node (lf 8412526040113556504708) (lf 864790090273521716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120960239354052) (lf 134702523793446) (lf 120960239354052) (lf 120960239354052)) (lf 3195139) (lf 1144042956669141003)) (node (node (lf 1369121227842879504) (lf 8412616117599299239990) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1558297154224275530) (lf 999887087602483212) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522871) (lf 116554675683352))))) (node (node (node (node (node (lf 548869) (lf 1144030862041055256) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 8043735279319965663286) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 8781388846397831544844) (lf 122610245066955) (lf 122610245066955)) (lf 3408193)) (node (node (lf 5435957261) (lf 7822320292945868685340) (lf 5435957261) (lf 5435957261)) (node (lf 1548445) (lf 1116998268757999680) (lf 1548445) (lf 1548445)) (node (lf 108203214782563847118798886) (lf 882802294725836848) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627)) (node (node (lf 1279038238836817932) (lf 8043645201829859950636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369674949) (lf 9371981933915436531796) (lf 15369674949) (lf 15369674949)) (node (lf 2023603) (lf 1071978764487688286) (lf 2023603) (lf 2023603)) (lf 1026919677798285323)) (node (node (lf 10847144912192639614982) (lf 8633941016587685855284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 6493884492663606050824) (lf 5436465227) (lf 5436465227)) (lf 3326211) (lf 954848888546885656))) (node (node (node (lf 1409359877) (lf 136347495694360) (lf 1409359877) (lf 1409359877)) (node (lf 169328347856916) (lf 8634058111277509328950) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690001999) (lf 882793497827508244) (lf 53332690001999) (lf 53332690001999)) (lf 3195211)) (node (node (lf 1220629) (lf 981870486714236956) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 981894675970048072) (lf 140200686117047) (lf 140200686117047)) (node (lf 1621353597059760200) (lf 999907979665588294) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3441023)) (node (node (lf 1319063) (lf 954857685445673004) (lf 1319063) (lf 1319063)) (node (lf 126457260597442) (lf 1117018059967332438) (lf 126457260597442) (lf 126457260597442)) (lf 8523800631) (lf 981890277923356683)) (node (node (lf 12416589961) (lf 8634031088580233429044) (lf 12416589961) (lf 12416589961)) (node (lf 5839167571) (lf 891813890416492552) (lf 5839167571) (lf 5839167571)) (lf 3244303) (lf 1116987273641295896))) (node (node (node (lf 13221666949) (lf 774704904257503260) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669463) (lf 7822320312737077985344) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181492323) (lf 87970997403670) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 810733704834072708) (lf 8486529180390187106332) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1597507) (lf 1117002666804510792) (lf 1597507) (lf 1597507)) (node (lf 61030076833871) (lf 909828290939273254) (lf 61030076833871) (lf 61030076833871)) (lf 136347495104523)) (node (node (lf 15235063971) (lf 9371927868729675431980) (lf 15235063971) (lf 15235063971)) (node (lf 12101532530700077023240) (lf 9150621008329054142554) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16712130745) (lf 128649974693895)) (node (node (lf 3288702989) (lf 1026919677798645812) (lf 3288702989) (lf 3288702989)) (node (lf 1531270608053633044) (lf 6272559594774731063308) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244315) (lf 100061329932312))) (node (node (node (lf 614411) (lf 7379517370382741323804) (lf 614411) (lf 614411)) (node (lf 1116998273120780468) (lf 981890277923536960) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7047258149) (lf 828753601236353050) (lf 7047258149) (lf 7047258149)) (lf 3359079)) (node (node (lf 153933305774088) (lf 8633886968994110799916) (lf 153933305774088) (lf 153933305774088)) (node (lf 11953868501719538221060) (lf 1144030862041071700) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15973613744) (lf 104465953521726) (lf 15973613744) (lf 15973613744)) (lf 819749693805658123)) (node (node (lf 125906229436579) (lf 7379517383576880857140) (lf 125906229436579) (lf 125906229436579)) (node (lf 15772377291) (lf 9371981942711529554020) (lf 15772377291) (lf 15772377291)) (lf 1153061708850118846) (lf 139646433230859)) (node (node (lf 3288719399) (lf 7822284278442500816950) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038389123694614) (lf 6051225687487578062860) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3309873) (lf 1144019866924613656)))) (node (node (node (node (lf 548883) (lf 126450683002904) (lf 548883) (lf 548883)) (node (lf 12282405043) (lf 8634031089679745056822) (lf 12282405043) (lf 12282405043)) (node (lf 999920078253801626) (lf 765688909446594572) (lf 999920078253801626) (lf 999920078253801626)) (lf 3547567)) (node (node (lf 10035389090457605734408) (lf 8412616103305648078876) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12685058221) (lf 9371972915721065496640) (lf 12685058221) (lf 12685058221)) (node (lf 135805726941383) (lf 108864000491590) (lf 135805726941383) (lf 135805726941383)) (lf 3408249)) (node (node (lf 86322065875085) (lf 8633941012189639344172) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 1026940568519524438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1108019663920054450) (lf 900819985864507403)) (node (node (lf 15503646887) (lf 900818887292551220) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 882793497022201864) (lf 5302214727) (lf 5302214727)) (lf 3383707) (lf 1053928081825431576))) (node (node (node (lf 4630618117) (lf 1117018059967332376) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759972) (lf 1035927976699232310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418639) (lf 999887088139354132) (lf 69825364418639) (lf 69825364418639)) (lf 3244369)) (node (node (lf 29139004497941) (lf 1053928081825906716) (lf 29139004497941) (lf 29139004497941)) (node (lf 2089151) (lf 1053952271081717832) (lf 2089151) (lf 2089151)) (node (lf 13355938164155175485482) (lf 122056528953438) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 94560952975371)) (node (node (lf 1564827) (lf 9371900847131911159852) (lf 1564827) (lf 1564827)) (node (lf 44535120453701) (lf 1144040757645852758) (lf 44535120453701) (lf 44535120453701)) (lf 17114800375) (lf 1116998268757737483)) (node (node (lf 101166882275464) (lf 98962489655348) (lf 101166882275464) (lf 101166882275464)) (node (lf 5839151171) (lf 7674728314962298044424) (lf 5839151171) (lf 5839151171)) (lf 3195157) (lf 900818886352863256))) (node (node (node (lf 319495) (lf 9150359765465805717532) (lf 319495) (lf 319495)) (node (lf 9076626847213796245654) (lf 8486403099391829803072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 6494019608349008805910) (lf 15369789635) (lf 15369789635)) (lf 3490139)) (node (node (lf 7822230220957683957892) (lf 9150620974244193681436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13356277955) (lf 9371972920119112007752) (lf 13356277955) (lf 13356277955)) (node (lf 13503584176538181550126) (lf 1071957877524906022) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 864776894657298443)) (node (node (lf 8338730055520019054755) (lf 1116987273641721900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614601) (lf 9372063002007264231514) (lf 114912455614601) (lf 114912455614601)) (lf 2105533) (lf 119853210615819)) (node (node (lf 103915728511147) (lf 1144013269855109172) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916693) (lf 7231790286609372577804) (lf 14295916693) (lf 14295916693)) (lf 3490077) (lf 1035927976698888216))) (node (node (node (lf 9887580933094851559428) (lf 8412535038512355262492) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819259563) (lf 1053947873035206720) (lf 12819259563) (lf 12819259563)) (node (lf 134155788370116) (lf 936849887898239002) (lf 134155788370116) (lf 134155788370116)) (lf 3178857)) (node (node (lf 1286299) (lf 7379517379178834346028) (lf 1286299) (lf 1286299)) (node (lf 13490495683) (lf 9150566961834990714964) (lf 13490495683) (lf 13490495683)) (node (lf 974931) (lf 1071965575314260038) (lf 974931) (lf 974931)) (lf 1026915279751708679)) (node (node (lf 12148056197) (lf 819754094670823476) (lf 12148056197) (lf 12148056197)) (node (lf 14832771275) (lf 9150639029324633423974) (lf 14832771275) (lf 14832771275)) (lf 17249067257) (lf 1117018059967332363)) (node (node (lf 4228243499) (lf 8412580088802280210486) (lf 4228243499) (lf 4228243499)) (node (lf 2031828) (lf 7305604284502109274124) (lf 2031828) (lf 2031828)) (lf 3424565) (lf 109957605818392)))) (node (node (node (node (lf 1335429) (lf 119853210615832) (lf 1335429) (lf 1335429)) (node (lf 1499315) (lf 100062001283126) (lf 1499315) (lf 1499315)) (node (lf 1810651) (lf 720658413683654676) (lf 1810651) (lf 1810651)) (lf 3342661)) (node (node (lf 1812127763) (lf 9371846795140289593372) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211759) (lf 9371999937318829768768) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108016365720846502) (lf 12349341800) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506553)) (node (node (lf 103914654638221) (lf 900814489917128748) (lf 103914654638221) (lf 103914654638221)) (node (lf 56630687883331) (lf 1144034160575987798) (lf 56630687883331) (lf 56630687883331)) (lf 2007221) (lf 100062001020939)) (node (node (lf 12416508069) (lf 8486403092794760036404) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 6272631650169745866760) (lf 7449731143) (lf 7449731143)) (lf 3260681) (lf 819749693805658136))) (node (node (node (lf 9463472261) (lf 1117021358502264856) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 8486529194683838267446) (lf 1499191) (lf 1499191)) (node (lf 193520556818512) (lf 7453250299084138692628) (lf 193520556818512) (lf 193520556818512)) (lf 3424597)) (node (node (lf 83418980732527781374738436) (lf 8634058096983858167836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028272) (lf 8412697192288196706376) (lf 175926223028272) (lf 175926223028272)) (node (lf 130857656139978) (lf 765702103586127908) (lf 130857656139978) (lf 130857656139978)) (lf 109955994812427)) (node (node (lf 1827007) (lf 1035922479141011500) (lf 1827007) (lf 1827007)) (node (lf 44535120453641) (lf 1026940568519573594) (lf 44535120453641) (lf 44535120453641)) (lf 17114783927) (lf 116554004594699)) (node (node (lf 15771984035) (lf 1116991671688151092) (lf 15771984035) (lf 15771984035)) (node (lf 14295916739) (lf 8781541966586139164680) (lf 14295916739) (lf 14295916739)) (lf 3277079) (lf 98962489376792))) (node (node (node (lf 79791760533807327459983364) (lf 7379508363183486566428) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416639157) (lf 954868679890862144) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 101165136936982) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 10256777027746147745798) (lf 6715425585324827770924) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13624729795) (lf 9371999941716876279880) (lf 13624729795) (lf 13624729795)) (node (lf 140203773485287) (lf 999890383721447462) (lf 140203773485287) (lf 140203773485287)) (lf 981870486713761803)) (node (node (lf 55528894341157) (lf 9371972904725949218860) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495625) (lf 1144039658134208608) (lf 13490495625) (lf 13490495625)) (lf 2089087) (lf 1117012562409111563)) (node (node (lf 97318390243469) (lf 9371972909123995729972) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 8191020978444014092300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407) (lf 954868679756480536))) (node (node (node (lf 11611119757) (lf 864776896133988380) (lf 11611119757) (lf 11611119757)) (node (lf 104466222563498) (lf 8412697187890150195264) (lf 104466222563498) (lf 104466222563498)) (node (lf 1892455) (lf 90170691747876) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 1269907) (lf 819749696624312364) (lf 1269907) (lf 1269907)) (node (lf 15369543875) (lf 1053958868151566420) (lf 15369543875) (lf 15369543875)) (node (lf 679987) (lf 130854232637544) (lf 679987) (lf 679987)) (lf 1144008871808172043)) (node (node (lf 125906229502117) (lf 9371765743541136310324) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832771269) (lf 1103463281961631756) (lf 14832771269) (lf 14832771269)) (lf 17249018049) (lf 1117019159478976523)) (node (node (lf 1450033) (lf 7822320307239519846454) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 882793497290637324) (lf 1794139) (lf 1794139)) (lf 3359031) (lf 1117002666804314136)))) (node (node (node (node (lf 1597603) (lf 1144034160575987736) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 1116992771199778870) (lf 1466515) (lf 1466515)) (node (lf 1810589) (lf 765699907515662356) (lf 1810589) (lf 1810589)) (lf 3260743)) (node (node (lf 12013707411) (lf 8412670146501176623132) (lf 12013707411) (lf 12013707411)) (node (lf 12953575607) (lf 8412670170690432434248) (lf 12953575607) (lf 12953575607)) (node (lf 66527500755045) (lf 936856485370658884) (lf 66527500755045) (lf 66527500755045)) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 9150485875051465343020) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768226848774) (lf 136347495694422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121147479) (lf 1035927976698888203)) (node (node (lf 12416508041) (lf 8043735278220454035508) (lf 12416508041) (lf 12416508041)) (node (lf 12396644407632502259728) (lf 747672311913824264) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3244301) (lf 94563771711512))) (node (node (node (lf 10000375941) (lf 6715389547731715719196) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503578646) (lf 9150620988537844842550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 23623114832) (lf 765699907649880086) (lf 23623114832) (lf 23623114832)) (lf 3359063)) (node (node (lf 99516339626117) (lf 1035913683048071196) (lf 99516339626117) (lf 99516339626117)) (node (lf 141300197630113) (lf 9371927884122838220872) (lf 141300197630113) (lf 141300197630113)) (node (lf 876589) (lf 828759099599880230) (lf 876589) (lf 876589)) (lf 6442647563)) (node (node (lf 2886000675) (lf 981879283209945132) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 8486529214475047567450) (lf 57729259970569) (lf 57729259970569)) (lf 206716307161192) (lf 1117009263874179083)) (node (node (lf 26941055131661) (lf 8486484157588052852788) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 5682263784414951669772) (lf 1744981) (lf 1744981)) (lf 3490073) (lf 1116991671687872536))) (node (node (node (lf 13422895236) (lf 8486313007608072929308) (lf 13422895236) (lf 13422895236)) (node (lf 12953526453) (lf 8486457142587358347328) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 891800697484918810) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 13745439023113) (lf 810742496698466348) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 1026937269984608340) (lf 15235375299) (lf 15235375299)) (node (lf 16040730801) (lf 882809992917844030) (lf 16040730801) (lf 16040730801)) (lf 1053928081825431563)) (node (node (lf 12148056227) (lf 9150638997438796218412) (lf 12148056227) (lf 12148056227)) (node (lf 12175256455500754599946) (lf 1117021358502264928) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1720444884563509310) (lf 125351037239307)) (node (node (lf 792728653582860428) (lf 9150639001836842729524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672326) (lf 6051207673089068548108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326247) (lf 1026926274868150296))) (node (node (node (lf 647215) (lf 8486367050803601473564) (lf 647215) (lf 647215)) (node (lf 104465551409306) (lf 9371927879724791709760) (lf 104465551409306) (lf 104465551409306)) (node (lf 57731273252903) (lf 999890387479543846) (lf 57731273252903) (lf 57731273252903)) (lf 3342703)) (node (node (lf 15944730714125) (lf 9371765739143089799212) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495621) (lf 9150611997831264501844) (lf 13490495621) (lf 13490495621)) (node (lf 2007251) (lf 936856481612562500) (lf 2007251) (lf 2007251)) (lf 900818886352863243)) (node (node (lf 1368103) (lf 8043645206227906461748) (lf 1368103) (lf 1368103)) (node (lf 114362766885004) (lf 5460866824533992112136) (lf 114362766885004) (lf 114362766885004)) (lf 3227907) (lf 1144050653250650123)) (node (node (lf 12953460909) (lf 8486403093894271664182) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275482) (lf 6272631652368769122316) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277119) (lf 1026937269984591896))))) (node (node (node (node (node (lf 286731) (lf 119852807929880) (lf 286731) (lf 286731)) (node (lf 3691421747) (lf 954863183003811894) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 828753600296828940) (lf 122610245001371) (lf 122610245001371)) (lf 3440961)) (node (node (lf 3288473609) (lf 900805693153017884) (lf 3288473609) (lf 3288473609)) (node (lf 12953559221) (lf 8486529200181396406336) (lf 12953559221) (lf 12953559221)) (node (lf 108203214755541699262988326) (lf 891809493980594224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506547)) (node (node (lf 156132597465100) (lf 864785692898099244) (lf 156132597465100) (lf 156132597465100)) (node (lf 14295801989) (lf 9150639019429028773972) (lf 14295801989) (lf 14295801989)) (lf 1859795) (lf 1116991671687872523)) (node (node (lf 10847144912193109417990) (lf 9150449850652492824628) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465223) (lf 720657313366704136) (lf 5436465223) (lf 5436465223)) (lf 3449251) (lf 981870486713761816))) (node (node (node (lf 2483101701) (lf 139646433230872) (lf 2483101701) (lf 2483101701)) (node (lf 1387137825643986964) (lf 9150566945342316298294) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701911) (lf 891800697082265620) (lf 69825498701911) (lf 69825498701911)) (lf 3244363)) (node (node (lf 29138736029715) (lf 85768350122012) (lf 29138736029715) (lf 29138736029715)) (node (lf 17114341567) (lf 109957605933128) (lf 17114341567) (lf 17114341567)) (node (lf 1621361843598311496) (lf 108862389420102) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3506559)) (node (node (lf 1564833) (lf 8412670155297269645356) (lf 1564833) (lf 1564833)) (node (lf 15436677319) (lf 1144039658134208598) (lf 15436677319) (lf 15436677319)) (lf 7986798679) (lf 105559559241739)) (node (node (lf 101166882275492) (lf 9150539922645040398388) (lf 101166882275492) (lf 101166882275492)) (node (lf 6107603027) (lf 936849886690279432) (lf 6107603027) (lf 6107603027)) (lf 3260687) (lf 1144008871808172056))) (node (node (node (lf 13221798021) (lf 8412490002516081475612) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 900825484362317888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181459523) (lf 6272631657866327261206) (lf 7181459523) (lf 7181459523)) (lf 3391835)) (node (node (lf 954848892909928580) (lf 8634103132980131954716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 1144024264971386952) (lf 4765294659) (lf 4765294659)) (node (lf 69826438291535) (lf 936849888703545382) (lf 69826438291535) (lf 69826438291535)) (lf 774704900767711243)) (node (node (lf 11476983971) (lf 1026915279752134700) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 9371981937213971415130) (lf 114912455614661) (lf 114912455614661)) (lf 1153058410315284664) (lf 128649974693899)) (node (node (lf 3020201997) (lf 1035926877187604532) (lf 3020201997) (lf 3020201997)) (node (lf 186922681532436) (lf 6493920523659648335884) (lf 186922681532436) (lf 186922681532436)) (lf 3375389) (lf 981884780365135896))) (node (node (node (lf 1155085) (lf 7822239228152575868956) (lf 1155085) (lf 1155085)) (node (lf 12819341483) (lf 105559559422016) (lf 12819341483) (lf 12819341483)) (node (lf 57731139018789) (lf 7453250302382673575962) (lf 57731139018789) (lf 57731139018789)) (lf 3424615)) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 981901273442500692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140753461969072) (lf 936856486981271620) (lf 140753461969072) (lf 140753461969072)) (lf 900814488306286599)) (node (node (lf 12148121765) (lf 7822239241346715402292) (lf 12148121765) (lf 12148121765)) (node (lf 129207314768067) (lf 9150639028225121796196) (lf 129207314768067) (lf 129207314768067)) (lf 1153061708849987774) (lf 1035953265466703883)) (node (node (lf 4228259887) (lf 864791189785149494) (lf 4228259887) (lf 4228259887)) (node (lf 16711852233) (lf 6125012663782550487052) (lf 16711852233) (lf 16711852233)) (lf 3326257) (lf 954873077803057176)))) (node (node (node (node (lf 548899) (lf 128649974693912) (lf 548899) (lf 548899)) (node (lf 1482931) (lf 9150539923744552026166) (lf 1482931) (lf 1482931)) (node (lf 990912328639266970) (lf 828759097855049740) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178821)) (node (node (lf 1204243) (lf 8486403079600620503068) (lf 1204243) (lf 1204243)) (node (lf 12685058205) (lf 9150620994035402981440) (lf 12685058205) (lf 12685058205)) (node (lf 135805726941351) (lf 111063023747146) (lf 135805726941351) (lf 135805726941351)) (lf 3424633)) (node (node (lf 88521223348365) (lf 9150449846254446313516) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1035947767908483158) (lf 1630279) (lf 1630279)) (lf 2040053) (lf 954863182198259723)) (node (node (lf 127005875298467) (lf 8043681235024925491252) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 891800696276959240) (lf 6375989323) (lf 6375989323)) (lf 3178761) (lf 1116978477548142616))) (node (node (node (lf 2483200005) (lf 1144039658134208536) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424759956) (lf 1053942375477149750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12913153249393756520526) (lf 87970863185940) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3342673)) (node (node (lf 46731190542357) (lf 1116978477548617756) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581121) (lf 1117002666804428872) (lf 1581121) (lf 1581121)) (node (lf 131407411962027) (lf 130852622024808) (lf 131407411962027) (lf 131407411962027)) (lf 100059182202891)) (node (node (lf 1826971) (lf 981879282807259180) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 1117021358502264918) (lf 57729259987013) (lf 57729259987013)) (lf 16712130791) (lf 1026930672914726919)) (node (node (lf 101166882259080) (lf 1026919677798563892) (lf 101166882259080) (lf 101166882259080)) (node (lf 5839151123) (lf 882780300735184904) (lf 5839151123) (lf 5839151123)) (lf 3162391) (lf 954862082686615576))) (node (node (node (lf 581639) (lf 9371720694350722990108) (lf 581639) (lf 581639)) (node (lf 9076653869361651826838) (lf 8633977051981774651456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789603) (lf 891813891356016662) (lf 15369789603) (lf 15369789603)) (lf 3539291)) (node (node (lf 954862087519248516) (lf 9371981903129110954012) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 13624713411) (lf 8634112164368642523208) (lf 13624713411) (lf 13624713411)) (node (lf 16040943847) (lf 7305766428382346068006) (lf 16040943847) (lf 16040943847)) (lf 900805692213133323)) (node (node (lf 1351717) (lf 1144008871808598060) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1035953265466703968) (lf 13490512009) (lf 13490512009)) (lf 2007229) (lf 1026940568519524363)) (node (node (lf 97318390292621) (lf 8486529193584326639668) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832804037) (lf 7305577262904345001996) (lf 14832804037) (lf 14832804037)) (lf 3522845) (lf 1116992771199516696))) (node (node (node (lf 9887652990688889487364) (lf 8633895967397272535068) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819259547) (lf 1116998268757917760) (lf 12819259547) (lf 12819259547)) (node (lf 134155788370084) (lf 101166076919844) (lf 134155788370084) (lf 134155788370084)) (lf 3211625)) (node (node (lf 10537361555) (lf 7822239236948668891180) (lf 10537361555) (lf 10537361555)) (node (lf 117111478853827) (lf 9371927890719907987540) (lf 117111478853827) (lf 117111478853827)) (node (lf 974899) (lf 936859785516154954) (lf 974899) (lf 974899)) (lf 1026915279751708683)) (node (node (lf 15369412773) (lf 8412535051706494795828) (lf 15369412773) (lf 15369412773)) (node (lf 14027415693) (lf 9371999958209550696550) (lf 14027415693) (lf 14027415693)) (lf 2105599) (lf 1144039658134208519)) (node (node (lf 4228243495) (lf 8486367065097252634678) (lf 4228243495) (lf 4228243495)) (node (lf 16644735176) (lf 7453178237092054122508) (lf 16644735176) (lf 16644735176)) (lf 3473717) (lf 1026930672914726936)))) (node (node (node (node (lf 1597573) (lf 1026940568519524376) (lf 1597573) (lf 1597573)) (node (lf 12282388643) (lf 1026920777310191670) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 720660612706942996) (lf 14832853149) (lf 14832853149)) (lf 3162439)) (node (node (lf 5570224147) (lf 954848888681562140) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956087) (lf 954873077937373256) (lf 69823350956087) (lf 69823350956087)) (node (lf 1071983720075411622) (lf 130854233047150) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539321)) (node (node (lf 121506840682637) (lf 8412616112101741101100) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 125351037239382) (lf 56630687948871) (lf 56630687948871)) (lf 2023543) (lf 1026920777309929479)) (node (node (lf 11208532105) (lf 8633977045384704884788) (lf 11208532105) (lf 11208532105)) (node (lf 7449862223) (lf 6493992579054663139336) (lf 7449862223) (lf 7449862223)) (lf 3293449) (lf 864785690750451736))) (node (node (node (lf 10000343173) (lf 1144042956669141016) (lf 10000343173) (lf 10000343173)) (node (lf 34638307680295) (lf 8634103147273783115830) (lf 34638307680295) (lf 34638307680295)) (node (lf 23623114846) (lf 936849887495585812) (lf 23623114846) (lf 23623114846)) (lf 3473749)) (node (node (lf 99516339626131) (lf 9150566931048665137180) (lf 99516339626131) (lf 99516339626131)) (node (lf 21475369008) (lf 8486484168583169130568) (lf 21475369008) (lf 21475369008)) (node (lf 130857656139946) (lf 792723701350400036) (lf 130857656139946) (lf 130857656139946)) (lf 116553869885451)) (node (node (lf 999903581619568790) (lf 1053936877918928940) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 57729259986953) (lf 1053962166686449754) (lf 57729259986953) (lf 57729259986953)) (lf 16577781943) (lf 981901273039798283)) (node (node (lf 128654404575394) (lf 1144013269855027252) (lf 128654404575394) (lf 128654404575394)) (node (lf 14295916691) (lf 936823496263729160) (lf 14295916691) (lf 14295916691)) (lf 3326231) (lf 1026919677798285336))) (node (node (node (lf 9740205138888510980100) (lf 8043591149838238384156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953526455) (lf 8043735284817523802176) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 891795196571336726) (lf 15772442819) (lf 15772442819)) (lf 3408225)) (node (node (lf 10256777044238822162438) (lf 7084360466799689891884) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14161600707) (lf 9372062992111659581512) (lf 14161600707) (lf 14161600707)) (node (lf 139654017663206) (lf 8781650069469870669862) (lf 139654017663206) (lf 139654017663206)) (lf 85768349646859)) (node (node (lf 10773348923200854310916) (lf 8634112148975479734316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399305) (lf 1053968763756265568) (lf 14027399305) (lf 14027399305)) (lf 69826438225983) (lf 1144034160575987719)) (node (node (lf 103915728511117) (lf 8634112153373526245428) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641470535) (lf 666609717644263436) (lf 52232641470535) (lf 52232641470535)) (lf 3211559) (lf 105558888153112))) (node (node (node (lf 94568470126724) (lf 8043645193033766928412) (lf 94568470126724) (lf 94568470126724)) (node (lf 104466222563482) (lf 8486484164185122619456) (lf 104466222563482) (lf 104466222563482)) (node (lf 61029942616163) (lf 101166211137574) (lf 61029942616163) (lf 61029942616163)) (lf 3457387)) (node (node (lf 1794203) (lf 8412535047308448284716) (lf 1794203) (lf 1794203)) (node (lf 125908377182403) (lf 1117009263874277460) (lf 125908377182403) (lf 125908377182403)) (node (lf 1666396739890462770) (lf 891817186803892286) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 819754091852234763)) (node (node (lf 125905692565637) (lf 7379562419573154644020) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027366541) (lf 134700913033236) (lf 14027366541) (lf 14027366541)) (lf 2105537) (lf 1144040757645852683)) (node (node (lf 35737416605713) (lf 900819986804178998) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232909840411) (lf 891800696545394700) (lf 52232909840411) (lf 52232909840411)) (lf 3408183) (lf 1144024264971190296)))) (node (node (node (node (lf 106663500726404) (lf 125351037239320) (lf 106663500726404) (lf 106663500726404)) (node (lf 1482805) (lf 1144014369366655030) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 792721505279934484) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 14161191059) (lf 8486457122796149047324) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 8486457146985404858440) (lf 1581247) (lf 1581247)) (node (lf 57731273498697) (lf 999906880153960516) (lf 57731273498697) (lf 57731273498697)) (lf 3359103)) (node (node (lf 8117414155484147122316) (lf 9371846803936382615596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007083520195) (lf 139646433230934) (lf 127007083520195) (lf 127007083520195)) (lf 8121147447) (lf 1053942375476805639)) (node (node (lf 12416589989) (lf 954862083492184116) (lf 12416589989) (lf 12416589989)) (node (lf 1513254010252492816) (lf 8781397851398063046664) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3326221) (lf 94564442800152))) (node (node (node (lf 11074117765) (lf 7084324429206577840156) (lf 11074117765) (lf 11074117765)) (node (lf 11437512780695877238806) (lf 9371981917422762115126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 792721505414152214) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 117108525670533) (lf 1053928081825988636) (lf 117108525670533) (lf 117108525670533)) (node (lf 9445602264933595545776) (lf 1026930672914923592) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 827437) (lf 855785095410728998) (lf 827437) (lf 827437)) (lf 125351036649479)) (node (node (lf 11208532131) (lf 8412697176895033917484) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 8634103167064992415834) (lf 57729796874249) (lf 57729796874249)) (lf 206716307161192) (lf 6443155467)) (node (node (lf 24741897609229) (lf 8634058110177997701172) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922681647172) (lf 720657313635139596) (lf 186922681647172) (lf 186922681647172)) (lf 3522841) (lf 1144013269854748696))) (node (node (node (lf 106507) (lf 8633886960198017777692) (lf 106507) (lf 106507)) (node (lf 136902151184565) (lf 8634031095177303195712) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778806309) (lf 999887088542007322) (lf 6778806309) (lf 6778806309)) (lf 3539297)) (node (node (lf 153933305790484) (lf 8043591158634331406380) (lf 153933305790484) (lf 153933305790484)) (node (lf 8338874188302428700867) (lf 1035944469373567060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248690353) (lf 891817192172601406) (lf 17248690353) (lf 17248690353)) (lf 1116978477548142603)) (node (node (lf 15369281699) (lf 9371999926323713490988) (lf 15369281699) (lf 15369281699)) (node (lf 12175328513094792527882) (lf 1144042956669141088) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1720444884026638398) (lf 126450683084811)) (node (node (lf 846773498580123788) (lf 9371999930721760002100) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12618104422856248672278) (lf 6272568601973985820684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3457325) (lf 1035933474257109016))) (node (node (node (lf 9961593105863934033926) (lf 8633941003393546321948) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1581245) (lf 1026926274868412480) (lf 1581245) (lf 1581245)) (node (lf 61029808365607) (lf 91270203375654) (lf 61029808365607) (lf 61029808365607)) (lf 3482023)) (node (node (lf 1279038238836817932) (lf 7379562415175108132908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 9371972926716181774420) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007219) (lf 936857581124190278) (lf 2007219) (lf 2007219)) (lf 954862082686615563)) (node (node (lf 56628540137507) (lf 864790090944610356) (lf 56628540137507) (lf 56628540137507)) (node (lf 120960239353996) (lf 720652915320127496) (lf 120960239353996) (lf 120960239353996)) (lf 3260675) (lf 819740897712504856)) (node (node (lf 1450157) (lf 8633977046484216512566) (lf 1450157) (lf 1450157)) (node (lf 1558297154224209946) (lf 7010501415318493364236) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326271) (lf 1035944469373550616))))) (node (node (node (node (node (lf 548875) (lf 6443155480) (lf 548875) (lf 548875)) (node (lf 3557187619) (lf 8412670160794827784246) (lf 3557187619) (lf 3557187619)) (node (lf 999920078253867210) (lf 828755799320117260) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506497)) (node (node (lf 5435957257) (lf 8043681221830785957916) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 8634103152771341254720) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526599) (lf 999895885037682736) (lf 131407143526599) (lf 131407143526599)) (lf 3252619)) (node (node (lf 88521223397525) (lf 8412580083304722071596) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543813) (lf 9371999948313946046548) (lf 15369543813) (lf 15369543813)) (lf 1859763) (lf 1144013269854748683)) (node (node (lf 12282290339) (lf 9371810779537410097204) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 720660611901636616) (lf 6376005711) (lf 6376005711)) (lf 3514795) (lf 1026906483658555416))) (node (node (node (lf 4630585349) (lf 1035953265466703896) (lf 4630585349) (lf 4630585349)) (node (lf 169328347742228) (lf 9371927874227233570870) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701903) (lf 909815095591780372) (lf 69825498701903) (lf 69825498701903)) (lf 3178833)) (node (node (lf 29139004465171) (lf 1026906483659030556) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564855) (lf 1026930672914841672) (lf 1564855) (lf 1564855)) (node (lf 1621361843598295112) (lf 111061412675658) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3539327)) (node (node (lf 1826977) (lf 8634031084182186917932) (lf 1826977) (lf 1826977)) (node (lf 15436669122) (lf 1053968763756265558) (lf 15436669122) (lf 15436669122)) (lf 7986798647) (lf 1026926274868150279)) (node (node (lf 96768164659336) (lf 9371900851529957670964) (lf 96768164659336) (lf 96768164659336)) (node (lf 5704933443) (lf 101164197412872) (lf 5704933443) (lf 5704933443)) (lf 3293455) (lf 819754091852234776))) (node (node (node (lf 73735) (lf 8486276978811053899804) (lf 73735) (lf 73735)) (node (lf 9076653869361651925158) (lf 8043681241621995257920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 6493992586751244533782) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 954862087519248530) (lf 9150611967044938924060) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 5033730115) (lf 8634103157169387765832) (lf 5033730115) (lf 5033730115)) (node (lf 69826438291503) (lf 999900283486847014) (lf 69826438291503) (lf 69826438291503)) (lf 810733698323546123)) (node (node (lf 12013887651) (lf 1035922479141093420) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 9150639022727563657306) (lf 13490512069) (lf 13490512069)) (lf 2105589) (lf 136347495612427)) (node (node (lf 11068262641749675245580) (lf 1053941275965521972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832804051) (lf 828743704692031500) (lf 14832804051) (lf 14832804051)) (lf 3391773) (lf 100062001020952))) (node (node (node (lf 24740957921293) (lf 8043600157037493141532) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685041819) (lf 1026926274868330560) (lf 12685041819) (lf 12685041819)) (node (lf 6778560549) (lf 891813891624452122) (lf 6778560549) (lf 6778560549)) (lf 3457383)) (node (node (lf 1270030489893355530) (lf 9371756731943835041836) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 11953940565910645915652) (lf 8412697198885266473044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17181573296) (lf 936857586492899398) (lf 17181573296) (lf 17181573296)) (lf 954857684640038923)) (node (node (lf 11611185285) (lf 819754093999734836) (lf 11611185285) (lf 11611185285)) (node (lf 128657491845314) (lf 9371999957110039068772) (lf 128657491845314) (lf 128657491845314)) (lf 1153061708313116862) (lf 1053967664244621319)) (node (node (lf 7449485359) (lf 8043645207327418089526) (lf 7449485359) (lf 7449485359)) (node (lf 16644735176) (lf 6272586616372495335436) (lf 16644735176) (lf 16644735176)) (lf 3375413) (lf 109956934729752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495612440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170915) (lf 9371900852629469298742) (lf 12148170915) (lf 12148170915)) (node (lf 999919527894007962) (lf 792710507210866700) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195205)) (node (node (lf 1543675923) (lf 8633977032190565351452) (lf 1543675923) (lf 1543675923)) (node (lf 12684992669) (lf 9371981922920320254016) (lf 12684992669) (lf 12684992669)) (node (lf 131407143297191) (lf 114361558630480) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 103914654638229) (lf 900814489246040108) (lf 103914654638229) (lf 103914654638229)) (node (lf 47834058006599) (lf 1053962166686400598) (lf 47834058006599) (lf 47834058006599)) (lf 2007269) (lf 100061329932299)) (node (node (lf 126456052375714) (lf 900818887963639860) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731147) (lf 936836692550746120) (lf 7449731147) (lf 7449731147)) (lf 3211529) (lf 1144000075715018776))) (node (node (node (lf 4630683653) (lf 1117019159478976536) (lf 4630683653) (lf 4630683653)) (node (lf 9002857884217955877012) (lf 1116992771199860790) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587355) (lf 8191093040436098662420) (lf 17114587355) (lf 17114587355)) (lf 3375445)) (node (node (lf 46732801155093) (lf 981870487116922908) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926223028272) (lf 1144024264971305032) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411765419) (lf 828753601907441700) (lf 131407411765419) (lf 131407411765419)) (lf 105557411430411)) (node (node (lf 1564823) (lf 94564443144236) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 1144042956669141078) (lf 40136939708425) (lf 40136939708425)) (lf 16712130743) (lf 1026930672914726923)) (node (node (lf 11611234467) (lf 1035926877187522612) (lf 11611234467) (lf 11611234467)) (node (lf 6107586627) (lf 7674737322161552801800) (lf 6107586627) (lf 6107586627)) (lf 3211543) (lf 98961818288152))) (node (node (node (lf 1122313) (lf 6715425576528734748700) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 9150485886046581620800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772475619) (lf 936849887629803542) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 1237015) (lf 9150638988642703196188) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 9371981927318366765128) (lf 14161584323) (lf 14161584323)) (node (lf 17114718443) (lf 855775195645329446) (lf 17114718443) (lf 17114718443)) (lf 954848888546885643)) (node (node (lf 29140078338083) (lf 8486529189186280128556) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399365) (lf 1053967664244621408) (lf 14027399365) (lf 14027399365)) (lf 1810621) (lf 1035947767908483083)) (node (node (lf 95119232770189) (lf 8634103146174271488052) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832803989) (lf 7453151215494289850380) (lf 14832803989) (lf 14832803989)) (lf 3195173) (lf 1144014369366392856))) (node (node (node (lf 10537246853) (lf 9371765730346996776988) (lf 10537246853) (lf 10537246853)) (node (lf 12819194011) (lf 1144019866924793920) (lf 12819194011) (lf 12819194011)) (node (lf 1099004218327990436) (lf 936838893184614436) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342697)) (node (node (lf 120407060603027) (lf 819749695953223724) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571876035) (lf 1026937269984690260) (lf 125907571876035) (lf 125907571876035)) (node (lf 811091) (lf 999913478834339920) (lf 811091) (lf 811091)) (lf 1035922479140667403)) (node (node (lf 15369281669) (lf 8633895980591412068404) (lf 15369281669) (lf 15369281669)) (node (lf 13624713357) (lf 9372063008604333998182) (lf 13624713357) (lf 13624713357)) (lf 17249067201) (lf 1144039658134208523)) (node (node (lf 7449468967) (lf 8633941017687197483062) (lf 7449468967) (lf 7449468967)) (node (lf 2031816) (lf 8781343810401557757964) (lf 2031816) (lf 2031816)) (lf 3506485) (lf 1035937872303685656)))) (node (node (node (node (lf 1335443) (lf 1053962166686400536) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 1035927976699150390) (lf 12282388627) (lf 12282388627)) (node (lf 1810645) (lf 7453178241490100633620) (lf 1810645) (lf 1810645)) (lf 3211591)) (node (node (lf 10134659219) (lf 8043735265026314502172) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956079) (lf 8043735289215570313288) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108012517094375590) (lf 999903581619077182) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3187075)) (node (node (lf 103914386137229) (lf 8486403088396713525292) (lf 103914386137229) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 126450683084886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523817079) (lf 1026920777309929483)) (node (node (lf 12416589991) (lf 9150485879449511854132) (lf 12416589991) (lf 12416589991)) (node (lf 1712209) (lf 828753600028393480) (lf 1712209) (lf 1712209)) (lf 3326217) (lf 900814488306286616))) (node (node (node (lf 11074084997) (lf 1144050653250650136) (lf 11074084997) (lf 11074084997)) (node (lf 34638307581975) (lf 9150611981338590085174) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818512) (lf 8191237155624174780436) (lf 193520556818512) (lf 193520556818512)) (lf 3490133)) (node (node (lf 117108525670547) (lf 9371927859933582409756) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115557105825) (lf 8634058121173113978952) (lf 106115557105825) (lf 106115557105825)) (node (lf 129207784521898) (lf 936849888569327652) (lf 129207784521898) (lf 129207784521898)) (lf 5771558923)) (node (node (lf 12886220956) (lf 1116987273641639980) (lf 12886220956) (lf 12886220956)) (node (lf 57729796874309) (lf 1117012562409160794) (lf 57729796874309) (lf 57729796874309)) (lf 1144050661371723958) (lf 1026937269984591883)) (node (node (lf 1417261) (lf 981883681256456244) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1071931485487693832) (lf 14698569923) (lf 14698569923)) (lf 3408153) (lf 1035926877187244056))) (node (node (node (lf 9740205143286557491204) (lf 810733701276532764) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 136902151184567) (lf 954868680561950784) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442787) (lf 101165808435226) (lf 15772442787) (lf 15772442787)) (lf 3440993)) (node (node (lf 12282159251) (lf 7379508371979579588652) (lf 12282159251) (lf 12282159251)) (node (lf 15235342531) (lf 981901273039814740) (lf 15235342531) (lf 15235342531)) (node (lf 17248936145) (lf 792726999885283370) (lf 17248936145) (lf 17248936145)) (lf 1026906483658555403)) (node (node (lf 10773348927598900822020) (lf 9150620983040286703660) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 936859236700815496) (lf 1117019159478976608) (lf 936859236700815496) (lf 936859236700815496)) (lf 1720444884563640414) (lf 1144034160575987723)) (node (node (lf 103915460010125) (lf 9150620987438333214772) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470487) (lf 8781316788803793485836) (lf 52232641470487) (lf 52232641470487)) (lf 3227943) (lf 981890277923356696))) (node (node (node (lf 385041) (lf 864776896805077020) (lf 385041) (lf 385041)) (node (lf 104466222497946) (lf 8634058116775067467840) (lf 104466222497946) (lf 104466222497946)) (node (lf 61029942616135) (lf 891803996422455334) (lf 61029942616135) (lf 61029942616135)) (lf 3285391)) (node (node (lf 14698111123) (lf 8633895976193365557292) (lf 14698111123) (lf 14698111123)) (node (lf 14295834821) (lf 1144030862041153620) (lf 14295834821) (lf 14295834821)) (node (lf 2023669) (lf 7674737355146901635140) (lf 2023669) (lf 2023669)) (lf 864790088797028363)) (node (node (lf 125906229436549) (lf 7822284277342989189172) (lf 125906229436549) (lf 125906229436549)) (node (lf 14832771213) (lf 134704134357072) (lf 14832771213) (lf 14832771213)) (lf 3187075) (lf 1117021358502264843)) (node (node (lf 11215908654132681342992) (lf 8043681236124437119030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033349713947) (lf 936836692819181580) (lf 50033349713947) (lf 50033349713947)) (lf 3424567) (lf 116554004594712)))) (node (node (node (node (lf 1089541) (lf 126450683084824) (lf 1089541) (lf 1089541)) (node (lf 29140480991253) (lf 981884780768084022) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034775) (lf 101165808386068) (lf 53332690034775) (lf 53332690034775)) (lf 3424585)) (node (node (lf 12013723795) (lf 8634031075386093895708) (lf 12013723795) (lf 12013723795)) (node (lf 17114341567) (lf 8634031099575349706824) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755017) (lf 107762877792324) (lf 66527500755017) (lf 66527500755017)) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 954857684774584364) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13423403202) (lf 1035953265466703958) (lf 13423403202) (lf 13423403202)) (lf 8523800679) (lf 1116992771199516683)) (node (node (lf 11879620745) (lf 8412670159695316156468) (lf 11879620745) (lf 11879620745)) (node (lf 1712329) (lf 6494019600652427411464) (lf 1712329) (lf 1712329)) (lf 3162383) (lf 1026915279751708696))) (node (node (node (lf 13221601413) (lf 774704903586414620) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957911) (lf 9150639002936354357302) (lf 101717107957911) (lf 101717107957911)) (node (lf 6913040483) (lf 101165808402454) (lf 6913040483) (lf 6913040483)) (lf 3424599)) (node (node (lf 117110136348821) (lf 1116978477548699676) (lf 117110136348821) (lf 117110136348821)) (node (lf 9445602264933595480224) (lf 1035937872303882312) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 882806693175001126) (lf 1957999) (lf 1957999)) (lf 125351036649483)) (node (node (lf 11476967587) (lf 8634058105779951190060) (lf 11476967587) (lf 11476967587)) (node (lf 99135754491495030974873608) (lf 9150612001129799385178) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 25233924214) (lf 125351037157383)) (node (node (lf 26941055082509) (lf 9150566944242804670516) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647124) (lf 6051198665889813790732) (lf 186922681647124) (lf 186922681647124)) (lf 3162395) (lf 900819985864507416))) (node (node (node (lf 221195) (lf 9150395794262824747036) (lf 221195) (lf 221195)) (node (lf 16711622837) (lf 9150539929242110165056) (lf 16711622837) (lf 16711622837)) (node (lf 55531981545509) (lf 87971265839130) (lf 55531981545509) (lf 55531981545509)) (lf 3391845)) (node (node (lf 1261021641035644936) (lf 810742497369554988) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1613893) (lf 1053958868151484500) (lf 1613893) (lf 1613893)) (node (lf 17181819088) (lf 909831590682116158) (lf 17181819088) (lf 17181819088)) (lf 1144000075715018763)) (node (node (lf 99517413499043) (lf 9372062976718496792620) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698504387) (lf 1144050653250650208) (lf 14698504387) (lf 14698504387)) (lf 140204310388959) (lf 128649974775819)) (node (node (lf 846771849111306380) (lf 9372062981116543303732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104419007622332438) (lf 6493929530858903093260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178801) (lf 1053947873035026456))) (node (node (node (lf 1140957193) (lf 9150449837458353291292) (lf 1140957193) (lf 1140957193)) (node (lf 1548469) (lf 1035933474257371200) (lf 1548469) (lf 1548469)) (node (lf 61029808136231) (lf 891806195445710890) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 156132597514260) (lf 7822284272944942678060) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111478853765) (lf 8634112170965712289876) (lf 117111478853765) (lf 117111478853765)) (node (lf 2023651) (lf 999907975907491910) (lf 2023651) (lf 2023651)) (lf 98961818288139)) (node (node (lf 10846928735012479320070) (lf 8412580087702768582708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120959836651660) (lf 6051162634893771505672) (lf 120959836651660) (lf 120959836651660)) (lf 3293443) (lf 864776894657298456)) (node (node (lf 12953460909) (lf 9150485880549023481910) (lf 12953460909) (lf 12953460909)) (node (lf 1558295504352788506) (lf 7453223273088327909388) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3350935) (lf 1053958868151468056))))))
set_option maxRecDepth 524288 in
private def p25802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1542700c3f301d137fe04980e69bfb105c2a84dfb818a033404d822a9bdf0b1418b4d31844217a430182ae8afb034c2d9857c8d3f075c2a8469b8a96139a34cc0331a4d1a5e1ec80d48d1f12dc224845702f11a1e16583268d0b05040bc45918b220152341c5830bcd1a0616283188cff0e7c273409f802e027c11681788b2b190427a45818b021652168c2d1059e142a33ec389073919ee11c85998be6179a126c659086501a6040859900d109161228503049919de02586768baf012c2eb439b810e0e6a33cc1ed1bdd19d620d8d3080ab011c02a4057808e015a029c04700a5039e02f80e682ff012c0bf406d80ba01b2074c05f01d10c66026831880d30174034435d80c60d7218bc04d062d0c6e026831a8307012c0c141858096061206ac04901a9034e02480d286b7018c1ad406b80ba01aa332c68f0d05196e34786648c7f1a3c31f461f8d1e187a2fbc68f0bed16e634785b88b8f1a6c2e3457b8d0e15ea2e8c6870ba1188634b86808c171a5c31046098c1618222f8c60b0be1173630585cc8b7b182c2de408b8cb6022a32cc65b0cb1192e32d864a8c83196c32046378cb618da2e5c65b0b9519be33e86748ccf19f433346618cfa19822c1c69f0b05198e34f86628bff17fc33d46518bfe19ba327c5ff0ca118b62ff862c8c2717fc309460f8c9e19e22bcc6990af1173e34c860e8b531a642e744f58d0a13d22c1c67f09e9022e2d4808a801f160c007457f8afe003a2bec57d001d15ee2bd800e8af315e40074d3d8a1a34f2236c50f08d908be289822e88e3143c238446f8a1e11ba1e9c51107a508b6289822c8463144c118422b8a2608aa2a2c50d0a89050e28981429a4b0b4c18f45ed807234922eec455003916962f6867d0bb90a662d282989bf3133c2b3c56d0acd37de212892c9beb0bac6ecc39f06f116fe34b85be8bb3003c6ec85d886a300e41a84df3811215da0c0c04b030136461a484e68b3f18542c6407d80fa36442cf45a180fa188c2d04df196922cd42128b0e8baf175c03e46238d32188a000c04700fa167c34b858d00aa000433b4db580fa36d4069439b86720e6a6f7c05f012608dc6de45a780fa169c3278679099537b62aa82989bd701f42cf86970b1a01526d4c5910c551a062cf807c8cef36a40c045a58b4a01f22fdc69b0d0213d22ebc5d7030916962d286770bf537a62d885c29b63003c03e8db10af1184634386109bcf04fc0ee4de59bba0ad26f1c5910b3537861d4841f07f5167631685ff0b39377e0e98db69bbb1a343024ddb8ffe1ee44d180ad10b91ffe3ff80ab015e227a3ffc7ff01621e2a6ecc64f0afd375e1d28da48b0f161c31b4dd59a7e10d26e9c5170a79374635086458d361912346c68f0d19373e2d3807c9b9b190432d86a48c631a6c3184dcb9b2e08826e4c521084a156a6e3c5f10c16371634a8d0e9b87080415e4dc18be2182c34a853e9b7f12f4543469d8d3e1a746cc45918d0e16426dec04900fa36d406a4dbb844217866cb853c8b3316642f081f89b7300d402d4db7807a01d22f1c1e70aed175e2f185d68277012c09d4619806601d22d1c5a300f9177e34386188b0316040fc413b827606022bbc07d0b3e15dc2ef81f88bc31a642f045b18d0e16c26dac5b10bc71a1c2d145818b02178a6d9c10d1b4d16b634b85ac8ba71a5c2e945c18d32170230ac6970c2936c634c85a09b5f16b434b858c8b571a642d54dad84020b026d5c5810bb119c634d86709b53176403e85810b4d07de0fb807d0bbe1a5c2cf4da7807601d268acd150a75346628b8d188bf315b426885628b1316242fc4da5877e368e31b853f0b0f161c3494da18b1635d26cfc5171b32162e2c5869c9b3b08042ba84e69b37146424f853a9b33145c2ad4d978d1617a634d85e89b2b1a2c29f4d8b8a26362a2c2c68d0b0a1814157458b8b161a2429f4d9383e60aba6c8c5770c4e0e726c7c3a3077d3636292831107b5362e105822c9b13028c1114d878a1a15c42a24d8589e6088a6c1c5170a7d36060a0801c9aff10d41d186571afb18cc1df4d7b8b0e196421a4d79886a35de32c85870c0e0ac26bac5230ab535ce30082b09ae318042f9c69f0be535be318869b0ca935b61d483fa8bd717ac15885850c0935ae34e869f0bcd35a610282229acf104c2a84d6581a208ea341c68309e9358e2e486338d1e18ca321c6430d3e17126b0c52b0ac516ee2c385ba9abf18bc6aec69f0c85356e321869f0d1135662c285f70475355e27a86470d1e1a0a6aac3db1aa718bc31dc69f0c75354613a8277043206d26a7c5c91a9b1a3c2f54d4b829206d26a4c52901a20f726a3c2890aa1351620b830306f1350e29d8d41886634fe346868f0cad11ae287846a9a7b15ac2a24d3b8a460a5411c4d3987460ef269bc2791a6b04fc0da4d33853e09d2698c5490a9e04dc09282bc9a5f0b4c1b34d2d812e030a695c28104f134a614385508b6719dc2d9414384fe083411541418282050c2854d2786aa016a21bc421086d34961a9805a9a47025c0624d218a2605b42384d1f868a0b2c190434b86960c821a8c35100b5058e0bb81630039347620d828f0aa1346e20d85508cbf1a6c32f4d198a7a345e2ac8d158d12344e34f869c9a23146c29f4d0f8a3a14fa686c3b3076a0072685c4ed044134260a2818e9a0f107c682c3a907f1) (q (ReplayFast.packedGroup 6 0x141c24b4f41841a09fc13a4f3f8a4a146c2908b6e9e7b0ccc2da4f3b93222a6c058888a9e7302c43ba4f37827207b40bf4f3587621022799c50b05a23cc6229801c9a2b145c68a85569e5f0b1c1ad4145828a06d2796c031066e11941724f2b88aa0d84259413d827a063a794c1b103b100fe01f8074823f106c08f4f27882e0f4a792c3a50779162e2c585569e4736ac0c04cfb865e33ea790c6590c0d33e61ec80d28b6b16d419c833b19f933de209837c975714141e9464f86622eaa2daccf7067a33e2216c42d0c9e16d21e0c631078107a631c85f1044d04ee0f4813a8d3b1a746e94f1f8a3a17846b44f1d81e2084c13a4e919d22120278dc68b0bd235a278cc53b0b061a225d5c32d17553c5e223846c9e2b09342ab4f138bd2089a24cc30307e1125624c84ff09293c4626e81aa9e1f15b47164c5b98b603ec5fa4f0d8b0e34e2785c56d0aa138be2b68e2e9e13145c2ab4f0786c612ca782c07307013b9e09c8ee69e070ca41f74b879baa1502164c2c906b52df65c28b7d01f62e1a780c5751d8d3ace013805305ca173c2c74d318a5e095c7594d03815e0f12680c2051a61335660f80db187d33466808cd319a211dc66a4d019a0633fc23c8d009a0711ec23f8d029ce339c43294eff8a5a361a77ec55b049b09343524efb852a35d477cc2af1def18243534e73851e39ca77ac5e904453bce0a681f3034d3bc613f85509ddf0a7c13e82be9ddb10542a84d3d8a5634f2775c5250b2a3632774c63b0ca5354e1d185931aa635222c9c0af1b1d000e2c9861b06660c5c00180529dcf078c33b4ee58a0a14240a54ee3836a3b861098edf850209d22c8c5910c553b76019805a8c4b18443124edb8a66158a76cc0751daf0a0c68d4ded83e237b26e7c0491b9d3b5608480749da70b6c2854ed18ee21502767c6330c093b367668ecf0f0e02bc44d4ecf815602c43fd4ecd8f6a2164056899e9d970fec764c64302013b1e13e855089a3134429885609d43146429d4e9b89d613b475042a38a660a8c74d4ec584c23aca761c36306fd3b06223846a9d7f084405c822e9d7b10841fc4301851e01cc0ee42ef85de0c0400e4d63820a358c1e14ebb852a0ac275ccb97197e0cbc6604eb78a5a3aca75ac0ad1b1d17e629885f89d6715cc2a24eb189ea18dc1de4ea988320a247544eaf88360df2756c20109cd3aae0b6846c9d53144471e4dc19b82088a753c2050156088a6e3cdc704453a961d283be9acb14a46b24ea3874a02bc750c3bf1d3f088c74ec5f10c713a6e2b785649d3307f40ee4e978a3a3a5a6accd590d453a5e11d853f0b121a5274ac42107f53a4e33286a29d2313a427783da9d1f17a40e282269d1b051c0a4850a9d17341c744c41f1c7d3a1e28f85589d0b00dc02d469d8d3a1a22741c7711a1d3a061fa835a9cff36a41ce4e7d8af2163a6f4c603056136d60248db481cf039c6f480d29cf7011400e4e7988a239de29a850a9ceb35343024e73883601cc08f4e719a26155a3bac3a30ee939be2128dc91cdb10d432c86a48eeb37241df87738c661a8a3aec16504551d3e2b98550819b145c6eb40c7819a0044063474188921b6617c846a84cb1d3c36c82650eea017c02e875d0e82109421a81010b8e19523a7c7730e9e1d7413287751cd7017c03184211c8a38fe322865508691dce14184151c7e1dcc732c50d1cc939a616983209ccf01cc0f04e658ae21542731c4210869398621484009cbf0ec41e94e3380e638ca72ec5750402138272dc4250869396610282950475395e181846e9c7f38fc3ae4e55836234aa729c4490965394614882749c9f104c1b184069a7f34fc29f4e4d8892392617e846a9c7f09943ba8e3f1c91392e226801c9c9309943ba85171c8f375429f4e4588420ff2721c05f00c6168c720c3a51afb35f43234e3f884a1d02715c4151c5536b62ba8dac9c7b15d42a842658ada099271dc0bd07a538e6226844b003938de1cb84329c6b0ef416f8e3387020e5c21d4e318762101a717c50f0aa10996132875c9c5b0a042a84e2b81e21022714c53f0ee337741584765817e08ba394c68d1a1d1bbe058810284cb0994377841b0db11bbe3b287291c3a172c30385c51aba1bbc38dc29105611bbe132871b00be018c2b2841d0ddd1d96132871b00be018c14f8565083a38742e28d5d0ddf0ff4209874e84cb1c6c71487650a1e154414086ef09761dc422484cf096a09942b14e29897212f43b886ef099e0a040d8855109f212d2713c4cf1c4b06c425a4e23889211b2710c1b104e5387e0fd82bc9c3b017c02e81008e371d0429587730a661c6c27b805f00c60174687868b0b8e1914683874f1c3e154420a8e1c9c3f017c02e82831c3b040436c4e1b9bc238663238e178d1a14fa2d1c3a507fd0016025861d0bbe36ac2d18005030137ee209840c8bbb0b2c1a3831e890f113c25941418a16050400e844b02f1074e0e9810d026d08fe1a480d9047e0c7a15cc4570bb90ade00c809b013a0c9c0eac4870916142a0e9c2b7057236cc086803b03a637ec20b851103a9090e20c8550847f08fc1218e1585ae0b5428542bb851a08aa0eac2bb056e154208bc1d5022e1862709c3a507f13846105822a9c1f0d3402d4e0d85960c7a705c021067238260298de39bc601aa703c4d90aa13816224846a9c0707ec30c44dd89ba) (ReplayFast.packedGroup 6 0x3d560f483c29e7326f44e389dd1abf0e9475e8d5f07793686148869c9ae7270474589b49ab72d0459283a51f51355e79c8a808eff02c4057877e819b07f40664c1d983a2d6a64bcd691cea0ad2617c4211df503367d98367059a0b6c23582811f663eec06681cf1f7e30a61b382cd1f120e0260ec421168d304e1558eca819b0a040d78fb306ce00547dd8c130032032c1668fb706b207840328371019a049476f8ee31d96080c43f8adf09722dd47d18aee96eb12e47aa8ae71d163eba56fcc2f15be2c3c45e8b3516b63e6458c4b0f9b4230a243fcfc3183903361ac8fb31a5e3edc1b382d905b60b3400c80150196304c1408fbb03c20db41b880cd052209ac15582a7026a2c3c43f84b916ea2bbc59983a51f252dd65ba8ae715fa325c5034c199a2635ca5bacb751832342424684e290ff21fc10284b913d52c3e6178b0f15e62cd41d28f94961f2c3c5838a0b15d2325e15884210c02344c7af4b0f9f1e2c3c45988cf186e21b2587c0b10eea30ac2108b0e826b3f0c09a4c37874a343c6ad8ebc826b26f44e389cf13ba10846388467193903360d782811dbe3b8c76581350406033c7b18c3710fe12e464b8aef16662d4c45c80cd16a1325e6ab8ae715fa325c5034d57819e098c7b9487f9f8a3de47e5887510fe220443c83a50a2e11046ab8ebc9f9702c425c89eb1e362a2261bcc2f186e2bcc45e8b3516b62d74066c0b1019930de61b8b071416325c5744c37819e3e3c1318fcc985f2974549887d15022a1c53b80b1084230bc2338c369ec73f3c7b184b91f953f3e4de8983138e25bc64b89dc95bf2c1c505829515bd3e8e59988b916a22c547ccc3a51f453d5625c8da111623a2c4534da181623d540824c2991663a2c4554c1d937a271c74589b098333e645ba8515183222c4463886b0842368260cc0b1185630946118c1d183230a41c3804d0656078c7e4c08900f92dd62858b751f260e944584f739ee6231c4648fc910d53f367b988cf1f9221b27e5c9d313a225b47e4c2951d2d304e0fe8c129f8f0ad46ee853c98273ecc6098fc09afb0e940588d7c9f8b12e453e4fbb8ae23eec7324fc185020d9c1668fc106d60e7c73283e6992f108414a8c969f8712e44dc89c31d1626b27e0c3810a92139a7dfc5491f75304e7d9836700320484094826f04e2039400a80cb059a0b6c16c8fb705020d640db8065039e0db41b8846f10b23b2c60984e70a8e15c428585151cf312e47c88afd15de226c73c8ae69f233e4437788b1118e38642d14f918b9217143468d5d0b4614fc59f4c139d96139c2a3857118262ba444f8af3160e39e608086431c89304e7df84e309aa39e47c78c13116622f443683a5052a3e427dfc87d15022a4c52e8a771c8a190c3774ecb8ada159427b855090b3139c2b68fbf1be612e44dc89d310b23b2c4e14fbf934626f442e89c713ba3b2e1d284211d953ef625c89c29f6f0a042ba81ff1f6e3ee47ddc36b09cd3ee662e829d09fa3b7a7dbc26f1f6b048415f4fb39f661ca23a7c50d0e9d3ece039828f082603c408d84090a123ec60928ede8e5303d43944faf89722b6a7d6c31109013eae22184c109553ea65b48fa31191369659288a7164602c428b8da49f4f04fc2374fa585c234e27d1c0b11f4531761438e3c8e53104c20483b90a12141427d83a105023b7c2a8872918b93e8e28d8da48e5306bc3944fa1808a0e0279cc87d14d63ce45494adf94ba2c1456f8f9f8562146c70b86049f3b02c41df86390c1217c41588d6913dd3e6e54888cf165a02c41588ecf1b1d1ca62ba856d0ae20d7c148801d1f160a9c7cb84b91f262b6c57d8afd15de1ca45034f939f323e4c45c8a291b8e2d427c9cf9b1f26229c394886a9f2702c43ba83bf1f2628527cdc8c71e722c8a7ccca8b16d23a0c51c4f979f2a2bcc5838b0515be1ca45054f959f1e3e4445e8b5b1b8e28b278dcf1b1a1d3e467c88f9511561ca44364f9581621dd41df8a191f2718e42f88d689f23233c79c8b2c9f1f2dc452088d11b8f08140588dc69f1b260c4ed8e8312dd3176209840909f60a042a885091dbe06bc1dc850506be15b42b88c5d06be0a4425c801d054e3e2c4e189d313a226b44b687299b921ca43514f8b860e05d42374c5d8522271c42e89a313ba26c400e81250eea10940388c5d01f62fe27c4c39f07cd3e1e0b4846e9f0b05a42384f8382d211b27c0c16903c13dfe0588f7a9efb12e44194f7b83d20f127bcca591eef12e452e4f7589722aaa5bac0b116e93dce0588c1e9ee314ac2b24f6f89723b327b6caef09722bca7b5c9c30972271a6f9c99f0972268a610cd85077d304e0588c291856304c60e8c21070e01240f28df29ed3145c28e89729ecf06bc00e4f6593a212e44ed4f63897225fa04fc097013d000e04380029a97141c6a54f3d872e3cf2327c3350c9d3b0e2098ec29ec3020c03540e78126039a730c3a91cc1382e0418e0a9eb310547ac4f4f88223d3a797c3831e5d3c1620d8f049ebf0a546ba4d3384fa34ca7a2c20d1e8913462b684d09ac315ac6b04f5d859a0f4a7adc1a309c53d66078840a9eaf03c4204850904f13d566a782229ea739143a84f518a0609ca2c3c5871a213d3e0788f349e9b151424984910bba064c2374f4b8426091a7a4c2611a793d1e2968ec49e8b09fc1394d4b84ea09ec1408d4a9e87))) (q (q (ReplayFast.packedGroup 6 0x12fc2724fb983e6138a7dbc1531f6708141104f57882a0a0c7ab4ed385b23b4a7d8c57109bd064678b84950322138a7d1c90712a23e6e13e874e9f2f15140cb84e09f27102427d85509f2312e425d89249f1b07cc7c3c39709cd3d4613e8213053609d2771c0a31b953b2e5a78ea1897a252222cc5f10c120a0415982b5040607cc22c82209cf3126c7504df38162372e74d8fba96eb07f45ba4da5852a3eba159c5cd0c120a04695827301ca0a4408082b300ca07cc0ee4d8583fa11660a681d885b70b6c22c4d7f877203dc2044d7d8a0634ca6adc06503c1355e15485330ac930de6c283c2985307f42734739884a35fa34fc281082603347ab837186e21ce41b382db0d3d2dd60b481d8961f377c238469f859a3e1a1b8c0cd05021a7c1b88e9895bf3d442b2469f8502399406687390d3e0d646098367059a2d7461b8b0f15be2dd25f0ca03052a2bb25bacae9160a2bcc52e8af9160e282c2108295193a118434e4b0f819a1ce41b382cd18521a7c1ac8b7517c22c3a61bc121024a09da614c28106da3a625f0c2811cca304c5ae838100ca2f8414884b91f260e941d18b0a97c30a0413b80e509723e446ad84eb0a423692587c0cd05022d7439c8b0e96bb084c1538272961f0a046098e650d3e2c3c1488d571f2e13ac7cd4b0f850239946098367059a0d641398277040613f4072872907022d740328b0e96eb1ce41408c131cca033434f835917c20a441538b751f192f861408c131cca1a7c1ac827304ee084c0908fcf16eb3ef425c89b913a2274c61b896c96db145c28f8b6095bf2b7c25c8aee95bf12e45738e8b15b51a7e140857503fe07640ee83710d3e13f4511cd2b025609ca394c2810e511ce620982811cca0faa394c36d09ba0772135c2051b9504d603881dc819b3ecc7e88fb3026a01cc147841b019a37cc7eb87291f623ee47ef8fa304d51ca63a88b6d0e7109ae25c8736826b1ca409a826b10ff0da479c48598162390a1b5c2d906cd09ae6be81350e520d9c16d82cd200904d6394813506da0dac1408e65185104d642c8fb7019a04d402f805d06e204dc5f0413590b23edc3948281019a017c02e83591cca07f41b382d905b60b346098381039e139c2a3887f052209ac09282a70a1604d428a8e790db6288c39c487f8502304c7328edf040606bc77183670032005406582cd00ba0d6443f8adf09722dd43ad485990b235f61b8872903fa3f0242cc72904de09c414080cd00be01741ac8e651d960d9c16c82db059a0e040e6885909ce151c28585151cf21d7c3a887790db635f439c50138d16191468341cb83961392808cff51fda105c8038281035e01cc8048f051cca403e1cf83eea01b3e5429f500b816e0072804c2cd07a20074076811c9b2f365c2a04fed835e3fd48038d0d1fd93d7600e80c31eb93fb67fa8417050239947f683eea00f00541b34fed882e0bdc1cf838100e23fb400c8366a00b11bc0e78380a00710d4800c42516153ffe5928e8b1681386659e8e8b16412d765ad8b19166a2d7428d8e191cc13ff620b83051c753fee28b8e169ff30a1c3a74ff78132030a7fac3b1082e03d42044ff38ad63dc27f8c2951d053fb620b82f71fd93fbe20b85111e1d3fb606183d29e433c8415a4feb9d4227627f4c4f307fd2bfe17c8f04819b3ecc0668df300e60a3c20d8fd11fae2bfc7d88fb91fbe3e8c25c8fe79fc62bba6f2cde50a7d3f8e28b8e478842391a7d1c51700e60a3c1ac841b074a3e8a6ebc0af1bad3f7e7ef8fe189722bf27efc4b9105a02bc74d8dd69f730a3c20d8e651f723f7c25c8afa9fbf12e4147841b1cca0d645a883a51fc53ee625c8b689f633ee47e88fb11fbe3f8425c8ae69fc3145c039828f097229cc5998fe10a7e053434a81e10c123f960f982b49fbf12e45a04fb1851e106c7328f7989722cfa57fcfb3019a3ec420d828f00e63f5c7e88e651be634bc1ac8fdf16da2c1c5828fb915f2106c7bc8af308422bfc7228ebd01ca13cc08e80a3044635ec2f74aff8c8e192c34686a51ba63d7c24d8a0b1fb22bfa5b6cfb11a5e0e94147841b00e60d647f28b6d0a2e3e8a5b6c07316ba38cc6878a410a7e14647ec8b6c9fcb0e94147841b1cca0d645ad8b711fc7108471f8ebc9fbf106c14780731fae39946f98ae916922d1c28b8fdf166a3f8629f868b1c6617a427982209fbf05347eec1fd03c13f6e29182950ab13f660c584949f6301cc147841b06ce0b3478284d70aa203ac27e8fb102353f5e765826f06ce04747eac019002a03226f9cfd11be53e8e29f868b0c6219141df85a30146039408e4f3988d60b6c1b34e33883638ca71ac2f306cd38ce34586930c62196471a4df380e60d646f98fa31c6612e47ea89d313860e9420d8f8f0c8e191431986551c6938ce7d18fd506b2277420d89c71e723e3c16f86450caa38ca7dcc41b01d63ee27eac28f1fa7106c6094fa39f4626f278cc4430a323c627e8c3671f9b0b6c166846a9f97145c70c8f8e9f8708143418d689f7f0be47604fbb8a7e308634585e90c6230827cece9d077d288e51183a51f393ebe2f58d689f53039407f4a2381622d1c78d8a229f3738a47cd4e419c823e3a6becd7d1f1d3e8e25c89b89f3314b42484ad78842109456b478f816202bc3c74f959e261a2a7c7c3a51d793dce0588c969ec70ef41ed832b0865) (ReplayFast.packedGroup 6 0x2112723ca8f0a322112587cfd110f11ca67c78d95019a1ca45878b75a0224142587cf8f1b2a1ca40668b0f1c8e145c20b830310fe38d44228380961f415c20b830310fe36fc71a8381108a146425d8958908b406c282846a8e53033420b851106b240cc8168281200e40443948b750a2e2c3c45884211b061a243468d13108a3d7c109886a961f105c1818381161e07640a681611a1a0f4c051900c96eb2dd4464502d9fa240b2819cfd111713ce61818f38a0130a0c804501b85060f4c051810b0a7e09e434582031de9365625c8d949fff0ecc1b34fed8c320e026cacf8f1b293f4e2a484de9b2b03e4066851106b2105c7e98e2d0ada3fb43948fdf1fce3a646ca8d830d161a543228fff08b20e8475e8a729b2b145c5998d950c8a3ffc1d083f9202710a458a4e9985020dbc74c4fff8bd2171c20b838107a6019405182230206080c0728d2a9feb141c1394fe79ffe2d4a7efc28116e93f4e1ac8fd1097624f44a28e8b1261391e28b84bb127a391c4a24fa7889a05742364f958a7e05347ca4f91889a05842364f8f9fea03327c4cff112d93dc605180fe918b10441d88045028301041e940cd82823f4406648458842191c3518e4506e336640728e50819b21141b88af9019a12f4493437182823f44462907506e139061308201034938d67d381b4918b21147c8437182823f44462884506e23e422c2c5850a79231683488c49c5312ec4944dbf888e38d423548c589722312609c2951a0123160a0884515ce2bf47f38afa908b05047e88e410ada3dc47208371108a304c4628dbf12152316720884506e2406c46290350282390442283711f12153c2b684d106ce006c0da8adf05223e3c7144f89828239041b88f889f1f146428d8b269f133e241b382cd1fa6005403a8380918b2d946f98fd31189304e0a083711f1d253e1d18b10908b41a4720856d1aae13441b88c130a1a3b5c7ef84b9108a12ec05889310746253a609cc131c820dc47e984b9208a21127e9c2831fa53e3e2b6827d053e2b7c8328366982739047ef837185020dc46094ee3a02614ea720c1411fa241647c785710a1a39048198ed71dc540ce83a8f8e9f9702bc1df4f8fa0b239040a080cd1fa23e3a7d3c44d1f4d3e3e1ac8fcb20c640cc82d8ecb0a2e3e3c210864b0c8a1a9432a8fc18aae3f042195033927e12f459e4fcba066418483c8ea1097a3f2c4ad5079897a24fa819c549167a2d9c8198fcb169d41de17083bca0b34164720814120ee3f442b8850d1dae40b283bd05920eb15c42868e2d06e3106c1b85073808a0c2a838c4bb108141be25d88dca0db130428f8556a0b34164834c1411fa14166066814106b24164834905d1f9612e480f506b89762502834c4b9097624f2833c39f1e0903361b880cd20a1417e0578dcaa0a307f41804e4182823f4482f905102823902832c01b0369390680d80b106b23904831505b92b612f45b24e41a0b612f449f8e411291418e5b39061897a257282fc0f906e1416e59e8e41169d415647d893901a21e92828c1411fa203e41b890510282416c05884b906b2415282ec4b92049416e07c837120b312e482bc4bb12a5415625d893d1c822512829c0ad0f79414607c814106e2413e7e88fde9d3f3a7c1e2504d884a155a0a0c413028215b48264c5b98b63092817c311093e40ba826c0f5055610242808564a0970c44817d02f0a7d412633186889ee30aac7b8502f8d22199c2404fbb897240ba4a7cfbb129e23d42f38443208f08142938582a08b37cc8124fad897a238a34fc44309823eb20a0c41302821a7a821ca5d208312ec47f4e4b88e211b41838e4a9b270a446c94b2194b212f447f469f8d3e2c8481fd03f208212f457c5041897640fe492903d8972249a7f0cfe1160d2c86590841302831a7c6bf814107d13d8e25d88bc8c83196432086370a423d8a81dcfb303820aba7b1c3a3084a3d8a81cc283082603c420485050a1234dc13a846f06de049408d41418826050281bc9db097623927cec3a31f3a35a2818c53907e1050617c839f08d6141c28782f9070211ac238850509fe00f40a04fa39f3612e48184f9b908a2312590cb211f36104c34f8fa3206640c41418e65206b12f44ad503396ca23141418e649f472c847cd84130d3e12e47d1502b815e1e027d1c845050639948124b219f361a7c7d1902b16413b8e42484bd11892c862098b211dc640c2135c26b1a1d40c625e884896432d9c4628b4f0a2e0a0c078853f08122c843448509084a344c13a82911b3140be25d8906a0573e8c7cd869f205540b625c8844a05712e420988451dc703c42048509050609d40928ee30231211625d88449f471a7c80d869f1fbd3e4e14180f11f253e6e34f901d1f46104c6f9902b1f3602c481684bd12ba369447b502d96ce369451a4f9ba05a12f44ad8f9b121540b65b28f9b150d40ae81584bd2052256a815cb65205315c4802502780ca0412811ce9f0b253e8e34f901d204612e481380b1082612ec4a988f51b4a3e8a813c4b9204e12ec80289508b7b18e42de80e2a04f15c4812c4bb12a1408e34f90219be6407280fc4bb128940767ef901b91c612f44e7501981a218e42de80dca02f142413d5015873e137a802c52f04b215127efc4b9097623827ebc52b0ac13f3e0a988ee9f830e5c25f84de9f7735a447a44e5872e)) (q (ReplayFast.packedGroup 6 0x401c10690cea1b710641e9836f023943661d990089e6311447984dd985ee376283ec45320f9401e8038ea0a18310a4497437188520dc26e6c52101a23d7c1eecdcd07b9401e80390bd1fc6430286bc3a921ab0dc429f50d3874a0dc634586890c8a344c1b883faa1a318c41b550cf89723eb2866c2551b85413e1cf8d9c9b8715d46e14ffb9b923fec3515007a00e431c8555007a09e42ac066c28301e2105480380cd08154306860851102c642b4831468382a6081434150c78762425a827d04f217a4304863903ca1970bc41e9504f850602fc1178419209e420c0b5815b219234341e982ed07dd43260ad816b0039431e5ba90892155430e29a818b08a20c7424b4b758a2e0a0c07882751a6e0a4411780a30a7e1a2c34486311a260efc5ba8d98a18323840b19062a17b420c0b190b1217d42ee10285230cc942de2849096a16715d476b4b75883a0e8471548e182c642dc80f90c1216e058c86190b316ea23846e580af0f3d2dd60b1828316ea0a0c47a8d0f0d1618c432290bb127a42f449850bb841a0a0c0788d37217624c2859d0c102c642dc86190b30976273c6e580af1051431625d8a86a187249425d8af896eb0aa42998b74a18342dc8418163217f254425d8b64a17b08346c78de10146039469b822ea17708bc0518d8ea16f40f485990b1097a42dc6e580af217312e43d050b78972238a85ac13309a142ce28990aca15f12f485750b1897a420c857c4b912b5178e04485e296eb094c5ba50ad8ada3b5a855c4bd097224fa854cfb7126d40f625e903ca14f18ec3444d858a5203446c250a58a52081427a4d859b0a0fea80fd01f169d3a8625c8ea09e970ea421483fa96eb084c5ba8f4aa09f0a0c00b904e8d0714a43418fb2a14708140578222a0c712e48315057a0ae2d9a850c2050a52199284fce6d0ab5427610d8d72a13735bc7924e719ce210d26fbc4211bed42667af8d6b1f65201621084251009403e210900ea12f03c414190071c5542561708f249ceb0ac473a8222a12717a42db4d859b0a0f72848ced306cd423e12f8d3ca11b107c21a4dc58752107c6e28de0a117139c0cf8356a0b3046408d803b01913f061028ea29a2f345c29f4e1b8a36386a7a6c4471e993d666c28d0686d719543508fc082ef039474a4163a1060dac141820d1eb203b40bb905908d611b41798162a113108428b8e170c8e1a8c74a8d9901ca0a447a05087825609e20bbc0bb02ee08ba7e0c521084a3f026a4c3a9083e3522842c51f1551408e0579022a1070a0c840c41b1cc941fe0578ea4a0fb062424b507b883a15926a0cd410a7d41e601c81a69eb33d6469b846c9cef143c2238e769d2b0e9474a506582de11c282cc44d0896416281cd06b168d3d66283844d1ae538a67148b0486d70a0c1b580f1200e40e47ac436b86d6419417c83e6a0eb41141394d53884a354a832c41b050638bc20d836b086241940668dd8a0d3145c28e8519147941961f3836b86060a0c20c8e2f05060dac7a780f1200d418683089c1083e26d2830c425084226a282ec28304ea3fae092811886d710c41b54d959ba63faa1b5c4191b2a116405f836b07a5416e8228274a0b30a0c822801d209f03b46b94f39850603ac79c50458432086c00e4d7d9afa40b281ac36706fd40ce14f8d50a05b15bc14f8564a02314d40c58447092536261d084f31b11403e2128a629b2b1064141837f08d611c428285071b2a34da77ccef90ab1402618f8496a00f04cc6a84fff8a1e3b5a7ebc2fd1d8136266c483d29f1f03941ff4f3984260aa413a4f338c060ad2765c61906ad3a660e08fb29c33007410c8f329b8b191c31f8d489b2f0f6c6c2c63f0c8d2d762b58fd691a3145c28e8a408e53365c11344599f1e1ca40668511082e21fc79c902d08b2276c4c189cf097a238c1408e2d202215b481989dc88b340b439480cd1f1e105c288835908b215b47168e191d95116639480cd1f1e3ce443f8417206a0a047ff845915222dc48088e9907a6028c5ae8da5147d11660668f8f206a401c7ff887f0e520a048088e9916ba361454988d1148211646e24d858502105c1e980a30a2e36148065007a06a01cc0668f8f200e0a0479c8417201e3c1480481af02b2077a81ad02d0e5203347c78f3920c6416c76585170a7e1a4c32c9035097a398c49f50359cc62cf270cce19097a24fc7458934a0672d747f8896ea05b3e3c7e8501b89fe4006181846a9ecb12f448547299f1e033479c87289ebb10848004f398ae2144420b8ed706ce006c00c801505b23d72723c2951b912c3e0558da48e531ca47c78b0f019a3ce47b24b0f9f1e1ca40668b0f0a2215b420b8e2d1c8d3e265128a79052a2d2a723cfd120b938d62108f5e961f12e47c78729019a2c3c8088fff1d320a0443f841707a6028c5ae8fdf16d22a246d28a36963710a42108b1a961f1ca47c78fd120491ca63948f8f019a144420b8b0f0ada38b48274b75828a09ca587c0cd1f1e2dd4394901109720a0443f8b0f1fbe25fc5ae8f88961f0d645874dbf882e01bc18283809b2b042c1e94d73836a09e25bac7291f1e413a587cd7313951ca6066872910ff144420b8f008e5312e43944845825634aa394c0cd1f1e105c6ca85110e5215b476b8e2d20591ca60668d951f1e1ca45878b751f76105c181887f1b7e38d41c08e470a2e) (ReplayFast.packedGroup 6 0x321285ec805217a20928b3c535049d45962678b5ca2c7096c6e14d7d824e04846be440386b2121a121c511051e090a16cc2d908060d9a8b0c4d309213d362b58f4ca2bf098c0d24207840e088a884c3b1229d3586288910896bb2d740998d60a1d310847844d438a36107c6a143dd874614846e4842507b91896163835d0c4a0b926aacd390746355262bc44f21d12fc662b8bf0a2bb10641e94e1184a638428adc4cd090d337666e847b1979456603f8054a2af09540c581a4a2ab17dc31f823b09e60f7a62ccef71d752fce62c80fb17e5315e07d8c56868b0d1470651538042014a5f3c06100be2f9a449c7b30f5e10943de4889912622242108886a2a3048c08c467781b2004402d400785a60c9a002c0050632001c00686768b630124025823c8af716c42bd83ab01a5453e1b18dfaa29b025c06c4581810a160402a45878b0e34e28a5c46304d545261c1839ca28f01140bc514584fe08ba8a1c5190982155a749ce930ab5450631c86310c12195489045bd8b7a0f1289ec41707013c362278492857b0a1478641fb90ee3d8c43b81fb0d12344c34585e90aa622fc28b913d057a22e289ed13d10ed44fe12d8165028544f61008575117e145c0fd86891a26138425f8559052244f425e8842a27b0a1c6f5812104ee06c489f42bd8aea080489c84e1029a05b425f88570ab2088414882bca27711b422484d483f707ec45d857504023d8c45f8dd3093e19fc44442bd84fa081415e825510d13d8e100827d227907ee0fd88430aea080427084cd1ec53ed613e8fb504ed07ee14381fb227622e489e88bf1cf222ec2ba84e1099a44fe25c88bca27b09842b982c1857a0494160513b8aa605a489cc46d088e112426a8e5c84a309446c54f0d84a238420fbc089070e07da6f5c28703fe15d415f4d599e1a360a2ccc5230b31321e23f847919d132162918d591ae917960238dea83f302240fc839d0c5a179261ecc87190a0f6461e5137889212d289ac4cf09c144ce26784b49e6b104479a51318ade0a24897c511048541ee148907aa25b1a4c14886590aca44ae20e8434a25315b42b251278a4235646e451258a1209d2891c2951cdd448615a8f8d9f1a10ea88fc08905694476078911b850609d288ccdd51a21445e1ac84b2a22b14e41f55113816235a26a3c4151a8d444610290f8a21f15d40ff84e6a21b02c41e2510b81b62e42884c4110aa139f673e8054a20f15b476d51058aea07fc2704e218502388279bce2503623fd22ecc1390bb23cda001c3850005409603990249b0b0a146c24dd9882e3762881c5710cfd3ca61408f2881df10540774d3f84fe34fa7a6c52d1e993cce19c802700a5070e0e18e8f1e6544060fe8165035943fe0e08de48ebb0a2c3ae50b5a16a17e287ec46b1f4e0bba87dc28b0aa137fe2e08dfe8ee31dc429e50f98156370287bc4d509bd3aae2238eaaa1eb10846ba4499893243ce147807302d23f72124c2490326093a183c30720c912660668449093211aa878c5350316402217ac44b05ea11aa184c30920c91236246850aa1df14d424b50e3a08a1064871801ca1db010c06450db9636436c59b4fe3803a03b482d4f3f9e7e3f8a66ac99d1e4a26da5c4ccd5171143ae17a83b307a543a626684b4a1cf04b40998274a00f152c27044959a4a1252077c0ef200d3d860158f609a7f083411645fd8a2e34fa264c4c90bfe17f2069c08f01a517ae2f582209cb3148c72c50e586be0de24a7c9e7084227a2468c8d1129e2baa2cccfb30b323962871c0b701da4172870c535042e142a3b9c7730789437e198833d174543762368507045502d605a801c8423083c108801c842f085410b4939929a250c20f8938842f085c00e4d178a2e345a2c5c5170b15436e2128b10a18f2b5c86350d79d7e08bc107801ca1ab107468a50cf80e63aba863cad908522b92402c805102610a440350bd903642de20f8810a16314dc2854a8394f2108454150978bee1a8a04dc09b013a142a844c0af0e71418e0938118a04b106c1bf501f89d60fe2803c3b908113f8e28c8b2a9d430ea41ff426d81ca09b41fe841d15bd0f0e10f83c293c329144f080d10fa137de4f787df01a229aa6ebc1ab1d0a06926c2c25b1b592dd615485f896cf43241154b3d874a0e8c5314af98d463f6a49fc295127b30647ed492587523612485c0eb04e9238625e88e491a30e941d48ae082c712f44a040cd91a2058c80f816311a2242c06690c7167a420c5b288e11fc62d9a470c93f019b058c84188d112162d944708b670a2e2be40668b3d2112273c6eb8828819b242c468816311c22d9c57c908316ca425c2848b750199242e485892509fa42ca485c90b11a2058c750892504263eec25d88f51fe2254a492cea1121623440b18283124a431c25d8953126224f46fb851721ad2496750890b11a2058c1419007097624944a98931127a0e8c28b8df721a9401e0b188d11d420a0c0788275052212ec4a98e6f12613a86470893f8a2242b2485c16311a2420c81248d19d42401c25c90b7219e42c485e8419042613f40b190db1e02234429f9063097a1a2449f890b11ee344c71a50dba00e13f485650bd8832084c1018509050603c420690db0146370428d851d143142de8679007042642f425c88e111a2080c85b853f0d1617a4318903d044242ac2338f24a19f)))) (q (q (q (ReplayFast.packedGroup 6 0x370c0928dac988b112436c849897bb0f446254bdb988a2f6c5ee4ead82f607cc0d24e9181a208f2740c0d1196939ee0bd8d3a9ce306cc0a54919897224626b8cd7104710f0e31883c30bf50e761c2839c8cf319e4282914e9c7f012402380e09c571a9c2ad4871815602bc4384bb38ae22eca707c4490cf207bc761803d039e01d2700c2f908e1198e292863b0cc63a42625c0431faa0c2a622c06517b631140df8c4a9bdf385418f49a18026005c06247898f12268405680b10f6d26863fe80ab134135ae1c0841306ce0dea6b0c38d1d01046608d803b0231347e020803d0239335e1438d60996b02ac06e90931ad132ce8148a30988f15247564c0f884239c21fdc4211c7e0fea0efc4b706de077a600d0db16bd17e621881330bf12e4e0d88b9297e3105c7324bd79c4601147024bd582ce3f725e9c4cf0ac52f461d990f0979f43f47d38e3905de41925e6cfb31ad63f6a5e5c3051e4d2f26266839f202a15241c0492d961612f44964bc78552158a5e2c5170a362c4a5e1c54101ba16ec3494bc1851605947084bbf85020782166c38106fa0b341b348578032005406141bd815a02bc42b41b9837a303c60081b918152ef66278c3501b62e922d2c4131779071e0e385a504412ef628990fa96e7084c5b9437187520dc23b2c28d0ec92dce1418b729777360c14a86951a2e182425f8fb9055d2ee60d88c5696f70b7c6ac4b73a1ce38aa34bc1b1096d1a0600e8457036619e61b184b68c3b007468682f122b9186e2a4807506fd183e20c806f060a0dfa2ebc283225d16460b48f168997031c5c4448f806a383a0dec48f19ae06f465a448f837e06ec6594251850a0942246c20d22891226013833923110e4e01383390b210c6619b9148847f0e14195868083df1124237418586ce104c20441839dbe06d209dc489091901ee76f814504f500162b084ff096500066238001000a2f4419e8bd4800300145e88001070e2efa004c34d063d00065de800517a201ec004848f1782060c090812516f62eec5e4805f03da000203dc087188d00262398009179a01ec5bd834d00122f34190801500b501ee2398009179a01ec0c283211cd20b2c5e78bcb00c604ea03dc48f00f62f020c2c47300122f341a38bcb004e1794031861a8277009c2f240098012347a03cc32b1bdd00265de800517a20e142478bc103060484093812516f62eec5e98bc9010e0f6433c4005988e2f540028085178a07bc26d8bd6800b00242478bc100f22f3423d8335000a01ee0f6861d179101e62478bc100122dcc3078bcf00c60d2430e8bc900f22ee418f8019047e2f1a03cc1ed046e175c239832480130c645e9838d179e002419d8bf080130e4c5eb807906322f4c1c88bcd001216341c68bcf00aa009c5f840098ba616fc03d848f1782132c239813b030206145e180091c022ee411b8bc902662f4c1c686969c0304a40988bbb17a60e345e782d31b9f12bc70083668997132c5dfc31917a5186e0038bce89970e346e78bce891f2ef430d8121024e04945bd8bbb17a62f240f7805f17ae2f1c0cb819317aa2f145df808503ca0094265848e9b9f0d2473444cb867a132a247cbd1091e2f3419a83910bc9123e2478dab86920c92623cbbd0c362dea2ffc33d010e132e1c385e48633049c5de41ef87262f5418c8bc103de11e46238bb9177a049c0928bd31792155411b81850bb617fc26543198632347e5dc8c4782462ef21c9c39307120e3c5e68bd10d2f2f3c307c3491a490c6e1ec831a8633187418c860f00be311c5dd460f96f62f240f88bc7177a065c0c98127178a2f545df8bd3010a00941ca85551b9e1794307833506760cf42658bcd17962f442398d1e8c3b04945de435d87060b1c1ae461b83060c660cd8bc68307060c73d8bcc8307060c0918bb883072f045ea847b0bda2f2c19682c5024e2f4c1c883190c3a36ac30d85b3030608dc0928bc88307060c0048696a31b14e41f74e7b869a016c00a831e85a30b4473d5189810e0152623c12117792fc61b48bca841307f41044bdf97e2307a343c48f000e1a1a09ec13d0359288e1408a2297b72f6c0de81b917bd2f6e5ed81bb188d36463c788028d0f123c19382d7096e13542b6848f064e005419286872312364426d81fd00ea462e20d8378a313123c1928d91091e1a1c26d837a8b23021c2c891488197010c0655187825602822cec59d0739414e07a8f409e1b14b442dc4cd1e19002e00583168f131e2444e80af10b507760d881dc8f1f1e3c8298860a30b25ac47981531451460e0fe9181829a3ca2884d10907d145fe25e88fca2134594218812d2211421629090849e433c8421a50d1897a23aa1dec3a321a20ef25d6c33306562eb28bec54906f945ee0c581aaa2f331647af4f438ada40525d9c1fd09c1167e010859f22b12e562818507092116d619a85b4970711ec5d94b818bd23eca5bfcb81172a2dfc0dc8b82972b06ec0de8b94973f140c7a14b9383fa076a5c0cb81172606fc5cf51618a62113c8b051778a9630a20e5c54b099e072c8994bab882e0c0c5d58e56a2eb11340b08e5684130a2c0b281d8814f08240538222a2e714840688295055e455430251718f4e1f04058877ca2df151c27345e18a3a17847d9516d83fa19fa8b5c43f208d3cce0438f32917f02c445f51698f76054c4154c85852a) (ReplayFast.packedGroup 6 0x3f947334ee583123b928e6c05b03514546094915097a314145e8502b82563faa4d0d1c3205508be4d0822ea39707f473351c9897229328e3d05f0fd94716267856d1c4a06c428384ff1a5604b42b041e983d2164a8e1c0b1015a1eaa70bd08d0cae146c70b51c1a05227d28dfc3a30a4a10fc758452fa2ca12ec29751bda05227e28ddc4bd11ad46e625d8ad0a36f2b2425e891aa36b133c2b684f7236746b45e94f8f851e01cc812811d06b23e3a563cac7123312f448c474f8512106c3a751b1872e35da8d7c4b915a10016267856d000a12cc09984ff17a52f1e2998bc6a35b04cc2b04bd788920d8c25b81b3235a2f5c8a24bb585022ed28d6c0f5229d46ae0998e4e9feb06c47fa86969ddb0a0c7764681a29e03dc34051a98572142a6bbcd77087502d605d80b4a33b01cc20d8e730242047286ec2c505c505ce0b990dc8b67467411740038b66000a8d3c0bf22b9397e2088e5ea34b05347114f1d85063c728d1c2b1070e02240f2807ca343097c1f5519f814612328cec50907a5466e12f83eea33305943b25197840a408a8cac14d04d5464e8c085e09ccf0a3c7335191852237e289dc0bf1a7d10ce79282df08653cf678385051c9d33f6212911899f706cc13c4bb5836204cc13b438b87162ed467d8cfc958f2b1c25d891487173cf41c58bb0a21b379404280e2a0c30aa45e949b7a0c244ec4db4c0da21a30440448c0ca21b02040418cd8844b4434058822497db01740318beca31f0a041394d8f8a36363a8accd0d07a5454e1d48a54a293142c8a2c3b9076e0072656ccad194a11fc63e41dd8502077218cc0890631188602f8620a277272c21489aaa027404c5a951358842107c5574dfd8a2237f27e4ccf3190e33221c4c3891f91443e17589ce9fc715b489a42ef9fc63e44177510b836244da882c50907660ed48648764a1f7140c2838492a1e30df401f8378a17f01cc81a50afa15e42fa872c3031f093bae1d4841f1dd5432e25f8baca14f147c210855a9ae335c4158507b8bd2413277ac259183d2efe0fe8bbe9d3b3a7475242cd8a9e0b325dfc54b02d22efa6b7cea51ade398a276c2b51bca180c2768ef4a09b195430182b120f610d2825c59114b140ce0b4902f83fa2efe23884e706ea2efa6eec2b11bba374a7f1cfe308d536463c78d91114202ac4d35015802a40d2805c4b90bf93f8e71c817508e13f160ac816700393ee619480549f5b30b48858c429f2720747c6c4b910413de652d84c114b93cfe25f8bb295272a2c25c8a9295033f145404e3393d612e44f74cb9816236920f5c1ed03d632e2112ce9d044938c61d4842907b5375628d83a9083e14ec85383da9b373de45a34d8f8a3a145c50e4d8189722cca6bcd0db169534b628f8fb886370e4418d4bad8a4241321c5c33117590b261c582c880f30e1403c4bd38ada2f4a66bc4172195310603f9152981f00848ac49c78a72271a5f3c4111c612a8e1aa8db893bb01745f3426d84ce09b24edc2831fc5178e1c485e293ab146c817409f8022027a4e7c41321c9271e28b8f3e937b09f481949b18ae2405216ac2cb05aa0f4a4d1caa315761094558442d885a034a4cac27d20b504f609e81aa930701046c0496f880a0d9a3d0c4af1a69169e2aa85a68cc712f43d045fd8bfa15b429789db138e198c4c189b10a36344434986591f1a37922fec9c713ba17f421289b08bfb27744e384350a5e17f44ed443388660fe41cb83592315238e1d18e328a5f15c4297485d882243ea3dcc4211af114be2868ed70a5d196e18182f585ea11ac282844d22ba3ff4805452f8cb6273c3dc852f13611ee62a289b10f7240a41838fa712de034442e899522060674700485d9362198c09b832907d2105c18182f51a1a0f4c76083231a5a27541888c408cb721743dc86631306271c4d88c0f0cb610747f982910562181c32c843b072e139c25e81fd11c5196e85a89d50a5e271c21a86550cae18c431f865b137a26541f28eb5134526f621f8525062212746c68481075212fc4de842f0ac1303e4d889c70a1a27742128521086a194c25e8d1311c6413471684bf082e40541f4452f8cc6260c4e3852b0a5e2774891896e978703445e1413584e204d482246638cc6271c4ee8d8f12de148c72e84bf181e335c4de4d8f9a62276c66b89bd138e397425f866313ba43a435286590842363c2194cd799ae273c2878575221d363e1cb8d9c8cc7397482790b513aa26c429284bf132a0c447a489db093e412c6cd84ef0d1218ec33183df083a0a8c4b780d10f71335e4e3910513b626c466b89dd084a45147d64cd7a20a276c4d889c71f2621742ba913b09a2275473c868b0c62375420f89bd097a238c66b89a321e2363a6eac9c7220a276c89d84d113aa375473c513b883a271c88289db223226c2882cec50a5626c44e389dd084a44147d64f938aea271c89d841d1362107c4de84151f2544ee89d89b0a20b271c8828d310a4625ba8a2c9dd138e145c882513b938e446484189da9dfb108477e4b7387622dca887c4131d8d4416882910f1e2b12fc1cb8f14831b06340a5512f840617ea87ec2f91f0943ee22c8e30a1e302b43dc509386063b027eec43f093a120270fc2870aea387a7eac0b101fd3d9625c8f649f73110c26084829103298405888809b87134c2434dad82d23c5c89d4c4b850e)) (q (ReplayFast.packedGroup 6 0xde44e7843108b116d62da864f17520cdc5d74dc1a1be2e9419a8ce681ab12fc06a4d57934e09ac5074bc786d2138a5dfc4bb0bf92dce0b4856d205d2d6604d80c485e7111c1794b558ada2f1a5a2cfa702de0072549cbbf1f01271e29a8ec1088e062c179c2f32011025e29c8097231a0be41cf8e05060e3e1436c844b1ad601d44aac65b07d51dce00e8e390edb0bcc235475988e20bcc725442b883e2d62213c773218d025e04b83db814e0c4e299856d052f0aa48eb8d56840f001c765838083f312f425c8954814f14cc830409783f2025c88a842716a6029c58a8d110d123c245b98b32814f07e42138b53012e127c14d8a7d0eb61d6445c881d162a344434486951e12182459982b10522029c82989c2814f344434a860905620a5c34985bb0d1218ec34585e90a3202ac87c80a701c64434806820709e6009473e85e5062610ac1ed4427812e146424f81f90536109c545876f0eda225629f86950c121a4c32c84350876468c6f24427812e07e44e384270a3214fc34986950cb2182415882911e3a2252213c9c7012e07e428c849f0a7e1a2c34985c70cb22a4c2138e5b114d109e70e8426952733f440449c783f20a6c67e8a66878307f4794409783f2025c5b18b4d19fa2c7a0fcc097093607e470a8097093607e47b58b591062271c595853f240e1a4c4668659211a2dcc5a241f98936025c549881f03f20f045788dc1103e145c29f86930b763e5445d84bd0972251c71f8b549f2b02ac071839f1bb20bdc02792088783126c04b851707823702549c4a10936025c5498265084e33f44054a9389360a6c04b87dd14d22a4c28b821309360a6c04b92071b063fec43d829105063c741b88a749ed720c4581905f1c293d968a2840e9c7f07f40d883009c2b27645e08959897a25626e0c9c5178212f44a34d41897a24ca549c4bd13022f0448441f9812e126c250829b14962afc0fc8ace950306c4148918e884f360c34985bb1c7e1a5430486590a2e10d421d8de50562109c044829700f907e66c186950c121a4c32c8517086a12f421d8de50562109c14b81f8853709f414d90cc912b3d7421a47f7a0262cca251c34f07a50f862888d0d21c10f7e8b7813a861b030490142a1825a103212ac0ab183d094628b84211a81085e2a484e081ab07cc270409f808a41e204bcb75013e09541008c4b22ae45ec742803704aa062c29a90c3012e0a840bc409f81aa085c29a818b10b6027c7b5421781aa085c29a818b10b6027c2fe84b91359085e10b80d504a214d40c5885b013e402a128c9d3013f094c04f40d581aa14d40c5885b04a2299c15ec4b914d5094612880d50a6a062c42d8a81042f062c10b425181aa14d40c5885b1525035629c80d507dd085e6c186890c76344c28b8ffb175a109414882bc81ab085c6c186950c1203541488d17055e12fc0f98fd90692138a06acd830d2616ec28b83291b82062c7f0830d01aa229440380ab21f203741018e1481ab360c34a86090d2619642dd868b0bd2145c10e85350316216c2398233056a398c0f980d507be0f8490388a3042643bc1d8916723fa033c12881a687c312e440643df912a481c3fb40d58946229c404866b0156029c2d680d501b90c366c186890c76145c29a818b10b614e41ef83eb0a22084c86242bd897e3f6487d830d22ce033c1f04217842e0a4415e85350316216c7cf8b2e842f430c29a818b10b63d940278059042e459c0678fe11f2a2cbc68886930b760384900c4b910693d967b285350316216c7f08f95165e14440c585350a3634446f2868b0d1207cc2f4863b034e0f7c0a68221040643168b3850b0252352a7cac82d164a2324862851b01563e527f0c53503164802597c4b9165d3d966e085350316216c7f04b679eca2d9a150c2150542091a905c39f09c5370629c83bb07d50f06057853f201a3704345846509e60f02904c00706ad481e0558463201938ee20c8509042e0bfc71d4f098852146c689863b1e1211dc718520585d60de2901c0b9003943be109824f02523b7a1efc5350742141428490ef049e0c3406783dea403084c88d8129049d47fe1488ffaa3fb14444628684a18b344434985bb0a36430c0c58de503e6069c027805901c2085c70ac0cf22cd2d9e8628906857b0ac4302868d1a222c92128c04f01c1027e0a1816b178209fc28982130a6a062c125809f16ce3cc470a90ee812f082c12882bd012e092a8fdc41706f147e6212858a857b432415e4f3785023cda8fbcd371a7e47d604c80c48c370d8430d429d853a41d28f9c4bf029a2f328f8cad10976246a8f7c4cd1cb947b61438dfca3a7108410290f50d3a474c350491d897a24728b1c28522c547ae8f58acaa3d347a44fc4aa5934610842148aa4a3d712e456951e9897227f28f3c0d1224d479621091789f1f106c7c7488b87de40a444551d7842604c4096807b049d222e8eb83ef211e4594066891913f21fb444589911d022a9a8ebc28123ad478e09682a2a3c32f4c6fc8503025a09d28efc4bd122d13462fc84d0a3bb12f43cb51db850237f28ecc4171c59475e2b68dfd07d1475626784dea2d73b241ff4569897a243a0b8c3a922d502860508bcb0039057e14583d30b660ed41d9817102be0072269c53109a615a28e7cfb3029a473a8ccc20d2331474e2f484630441474625d8796a39f) (ReplayFast.packedGroup 6 0x3b6070802d231a052c15d81590a761a2c2f484b9083205644b68a15146628a476882911c2e288407682f71b1103b611e8f1881c338cc016c0e10cb603848c6814b02b200b40768fbb0576057c17b84190a7612e44bf85b3150903b601680e1231a03346fb841902b214e4147815f01da098c629402d81c246340a582bb02b214ec14984c3005a0bdc22184190b01130e17b84c28b67110c6ab45819aae1872149c0e105260332261d105234d0a4e070918d02960aec0ac853b0d2a182434585e902be473c2fe415f851e057a145cc931a42098a070c159231a038429c81371926098c0b681ce81c30a2c0708fbb01c20a2c8c6832902960aec25c84bb0dd61bb444a894481c34634194814b0576038454387690ece22545a740e185162d9c0a582bb231a0a2c261832902b214ec34a86090d2616ec15a82b10526198c0ac80d11786038401184bd0b01130e19487430e8a29ac44a8b18851714e40ac814b231a22ac4e7828b02ca3afc06c85b31dca12e426187da8b67059414582bb0e7e12e45ea8787082e0bdc2d980a30f1d2f5675f80d90987034462143158886130c18a84808e7f0ca415d853b0d16171c25c88a70e7e1fdc58a48ab91562f524e7c263139d22ae0ac828b02ca3afc06c88ab1bee310e09b8c429157052c0b288ab0576056429d86950c121a2c2e38d2b091a028c15882911f523d02695c1591a561e2a455c2bb02b214ec34585c7115629ac76882911ee23d02733c4bd11dd00b60ac853b0d12399c25c8265104e00b44e64ee58972299a733c4b9163d38c618184709bcb05340518baa9aaf1a2c2f486891b12411a016c26b005a3c6a695d19f1785345e15391d699af0a3c8ce4bed8a4238c2565c2811fe91db64458aca8897112c3b645d980be2fb22bdc3b319ad0e2608883cf018d09c604a857a84db012c2ec426784e209b209ac2670269079e0f3838899fb14a48aa4c738a3a44420a5c14b231a16c62d880cc98db28645168cfd1481187680e85b185ee419a076d14d22a10296076861c805b00b42f982050b6202920a5c14b17ab14e41318159139f04dc64944978f9202ac435424b80e22f52105c0ed2191052e1058165239614e41f5820b02ca1234051913f041a0a2c2c8851302b214e475f80c103f23cc4285814b0a2a0c3429e82f10d161a4c2e385bb03fa07841f7813700ca0c740278c73193e041407184670f0d091e16e8501092d082e75589cf041614d4129818b048e04bc12549cf9b0a03345b38f811f4506268a98a52829706240a545d585be3e3a11ec2032239029605285f301a2359411e813903da06042ea8579088a0eac2c141d98a9607623fbce1d11291e3e29f8de50d1607cc2e3902703c1052e0d7814a83f307e4686464f85fa3e1217fc82d0f920a543ed41f9835e3b920afc419017e057c17f82ed02ca435a0e7c2fd08e105668c681f902b2073a1efc39f231905668c6815905ee07e43278165073e45dc20b85b30796028c75f8209070201c40fe84e3097e025c85a8d8f041a06bc1ef801d034e14fc4e7804f0d2616ec32c878f01c642f421a88248f1f162c07190bc8c9f46341cf81f902b2376420b82f7070201c485a9177082e1164327904521cd073e1cf81fd22da138c2b684d482b346340ac81f9073e3c14175841b03fa399c0e78fc48a8f3d743fb41cf851e371c076821b1a5604940e7811a835b086c82c415983f2463487e815902cf15b48b6415983f207f48c6839f09c645b42a585490a8e05640b284d503c201c4106848d018a439c04c8019013a061409d837906a6069a0acc0c7012e46340fc904f0a72098c0fe839f09c612fc8b68549026e06b40a6815902ce345c3c741ad818e025c8c681f9209e14e413181fd026e06b460f8c6d06a63b342328c889a2f0e7c68b858b052210746e38459240a00723c7cd570f1e307a7b2c0f51ec93e5607a8f45081614248734f4581ea103218ec39f063905ce14581729b8f0a0400c801101e6416a0fcc0cd03f2371c103918c9cfb0d2416e41f983f2463473e8bcf1f4e377e0da821b055603cc13d4d6b873e380417c86d90cfe377c2258d6a9cfb03347ca81f904fe0aac73e8f449a5f0e7c1bd8d6b06ae0d7c6974f959f46408481f4e7d836a04fc10742bb8a3239f20fcc0cd03f1081e1cf841705ee081c6ec41f99b8e46347ca82bb03f2126c82b41f983f22d8a7cacf1d012e46341cf82bb1f293e6e07b909c85770e7c5e78e0105f200646db8d6a851b080409e40bb817605ac0ad8f9a81770a3415d8231017608427cdc28d016a0844116431d85d60c741ab4dc7819a371a7cacf9516cd3c76827918c9b8f371c7558f1d1f453e565dd88f69e3b371c04b8f1d1f0309fc10688f71a1e1a2c34a85c70c120ac4148827304ea34d47b8c0e51ee212322d3c3950b4d3c7678e8b6691ef3e0447a84b911ed3e0625d84bd14693dae106827f02863dac0958d369ed7083413f81431a6a09ca78ecdc71b0b3614117c12522c5083e107822e9b8f46347df8dc6853b09f414e4dc7a31a371c1cf841705ee37641c0861906ae34bc6d38e5e9b8f371c81f4f0991da12f45034dc7a03a3c241358dc708c63e6a6e3cf091b8e4072784c097204221ac25e883a9cfb146c28e8a169c970a3c0768feb13b538560588e9e975f27f425d88ea97533b740d3464f85e2))) (q (q (ReplayFast.packedGroup 6 0x2e4106827f02762df413981b3095e09fc1cf841b23160bec17580b50575050e29b8ed282770834795841b016a1234105905c8173037c05c84d5028609fc09d80b9041a09cc25784171bfa135c878413b813a2df409d848d033a02e413f820d04e612bc1cf867f0a9243c209dc09d04be04ec6c2822901462df405c827f041a09cc25684af01be342425f8513073e05b426c8da71ace0dec16f877f0a2a0c7209dc09d1b0a08a45be80b904fe083413984af01be34241cf813b02db069c273861922f904ee83480a304e612bc0f98da706f60b7c021821723ea394205cc27f03aa02e40b684711c46073c107873e8173361404e825f0422075404e8b4f013a123405c813b15463d6a05cc0df013a097c05c413b891a361404e81d504be037c106827f0a26083c0c781a703e6369c13980a3073e137c2a485b921e20e0425882df00862d648fa851504ea0a4410b81f90275085e29f868b0d2a18c430483c5055e2c820fcc231078a3b3c0fc413b96a204ec59f842116d107e625e82af12190756106827f03aa05b47118fa71705075604e825f1b0a084404e827f041a268c12f81d50452056c0b5819d042e138c1f891591a1a0da42598455057203cc05041d584fe12345be8ebf01820fb40d98f2b061904ee51b8b6922f22a2206fceab1b0a2cf4012809d04be083413f851304122e7c0b281fd035e12340f080a30076482c25f83eb03f23afc18682ed0276075479881a7048e142c027851506be21c406f831b09722dc206fc0df1ef921c65a88a0d10e22da25cfceab1b0a2cf4012809d04be42ba5cec39f17330bdc89e4b83836a09ca5bec09d04be0fc259ec09d18ae13345dc81b304122d3c2468b3d013a13341048b4f041a097c3b283ea969f06749054b3d96120304176807517912c268d0809c8413466c04e41af835e08223e9c41d097e3cf205ac20d04fe02d40d982728173083413f85130172030415c82730366343485845b986c63e5206fc6a30b7212e43e980de84e7421c1394a8397c22952176c2ed0619121e6928486941b2a2451b829516d1187630e8a3e8fa728fc0688b2c813b09fc04e475d8072016a0a1c16d1c450276106809d01761d740668f2b0fa60274106875d0176050c07582790f42106c6fa47d3813a44ec1f4474389722daa2e0c2d70965151e23c84771999109e25c8b46848f1144123440f959e2b5424d876c863b08c41e2862f1a260c6c59e8b68863715642ab8f89150610847ed8a2e84632bd41188aeb08422c22118ca5f161245e4506422b831e06a2108c025215d0276118822b02ca05b40b58b4f0422083469f80a3018a47d404e8d3704ea0a4418d8d870a2a46ac25e881d10e220b218dcb7d0f490846115816b02ca08c4108820d23ed06160c2840e84232e0c5a782110a7208ac0b5816d02ca056c6c2813704620ca41068d3f1346063c05180c50e8647d4873808d04ea09e41938291063a0fcc7b284af192632443e984a50cda19ac2e0861501d230e418d8c66863b361c28a8571026e0e7c4d8908b097e0b7c6488427127212f42a3831d07ea2d02213c4270ab12e0e77f8b4e96fb1e643ce87750f352d3e11883ea967b12f44af422b846208ac2818d8707d52c664158aff897a1e8a118c211028605ac0b2815b0a260f941068d3f1a1a02e41188355033e138c7b582b9099a42c2118cd3f0286056c186821102ca08c22a3c5471fcd0c762a38b25168228e46e28b5284630c741034211846208447b54aa5897620ca108c211046308c4880421187d2050c0b5815b042205ac30dc2f10c3637f24e7c7d708421f624d1c129025e09d238ec71d1065268625e882a91570d8425b48718a8e427a3c7d0db180235e420f8b308dd712e441542319d0a08c2160c12f230d0a166d780d284bb316c5be832f17e6308c1978c2484b715d4160422d84b6097414286eb04591d9e3c78b96845b1d9c1f74211842208b2429c41706fd1fde0cc8b9e88f71fdc23c847b19d51fde660847719951d163a28b9908ee2e723e9cc95190e31d23c7ccc1066633121f6c2b90969097614283ed04ba096c118cdb904611dfe0218b588ed3010c18543ed9d0a09761f6825d0ecf3adc698828c8e8b11e45c1474380320054062473f841a12346b9804323e907260e48d348e3b12ec3d14715954a268c89a8ac48b6b008c0108000871716d41c546ed96462cfc2148b688dd73a1402d80c10461198e6e08ba719e20ccc674422d861a08b230ec4b9146d17967748d488bab33ac665847b19e516ce824853c8b032eac181841721d640d401e915922ea01d2261c53322510c567528f250146175215dd02b13b5062659e818885270c0c72f428b89721ed211ec499073e2bfa0fbc77f10e21f4a0afc0bd016e38e20a5c1e503ed03b625e88d481c3470c4d08852805b12ec3c84025a22a463401282fd0a7205640168137051500b6012918d05fa3e140664025805a4634194814b0576056429d868b01c2009438e80ed10da28b42e387f681db00b401280cd048615b4636402581c200b48c6832902960aec0ac853b0d16171c01284b910d61c543fb8a28804b0094016918d02be23da012c0e1005a4634194814b0576056429d86950c121a4c2dd86910cce1a2c2f480ed097225b443587170f9228545198ed10156443418a82b501c6089c0f280250bc9) (ReplayFast.packedGroup 6 0x28aa125c1fb02e208c424d84a1004a264c56789fb052a092c55a91d3157d092e2a491de8463126c01284bd121208a614081b10782094c18d820984363f120b8c1fb004a05c48e2817103f600941048511082e2ee4834853d0d2a182409a8291056205c4268820903f608a412580250a22105c09a8291177241a429e868b0bd209dc11889f084ef1a74210894f10ea3a9c4e7424b83f600942888417026a0a445dc90690a7a1a2c2f4824b0b0a07cc794814d0bc2089c43480ab0f8d04d60d8831b05023cdc71082771c0e04d2125c02513d208c68c185e0845300947b4853d0d121a54689860903620c6c114898710c20acc15a904503e601c40ee4229804a06c418d82810c1208a4118877f1bba0acc14882b504ee07cc09a4231804a25ec118896084531d944be420989a207ec0b8802503622ee418d90690a7a1a2c34486930d2a344c32c8609049608a41048f1f0bc222040a682479726135c0389044845307ec834853d0d2619643448d130d1617a41408229048e0f0c6ee8df31cc62a0a1e1c6891a260f0c44b8e3510c90f0e3448d130d1619140fd8025078610841d290d30a0e08521e1cff10b29091e29e86950c121a2c31885e9048e134c75d8a04848f14f43458869115e22ec44c85e1087e0e9423383c28453009412385a7084243a4114869c8b4f169c52b424b83f600945dc90690362092c4e08987134e21844ec83a5056610fc897424b8c1200940d8831b0502186c3b2877f0566092c822477f909e38d442a47659d7625aa30dc97d1cc625ea2d3c9e9222621da268c1fb02e21524012440f9fb61f4c7af4253836209ca123ca5513ce444c43a417183f60094123825309a212f434281710c3614f20b8c1fb004a116c445840f0d2a182434986590d1207ec012825302e2056c474890312122404102843f1dd5103e34a86090d26196446a815b11bd094e2678f070a0a13fc8d58bd2848f169c12384bd04a5091e20781fb0b4e12f43b281fb0a7a1a5430486930cb2091c75d89031cc624123b2c4f90049103e2d3840f206207ec2d3853d0d2a182434986590d1617a425e8765048e20e43bf91131d7623fa41cc83d1086210441c829523a51dfe75d88d48ecb0e7c012841306c643c23aec1b320e9169e28b851d0b4d103e29e868b0bd212f4495884d11ce444c47d41fb813a07ec0ac858103f6103c22d815909421cfe4458685899e3d0a207c1fb02b2128429c845b0d0a413c8f7840e8d0b07ec0ac8685209e12846c1868b0d2612f423185e90cb2091c7d988d68d0b09f420985b883f702740fd461b8a36147473341fb8972186c28881fb082e317230dc1fb0d0a16042a0868b0bd21cfc30d87ff1ad11cfe44f87ff1b9508264378209141d1a160fd85fd0b0307fc0d881dd063601c414e41fb90fe07ea0b8c94711e624bc0b8893a83f707ec2c08685097a1cfc424468583f6077c25e8685109916062fe81df0b011cfe6f989268d0b37cc49545a7897a23ea2c0c4bd11cd07ee25c809d03f617f42d38dd30d1617a42c0861b9be621fc50545a783f621b42fe8dd30d1617a42c0cd6910fe1ffa10ad0e9042a3af22a4c3630d2e2b2c28291aa89f30d8c1d88be7025a453a0fdc09d03f5091e4798e6311e107ee8f785810a9215d414384f91bfa07fc15691931ba61a246898595048e07ec1048a048b2b280c6f988668a9315d414384f91bfa07fc6e986891a2615244ce8247133515262ba828722da13e40ff8dd30d12344c34586310cbe15241239095131d15260ff89bb131a10fc170918108d113e66b384fb09f215222c0c4bd0aea374c3448d130d1617a428b82010b2a169c30d85e1040a444c22e85fb0742160443f8921048e248a2c0c5750b01186e6f9887f11d9169e82782010aea374c3448d130d1618c446f88d7048e23742c083a1076241dc46c4595840215d46e986891a26210c423883b107210fc8238247074221042c0c4130a9213e476345499e0e393c25f90d489cb0a44261431d84320c7226cc21309af38846c98f2889a702c41138467186d12b688c8e83091b107414884d287db077c0ac41e9815e07a218ec4571ce10636229818c8637115445540a18af60282176c09d22bd09c6024827085770274342429383e2169a12fd1e31ea1094e47d884d11ce44443d24251853e09266be8dea848f43a42728250846343d48748229852212fc79b4217928a396c4984215897e445a0c3c1871ce1057e282815f22b9063610a818c841f04c479a420d883200741e88e4a841706cc871420981623a6c610853a83f3133c89b41df84fa0a7c8f041d5850206c40ef41af9c4605620c5c38b06ae222a0b6ce39229105ae29485951a910596149858082b710d420e9191056102ee2b68d6a817338140ac40a5883642fa04ec0a520520294847809c814b09fc0b282531b162f041068513014a3b5c05d80cd1e560d8426b8eaf021602e2052c165178209fc708815b041a2e0c0b28253178209fc708815b1b1602941f5416584fe02742b68dfd07d5035e06b91870491050e0f98d5a82771d740d340df825a1592060cda7206902fe29a818b10b502e61538274816b06747f140a584fe030430d830c813b02940d78165091a2c2418680df041a027412f85130412050c6ec40a58172033405c820d016a10643b280bf20ba056c0b580a4816b)) (q (ReplayFast.packedGroup 6 0x185242ace3f047920be17a84988cd721fc335480d81562154753466b8cd62c0414d8a3b1652465c417423d96d612ec25c8957047a2d82335c09d13ad185625e8b608bb70e940588f54849b10941268bac8b530e7c2b885a90bb6361c29690f68bb709842ed87de8b5334f42d482610fbd176e1cf85a9106a20844068fb1084a174e25f86148b5314ac2b882ab1042159420e839f0b523f9427345a99af6181a253c09d0bf9098e1e890ec8303234c4738d3b11a905fe1e4830a82ab12f43c84077832e0ca48c48c79033a31bc09c805500ee32a404e81550302176c32884a50a72025c78e826282ab0ca48c48ca9013a11cc0aa8539012e08041314155832e0ca48c48c79033a31bc09c805500ee32a46078bf716ee02741a38c9b08ca129c336866b0b52174c0aa817f036e08cc1008347009e098c2b889cf002a3b624c5c3f3086113260f883951bda1554264490f817a3432442c2890a1e15bc68d47e7829a3ab23d0c1c1056915a680880248ab309246f444d38a5a15120eac44903aa07ba249c5230472425c6ba429f815e413412dc5e90c621e82124c6310bd2134a0c8c49304b60644522829f049215a4553825b0322156452242bf84fa0a7c2b78fe3057e04844de4559853e15bc1008fa71fc606d47da425b832229142b48aa7040244e40a6855913ea3ecc2f8869504fa096c1308d0f155915660c8829b148906462ac890f03222abc2b6856920662a9a3d0c22309e63f2a2acc55909762aaa2acc191155e133c0c88aaf0ad22a9c5ae91372216388c3d084b5110906462b48aa703222aa42ac84bf09822aac38a8499110a1e865568569154e38141818df315291c567298fb10ac30da470245598ab22f344fa8191210a15a45538561155a126404b88850a7a1a2c2f4822701561f9a2b0c559179a47022acc191210a158460c85588ac30a4414a89f50f4240a410985530ad22a9c0c88aad0932025c68a8561110a1a2c2e38715050207044874715883a15a4553821d04ea039438a8fd517ae217454a47a1852a27d40c8908520522ab404b8fc68ebb098462545699eea064422d888b155e42145548569155a126c25e890f03620f040a68dbb0406288a2b4c45b11162abc2b48a45205215c44fa82950eba243c0a98bcd01aa34023aec3c10cc747cc5d945b585221c622b4cf1d1ec62ab2249c09d131506462498aa7032213347ba4493938e111c7c18191099a3c5c0a68ec105be27d4066888521262a5404e898b040a08920c8c49322b634942b4819106d23b022b4c493089e2a9c7128568890f113c2438f98892702744c58493155a05642da8f75154e40442f089f48b6b2aac0a68f170b69124e55584930b6b12e455344938b6a2abc7a38a450a5a02744c584470b224044249890f13ea05ec1028d3b0bea17a47d9814d02a63c5c55345b59e9a222a2b0c53d1ba6146456740538b6a014a12ac66304a9114e822827a88a31e844d185350a721e844d1875d0a0a1144229856093473c74012475d8a221d7428483b117a242446ec475d8a22142c3ae83ee8f4302fc139413f827e0e7c4f4894f05f600f41bd83810f423f4a25ac13f13460e7c25a894f13d31b6422481b4939f0c9c1ab49bb813a098a4d1c2832106106c24c80eb1a3e253a4b0c50d1dad2426484832d06762e324a7c13f013a05e234bce550a0e1a5a4a3c2f90931251621286159cda2eb21cdc44903623e2c18d90451445085634586890c8a344c10a438387060e6a1cec32b0739002e2d6861507b20e440058cf8924f04940938ff29213326419a8b8a864720e4191425591221fcc12a899691b3136c5ae48aba2d21e8a44ac017002205e2440ccc10722331a43bd02907dd21c604b8d188eb312bc26a42f585fa0bd20ebc54f03ae0dfa0bacf91003a05d43ac486f88263fe2436c50d10d9046e08d8f0490db15ac68e47739f4e0c1c3b94869898217f242dc4491e0d05060bc91470281215e0d88e2105660a443538dc890ab353c082484d919e02c45824849960202c446548479d123782421c9290162212a420cf05219e0b7c1ac8d5e907b222c528483990ae0b523e9c017002200641f083e88eff084c1538e208ecb215c2bd475da18638ea26ec2e109b9083e094820e8cc3198423445619ffa438a26ec3110a4a34e46aa8635083a199c26e85608e33084c710468f82a6251a30dc213055238822d3c07510a5137625f8fdc830f084c0c3437d89ba0df21efc56d099e46ca139c3df04e50bae1b082eb231509ce78e802501da4454105cdbf04160bc41b0918a84170a0c822820b04e516562b691d4896b106c0378fa0823701cc147841b1ce612d408d458582f204fc34744e3897a1e721e1c2830785134668691a8896b026487644a19dba0dfa24acf2b096a06cc00e43c3883616e213bd04f07e1094e3ae89da835b06b488d424b9a3208c63e9869c81db027407641fb856a079c21b417199ea11fc66740ed82e212840fd802508b61cfc0b881fb004a08c4266844f22b62ee4783824b073e138c0f980ed04a6452c4db8efb1382272c70b89b484a712f447888f31c2e23ba076c1fb004a08c45dc817104a6452c0764253897a23a2125c1fb02e2128424a817b22fe434428e91bb123a081414a8d70846305c424d84a103f608c4125839f04a6452c5dd89d884a709948348719112a) (ReplayFast.packedGroup 6 0x3cbc89a8cc6808f383401a404380da00d4005834d0bda3b741bd403598ea048c6608c75189200d41ec8156806b002c6618cc1008616bc31182c9006a331c1fa8c63024231d2021cc49000630c400680d2806b049c63a40338b9e188c79782e507e6116c4458430805f0a84218402986920c7c192803508260b5477f83e6801731d40148c0506da002c65f800d198a00bc5cb8047010e3ccc2c685bf0066010c66082d3024e04840928cc718c632f41c3862103e207ac6e78cca808700340058cbf005e2e5c79985970c5a021c005839d197d00ce0018c31011e19d2017c029180a002c65f803300b60d346608cc9008600bc2d6800d0246049c6248cf9198d00be162860d0c4e074a014c00b000630c40908c6301f600a4029802f0652349475c402f8006002c618812118c603ec0148053172e32fc017800d0099014e6938355006e01aa005c003001a0dbc602808d19820da4662808318ea17b45cb876700a616340918c490016055a021c0031862023c04888488053010c0328029198217b41a68d2506f500d62fc8324805333140018c3100520e140628cbf065600d2062c5ed0087000c6188029001a2e5c021804c811b0d1c6924043998a010c5cb40799e6636a41c14043867a3322001c00300862de463a8111021e2a8c788404d988201fc6f14003800631d2021c04d1105000e6628113065201340068079197e010c1a98347172e330408a8127018a348c663808d18920f640018cf8822b33145cb8087001a03e40868c050042382203cc1130652013403c8b97091e330404e8385018e03e40868c05005600d203cc04d00f2031c117813680f3003407c810d00f1044e02683e880f3382c602404d809a33141dd8b7907a20f2c1e78cbf02962e5c2478cc11992091411f847b070201e40d281171c0d01e61dd804d198a0f2c1e88cbf02e6052c5cb848f079e33246608245047e0f940d5847300f2422c2b68113221e0452122c2c50c2e177c2e7862b03a73cb4657819f197602241ce41ab8cb63e147f6414b829600345bc8087004e3ccc2c785970b9e18b486e82e305d2330416182c719863324003867d08ca332c65782b70916260a0b9c04d198a0f4465f814b077600346dc8b97004e3ccc2c785cf21ba0b8c66082c71a4a330a0a5c32b067233042478b96822b01041e58b79041e31241ec8cc70266091429b89831b8e0aea089c00d086242f4663404d809a31d46fe810f10fe04da084c33b199101361cf84171b72152c5bc8f10801b01346028109172e00346628c75024e048c6638c4902260ca41a4834f1982220465f83d90b3d044e0848b9718ea044c0918c4901b630c409b8b79045a0e24780411398ea0034662810916f2044c08781111e21044e63a810903562e5a084c00d198a01b663a835106aa2a8c742806b80d60fbc1f48d870a024572035c1371c820fba026c04d172e011c0068cc506ea32fc63a8121024e04940918c63198e32f4624805f01b630c40e98cbb06da02140f28cc3058e0e342d08d60809b003434c8cc4801b01b40358cc1009a003463a81370242049c09282ad18c6331c65e805f0212186470181b7029632ea084cc7500da048c6248125026e00345cb80db1862387c6d9406d801a31d40868c3102e601ac660800d18ea04340368c49119632fc0848c630226045407c9063198e0f6403c81cd9bfe185a035c00d00d60d3476e406b801a31d41498c311b6606dc5cb806b197e009c0438047024e331c6648387024204946318cbd00be073465d81e50aed07360e682cb83d617fa149cc7502e705cc5cb406b801a31d403581ab986205ce06d867480d70b2c0868db3068e0f443b48173018d00360068cbf0bba301463a8121024e331c149806d1892003465f8b9701b630c41e88125197a01ac024808300ba2de466481ab0912043c0888e0689133d040634293801a17b465f41ab999611ec149406d824631d2035c00d197e17b40d5403581061674035400d801a0cdc664400d980a00345cb808318ea255c73f8488801b30140368037006a32bc6188cc908ca00ac2cd85d10c223cb400682e88b3731d42cd8f6101f60484631467582463122036ccc900b619d4602819f195e01b43088f2d058a2152036c02b0106166c0e2806c92af0e1c0abc127198d003600680af02ad19d616f839718ea19d41c048cb86a600e48e6819f1bad220e04e80c68b3f0b142cf831690ab0d34660484998c604a462447f785be40923dcd08118891d0e2878d1a8cd703c40d888548c2b02744cf4491878603321c5c4910fee136c1c540e181c21f9444180ab131108f61d280b11f85050e30485cd056a050c08241778f7208f404e89d71092232c30a817716020a047c281fd02d20b7c0f080651ac613cc74f417796c22d5c3358b6f02ee1d0a335c23d11961ee458086150cd62a3404e89d7109212e45b5861b1476444c7b985ef03e6172c81381dc82ef18543dc8b01047a232c3358a8d036215245a1842122f228ec10982b31caa19340bb47b98f72439430a47b996c2185420b866b12ae2dbc2888a8d16ae12e45b58549026a2d0c14887b892af144430a84171e1d185604e89d712ae19ac546823d1196185442488e7838604143d0c5c90b96353430387a1044d18564ab861512ae0c0c25d8e0516d521565da8f56847b21544ab823d188a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c01a854b0b7100d603884910072104c0878071006e0d8c0658bd7129e04fc01a88c5018500f61098210806f03ec07b82d9007201c4209810f00aa00d44b78d350222049c03b82bb008200f402280371a5e34947d1825d158d03de07d807100aa00e4209810f006a43c407b83b1054103ee01c80710826043c02a803508b2217487880f7873e030e8398db706fd015620980551afe1dca02ac071007205740da844b007205bc822877301ee015201cc071082600e42878bd708da0c1c28384ff089a06d40b680f700aa35fa01cc0c30072032e07a86788073030c2098039019603ea084c13b06fd03ee07a90171e89032e209813301ea102a01cc0c30826043c1af8459080a01dc01c80130266114a03bc4590a060156099827a8073104c061810f08b210140888f010aa23bb41af80710212049c09981311a2e09ec22980250406141c10d8055022601dc17d8305019600e4804831f032e361c12a40778226137c00f8025026211cc20983810c32369c72f811506ae1a1c0d4832903e600941f581171f5a1294328859701f6376c03b8b84822f16a407dcf6f01f504562839009063e065c1c58d8717121fca089c39f063e136c5ca4055a16a11cc1af869b0cfe13841b68369063e402425f801f02260fbc0bd80251b0e0fa40cd83bb00aa045432b86a3022e12e410b8952822f25744a48bad126904566a685f70446060202acb7f03722f6c48484a513c219b432885cf0b2e303c02a8bf503ea437464141138146397c1f441118a9a13f413c410985b6104c087845905b20d7c0388f010a16084c822842f21ee0e7c1f484d51796138405181f301f72d9c80e8c9711ed030e20980fb06c60424061410f8a263bc2084c269080a15442898458818703ec1b1835f08260424217807101f60d8c209835f02120b640da81470026051406190f70266439c09889950a9a459c74680250a5a42ba061c071092203ec1b1841306be04241cf836d06d206d40a48147002e004c0614109830a116427d8ef08187439c16c81270a9a09fc28580c31cbe0f9c2a18bdf1f4503ee038841301f61544134840b1bf60ec41db810f19ee0dfc1cf830b00260422087c41300e203ec776855104d2102c6fd83b100ea43c4009839f021306d488483e681f7104c27d8f4480e3104c1408f9501f60a04209810900e21542084c28109fa439a038c1fd02120d7c7e2828103c207640388f66821303ec140821b21cd03ee07d841305023e5207dc549013a1162062c09d12cd024605680ab12c9023e88f843a811b146c18180b91a863b8c1cb83591a89020e768912d0a8101e601d80990216030a016c0791fc617f414580791fc617f42b69033005901e6041902900f21eea041c201011a1eec0fe8082811b09cc01287b5010f16542b08004810714bc3c84079a16a1edc28c80970a7a1a5430482011fca1ea2036c291052a1c643d340538f5242d43de80bf0f4e0a543d98ffb0f5d0136273819f08d6422c16b89ce808f0e9418a40438a3216cc2414035803600540bc4033809a00cc03c8a5680670134036803311320ab4021809d133a1fe409b80c7015630b2019c04d0066248c4368033124601345d984bf013a267457b8dad0069010e0238af7008642d45784043809a15ac021803312462a6424e903315dd010e021804c808f011c0298a5680f300cc3ae892280a70134029806da0522812029c053013a2674026803312462f342318aef00d715c48194053809a00cc79f8922809b2bd4026805304e62bba029caf5009a28140198923013a267403685e1029a07540298af500da02744ce804d140a17840a691390049014e035805315dd01b6019892302d206ba035caf5009a09ca029c033124605a40268af50066248c0ea825100490136026805315ee00cc4918b731ed9014e0198923009a2bcc57a80970a2e374c34886891eda199c689805315e21304836887105223b84019892315b2431c34f80f705de2a62029c50f012e374c109803312460a0429a8f171d8239dc0b082d107722b641b88ae4809b00cc3bf8922806700cc52b80479ec63c7457a4033809a0ab40298af5004a00cc57b856d099e12f4577844909be394c1b4846a806702744ce804d055a2bd40128a05097a2bbc2248e23006605345788c13099a011c8ad4053809a281404e899d00a62bdc25e84bb15de2bcc71191f30e29014e02183e8809b40a425d8af3014e2bdc25d8af3097a2bbc0268af5012e34545eb90c6809b12ec57984bd15de112457a8097097e394c0538af71ba61a5430482b5008f07cc5e3846a8087459404e899d0ff22b648148a0501a2059c0668cb5113100d65e6814d07823db2019c09d133a11b40a685e1093e1b6454c4029852a3be2006c043190e1752005ccdd19c5000e0148329000630c40218b97004600d463a800b1986018c0068349068e33146648cbf010e3ccc1638eb30b1a165c232860b0c5a32bc1ae8319095232ec0e48127024a331c1658cbc805300d40018033198a011c0268029198d011e0238cbf008604245cb404d800630c40218b970046003402b81910016330c1c68047197e0b1c0018c3100862e5c011800d0b1a163c30585cf05ca0d6c22d842911161fd2019c00b1986011c65f82c7000630c40218b970046003404383391e6601e4759858d0b1e116c30580331116) (ReplayFast.packedGroup 6 0x191413f82831c26264479d838f044e30dc0a88624830305b48de4179812e374a0b6cabd02da1db401b89151df6070404e9099132105d63b6887f149205d44fc817322f105d60ba9029159105d643f8a490eda1cb439780971ba61a2434986951a261964304803515662af40b0c1fb21d100de0b08a49006e1d74564403782c229242ba82810eda16040ac8dd3006e175c54d90b309fa05cc3448d130eda36648698291223a2aca01bc76d02c229242c081591ba61a2c2f4822d132200dc4fc8d6910fe3cea0b9c16d1579058601b89f90eda0a540b98ac902c22af20b9c03713f20a0473285710eda02740fe8bb31322139c25f8bcd029a059e1bb81e0806f40a4564816705223b84072803682df3cfc7ed416d8eda10940c840378eda025c28b853d0d16191401b816d006a2aca01bc76d05022b1c01b8ab31e9606420b6c0970eda084c28b853d06e206420b3cabd0eda05867fd819082bb15d4819415782ae272478e80b482af3d8c05a41498c62191402340b5829227140ab8bb90169055e2fe8fbd029227142c880b4809b01347004149828a02d40a489c902ae270c24e81fd2206263a0abc149139201ac05a4149816a056424d81b11fbe270a0a2c47312fa05144e58149139236543448d1302ae25ac7ed84bf016a009488582731385055e2398149028a27246ca86891a26272c0ab85fd20da00d44db4157829205144e489cb0a3e25f43b885b5016905260a280b50a1a15c47168bb303fa139c6d689c3097217f40a3c37703b9051605a814710da05144c783e5005a04dc0a44145828e02d4295856d135605144e184dd00660a045f841498066031c0de8c2c828f272405a814921e6270c0a382728293272405a814913860e6c4e48149138617f405d80250886263c5aa84bf13aa26aa0a4c0ed028f14cc25c83df0bf905165b980b582ba25f40a2814702ae263c0a489c5016a27248b289cb0ae240a44b5816102ce07cc4d5831122e61eca0b3ce0506d2139a0b0c0b5139240a44b5815d12fa05140a3844922ca272c25984bf127d057605a8f631391055e05a89c90ae205148b281492052055c100826109ce0d541464157816a2724814896b139625f405a89c9127e12fc4d84149828a02d44e4814902ab14b42b88f971e1905262668144828f270c25e88de827f04bc13d40b591be05240a2813f028e11244e284cf03f2029c36c8f2b1a120c8423680b5008904fe46f8149027e38140a2414b9c9a12620a3c8df028e052625e89c2828f42d409f8ec0828b2efc46f413f91be2efc16f89cb0a2e0c0c5eb8da319a9045e2258174809b15c417c8fbf009904560fb8850821f329464f832f172103ee2f2908c81ef070c08240d79eb2352203bc08d07ca035c04683e500ee193c415407787ca023404e880f104612e441982f71bb201dc1ac8e8b1031035e3d184bd097620ac7268832811b035c046809701ee03ec75485d70ada363c29f86891a26043c24d8451101620c43e58e470fb9043e40487c90fb6391c41640fb81ae0564046809701ee03b440487c901f6133485a882d084a45e472e87da81f7035c04b808d01da1f240ac809d005a09ac0a683c1040d035e08780fb039e053472484ff0a0e141404e8bcf005a1ca405180d681f7043c14d80f701f6043c40487db0a821a4c32c84351cb63b4420e84e51059043e07d80f710fe00942a08e4d0d121a4c34a88090f921f6c68986590c12391c0ad882c809b0e7c02640fb84e603ec6ec810f013a044e3b28111806a0d9a087c39f05ee03ec78284bd217103ee07b85410d16191407d8dd906b20d8c05388111a0e206a07dc0f70a821a4c32c855309f242f421a40f7900e3444345864501f603dc726881d0a22105c6ec839f06b20d8c2718813100e341485e81cb1e1503ee403851b01ee393440e8505087a115c22a844f103e126c29d868b01f6053478e87d90d2a182428384bd09ae1e7207dc65f08d20b7c79380a3061a3c4c01640f79f1a20747eb881f1c9213fc283843d05ea201c28d81590a761a2468986910cce208405d8825098234b483680f71a3212041ea87c7046a3c6207bc4c11a5a41b468c817b100a0a44107824e81870274016408d85fa02e2016c02d00a501c62b78eee80db0ec42048e5f118a3fda029c7bd00e201b43dd80530f6a0c0c76080b90f6e36543448d130f66014c3da87bd0f5e224c8fc808d228612fc3d8885b0bf901b63de857107ca1ebc3d980c30f6a0c0c03690011c6238143db84ff0bfa13042a2824d033a3e1a061c3e5082e12e42fe80cb01863fe40aa40cb899a121a061c5710f561ebc20b85110f6e12741888ed7064604dc652407988924002038c7ad0f66154c3d7889307d201c42e989b080e31ebc3dd80530f6a01c43db8d5905be02e470288691a2901c63dd80530f6a1ebc5bd8ec080db111c296846d1d8215c4179819309a5014e805815500a600b43de40539e3a1ea403680530d3a01c43d884210f65014e24d805280e33c7429c87a900da08c403840779d860ec472f8079229d014e02987b680e31eec3d4806d1a3101565fc8bf507b22f6201ec29b147d00e604e8996806b00dc01a84130a963e5404e8071006a152c02a87730ae215d41af803908b2004c4b7803d1ae5015600b8f9a808b11ec7e44039806a152c22c836306be25bc099905a806f)) (q (ReplayFast.packedGroup 6 0x179c6ae84bd0b4612ec36b86d317ae1b6a0e3c255022e1b1404e86c7040a017403081c7029a054c36b8e2304d1099e12a8267052700d4369426781ae095436586d504ba099c36f829320521b22133c25d04aa018c85a83e504ca1b34368841f1a0e0ea429283111b2d045e12e81170ad6476c04e82b704aa017c031805d04ce1c0436382cb074a45aa133c25d022e15ac295809d056e143412a80d700be018c03082a1026e031c15187350d6a387405585c5182a306c6138d5d04ce06c484842a390b21d2c151872285430adc12a86d30d9e0a843544117822e095436f82b70eae017c031805d059d045e08b82b700be018c3a582c90b8a3574730873c8593387412a86d5022f0adc12a80d700be018c16486cb0dbe1b4c72282930c9a1b243048213022e1b6c168c71b1c41045e06b82550d960adc36982930d92017c0318e450c9219bc12e806109723eac36b8265009a111c3e9811685930adc02f806300ba0b243ab82cfa2d60ea43a442c9856e097402f80631c3a17146ae8e4505921d4425c806b0e990b2615b809d00be018c1648e1d0b8a357472287010b96181c14082cf0e6a02c46d281af0e210b3e5f8825c85930adc06b805f00c61bdc3918e450c9a173416442cb813a1bf2164c1810d5d0ade140825d0826399212ec25d006a1d4a12ec2550dba017c02e8ec900be018c750874684ab420c16487770ec200d43a982550de20a0412e871f00ba018410982b70ef610840d890e700e63022164d08304aa0b2c37842b7a106097479c871e84ab06dc841876104ba1c7c15b8753019a017c03180bf014e09943bd851f1c8a108432586a5097a155c3b584bf04aa388a15bc1b709210976841825d21061d8415b86f121060b243bb82cb897243cc3b542c9a106035c395866b0ea60a4c3bd856d236a347215bc1b7019a0a0c841876101ae1cac02f80630786106c3a982930ef60adc2f38d5d097a168c3b5882f0e750ade7db8e2f0ed50a8e14f86b885270a5402f80631c8a374487a428b815e369213fc0af006509e623f8bea84af02b401640d7806a0a2c06b86c3006a0a2c06b8753013a1c14150873b013a0a2c01a80d70ea61c1402e8e6b0ef644c436e880d04be1c7a06bc09d00be0adc16480d70d6a0f9435b80290752107c6f086470c7e363413c40d78592095c06b827f07ca0a4a13fc06300be035c1fe841d1a0e391402e83e90e9244c4151827f0da1035e2b9805f0c8e193431f85cd03023d1c13282cf0596018c1d4841f01ae3634698870a859f018c1f287331a62035c38642cb8e66175c368425780be018c01686fd07ca1bfc37d83a9083e378406b86470dea18fc12b8d8d1dfe0992164ce43059200b4056874f0d8d0b26031805f0b46191c3198e430ae6143483f80b11dae1aa215bc5730a1a017438086b91a621c444068ed70da50a4e02f80630b46341c399428b806a1d843a5873d00be34c414987130a5640b420e828a85271d8c698871305261cf2150c0af1c850a4e02f84290517249435d427f901a1c3a13ccf4704c909a625d86da84bb02743824255819a12d489b42459c360914683424f8a124172122c0e506b21a5a11fc0ff0c8635b211ece1d0d8d08d60b98996846327fc527917915a908be2b78dfc83c3379c0f04091a2e2024443280af109d085e25c8b26842302744d7420f919a02c458141fb90720c7a0fcc14d1c0107d63b280c082d7371406b83f702d507c632a843a8377015461e81bb18fe32041ec8c3a83d715c461441dd863604ac83a41d9840a19ec6b441d5988a03320e9c87f0606381401241cf986e028c66b41cb812e14f209dc0970a81038601a84170eca059418180c08053038404e802d02e6027409d87f101c200dc711814d005a00a413587f2805304ec3f880e1006e00a46988e0523de08041308d9d06a204f2014c13b0fe2038401b91650fea1f4404e9029005a1efc01484bf0e2903868ee80e10fa2072c78e87f2839703843ae87d081c302748ee81cb0fe6116c445813b0fe22ee43f7843f0fea04ec3f88bb90fde147c140802d055a42045f880350f021f9407080c70fd21fac09b823d08421efc615821321cd072e0e781cb029a04ec3f884bd07821e5a0e7c13b0fe2126c3f78bb923b9072e22d888b0fea145c09d87f1013a00b425e85e10f2e1efc38c816185221dc209dc161039201ac8e840298a4608145e68fdb0052053435181f308e217dc73d813a82c305840e4c4b9006d05860b084bb21e61e5a0b0c09d005a1e043f981cb0fea05843e885750391072e445856d206647420e4cdf309761f948f6879682c312a40ac8dd30d2a182434986590d12344c35986b1006a1fa40b087ea837b077c06641af8b6a0ac20d5c6372149043e484810e834b3a746b44155899a05520c9c0ad1add05fe167817e830f3efc4e3418588ae061a0a1c2810285060605580fe82eb479c2798dcc82e721dc0b6c03702da218c0b98e23089238140a682df006a40044fb85db13e505ce5d7806b02ba00944ff416d893215c47ff403782ea2a6c01b8a49045a26440b68d3113f205cc85187ec82e717bc31b816d006e2924116817515361d3c01a8f3b1d4a2aca0b6cac9006e2924116899102ea471c54d403782ea2a6c01b89150eda05b44fc8213006a05cc55981811592025c0bc8d150d16434c25d85e90c62) (ReplayFast.packedGroup 6 0x1b2041c4bd12862ce40398273012e15044718b1280f302744e0406d95da22dc4e080b11b962d2a030cb9b176211fc5db405d80da0184419805d0fc215d481986ea80db1e8c552806180c201b403c882a80db01743f0857500c2144420b8d2915fd018602e82770fc1017602e88330dd60184031d0e521fa0fc2030c71d00bb017414187b9105601840d88afe80c301748288b1880bb018440084170a2200d440c82ad00ba1e8c03c89a080bb2ee4787813502ee20dc148882300ba3bdc85340618f1a027401680b1006a20640d28ea50f9a18e410986090be2089c0a684d71c4622aa02fce2103620a441598e2a80bb0ac43f040438292210432a8e3680770c0c2388e050cb6112c03680c08003035c000868b027600ec000868b01ae3444387403b80021a2c68780d680030274000814d00760f0404140018086000401d85e90106035c1cd80ed0541010e0008083007606c407e82ad01ae14e402e806100e626ec6034001807600042f4808301ae186c0bc81cb1a161c1a01dc1030b8e010c00080d7007612f402f806304ca14640e581d280c7171c021803b097a424c02fce1d0dad010e02184190a22000406b805f05063c2c151405f81ae39e422882648087020c06b8539029500ee70e86c48003027401d8001022e171c37080d70a7212f411e882f0e0500ee00086450b8e020c07e82ad01ae027405a823d0cd61bfc12287008003091c06b821d022e17a4041805d00c200040a68fb300760c141818585129e0a4c1b78097181500ee08b85e90002053411380a30af608842798417048e0f4c72f83b5168a010a000c117082e020c12385e900020c140f78d8900760d8c021c64500be018c021403b882e17a41828d890c8a017c03188530076397c021c1c7097a0ffc37440018bd2045c134841701061444000801b00320ecc795836108aa0bc416e84d106f2122c6d54001822e035c20b82470c8a197c04184a900be018c02e818509e213cc10280430366343404c8bab22b20a4c16f80970d02026c000821f08d22ffc5f1874d095e09bc2008c0309922ff204dc4170106010c0d9915900be018c15b836f182e087c63040998106010c0d9801d016e01d404181b3003a026428880fd055a035c29c805f00ba17645f484af096226ec5f783e101360994120800704f22f92021c20509e2020c0c682cb0592277404c82b9003a395c02182928597020c02f806300c2319425b809905710b26041836f03de0a4c021801d016e01d2149c2c901ad063610284f1082e035c5d5818d05260dbc8ac8043059309cc38b429380c60184658821f1865063602e806117f6087c000404381ae025c0418017063a115c0c6849502f6099425f8042830b045c3448d130bd2020c11180a317560a4c28283b51a1a12540d984bf030a020c07e80d704e61c5c7ed91330edd0a4e1498116856f0dbc16480d700c63b5415b8097194d0b2602f806318d23b546464293882e17a411180a307a60bdc14942b781fa0ab406b853913750a4e8c680d684d314241018223014615ec5e59044848f03f434a86090bd2020c0d8831b048e020c07e814d0442080c16841c780be018c1ff874c822f171c0418103022e15240e3873721e6387436741c7822e040c34a86090e6a0b2c32285e900be018c149814d1fd2088208bc1030c8a171c04180d700be018c02e80610b4609a40e3874d013a045c37781b104e61b4c04b807318150a4e04180d701fa136413942698206018c02f86450b46171c02e90f3038e0b2437786d2838f152404141038206071c031805f0c8a168c04184490b8e035c29c846b128e387414941c78106040c22485c701ae14e42358e1d128e1b3a081c1c70206071c25e826900c6017c32285a30dd2171c041805d0dde0f0c36241c78c8a017c03187370b4600d43a64103897a1b9a041c1030972020a081c1030107017c041877901fa035c156802502f21a2c3228063006a3d4c3af410381ae056408186730d1a1502081c0d701fa0ab401280830206099402f8063038e13a427784f103961a2c2f48645056e3c5c0a683ff044200d4164c09d0e010ade02f8063056e1dba0e3c0d701fa0ab40128083020609940318061095612fc0e3876f05921a2c0bc42c980be018c32282b7806a1d34722875a838f035c07e82ad0ad1040e06b806300c214647d581cb0ede1a2c25d85c70de643cc70e86de8107035c07e82ad004a0aa415b826502061a2c33880d701fa0ab4012853302b215b488384bf038e020c3af41c780c601840e342b781ae03f41568b7500490a8e6c1876e84bb127c39f40fd84ba03f2150c7171f661c0a12ecf1d01ad09567e68110838f110c255411780be018c37e85a30e01040e06b81590a8103f602f80350e46035c3928e1b0e41035e07e80d70d5e027437b81c704ba040c2e48d4d1d4e40a4384410381fa035c357809d0dee01740e380ab00be040a07ec11704aa03f4134c09d0dc103f612a81170d56095408b81c704ba017c02e80ab01fa17246a68ea720521b8a12ac09d038e097412a802d1c3a40a42e486ad1a9a12ec25e8fb30d82469435f4255813a097412a826902ae08f42b885cd0b961974303912084d3071c02f805d01561e8407e4267897a00da0e3c255038e1b24814825c838f095404e86c704ce1b3c08b86c500be018c0e381c11f66))) (q (q (ReplayFast.packedGroup 6 0x7d627f85011e0e157c727419d8a5602740ce81f513a207e410082be83eb027429588e1033b14ac04e84ff1f06274480584ff1c4d062e51f8b2d109a3e720afc327031501ae20b8bab060607d2026c6d907cd00ee026803b026604b47d3806b221206d4225830708a501863a28060807700ec0af819d1c0200ec0af819d043a11c20afc2070ae2406c2a2403b82be440c2b884e706d20fa47d3809d00d60c24686841700763c9a0afc5710cfe087c832846b00d60fa40af85a6843f15c4273834f043b0c0c1f4416982ba16440358fdf03fa05a468482ec842f43f403583ee842b15b48d685628423439c22c41af87262e820b6c16d12c502e610881af163e02e487988a9042a2b7410b8df30ae205da10bc1af163e40cc05c4215835e2c7c71881af163e05a405c41af842e02e410a821d02ee04ec34a8609043e06bc534421da052085610a8b2b04e605dc2b5850d043e29a404e89af017221b445491d90439085658b8a17044a085410b4225843e31645344215843e29a414a840f21ea2c3205cc933044a24cc05c880b126602744d7821f14d240a458b8215142d02e60bb80b90421087e1208933043e089625e8b1e843f0914454823d013a26bc10f8ec509fe4004235846d15ba0b7c0a68224848b087c2b98289048a1d0c58f42459a8209063ae821e847b02744d7821f040a34c450b421f9e3a05da10ecadd043a2cac25e84b912664714593421d8162369450b84bd049224cc30182b105221c6410b4215840a085411082231f6e428c0a680a3163e2eac56e42158bde17c42f486590d2a180c68782b11d7605dc1488b2b22563fca05cc539043a20bc10e83030172085450b85e11bca3c7a10ac21d082e0c0c0db813b0d162c5c2f484bb1b122c9c2248e0f161a08540e98b2a843b2b7482f880a82e3151c0b841d78506094a0c4c1d714b2062410e8a5f04e614cc1ef8f76843b08740c441d78312075c10e8a5e83af15b4819808703ae00920c4c21f14b6298411e8a5f04822c841228449006a11ac0c4849f05f2290a0c4ca55089200cc6e9818904290916821824180662984120823d14be087c5308d9f0b160a4425f8f371ef108f610f8a5b14c2147c0198245047a07ac78a8bb2847b027481489e3047a05344bb88ff02a612ec52c8e2314b90916530803304831094529423d80662984529857112ee2e041b5421f813a25dc10f8a5d02aa297c5dc88ff097a296478b814d030e09ac4f1421fa08212e4825421d843a081c52c421da2ca3dda0f7c1ef03a6081e02683e883df021c0eb802502ee07bc47c84bb147d07be04381d7004a081c0f782df08e211ac0a6843d043a3ecc2f3821f208e0e9401a8940843f0b7c238814d1f66179c235843d040e12ec04381d7004a411c1d28035168d087604e9036840f074c04381d7004a38a20f7c08703f2081474f80cd03a6021c0eb802503dd07e604e808703ae009481b41ef909a12ec42141e7825a09ea0ebc56d200a0fac0e9c087013a196c07041cb813a269a000c0010af9071e00081e68383000413841bd800209b20c6c0011b61061600085e2830300047734179800236d203ec00100f9003e000800e829700042bc4149800215fa0a1c0011b79045e00085768207424c1818f850cb6081c1f740d78746109474940bba2ca42ac2958ec51fde02ea060c12b025a3fca05dc52b0ad612e48b280c0813701b404d80bb11161a14036809b0176222c06b8d9a80e335f403840d78a563b1429583e50ada027406084b914e626e45998815053e2b9a060c09d01ae17f205dc56d0176030455c8a4722ca2adc7e88103097624446fe8e310606075a081cab1013a2634295856d152e0a7c01440c18e820304026903881fb12ec5a340d7966a29dc574829f102d030617782ab1b8d02ee05d80d70ada077c0de8d6a81773d2455c409b813603f405d809d131a040c71888850181040e04e898d029a040c12f89f682070fb42f040fd8136367404d8e5d013602ec06b84db057d035e1528dc705dd02ee827888a811f023c57340b5924212f4573409b813a02d4140809b21e615b405d8dfd131a03064438df3152d026e05a888b0d0a026c01240b5816a222c3428313004902d628790ad016a02ee3a080ba816b02744c68911148e221c85a8df3156a2a5c28c830301723f1c25d81f31fc62ada04dc28104260aa487384c2813322cc6f98ae8811f37cc4584079897a26e2036c09d138201e4513806d1696026455d83e51626206c8cb8aec80f301b45a580791a6229ea03cc001013a27040368b4b0466026455d875507ca206c5768b390106180c32a82b50562023c21d843503ca0e1c14c406d80f201b44a1809b097a2d0204dc09b116e02d4055881a816b02d406082270be21a545e2853c8183026455d82f9017102d604c81f91575026e04d8b4100da250c29c84bb188a2d2204dc06d097a250a036c06d1682026c57690f31be622da04dc06d1682026455d8b131a221a2c2e390f3116e01dc63981810136289c0728f5114f501b629c809915763c7453d806d15da0bdc1cf881b1e0a026a04cc0991e05026e45b80ab18e613b451380970a821ca434a814d0382050c4a1409990362c4c04c8aed013a27048149197144d02662b88b13103602744e09029144e3a042eb88b6810702bc12d406d96960eec29c8083013a) (ReplayFast.packedGroup 6 0x94046809b04ba14f434a86090d26196404e80e302b60512071c233004a026c267808d04ba445478f80a3000a08542ca83690a023c9a04dc23301da3fc44648d0f0d1617a4084809a811b3fc411980ed011a038c4a9851d013a274c87f826a81c708cc7f8802501c62ee4073409b813a274a046c0e3046600947f880e71b860d64119916101da3494194808d1172229c688868b0c8a341c1b1809a811b349488a809d0a3a051c4d6820521f202320a3d115013a12b40ab8c730119039e11980ed16c6039c2678359163e0aac2b3842f16763a2c5a640e3846603b428e853d0d1617a4071814711863a9c4134147846600940a3853107bd051e119851d01da14f434585e91fe22324084cea71059038e1198ff1013a03b44e989cd004a07d40ab4089947242d439f849f146501f607180830b6d010e286851107d500e60568738806f1084021402982ce00e40448f470052022401c807d006e05548e4405f884205ca014c05f0052022401c803b02aa47aa014c089007200a401d815523d100a60448029007200ec0aa8ac68053022401c80290b2200dc08484b902aa2b02084c039006e12e42b88155153e04242fe85a523ca2ada084c1091972223a084c961007100a601c850d0b2200dc01484190ae238b2014c0390972055404e85fd111e2c3c0144089811227ec0a38a4b00fa00dc02f809d132612f448b8089159e00e425c8acd0cc604220a3c07d006e02244fd814701122a741168993007205a444684bd0162245c0d2886f156905a60448a9d045a264c10280390ae614346a38ab51d4600a20a3c22d007215cc0c880290bae02244c989fb1d022232044c089028e1d7401c414782ce07240a38089007200ec5d98037097e12e44fe81691499072602f814715a601f40e44167a05200e20a3c0390ae202240f581fd007214340a38e2c821300e48148bb303fa059c2a781d103b634243ac810883a340a40fe81eb03a20db425b8457031e2ea20b3c1fd03d6059c7324173874a3a4a044c039007600dc02f891d006e022401c8267123215c4814910911d605a425f84e11e7a07cc4898c2f122105a614a8c191d0d022601c8f6311fa099c03ec03b0071017e01c803b111500e602f808900fa00e4119809d02d212ec0b988d682d305cc2fe40398072017c4d1408980fa085c01b407d80be00e422d89a3111604ec349865909722b045698e5b0321017e02f8039040e017c13381c7046201f401c851702761a4c32c86891a26025c44580890dca244c47e8fc7006a24440b490e8811300e409d8089046a084c140803503220dc45584235807204ec3448d130d2a025c1098bb903621c6415982911496429c1258a468113025c01a87191112368203ec05f111600e409d8231107a1a5430486930cb2025c0c8851b0e622b1415884351f8e10ec21181e5011201f2118cf1d0071087e1d284210865071e10982a702db0a0c485405f8072116c04e805f046605cc0ab808713321be409d86950c121a4c32c86891a260a6c01a8975131a43a415a8169838e10da02fc039013a116c043816d089211b402f814d04d600e47f8899880bf00e404e845b02da017c112897480bf11248ca846c807300e414d8039149e084c01a8ab9158605a4448821f042e222c01b8ad5084246bc5dc805f0a3e05da10fc91b0072027411984bd046905a60b4891b0932099a0b4c0390efe2b4410b81c8807300e410f89ff02d2222c56a8523006a2ae4102823115420e942c1862f1f9600a210fc21f02d200dc220843f15a22ee40bb4231846215d48ed821e846327fc0b4888b15aa293c10f8037006a2ae45618421213212e40a683c115a1087e8db816982d2087c8f882258892143c7808c4706e611aa10fc1691236087c561803515722b542108230843f021c8dc420784e600da0a1c3d90285080688a8afb2052281c3fd82070402226a103c033222a2bec2b5809d133e011c75385e91e9241340c44201a22a2bec2b5850d1a3a459481f41f9840202740fc9115160a031c6ed81371de9080604e85fd03f2062488a8b050ad600cc0238a0b1bb641ec6b441f9840207e404e85fd008e081c10ec46308c23dfa103c56b013a081c2fe41f9840215ac04e85fd008e07e4103c8bd10fa0a7c3c541f9813a17f405881f88403080404e85fd222a062a100c09d0bfa4454023902916b62a4446782490ada41320fcc0c7026e30b20faced1091a2e1a0cec21919f5039e0028158809b161c4d440478a6614540238f1d004a09cc07380330a7e1a4c32c804d15b607d48468ae681cf14cc02382731e3a009404e851509fe06741d2804d0a7e1a2c3188645077e133c259835907fe0fe420e8df90522039c5148e8314f9039e68389ad142a3f04058820501ce3a5a0cec5331e3a009404385331e3a00940fa809d09ee26e46f9856d1dae22c2023c0350a5623440ce853102ee14cc28a81f9009a081c10e8201006628bc5a88b37008e1a0c4a5421d91a22b8450d8b111646081482384f51d62179c317864b05be0efc05180b1115a3e3c85442018a5614c40bb81f9009a081c29982010c39081e21f844316c908060ce8205009a14ac468853102ee429431b82011dd62bac7d28b3e840307e4026888b0a5615b48b690ae809b14ac27f804c83f314ac34283e6808f28bc85090a50c8e18dc1df8047117d)) (q (ReplayFast.packedGroup 6 0x1ac544408981c2022446380fd15f602c4089809681fb044c01a8041011203f207bc0ab01ed044e044811302122da404488c7164600d402086ed16a2448c51b8521047e04760728ee10522427a044c10901122da2084cb5100ba02744e880b7118e02ac08e8a8911ce25447f78108823b077c12890ae815b02b480c8eb48227231c055882a81fb2d444638951105621fc54480ab0386041440685cd146e19741ed8e6316d1025e47389508113044c0448b5101fa04743bf82b10c0618043228d13006a025c2ad804106b2407a08ec0cd16a203f404483c300820ac430186010c8a344c2ae855b097e13ac5b6840307f1044e5a88a3701fa45e2044c295146e084c044410b806a0102084cafb013a011c2b6829f13a103f62128b2281c302744e8409f813e069c0bf80e081db0c3c0c040eb81da299c07580fd14de459415e40fd81d640a44f2809d12f215c40768a67097212f4535890102aa45b45d980bb0172299488484bf10e610fc07e85e71d4e1f5207ec5231a26411c2ab83a11c9e403a076c03b01d729b4073d115004a4632021c0430269038602182ba817b010c6f740bb8086347205bc043215902d60218e18814b010c76b409b808638b2046c0430a1500961f2802480e714a4748406f9f9e2852012c035004a023417b8417050615ec0379159013601cc06681d70256067204dc283023e40d409281d680df105c141806f01d60472046c2f7004a00d405b80bd011a243c00e8b9d00e603341b082eb057239f2046c0bd05ee105c141801b011a40d40d981dd033902361418073021606740664025806a026c21880a5004a1e3c43f89bb026e3242012c0a504e600d40208dd910fe0d640128e4d011a28a47458a14813702743b28685013502960528dd9013a044c2d880a5873e071c3bf82f7082e0de41b08b99017e0c9c765409b8222376204cc4130081023e7918148810f010c2098e3c80d7010c8594041808601ac2b8804080f30e8c0d5859280db081414a85ea80833b5c020406b80860104035806d00f2445420c82831e1501ae0208079010e01ac0128c45011e29cc7f88a20811f01ac139807880d7023c020828f00d612a41098097013a084204bc04300e6106c109828f06fa0c040f080eb054e060a047c06b09520334020406b80d601040668041011e01ac03c8c45016a025c25e809d1372417c40a409781320a4404b40998082084c0b64097810e240c03c80971bb9023e0358079012e145c0438041011e084c25e890302c205b2047c213008220bc599807916163fec044c29102d901ae020808f01120a3c0398b9d013a38fc1098211204a183c178806a811f0104147807902761a2c31885e9013a38fc10985fd04222ba43fb81ce811343cc0204087808642cc02040798082255459f80791c7e058a035c043014a01cc141841b06164114035919904220df40f04079808225546cd406b814a0834185404d85c200a2020c09d008200ec035807902ae26e405d806d009a25a489189a880f30104814806b008215c401d8079017614ac4588b33102a288483d8ea680f301ac0368079115e219c3c28205052a479c451407980da01e450f87c5142202ac04d407980da01ac58790bd22f101ae04787d7011e01344f38875013a25ec7408a62809b40a4020c08f008229c453c804d00d629cc25e890314c603b404780890e3247fc036406b811e02744bd88751be6062404384491c9a01b472b8029029a360c135868b0d12279c2f4863b0442298c0c3900f09e6363453a404d811e02744bd88751be6062453b84b900d629ca020c09d0082055c4578b3700f2013459a809d00d6360203cc09d0082055c4578b37009a040c59980ed097a1dfc49d404d9be600ca020c09d008222d44df804d00f2021c036809915d602c439c8b108133040c0264079809a01045a3821720d501360208b3f084e010459f804d097a250403c8fef00d901e604e89bf116a01e45128b0f103101e61098857162101365758163116a02744df80b1009a28947ce8b10809b1c64148855880830104026808f011201b4076813b0d2a1824349865905620a4438c8e5b12590136020844920020104026808700da360c349865900f237cc56b843480f3021c03684490db200a46c18693112e19044514041809a027403c821704aa01ac04c804120e101ae10b80e0808302746f984bb12420c0c0b285a7008201aa03cc08f011201b40ac8079097237c45c34079811e009409d86930cb2400a026c09d009a17f407384b9042e26e2026c09d009a03b44b480871fe201b2026c09d012e029c0368ddd05221c6403c844908d6400416f804d133503b6047808d01da2882073d06f0bf901e603c88dc81c7020c32a408f8536039c0718f6301fa023c45a8a25167e2bac10284bd128204242ba916d005104261708e14811f03f407380e301da023a07ecf1d01ce3d8c59f80fd01ff0a1c2ba8dfc81fb3d8c0b140e79e3a3d8c0ae80e70ee60c1c89c8225003234d414e40e782ba250404380fc81c702747b189bf01da26e40ae88dd097608942fe409b884a14847408e5b213e195414885c70bd203fc082822301ca3a3c1018edf11e102261ed8553011a03b4012808901da00d451090b50d0a2854519802906223754514408d811a08cc076809d12fe081443c851d21f21f6a046c51d0466) (ReplayFast.packedGroup 6 0x59606a830306d202248ad810a82bb141486c40d5869e0354181815c81ab0d3c06a40f7884a0a540ba40d58ae200ec00280d504660e5c04e835101ee05940bf8181101220b417f80530fb6207410284250926426477d817b1de50606002818112fe274c0ab89ad052a391c05380d119fa1a8a0c0c527000a08140c080eb164a0a546b88479127d060600280d1030232d42eb88c88303060453e8b0f0bae22e20c0c0d1040a3a0489382950bae21e20bfc0b916c62d344e68827150a109410280d11909059608280b9000a059441889d91d02175c466416582ca29fc0ab881f161e034445d859904861a3a0b2c4250bae10e432a86530bd2344c7af87dd02ca3a9c43d40d5a05203541a880f784c20a3206ac0d502fe15c401d8005072e02740c0896d13d628e450a87c90a3e109421c86550ca6175c2e385e91a2621ac24b80f7044641b42ad88f504062a0451a418181aa0d3c082417f807628a41cf810481ab40a45158005147a15c405c8425072e3d8c4f684390ca619746898609175a035415a4165813a26020afc7c9020a1f2a0aec177020a02220adc10319e105660e8815b083e057204fc099010e027a0a1c3290731015e194805682830ca418b4029867e00a209dc341005104761a18028821f0cc40144103866600a2028c051005103fe19e802881eb0cd401440ed866e00a206fc32d0051030619d8028814f0c4401440418812010204fc40b0081025e2068040810f0d8c020408181ea010203dc365008101d61af804080e30edc0204065882a010202ac411008101261c88142808f00ec081403f84022bf2000c0490001006e00d80ff027612f40448225007d006e0028159007e011c09d84bd0112055c00d8bd70082055c01f8449200238140d582df213610d2023c1c3007e00140ac8157003645e40db81630e3100fe01b84bb016e04ea01ac087007e00d401b403f897612e409d90f3011100d60438035011212f471f813a806b3114043401b884a073a00ac0b10e71004e2b883510026068c2a2850106aa36e4793401386a240a42b8800506aa36e4014832500b63b7474286771cbe2f2c28085451d8a066c42984e10eb202942188137037630f402a8097002602046388c7b062203b2009c1370862025c651400d821e00a2002c00d0ada0014614400d800a165400680470a560502006c0050b2a15b4006850709ce004c0d1819f1b0e11b40a24013800a1654066800d043642d4009803f00ea1dcc00a815e802700142ca800d0ada08640da801b030e10bc166400d800a165400681b500360aac0f3400d8036004c0028595019a01d401a82cd0556003200dc56d05561592006c01b002604b482d40058ada001429980a7052d001600290b50ada0594006818f04320aac06f807a801b00140b2852b001a0192002c005001b0a042b68dfd023900161558005001a3f8c06680711fe603042178d510a9e0474295803b1fc602741f2809f0eca069c6db9034823b0e7c1f44071801a01c40bf800d1fc604720a0c1d30289003626d8215001a2364032c037008e074c032400d8556136c2b382150a06439c2a7812d1a6609ec02381d30a0215b476d88d9000a02740d98141137606a2002c2ab216a060426d88d9042a159c2808503008e04b413d90e70a9e068c006800506d22a8c1e9400d82ee060c00d834b001906061558fe3019a18640c08ff301820d542178d5100b60d442a7901483033f8c0c08144830f0aac6a8812d15bd06067d38ddf0ee505fe85a81ee82cb42d4684913308ae063a0b1c0b70782058c18d82091089058e0d880b681ff03fc1f881ff0aea19fa08ec065006d042e25c8036816f00dc10b80658972022201bc03700ca02dc01a80410302076c085818702fe14841d4811d07f5039e7a78040807b12f4044403781ce071c01e819102c600dc04e85fd11ce028c0b28144821700f40c88065016e45e401a81da81cf00dc4178144806f042c03280b70302062c0738145006e060403280b70316071c0c9805c81cf085c0b1809d0bfa033401e8191038e0774473408981ce022202ec0e700b905de073817683bb039c42641db81ce30720e8c0e71635073e07389b28393039c42541c781ce233a0e1c0e7130906de07389708357039c4d2419181ce2a420c5c0e71609061e0738a3e8303039c5ad417f81ce2cb20b9c0e7125105a6073894a82cf039c486416381ce256a0b0c0e712bd05760738b3082b7039c5af415981ce277a0a4c0e711f1051e07389368277039c47240b781ce2dc2043c0e710bd00f603580e7010e010443f8b05016e02742fe81a5007902de073809d0bfa21fc426403d81ce00f2043c0b7050e021a05bc29b094e039c066887f03162c12032c0e7013a17f405b8065152204ec582825f031504ee0738065152209f41174105893a00a2032c3db01ce02dc467809d0bfa04ec426806511ce256a032c0e7013a17f405b88cf02760ab40fc8089109a28fc58291130bde172c08280651ee607cc549413b9fde0514073813b12b5051607390ae8277039c05b88cf013a17f40db88e703a62132077c0ef008104d61d8804081e303c4020411f8e820f9a089ce5f0081042618d8fc481fb101c02040e19e6a010204bc041127210848604089806a02744e88089151204245b4804116a2025c463887f15f602c46b740978112)))) (q (q (q (ReplayFast.packedGroup 6 0x29c0c3c325189905fe102829521323bec3f38492812328a47ce8b1480373644048829502fe006c12b812082c70d44250415b883e10a40b1411582c2227200dc15b0229004e009801a82ab055400d40cb8196006a0c1c15b05fd06066c3801a82ff056c0fb417b97e2006a0bbcbb3003505d6884801a82e7420400d416f9362006a0b6cd3d00350506296801a827f056c53f413782b62a1a099c15b13dd03ae0ad80ea8243056c0c4410d82b61c9a084c15b10a103e60ad8a7c81eb056c09b40f182b61f6a070c15b0fb103560ad87de819f056c3f140cd82b625fa064c15b130d02ee0ad87dc8127056c4f6408982b623a203fc15b13d501ee0ad88d480d7056c483406982b61e5202cc15b1209015e0ad89f08083056c545403b82b62a3a017c46301a900ae59284211629009e00d84bd0ae2247c04c809a8043006c01085710076281c25e80bb11d9008e0b0889a80430584432401f82c21e0a004c28301e201ea001c01b02b6002404e8d3d003e000c02c8c8f026e048409380ef00ca0384064824f0081000e00d90290036056c0048d3d003e0f9404e800302660084003c065050603c409381ac8007006c004800706ae339c69e801f174a000c04e8cef005603bc13180d9186a313c01183d9050a015a003c01b001234f400f8ba500060d1c672802700ae1634305805b0a8a1404281852d000e33b4163802f19de0e341ad402f803634f4017854f21cd016e2b8801a80130fa400d800900b6044c00f8927191d016e024832519ce17b403540499dfe006a00fc00300c603d2004c00907d20f4469291fa8013339c6dc806a8007000c5d28009003e3494044401f82b6323c004801f00062ef41f48137024e0332004c0090057056c010c137191d00260048c4f003f048c647400981f2000c5d280cf177a323c0868c1100fe00846f181088007323c0ad8137024603e40908127189e31ac67780031dba17b41a68ce519ce0b141ec8391039a0502001cc110006007c015805b06a63392001c15b18220494670813701f2002400181950332336409f81e500d100260918c4f024a338411b81ed024231ac049812719de17b46728009196e067c7428c0d069a01246734009846e06f416182c50012339a0b4ce650035058e00d8163013a055c659801b104a2c7401d8b530ae212f4068894d196a090c4604163803600ec5a98033009a02740ab902914620814412803302ae046474f416182c205640b1815b006606248918e5b0ca6344c5d684bf003600ec5d98f0882c700140ac8a0f02c2200c74081ca82c3006c0b1816102b6006c0c4816902da2c3c01d803e82db006c01d87fa82d3006c01d861482cf096400d416182c20014571416182c212f448f4161803605840b1d029140105860ad801b03123aec3008d1302dd056e7b1801a82b340a400d4149883a108402fc06500bd051e28f8521017105160268e9e825b006c77f811f864a33a2056c039015a25ca08cc27f02ad042e881801a821301fc7dc4107802e2254115408980d6022467440ff81e2446a07ec0ff03e101f6057807c81ab11847bd400b88e6002c00383471b560d3466f8cdb035e338205fc81f1062109405c406380c642dc41240638852018a044c0ff19cd021e06f80c11745018e2108806808f07ac00d403d8076006e01e8047003500f60318005010e02fc04480d5007a05840b48e5b1dd22fb2043c01b00c604d420b8145010e00740968096817f02fc0318145000a022425e801b004a051c0b080fd014e148432981771a26456c2ad8159010d03f60a381611cb605a206ac4bd028d02fe06a8063003600940028089097a059c0a38161052a029c0a48177017e051207ac98b19dd035643f801a806f105c09a8087005e0076043813501f9006e0028037011212f40318173028e05840b48089097a007400d4037803a001408f80370976018c0b9814702d2058400dc1c9002a006a066c3cb020e035407e4071817210a4215406b80d603d40878ba480d7056c5d3406380c6022408581630362388410d81090781017e078804080bb08142918d70803b02dc0ea803d003900d60788274803b01ac00e8397016e03341058034803b02dc002816902c20074210816700ba05247af86a50cb210da02ec0b7000a05a40b0801d042601740bb851f02da0a4477e405d816e02fc066403580d602dc0668c45011201c405b8005019a31140448035003a04640ba816702c2108402e81490a460a54102909908ba017a02ec005016e058402e80cd003a0a0c10980bf04ea05dc14890a70d421a9431886450cb2087a0bac0b7019a311401e4119816e046202ec035016e03340728c45011201c402e8119897a05ca02ec0b7000a03346228089003a12f40b08e950c8e18cc83f805c80e312f40b4401d81e2007201ac09d01f200d200ec065016e03340388283033a05d408c89db003a04cc077417580ca0a0c093812500f74494020407180e201ec04b40d581aa33b205bc41b008702942b88163008602da00dc09d0035059602691be8207040c6508ca901ea2e3a081c1650206043c5c84165971a03fc652413f982233640df8cb681ab33bc1fa8c6a81430c1405080d502ca14b41a2907d05e203cc00e40a182ca03542968155068a0f341e8857107920c14178907d003a086c04d80a1036a04fa07ec05501f9) (ReplayFast.packedGroup 6 0x147c239800f0aaa08dc01c85fb0c7a0f8c075403980920c9462a813119fd003e005800f0d4208142fa80eb1b923594070400f8016003c25f80390b121a9c0758dc902ee016201cc001001600a423f84790982147c102823b087e17ec2f48d69014600e402580430241012e07583a91aca044c03b8e0d0095010e1d180ea80730f5c075400b800210fc102851f052a010c72c91790562180c2fd83d7001500a601480010072041421f82050982147c23980eb014e12143348589047201cc2aa8325009733fc0ba80d4809303ac1d1804880730004007843f040a147c25f803900930094090403981d60e8c2fd85f500e605dc034400f897a00062608473097e000401e813700b6138400c800f08f211fc0b78175004e33fc2aa8171024a32b2013ce690b820c82007c03d000212fc078805b09c2006400d851f001e009c2aa8cd3024e31f2013c1d9199e028c09781251f59003e01e8001097e009c078805b09c2006400d8049098a131c23a800f02a2053c0b780eb040a147c2398073064a17d403085fb00a20eac1d6818c801f081411085e70be601cc0754001807a0a540138205098a131c28f805d009611f40be847908fe014c72c80391a9a187c3328fb31ad205440358efb055e180c2e3800f07ae02540e080d302f200042e185af074e0ebc07485ab0166019c080400f852a0abc3038efb07ae10747d98151012a0e846b48b0f2146036c453814900be0ebc0c6814b001e071404586290c260b9c0a1813a80d7009c01c8d4d1d3100e614a803880a70a54029405d852a081469d80538bea17dc2f486052075009e25f8027007a05dc0354049807a0432013c4bf004e081425f803d052a05dc3cf804580863592013c03d02ee24c2005c20501d60a5428f800b08f235c2005c0eb0a3e0a5425e843f040a12fc014847f0086396400582af0c0618142f485fb0c3e088c1d0802700b6028c0758b0f015e036c0bb891f107e106426f84a3072e0472005c4c501d6147c14a84bd098e00a402580431cb245e408b8085040a0ac430185e9044610fc2fd806d030a181430f847f1aee002a021c5f7007318141584029852a0172013c03d00b6154c075809d02ee014c404879b02a613840f98c128007066c001401b8346000a00cc1970005005e0d080028023000c0b384bd002223cc0018167097a0044044805b002e12fc26f84e1072e07cc6bb85551e41005e00184bd02ce00443c9808908b60274469805b014a20ec055801703e60ad430186010bd2344c1138bad00dd005e001805b097a059c00884e7072e093447740118006059c25c8177008e12fc1cb8229145a093450c400b872a0f5c233802900160e940128032801710b40578025004d000e0ac803900060364091914d026200940248005013a002c008807101de1e2460f40118006048c0988c908017000c06c80170092063c00c8327002204bc002804509aa075c0028039000604bc06c80170092063c0058123229a009404e801b183d00e6024803d0006027433b80d9020e07f409e4003807a000a01ac05b0779005603280428007000c01a8553009202741f48015017e0244075812101a201e46a9842500720f7462881090522262c003407982ae04fc07c843f00f1024605f809d000600d40768157006604641028b0f232e024474f88a5097a0b7c833892e81db00d405f82950092051c00180f7213e1084076802715b503b604e80f7051626b425e88db03fa042a05fc003006a027405f8a0714522854844896c817f06042818003006a027405f815712ca259c01c8e6f109e0a44072d11b01fe039442340bf806a027400180bf0066284c0f484b9029a46141e08a2c817f016c05f84bd22da23ba05fd089004100560018049006a027401680bf0f861f243e387c1002a12f43be80b70f2502fe04e802d07d2051c10280bf01da02ec087c43f00b603ac0708121074617ec1b540ed80b60274016817f097a039c212916d0f39039e02d916d0f3502fe04e802d01ce2022001c09d000600b401a80bf10121f24073c0f1103a10940bf40bf813a000c0168025006a154c02480e702be041405d80bf02fd039e64980ad807603d2001c003010f03d402bc05b0bad000e012804900ae0c9400183511916322406f8c928007012401283250006322c012810f1925015e04e802517122f746448057000603b46494057813a00945c48bdd191201246d58087192500d6002803500ae0124073812d014e02b451c8105023d04b601a805700b60fa45928105097a314c6499055048603d2073c811006a015c053882d020a04b2056c0a701a2061a01ac09d004a05b401a8157005a013e4da89a7015a00ec4304035804a02740b6803510061f3c4088f9d1b2200ee1418172806b00ec012809d02da00d450e8ae3040a02bc75181811cea140c03e829101fe013c07a84ca806b00ec012816d006a28e450781e92046020c0a681530406180c25c88fb09ae290201ac02502da015c10280d11d02465c4508033007e12f421f892b030230fc0b5828f0a06049401a40578092027402b8025017205b45818a3d1062465c4ec4057800a015c024883080af01240028a3d017202744ec80d11d020fa461f88cd024e31440ad80e6807703ac01d8005019d00ee01d800500ad00ee0248005013a034401d80c9008210fc03c8121004a)) (q (ReplayFast.packedGroup 5 0xac0008021003a002401580010042013425e843f0a4e1e6c00e82051d620e94006c281013205a2004c0af040a0512003c003004e0482000c003005610fc0108005003a001c004802d0242200c0068001179a003c0a983a9002a1e62016c0030a4e0814002802d021e033a016c009074610fc00783a3000a016c341916d0f49003e00090bb15f10026002881101d600045e6815301cd001e001802b0042007400480af232e428c0d285ef0c6e003c14880071a06031c07a84611859003e7d780ea8013000c00e8021040a0014090802715c6006c022801d05220024007402b80060084002803d02b200740168037232e00aa01bcb25004e03aa016c82d01e2060c000893c80570484013803e8053000c0028159007a28e450387c9142a422451440218006056401e802100fe007450387c900b6020c3018655056a07cc2738397087628a2010c00302b20084002805b02b200a48b684bd002223ea014c01d097a0134082843f000a00ac68180290c6a0534330402b800a056400887ce8053056425c801111f60f045204027800224fa00fc3c50b7a18c407e401d807a000c0ac802d000a055c027801d02ae056400f80c5135a0a5425e88db004b46c4023401f803a00b40ab815901ee25b44a284bd097e05dc469401d803a01ec01e84bd019900760ab801d000a05dc06484bf049a03aa00ec397008d006e001816111410026001811901f6001e00180070011005e10980e48013019400440138272023a007cd690bde16ec06880dc801b007c001c00d00ae003c0a08025013a000c065876517963c9c05a904501e602341608d4a801b00946dc8025013a0f3c02b81fb07a20032007c025001e00740018db906a23c9a007c025064a005c00780051316021c094801302060284655802900c5005e0128325001e00144c58025010e004c0818369014232ac65383f518bd004e012800d810e0032007c00300aa020404b8005006e01d4088400380b6000c2eb80f480070f1c012809d0792000c02b81fb0019000e02d801b09ce140402d80250006057428480bd0a0a0f2400b846f00363b7409a800513160f1c1e5809d0bae026c0bd900702c6004c26a84af0172009c007802b020a06e4616883f0156236a014c3d1020602847d64027994632ac06f8c9c803b016c00d84e68033058444f400f87d2018c00e400b81c610d2000c00b097e05dc01e8159000223dc25f805b08e605d42708027003233442aa8171024a32b423c847718ed000604e84bf02de000426085fd00b611cc25f817509c2009c00c8cd10aaa05c409581570842027a005c4bf02dd0006005802908fe11e4000843f040a) (ReplayFast.packedGroup 4 0xf440f81551f2501066d28010807700f404e8008804b0274000400d813a00f401d800c804305540048021006601040128295002100860048159004224fc25f81770089000e00181188093000c10740478006046a019c00300650116001903e8087016c8a04041800640f201fc05b09c100e60018ada806f000c090402d80060452015c0030ff9009e00187fa8047000c50440218006281a00fc0031605006e0018b068033000c01f400d8006003400c88b9015a00740118ecd0f0e031c03e8c2d0182007a006c15900060064011801d016200040048005001a444c0d285e90132180c0b4801b02aa36945b1401b85023aec82b400d803a02c40028001146628a451c815511ee35bc0064019803203d40018001022a00743c480c7005e30b200cc00302aa006c25c801880370554056801d009a006c25c821d000622f43ff801f0f15006e25c801a801f000c007401b800600743ff800f818e30b2004c00300120484000801d0036056405d800f0125006e00e800302aa04840ac84b901aa04cc007d19701d50026004800500810026078800302420074041805b01f20dac0754007800a2c92000c01d00420814015800100120594001843f040a001400384bd1006006c495801502d600ca004c0210012000c090800500b6009c052801a8013))) (q (q (ReplayFast.packedGroup 3 0x4c01c4003804a007c00880b9002e002c04e803d027e2d3400e80030081002e212809d0016007200bc037005a00cc07b8e6f00460a4400b4011807a009400f881f0176209c01580110185007e012809d003a001400f8031009202e41d183bf0c7217c46b48159147900c60188005016e2562018c03d000a2d8a009c425086a3c8432981f31a26432c01f4001807a056401d809d003a00040028045104e207440481830f9220b435e81550746148421280350eea081441484931df63a4c84c80310152078c2228012808b001402280111062055490040118022003410282950a4612f40738425006a035c22f9098808b) (ReplayFast.packedGroup 2 0x2bc01784b9097a003c4a4839f008d00160018155000a004c008800902b22902009c007000605540028b2e8023027400e800302aa00140048835232e006a004c4b9000f027401e8005003a00240088b53003220b400380430b25004601e80110002009a008c03d00120074008828b0051004601e80090066)) (q (ReplayFast.packedGroup 1 0xc04e80050042002404e8005003a001c0018155015a000400580af097a00bc25c8d6f001e005449a4009801a027400e80070006055405680330002) (ReplayFast.packedGroup 0 0x7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25802 : (runProg 6 (evenMask 217) (s25802,get4 s25802 0) p25802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h102 h107 h108 h112 h116 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25802 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4866 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5464 u107 107),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2321 u61 61),(R Z6957 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3614⟩,⟨⟨(R u7 Z337 7),Z4990,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5634 u112 112),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2634,(R Z7431 u16 16),Z2634,Z2634⟩,Z3835⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5238 u107 107),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1754,Z5781,Z1754,Z1754⟩,⟨(R u121 Z2956 121),Z7831,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4283⟩,⟨⟨(R Z940 u20 20),Z5347,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6719,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,Z3326,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4885 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5482,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z7073 u16 16),Z2404,Z2404⟩,Z3661⟩,⟨⟨Z436,Z5020,Z436,Z436⟩,⟨(R u79 Z1585 79),Z5670,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2680,(R Z7469 u16 16),Z2680,Z2680⟩,Z3882⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5269,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5803 u107 107),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3030 57),(R Z4435 u107 107)⟩,⟨⟨(R u84 Z1010 84),Z5377,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2083,(R Z6839 u28 28),Z2083,Z2083⟩,Z3384,(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4929,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1376,Z5505,Z1376,Z1376⟩,⟨(R u57 Z2512 57),(R Z7195 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722⟩,⟨⟨Z486,(R Z5041 u112 112),Z486,Z486⟩,⟨Z1658,(R Z5689 u112 112),Z1658,Z1658⟩,⟨Z2836,(R Z7590 u28 28),Z2836,Z2836⟩,(R Z4035 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u44 44),Z5827,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4603 u107 107)⟩,⟨⟨(R u54 Z1089 54),Z5396,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6888,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3443,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4951,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1438 84),Z5616,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u54 Z2572 54),Z7314,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3780⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z5202,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1726,(R Z5759 u107 107),Z1726,Z1726⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7736 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4191⟩,⟨⟨Z897,Z5314,Z897,Z897⟩,⟨(R u102 Z1903 102),Z5855,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z3258 u125 125),(R Z4667 u112 112)⟩,⟨⟨(R Z1128 u118 118),Z5431,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2214 u44 44),(R Z6917 u16 16),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3546,(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4870 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1245 57),Z5468,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2344 u125 125),Z6979,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3619⟩,⟨⟨(R u7 Z344 7),(R Z4995 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),Z5641,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2652,(R (R Z7445 u16 16) u28 28),Z2652,Z2652⟩,Z3858⟩,⟨⟨Z680,Z5242,Z680,Z680⟩,⟨Z1758,Z5788,Z1758,Z1758⟩,(R u121 Z2963 121),Z4319⟩,⟨⟨(R u84 Z947 84),Z5353,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),(R (R Z6783 u16 16) u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3339,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4890 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1328,(R Z5488 u112 112),Z1328,Z1328⟩,⟨Z2413,(R Z7077 u16 16),Z2413,Z2413⟩,Z3690⟩,⟨⟨Z450,(R Z5024 u107 107),Z450,Z450⟩,⟨(R u93 Z1592 93),(R Z5675 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2719,(R (R Z7481 u16 16) u116 116),Z2719,Z2719⟩,(R Z3975 u76 76)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5275,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1818,(R Z5809 u107 107),Z1818,Z1818⟩,(R u57 Z3034 57),Z4451⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5382 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u57 Z2095 57),Z6856,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3397,(R Z4786 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4933,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1390,Z5592,Z1390,Z1390⟩,⟨(R u121 Z2538 121),(R Z7217 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3738⟩,⟨⟨(R Z490 u76 76),Z5046,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1672 1),Z5696,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2849 u56 56),(R (R Z7595 u28 28) u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4063⟩,⟨⟨(R u65 Z856 65),(R Z5294 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1849 108),Z5834,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u126 Z3202 126),(R Z4619 u107 107)⟩,⟨⟨Z1103,(R Z5401 u112 112),Z1103,Z1103⟩,⟨(R u108 Z2164 108),Z6892,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3454,(R Z4807 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4959 u112 112),Z268,Z268⟩,⟨(R u93 Z1481 93),(R Z5620 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2584 u58 58),(R Z7356 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3792⟩,⟨⟨(R (R Z625 u15 15) u29 29),Z5209,(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R Z1738 u38 38),Z5764,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u57 Z2939 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4223⟩,⟨⟨(R u84 Z903 84),Z5319,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1951 102),Z5862,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R Z3263 u125 125),Z4679⟩,⟨⟨(R u7 Z1141 7),(R Z5436 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),(R Z6922 u28 28),(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112)⟩,Z3564,(R Z4841 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4875 u76 76) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1271 121),(R Z5473 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2380 126),(R Z6996 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3635⟩,⟨⟨(R u1 Z392 1),Z5000,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z5648,Z1553,Z1553⟩,⟨(R Z2660 u116 116),(R (R Z7450 u16 16) u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3862⟩,⟨⟨Z691,Z5250,Z691,Z691⟩,⟨Z1773,(R Z5794 u107 107),Z1773,Z1773⟩,(R u126 (R u121 Z2997 121) 126),Z4339⟩,⟨⟨(R u84 Z997 84),Z5357,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),(R (R Z6791 u16 16) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3353,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4897 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1340,(R Z5493 u112 112),Z1340,Z1340⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z7097 u28 28),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3708⟩,⟨⟨Z459,Z5030,Z459,Z459⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5680 u112 112),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2764,Z7506,Z2764,Z2764⟩,(R Z4001 u76 76)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5279 u107 107),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1824,(R Z5816 u107 107),Z1824,Z1824⟩,(R u121 Z3055 121),Z4509⟩,⟨⟨(R u93 Z1058 93),(R Z5386 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2115 121),(R Z6867 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3425,(R Z4791 u76 76)⟩⟩,⟨⟨⟨Z159,Z4939,Z159,Z159⟩,⟨Z1421,Z5597,Z1421,Z1421⟩,⟨(R u121 Z2547 121),(R Z7254 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩,⟨⟨Z503,Z5053,Z503,Z503⟩,⟨(R u65 Z1695 65),Z5703,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2856 120),Z7615,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4087 u107 107)⟩,⟨⟨Z881,Z5301,Z881,Z881⟩,⟨Z1857,(R Z5841 u112 112),Z1857,Z1857⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4635⟩,⟨⟨Z1110,Z5406,Z1110,Z1110⟩,⟨(R u108 Z2177 108),Z6896,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3491,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4981,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1490 93),(R Z5625 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7408 u16 16),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3803⟩,⟨⟨(R u93 Z635 93),Z5214,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u102 Z1743 102),(R Z5769 u112 112),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2946 57),(R (R Z7761 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4247⟩,⟨⟨Z907,Z5325,Z907,Z907⟩,⟨(R u102 Z1959 102),Z5871,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u126 (R u120 Z3301 120) 126),Z4695⟩,⟨⟨(R u7 Z1149 7),Z5442,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R Z6936 u16 16) u28 28),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,Z3570,(R Z4845 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4881 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5477 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2393 126),(R Z7069 u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645⟩,⟨⟨(R u65 Z418 65),(R Z5014 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1579 u15 15) u29 29),(R Z5665 u112 112),(R (R Z1579 u15 15) u29 29),(R (R Z1579 u15 15) u29 29)⟩,⟨(R Z2664 u116 116),(R Z7461 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3868⟩,⟨⟨Z701,Z5254,Z701,Z701⟩,⟨Z1788,(R (R Z5798 u107 107) u112 112),Z1788,Z1788⟩,(R u57 Z3020 57),Z4349⟩,⟨⟨(R u84 Z1002 84),Z5362,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2051 u38 38) u56 56),Z6811,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,Z3373,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4921,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1363 u28 28),Z5498,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z7178 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3715⟩,⟨⟨Z476,(R Z5036 u112 112),Z476,Z476⟩,⟨Z1649,Z5685,Z1649,Z1649⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7568 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5284 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z5822 u112 112),Z1831,Z1831⟩,Z3071,Z4575⟩,⟨⟨Z1077,Z5391,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6884,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3434,(R Z4795 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4946,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1429 84),Z5611,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2556,(R Z7299 u16 16),Z2556,Z2556⟩,Z3762⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5198,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R (R Z5754 u107 107) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2913 120),(R Z7692 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4103⟩,⟨⟨(R u84 Z891 84),Z5306,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R Z5846 u112 112),Z1871,Z1871⟩,(R (R Z3233 u61 61) u64 64),(R Z4649 u112 112)⟩,⟨⟨(R Z1124 u118 118),Z5411,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2207,(R Z6902 u16 16),Z2207,Z2207⟩,Z3505,(R (R Z4831 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4985,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5630,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2620,(R Z7418 u16 16),Z2620,Z2620⟩,Z3824⟩,⟨⟨Z652,Z5220,Z652,Z652⟩,⟨(R u102 Z1750 102),Z5775,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2951 121),(R Z7801 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4265⟩,⟨⟨Z915,(R Z5343 u107 107),Z915,Z915⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6410 u28 28),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,Z3319,Z4719⟩,⟨⟨(R (R Z1205 u20 20) u56 56),Z5448,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6943 u16 16),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3579,(R (R Z4861 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4867 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1235,Z5465,Z1235,Z1235⟩,⟨Z2332,Z6958,Z2332,Z2332⟩,Z3615⟩,⟨⟨(R u7 Z338 7),Z4992,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5636 u112 112),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2635,(R Z7436 u16 16),Z2635,Z2635⟩,Z3837⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5239,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u102 Z1755 102),Z5782,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2957 121),(R Z7852 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4291⟩,⟨⟨(R Z941 u20 20),Z5348,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1981 7),Z6720,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3327,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4887 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5484,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2406,(R Z7074 u16 16),Z2406,Z2406⟩,Z3663⟩,⟨⟨Z440,(R Z5021 u107 107),Z440,Z440⟩,⟨Z1586,(R Z5672 u107 107),Z1586,Z1586⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7471 u16 16),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3883⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5270 u112 112),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5805 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z3031 57),Z4439⟩,⟨⟨(R u84 Z1013 84),Z5378,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2086 57),(R Z6841 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3385,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4930 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1377,Z5588,Z1377,Z1377⟩,⟨(R u57 Z2518 57),(R (R Z7200 u16 16) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R Z487 u76 76),Z5042,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1659,(R Z5691 u112 112),Z1659,Z1659⟩,⟨Z2837,(R Z7591 u28 28),Z2837,Z2837⟩,(R Z4043 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5291,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1843 u44 44),Z5830,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u108 Z3107 108),(R Z4605 u107 107)⟩,⟨⟨(R u54 Z1092 54),(R Z5397 u112 112),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6889,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3445,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4954,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1443 u76 76),(R Z5617 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u54 Z2573 54),(R Z7322 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3784⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z5204,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1734 u38 38),(R Z5760 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7739 u28 28) u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4195⟩,⟨⟨Z899,Z5315,Z899,Z899⟩,⟨(R u102 Z1905 102),Z5856,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z3259 u125 125),(R Z4671 u112 112)⟩,⟨⟨(R u7 Z1135 7),Z5433,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2215,Z6918,Z2215,Z2215⟩,Z3550,(R Z4837 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4871 u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1265 121),Z5469,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2345 u125 125),(R Z6980 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3620⟩,⟨⟨(R Z360 u16 16),Z4996,(R Z360 u16 16),(R Z360 u16 16)⟩,⟨(R u126 Z1544 126),Z5642,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2656,(R (R Z7446 u16 16) u28 28),Z2656,Z2656⟩,Z3859⟩,⟨⟨Z683,Z5243,Z683,Z683⟩,⟨Z1762,(R Z5790 u107 107),Z1762,Z1762⟩,(R (R u121 Z2964 121) u125 125),Z4323⟩,⟨⟨(R u84 Z952 84),(R Z5354 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),(R Z6785 u16 16),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3341,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4892 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1336,(R Z5489 u112 112),Z1336,Z1336⟩,⟨Z2418,(R Z7079 u16 16),Z2418,Z2418⟩,Z3691⟩,⟨⟨Z452,(R Z5025 u107 107),Z452,Z452⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5676 u107 107),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2745 u61 61),(R (R Z7486 u16 16) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5276,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1819,(R Z5810 u107 107),Z1819,Z1819⟩,(R u121 Z3045 121),Z4463⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z5383 u107 107) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 Z2097 57),Z6858,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3413,(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1391,Z5593,Z1391,Z1391⟩,⟨(R u121 Z2541 121),Z7227,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩,⟨⟨Z491,Z5049,Z491,Z491⟩,⟨(R u65 Z1689 65),Z5697,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2850 u56 56),(R Z7596 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4071⟩,⟨⟨Z859,(R Z5296 u112 112),Z859,Z859⟩,⟨Z1851,Z5837,Z1851,Z1851⟩,(R u126 Z3203 126),(R Z4623 u112 112)⟩,⟨⟨Z1104,(R Z5402 u112 112),Z1104,Z1104⟩,⟨(R u108 Z2166 108),Z6893,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3456,(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4960,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1484 93),(R Z5621 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7357 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3793⟩,⟨⟨(R u93 (R u79 Z628 79) 93),Z5210,(R u93 (R u79 Z628 79) 93),(R u93 (R u79 Z628 79) 93)⟩,⟨(R u102 Z1739 102),Z5766,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u57 Z2940 57),(R Z7753 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4229⟩,⟨⟨(R u84 Z904 84),(R Z5320 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1952 102),Z5864,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u126 Z3291 126),Z4687⟩,⟨⟨(R u7 Z1143 7),Z5437,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),Z6925,(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112)⟩,Z3566,(R (R Z4842 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4876 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5474 u107 107) u112 112),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7038 u16 16),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3641⟩,⟨⟨(R u1 Z398 1),Z5001,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1558,Z5649,Z1558,Z1558⟩,⟨(R Z2661 u116 116),(R (R (R Z7451 u16 16) u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3863⟩,⟨⟨Z692,(R Z5251 u112 112),Z692,Z692⟩,⟨Z1779,(R Z5795 u107 107),Z1779,Z1779⟩,(R u126 (R u121 Z2998 121) 126),(R Z4343 u112 112)⟩,⟨⟨(R u84 Z998 84),Z5358,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),Z6794,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3355,(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4899 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7112,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3710⟩,⟨⟨Z462,Z5032,Z462,Z462⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5681,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7510 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4003 u76 76)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5280 u107 107),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1825,(R Z5817 u112 112),Z1825,Z1825⟩,(R u121 Z3057 121),(R Z4555 u107 107)⟩,⟨⟨(R u93 Z1067 93),(R Z5388 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2117 121),Z6868,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427,(R (R Z4792 u76 76) u112 112)⟩⟩,⟨⟨⟨Z163,Z4940,Z163,Z163⟩,⟨(R u84 Z1422 84),(R Z5608 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨(R Z515 u15 15),Z5193,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1698 65),Z5704,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2862,(R Z7630 u116 116),Z2862,Z2862⟩,Z4091⟩,⟨⟨Z882,Z5302,Z882,Z882⟩,⟨(R u108 Z1859 108),(R Z5842 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3211,Z4643⟩,⟨⟨Z1114,Z5407,Z1114,Z1114⟩,⟨Z2187,Z6898,Z2187,Z2187⟩,Z3498,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z4982 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5626,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2613,(R (R Z7409 u16 16) u116 116),Z2613,Z2613⟩,Z3805⟩,⟨⟨(R u93 (R u79 Z637 79) 93),(R Z5215 u112 112),(R u93 (R u79 Z637 79) 93),(R u93 (R u79 Z637 79) 93)⟩,⟨(R u102 Z1744 102),(R Z5770 u112 112),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2947 57),(R (R Z7768 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4251⟩,⟨⟨Z908,Z5326,Z908,Z908⟩,⟨(R u102 Z1961 102),Z6030,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u126 Z3303 126),Z4703⟩,⟨⟨Z1182,Z5444,Z1182,Z1182⟩,⟨Z2295,(R Z6938 u16 16),Z2295,Z2295⟩,Z3572,(R Z4847 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4882 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5479 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7070 u16 16),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3647⟩,⟨⟨(R u65 Z421 65),Z5015,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1580 93),Z5666,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2668,(R Z7463 u16 16),Z2668,Z2668⟩,Z3875⟩,⟨⟨Z702,Z5256,Z702,Z702⟩,⟨Z1790,(R (R Z5800 u107 107) u112 112),Z1790,Z1790⟩,(R u57 Z3021 57),Z4351⟩,⟨⟨(R u84 Z1004 84),Z5374,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2052 u38 38),(R Z6816 u116 116),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3375,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4922,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1364 u28 28),Z5501,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z7190 u16 16),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3716⟩,⟨⟨Z483,(R Z5037 u112 112),Z483,Z483⟩,⟨Z1652,Z5686,Z1652,Z1652⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7578 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z5285 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z5823,Z1834,Z1834⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4583⟩,⟨⟨Z1079,Z5392,Z1079,Z1079⟩,⟨Z2136,Z6885,Z2136,Z2136⟩,Z3437,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4947,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u84 Z1431 84),Z5612,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2560,(R Z7300 u16 16),Z2560,Z2560⟩,Z3763⟩,⟨⟨Z548,(R Z5199 u107 107),Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z5755 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2914 120),(R Z7733 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4107⟩,⟨⟨(R u84 Z892 84),Z5308,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1893 u38 38),(R Z5848 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z3234 u61 61) u64 64),(R Z4651 u112 112)⟩,⟨⟨(R Z1125 u118 118),Z5413,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2210 u44 44),Z6903,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3506,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4986,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5631,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2623,(R Z7420 u16 16),Z2623,Z2623⟩,Z3825⟩,⟨⟨Z657,Z5221,Z657,Z657⟩,⟨(R u102 Z1751 102),Z5777,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2952 121),(R Z7810 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4267⟩,⟨⟨Z917,Z5344,Z917,Z917⟩,⟨(R (R u102 Z1973 102) u118 118),Z6713,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3321,Z4731⟩,⟨⟨(R u84 Z1219 84),Z5449,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6947,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3610,(R Z4862 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4868 u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 Z1239 57),(R Z5466 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,(R Z6961 u28 28),Z2336,Z2336⟩,Z3616⟩,⟨⟨(R u7 Z340 7),(R Z4993 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1539 126),Z5638,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2637,(R Z7437 u16 16),Z2637,Z2637⟩,Z3840⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5240 u112 112),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u102 Z1756 102),Z5784,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u121 Z2961 121),Z4307⟩,⟨⟨(R Z942 u20 20),Z5350,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6733 u16 16),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3333,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4888 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5486,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2407,(R Z7075 u16 16),Z2407,Z2407⟩,Z3665⟩,⟨⟨Z443,(R (R Z5022 u107 107) u112 112),Z443,Z443⟩,⟨(R u79 Z1589 79),(R (R Z5673 u107 107) u112 112),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z7472 u16 16) u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3885⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5271,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5806 u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u57 Z3032 57),(R Z4443 u112 112)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5380,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 Z2089 57),(R Z6843 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3386,(R Z4783 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4931,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R Z5589 u107 107),Z1388,Z1388⟩,⟨(R u57 Z2524 57),Z7203,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3735⟩,⟨⟨(R Z488 u76 76),Z5043,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5692 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2842,(R Z7592 u28 28),Z2842,Z2842⟩,Z4055⟩,⟨⟨(R u65 Z849 65),(R Z5292 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,Z5831,Z1845,Z1845⟩,(R Z3119 u116 116),(R Z4607 u107 107)⟩,⟨⟨(R u54 Z1095 54),(R Z5398 u112 112),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6890,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3451,(R Z4805 u76 76)⟩⟩,⟨⟨⟨Z247,Z4956,Z247,Z247⟩,⟨(R u93 Z1475 93),(R (R Z5618 u107 107) u112 112),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2576,Z7337,Z2576,Z2576⟩,Z3787⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨(R Z1735 u38 38),(R Z5761 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7743 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4205⟩,⟨⟨(R u84 Z901 84),Z5317,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1914,Z5858,Z1914,Z1914⟩,(R Z3260 u125 125),Z4675⟩,⟨⟨(R u7 Z1137 7),(R Z5434 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2282 108),Z6919,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3551,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4872 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5471,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2346 u125 125),(R Z6982 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3632⟩,⟨⟨Z387,Z4997,Z387,Z387⟩,⟨(R u126 Z1545 126),Z5645,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2657,(R (R Z7447 u16 16) u28 28),Z2657,Z2657⟩,Z3860⟩,⟨⟨Z689,Z5245,Z689,Z689⟩,⟨Z1765,(R Z5791 u107 107),Z1765,Z1765⟩,(R u126 (R u121 Z2992 121) 126),Z4331⟩,⟨⟨Z958,Z5355,Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z6786 u16 16),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4893 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1337,(R Z5490 u112 112),Z1337,Z1337⟩,⟨(R Z2423 u15 15),(R (R Z7080 u16 16) u116 116),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3696⟩,⟨⟨Z453,(R Z5027 u107 107),Z453,Z453⟩,⟨Z1606,(R Z5678 u107 107),Z1606,Z1606⟩,⟨Z2758,(R (R Z7488 u16 16) u116 116),Z2758,Z2758⟩,(R Z3991 u76 76)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5277 u107 107),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1821,(R Z5812 u107 107),Z1821,Z1821⟩,(R u121 Z3046 121),Z4489⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5384 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2099 57),(R Z6861 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3422,(R Z4789 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4936,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1392,Z5594,Z1392,Z1392⟩,⟨(R u121 Z2542 121),(R Z7250 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741⟩,⟨⟨(R Z492 u76 76),Z5050,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1692 65),Z5698,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2852 120),Z7598,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4075⟩,⟨⟨Z864,(R Z5297 u112 112),Z864,Z864⟩,⟨(R u108 Z1853 108),(R Z5838 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u126 Z3206 126),Z4627⟩,⟨⟨Z1105,Z5403,Z1105,Z1105⟩,⟨(R u108 Z2173 108),Z6894,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3458,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4962,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1485 93),(R Z5623 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7401 u16 16) u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3794⟩,⟨⟨(R u93 Z631 93),Z5212,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1740,Z5767,Z1740,Z1740⟩,⟨(R u57 Z2941 57),(R Z7754 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4231⟩,⟨⟨(R u84 Z905 84),Z5321,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1954 102),Z5865,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 (R u120 Z3292 120) 126),Z4689⟩,⟨⟨(R u7 Z1146 7),Z5438,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z6926,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,Z3568,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4877 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1276 121),(R Z5475 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),(R Z7053 u16 16),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3642⟩,⟨⟨(R u1 Z402 1),(R Z5012 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1560,(R Z5663 u107 107),Z1560,Z1560⟩,⟨(R Z2662 u116 116),(R (R Z7452 u16 16) u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3864⟩,⟨⟨Z693,Z5252,Z693,Z693⟩,⟨Z1782,(R (R Z5796 u107 107) u112 112),Z1782,Z1782⟩,Z3018,Z4345⟩,⟨⟨(R u84 Z999 84),Z5359,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1997 7),Z6795,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4900 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1352,Z5495,Z1352,Z1352⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z7132 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3712⟩,⟨⟨Z472,Z5034,Z472,Z472⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5682,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7520 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4011 u76 76)⟩,⟨⟨(R u79 Z754 79),(R Z5281 u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,(R Z5819 u112 112),Z1828,Z1828⟩,(R u121 Z3059 121),Z4559⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5389 u107 107),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u121 Z2119 121),(R Z6876 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4944,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1425 84),Z5609,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),(R Z7276 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3759⟩,⟨⟨(R Z519 u15 15),Z5195,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u65 Z1700 65),Z5707,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2877 u87 87) u103 103),Z7631,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R Z4095 u112 112)⟩,⟨⟨(R Z887 u20 20),Z5303,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1862 108),(R Z5843 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3231,Z4645⟩,⟨⟨Z1116,Z5408,Z1116,Z1116⟩,⟨Z2200,(R Z6899 u116 116),Z2200,Z2200⟩,Z3500,(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4983,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5627,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2614,(R (R Z7413 u16 16) u28 28),Z2614,Z2614⟩,Z3806⟩,⟨⟨(R u93 (R u79 Z641 79) 93),Z5216,(R u93 (R u79 Z641 79) 93),(R u93 (R u79 Z641 79) 93)⟩,⟨Z1746,(R Z5772 u112 112),Z1746,Z1746⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7780 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4255⟩,⟨⟨Z909,Z5340,Z909,Z909⟩,⟨(R u102 Z1963 102),(R Z6110 u16 16),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 (R u120 Z3305 120) 126),Z4707⟩,⟨⟨Z1196,(R Z5445 u107 107),Z1196,Z1196⟩,⟨Z2310,(R Z6939 u16 16),Z2310,Z2310⟩,Z3574,(R Z4848 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4883 u76 76) u112 112),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1288,(R Z5480 u107 107),Z1288,Z1288⟩,⟨Z2401,(R Z7071 u16 16),Z2401,Z2401⟩,Z3649⟩,⟨⟨(R u65 Z422 65),Z5016,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5667,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2669,(R Z7465 u16 16),Z2669,Z2669⟩,Z3880⟩,⟨⟨Z703,Z5257,Z703,Z703⟩,⟨Z1794,(R (R Z5801 u107 107) u112 112),Z1794,Z1794⟩,(R u57 Z3022 57),Z4353⟩,⟨⟨(R u84 Z1007 84),(R Z5375 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6817,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3380,(R (R Z4777 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4924,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1365 u28 28),Z5502,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,(R Z7191 u16 16),Z2507,Z2507⟩,Z3718⟩,⟨⟨Z484,(R Z5038 u112 112),Z484,Z484⟩,⟨Z1654,(R Z5687 u112 112),Z1654,Z1654⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7588 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4025 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5286,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,Z5824,Z1837,Z1837⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4595 u107 107) u112 112)⟩,⟨⟨Z1082,Z5393,Z1082,Z1082⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6886 u16 16),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3439,(R Z4798 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4948,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1433,Z5613,Z1433,Z1433⟩,⟨(R u54 Z2567 54),(R Z7304 u16 16),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3764⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z5200,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1706,(R Z5756 u107 107),Z1706,Z1706⟩,⟨(R u120 Z2924 120),(R Z7734 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4115⟩,⟨⟨(R u84 Z894 84),Z5309,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1894 u38 38),(R Z5849 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z3235 u61 61) u64 64),(R Z4655 u112 112)⟩,⟨⟨(R Z1126 u118 118),Z5414,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2212 u44 44),Z6905,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3531,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z4987,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5632 u112 112),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2626,(R (R Z7421 u16 16) u116 116),Z2626,Z2626⟩,Z3830⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5235,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1752,Z5778,Z1752,Z1752⟩,⟨(R u121 Z2953 121),(R Z7825 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4275⟩,⟨⟨Z932,(R Z5345 u112 112),Z932,Z932⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6716 u16 16),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,Z3323,(R Z4736 u76 76)⟩,⟨⟨(R u120 (R u84 Z1221 84) 120),Z5450,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6950,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3612,(R Z4863 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1244 57),Z5467,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2342 u125 125),(R Z6972 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3618⟩,⟨⟨(R u7 Z341 7),Z4994,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),Z5639,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2651,(R Z7441 u16 16),Z2651,Z2651⟩,Z3854⟩,⟨⟨Z679,Z5241,Z679,Z679⟩,⟨(R u102 Z1757 102),Z5785,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z2962 121),Z4311⟩,⟨⟨(R u84 Z945 84),Z5351,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),(R Z6764 u16 16),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3337,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4889 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5487,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2409,(R Z7076 u16 16),Z2409,Z2409⟩,Z3689⟩,⟨⟨Z446,(R Z5023 u107 107),Z446,Z446⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5674 u107 107),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2692 u20 20) u56 56),(R (R Z7477 u16 16) u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3886⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5273,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5807 u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u57 Z3033 57),Z4445⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5381,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2091 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3388,(R Z4784 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4932,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1389,Z5590,Z1389,Z1389⟩,⟨(R u121 Z2535 121),Z7204,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨(R Z489 u76 76),Z5045,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u1 Z1666 1),Z5694,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2843,(R Z7594 u28 28),Z2843,Z2843⟩,Z4059⟩,⟨⟨(R u65 Z854 65),(R Z5293 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1846 108),Z5833,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u126 Z3200 126),(R Z4615 u107 107)⟩,⟨⟨(R Z1097 u30 30),(R Z5399 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 Z2163 108),(R Z6891 u28 28),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3452,(R (R Z4806 u76 76) u112 112)⟩⟩,⟨⟨⟨Z261,Z4958,Z261,Z261⟩,⟨(R u93 Z1479 93),(R Z5619 u107 107),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u54 Z2579 54),(R Z7355 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3789⟩,⟨⟨(R (R Z620 u15 15) u29 29),Z5207,(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R Z1737 u38 38),Z5762,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7749 u28 28),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4215⟩,⟨⟨(R u84 Z902 84),(R Z5318 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5859,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R Z3261 u125 125),Z4677⟩,⟨⟨(R u7 Z1139 7),Z5435,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u108 (R Z2289 u107 107) 108) u112 112),Z6920,(R (R u108 (R Z2289 u107 107) 108) u112 112),(R (R u108 (R Z2289 u107 107) 108) u112 112)⟩,Z3563,(R (R Z4840 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4874 u76 76) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1270 121),Z5472,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2347 u125 125),(R Z6990 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3633⟩,⟨⟨(R u1 Z389 1),Z4998,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1546 126),Z5646,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2658,(R (R Z7448 u16 16) u28 28),Z2658,Z2658⟩,Z3861⟩,⟨⟨Z690,(R Z5249 u107 107),Z690,Z690⟩,⟨Z1770,(R Z5792 u107 107),Z1770,Z1770⟩,(R u126 (R u121 Z2996 121) 126),(R Z4335 u107 107)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5356 u112 112),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1993 7),(R Z6788 u16 16),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3352,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4896 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1339,(R Z5492 u112 112),Z1339,Z1339⟩,⟨(R u79 Z2443 79),Z7092,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3707⟩,⟨⟨Z456,(R Z5029 u112 112),Z456,Z456⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5679 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2761,(R Z7491 u28 28),Z2761,Z2761⟩,(R Z3999 u76 76)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5278 u107 107) u112 112),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1822,(R Z5813 u107 107),Z1822,Z1822⟩,(R u121 Z3048 121),Z4491⟩,⟨⟨(R u93 Z1054 93),(R Z5385 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2100 57),Z6864,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3424,(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨Z141,Z4937,Z141,Z141⟩,⟨Z1393,Z5596,Z1393,Z1393⟩,⟨(R u121 Z2544 121),(R Z7252 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3756⟩,⟨⟨Z493,Z5052,Z493,Z493⟩,⟨(R u65 Z1694 65),Z5701,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2853 120),(R Z7603 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z4083⟩,⟨⟨Z869,Z5298,Z869,Z869⟩,⟨(R u108 Z1855 108),(R Z5839 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u126 Z3209 126),Z4631⟩,⟨⟨Z1108,Z5404,Z1108,Z1108⟩,⟨(R u108 Z2175 108),Z6895,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3489,(R Z4812 u76 76)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4965,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1487 93),(R Z5624 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2611 u118 118),(R Z7406 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3800⟩,⟨⟨Z632,(R Z5213 u107 107),Z632,Z632⟩,⟨Z1741,(R Z5768 u112 112),Z1741,Z1741⟩,⟨(R u57 Z2945 57),(R Z7760 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4235⟩,⟨⟨(R u84 Z906 84),Z5323,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1957 102),Z5868,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 Z3294 126),Z4691⟩,⟨⟨(R u7 Z1148 7),Z5439,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),Z6931,(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112)⟩,Z3569,(R Z4844 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4879 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1277 121),(R Z5476 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7062,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3644⟩,⟨⟨(R u65 Z415 65),Z5013,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1562,Z5664,Z1562,Z1562⟩,⟨(R Z2663 u116 116),(R Z7458 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3866⟩,⟨⟨Z695,Z5253,Z695,Z695⟩,⟨Z1787,(R (R Z5797 u107 107) u112 112),Z1787,Z1787⟩,(R u57 Z3019 57),Z4347⟩,⟨⟨(R u84 Z1001 84),Z5361,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2030,(R Z6808 u28 28),Z2030,Z2030⟩,Z3359,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4903 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7149,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3713⟩,⟨⟨Z473,Z5035,Z473,Z473⟩,⟨Z1646,Z5683,Z1646,Z1646⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7526 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z5283 u107 107),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1830,(R Z5821 u112 112),Z1830,Z1830⟩,(R Z3069 u107 107),Z4567⟩,⟨⟨Z1076,(R Z5390 u112 112),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z6883 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3433,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4945 u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1427,(R Z5610 u112 112),Z1427,Z1427⟩,⟨(R u121 Z2551 121),(R (R Z7297 u16 16) u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3760⟩,⟨⟨(R u79 Z531 79),Z5196,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u65 Z1701 65),(R Z5753 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2912 120),(R Z7641 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4099⟩,⟨⟨(R Z888 u20 20),Z5305,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1867 u116 116),(R Z5845 u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z3232 u61 61) u64 64),Z4647⟩,⟨⟨Z1119,Z5410,Z1119,Z1119⟩,⟨Z2202,Z6900,Z2202,Z2202⟩,Z3501,(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4984 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5628,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2619,(R Z7416 u16 16),Z2619,Z2619⟩,Z3823⟩,⟨⟨(R u93 Z644 93),Z5218,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u102 Z1749 102),(R Z5773 u112 112),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2949 121),Z7798,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4263⟩,⟨⟨Z910,Z5342,Z910,Z910⟩,⟨(R u102 Z1965 102),(R Z6330 u16 16),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z3318,Z4715⟩,⟨⟨(R Z1203 u20 20),Z5446,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2313,(R Z6941 u16 16),Z2313,Z2313⟩,Z3575,(R (R Z4859 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4884 u76 76) u112 112),Z35,Z35⟩,⟨Z1296,(R Z5481 u112 112),Z1296,Z1296⟩,⟨Z2402,(R (R Z7072 u16 16) u28 28),Z2402,Z2402⟩,Z3654⟩,⟨⟨(R u65 Z427 65),Z5017,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1583 93),Z5668,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2674,(R (R Z7466 u16 16) u116 116),Z2674,Z2674⟩,Z3881⟩,⟨⟨Z704,(R Z5268 u107 107),Z704,Z704⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z5802 u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u57 Z3029 57),Z4363⟩,⟨⟨(R u84 Z1008 84),Z5376,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6818,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,Z3382,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4928 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨(R u57 Z2509 57),(R (R Z7192 u16 16) u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩,⟨⟨Z485,(R Z5040 u112 112),Z485,Z485⟩,⟨Z1656,(R Z5688 u112 112),Z1656,Z1656⟩,⟨Z2825,(R Z7589 u28 28),Z2825,Z2825⟩,(R Z4027 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5288,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1841,Z5826,Z1841,Z1841⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4597 u107 107)⟩,⟨⟨Z1088,Z5395,Z1088,Z1088⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6887,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3441,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4950,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1435 84),Z5615,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2570,(R (R Z7305 u16 16) u116 116),Z2570,Z2570⟩,Z3776⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5201 u112 112),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1712,(R Z5757 u107 107),Z1712,Z1712⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z7735 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z4119⟩,⟨⟨Z895,Z5312,Z895,Z895⟩,⟨(R u102 Z1902 102),(R Z5852 u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3254,(R Z4659 u112 112)⟩,⟨⟨(R Z1127 u118 118),Z5417,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2213 u44 44),Z6906,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3545,(R Z4834 u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4989,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5633 u112 112),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2632,(R Z7427 u16 16),Z2632,Z2632⟩,Z3833⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5237,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1753,Z5779,Z1753,Z1753⟩,⟨(R u121 Z2955 121),(R Z7830 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4279 u107 107)⟩,⟨⟨(R Z938 u20 20),Z5346,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6717,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3325,(R Z4738 u76 76)⟩,⟨⟨(R u120 Z1223 120),Z5452,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6953,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3613,(R Z4864 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25802 ok25802)
