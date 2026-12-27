import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s41086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 8781587015776552484896) (lf 57349)) (node (lf 87046201075363972785569808) (lf 119855827861590) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12013887643) (lf 9150611975841031946284) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701915) (lf 6493884492663606050824) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 110511187370117) (lf 3211591) (lf 7674737351848366751806) (lf 110511187370117)) (node (lf 12282355879) (lf 810731504266543128) (lf 12282355879) (lf 12282355879)) (node (lf 13624729795) (lf 8486367065097252634678) (lf 13624729795) (lf 13624729795)) (node (lf 6912794663) (lf 855758701897170952) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 1008900880973791260) (lf 4228259887) (lf 4228259887)) (node (lf 936859236700815496) (lf 8855473088855513284672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110621361578709332567834670) (lf 792710506137124876) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 88520954929289) (lf 94566456066059) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517816152213) (lf 131948912230428) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353681) (lf 1117019159478976588) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161176) (lf 7305703369191469744150) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1335429) (lf 3260711) (lf 936849888703545382) (lf 1335429)) (node (lf 2885984291) (lf 1035951068658057312) (lf 2885984291) (lf 2885984291)) (node (lf 69823350956063) (lf 8043645206227906461748) (lf 69823350956063) (lf 69823350956063)) (node (lf 1008928926708908190) (lf 5682272789415183171592) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 81000834017453136398098442) (lf 3424599) (lf 999907975236354118) (lf 81000834017453136398098442)) (node (lf 101166882275492) (lf 900803494129762328) (lf 101166882275492) (lf 101166882275492)) (node (lf 13490495621) (lf 100064014467126) (lf 13490495621) (lf 13490495621)) (node (lf 8121016421) (lf 1071931485487562760) (lf 8121016421) (lf 8121016421))) (node (node (lf 7748434236364146507923) (lf 1026904286984699928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 1080962874132037660) (lf 16040452263) (lf 16040452263)) (node (lf 119860593516738) (lf 1080973869248593992) (lf 119860593516738) (lf 119860593516738)) (node (lf 1080995317645164718) (lf 6493929535256949604372) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10404368998033204142090) (lf 98964502642699) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 101717107957927) (lf 1053967664244621340) (lf 101717107957927) (lf 101717107957927)) (node (lf 1720516) (lf 123153758814294) (lf 1720516) (lf 1720516)) (node (lf 17249018081) (lf 891795195497594902) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3260721) (lf 101166881636400) (lf 4630618117)) (node (lf 29140078338083) (lf 1117019160485757030) (lf 29140078338083) (lf 29140078338083)) (node (lf 175926223028256) (lf 1035926877187440692) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709957996704) (lf 8781343808202534502408) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 81605370723245044590002182) (lf 3457381) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15772016811) (lf 981868287690981400) (lf 15772016811) (lf 15772016811)) (node (lf 127007486173379) (lf 1080963974583681078) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545428901930) (lf 8781316788803793485836) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 47832447000599) (lf 109955994845195) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460911) (lf 105558888153116) (lf 12953460911) (lf 12953460911)) (node (lf 5302214727) (lf 8634112164368642523208) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837104) (lf 6272631656766815633428) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214846491) (lf 100064014286859) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925142) (lf 9150395803058917769260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 1026940570264436826) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 6272631663363885400096) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3277119) (lf 1071964475802632260) (lf 188423)) (node (lf 15369412773) (lf 1116976278524887064) (lf 15369412773) (lf 15369412773)) (node (lf 7121298999747529801888) (lf 981883683269722164) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772442787) (lf 747672310840082440) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957261) (lf 3482023) (lf 5435957261) (lf 5435957261)) (node (lf 130303739125925) (lf 1008889887871205400) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528713) (lf 1116998268757835840) (lf 4899528713) (lf 4899528713)) (node (lf 15906726061) (lf 6051252709085342334988) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143619768341) (lf 136347495137291) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405347) (lf 1080973869248479260) (lf 3691405347) (lf 3691405347)) (node (lf 1712209) (lf 1026940568519524428) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 720658409657204758) (lf 2023543) (lf 2023543))) (node (node (lf 14966579355) (lf 1080973870792310856) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184565) (lf 94563771973676) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066907) (lf 1035953267077333092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 855785095008075808) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548869) (lf 3522845) (lf 792723700276658212) (lf 548869)) (node (lf 106113677861009) (lf 126452897726550) (lf 106113677861009) (lf 106113677861009)) (node (lf 103366039781530) (lf 1116987274044571692) (lf 103366039781530) (lf 103366039781530)) (node (lf 69825364451415) (lf 5534689829625983565832) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13490069641) (lf 3342663) (lf 909831584239665214) (lf 13490069641)) (node (lf 127005875364007) (lf 8412535036313332006936) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235375299) (lf 8265042165009354391606) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 7674728314962298044424) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812111379) (lf 123154362793995) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 1116987273641295900) (lf 7449468971) (lf 7449468971)) (node (lf 114362699776136) (lf 109956934762568) (lf 114362699776136) (lf 114362699776136)) (node (lf 110621361574202983892762670) (lf 101164465717260) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 101715631349909) (lf 900818886352863243) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163571348) (lf 1026940568519524380) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1080987069898670224) (lf 1117024657037197388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140754200477880) (lf 909828289865531414) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1597575) (lf 3195179) (lf 7305766428382346068006) (lf 1597575)) (node (lf 6644097059) (lf 123154363039840) (lf 6644097059) (lf 6644097059)) (node (lf 11732696719070564040734) (lf 864790092957876276) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510338137) (lf 6272568599774962565128) (lf 6510338137) (lf 6510338137))) (node (node (lf 94567664820356) (lf 3277145) (lf 1071971067906162768) (lf 94567664820356)) (node (lf 101166882259080) (lf 8486403077401597247512) (lf 101166882259080) (lf 101166882259080)) (node (lf 1630279) (lf 8855419040162426601526) (lf 1630279) (lf 1630279)) (node (lf 8121016393) (lf 6051198665889813790732) (lf 8121016393) (lf 8121016393))) (node (node (lf 29139004497941) (lf 1080947480969019403) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 100060658843676) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053962173398212802) (lf 8412697192288196706376) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584210993) (lf 8191029990041315360788) (lf 7584210993) (lf 7584210993))) (node (node (lf 14698111123) (lf 100060658843659) (lf 14698111123) (lf 14698111123)) (node (lf 135802505339063) (lf 1080990361923141660) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232775721031) (lf 125352782102614) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248821441) (lf 909809594007109654) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 936845485422542896) (lf 9463472261)) (node (lf 55528894275589) (lf 131949851967499) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691421857) (lf 98964502839348) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 828750301493461000) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695889) (lf 3342697) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 1080947480969527320) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035941177416278150) (lf 8265042170506912530496) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130307900137643) (lf 6493929530858903093260) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 84023517546408279848181766) (lf 119852807454731) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 1035933474257109020) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 9150639012831959007304) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011597390000) (lf 936849887495585812) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 2080595991) (lf 105562176667712) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719541) (lf 9150404810258172526636) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769417) (lf 1080983765792981082) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 738678305724858400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3408193) (lf 1071965575314260038) (lf 1237127)) (node (lf 125906229436549) (lf 774702703892070424) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933327044768) (lf 1008905281033994292) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1603336999258325028) (lf 7305676339897124077576) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288604689) (lf 3375481) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 1026904286380720152) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286981) (lf 8486484164185122619456) (lf 5973286981) (lf 5973286981)) (node (lf 1080994218402152620) (lf 7674566187574735667212) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48930482233367) (lf 819749693805658123) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 119852807847964) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 1026943867054456908) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 6493992586751244533782) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 119852807847947) (lf 1318945) (lf 1318945)) (node (lf 12953526425) (lf 1035922479140929580) (lf 12953526425) (lf 12953526425)) (node (lf 122060489244826) (lf 1117018060370149476) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326229) (lf 999900283084193824) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 828755801064947750) (lf 286731)) (node (lf 864779649745617040) (lf 9060728918) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1548461) (lf 8043600170231632674868) (lf 1548461) (lf 1548461)) (node (lf 105784551419033653416149022) (lf 6272559592575707807752) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 221195) (lf 3342667) (lf 1071961172301512766) (lf 221195)) (node (lf 11208532105) (lf 864774697110732824) (lf 11208532105) (lf 11208532105)) (node (lf 11953832472922519257092) (lf 100061330112566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 7674737322161552801800) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403094675) (lf 819738698689216523) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 900818886352863260) (lf 11879702699) (lf 11879702699)) (node (lf 58829040083011) (lf 1035937872303718472) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192058063) (lf 7305793435686459179020) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 720660063086346376) (lf 1008905281637974068) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 119855223881756) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1026940568519524438) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 1071957876451164182) (lf 2105533) (lf 2105533)))) (node (node (node (lf 873787397950718084) (lf 3375405) (lf 7453376409769309945894) (lf 873787397950718084)) (node (lf 15235063971) (lf 1053967664244621323) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372719) (lf 8412616116499787612212) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 7305586267904576503816) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (node (lf 10994736874783114616842) (lf 83568655695896) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 98530627489893313900199942) (lf 8486511180285328752694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098313) (lf 828743704692031500) (lf 8121098313) (lf 8121098313))) (node (node (lf 12147925139) (lf 94567060045852) (lf 12147925139) (lf 12147925139)) (node (lf 62125695672337) (lf 1026920777309929500) (lf 62125695672337) (lf 62125695672337)) (node (lf 5167996941) (lf 8486511190180933402696) (lf 5167996941) (lf 5167996941)) (node (lf 132507192107217) (lf 693635712381304852) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214830107) (lf 1008906381149601846) (lf 2214830107) (lf 2214830107)) (node (lf 105015642841255) (lf 1117021358502264860) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 136347898544214) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7305631313796454940698) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 936853188446388286) (lf 10000375941)) (node (lf 12148056227) (lf 83567984214040) (lf 12148056227) (lf 12148056227)) (node (lf 106115691323553) (lf 1035926877187522612) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 720650713075810312) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433759) (lf 3539307) (lf 1433759) (lf 1433759)) (node (lf 1351106279510458404) (lf 8412697165899917639704) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933166964805) (lf 900825487046672448) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 7453160222693544607756) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 100615985504407) (lf 126452897726492) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460881) (lf 105561572507676) (lf 12953460881) (lf 12953460881)) (node (lf 14966989007) (lf 1117002667207360584) (lf 14966989007) (lf 14966989007)) (node (lf 1666396739890462770) (lf 7674755343157132083220) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6375596055) (lf 109960223096904) (lf 6375596055) (lf 6375596055)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438467608) (lf 1026943868799320160) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 747685504979615776) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852209157) (lf 3547567) (lf 114361558040656) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 7084360455804573614104) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033730115) (lf 1026919679543509044) (lf 5033730115) (lf 5033730115)) (node (lf 129757741858980) (lf 792708307113869320) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 10805715085) (lf 3506553) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 9150666008041444212760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852041) (lf 8412724209487914467392) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929871) (lf 6272640659568023879692) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 48929945329673) (lf 94563100622859) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388627) (lf 128649974611996) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298454544) (lf 1117015860944044108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 7010510428015306260502) (lf 7986798679) (lf 7986798679))) (node (node (lf 35736342732817) (lf 126452897726540) (lf 35736342732817) (lf 35736342732817)) (node (lf 9150449853405433594008) (lf 94566456328236) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 794715) (lf 1117019159881777254) (lf 794715) (lf 794715)) (node (lf 3277079) (lf 8191210140623480274976) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 855785095410728998) (lf 548899)) (node (lf 8265006124671624741008) (lf 1117012563415990362) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1564735) (lf 9150404814656219037748) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 7453151213295266594824) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 42334217805837) (lf 3260753) (lf 8191291225207982391364) (lf 42334217805837)) (node (lf 12416589989) (lf 8855301930079440338968) (lf 12416589989) (lf 12416589989)) (node (lf 13490495683) (lf 1035927976699068470) (lf 13490495683) (lf 13490495683)) (node (lf 1108012517094375590) (lf 909801897425715208) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013723795) (lf 83571944112152) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 1008905279020367900) (lf 11745452199) (lf 11745452199)) (node (lf 99740291233317385788735498) (lf 109959619117128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317913796814) (lf 8781541968785162420236) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 828750302635262088) (lf 1080962875676033076) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11437512784544503578646) (lf 1080987063388209180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 119855223881814) (lf 1728659) (lf 1728659)) (node (lf 1720444884563640414) (lf 8781505945485701529622) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 2483101701) (lf 3522861) (lf 999890383050309670) (lf 2483101701)) (node (lf 12013887651) (lf 1117018060974129252) (lf 12013887651) (lf 12013887651)) (node (lf 864796144030826654) (lf 900818889976905780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 6493947543058389352456) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 647179) (lf 3408225) (lf 647179) (lf 647179)) (node (lf 129204361732267) (lf 1035911484024651800) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217821735768159698950) (lf 8855473083357955145782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227))) (node (node (lf 12147925125) (lf 100059182235659) (lf 12147925125) (lf 12147925125)) (node (lf 11216124835161333678096) (lf 1116992771199516700) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465227) (lf 8486529204579442917448) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 6493974571253223391252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214830093) (lf 1035927978913873974) (lf 2214830093) (lf 2214830093)) (node (lf 135802505322647) (lf 136347898544156) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215052822) (lf 1008926171754922074) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3482023) (lf 936849887898239002) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 909834889216999492) (lf 13221666949)) (node (lf 12148121765) (lf 1026904284635299864) (lf 12148121765) (lf 12148121765)) (node (lf 106115557105825) (lf 8412697181293080428596) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 738665111585325064) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 8412724187497681911832) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416071) (lf 1026926274868248640) (lf 5436416071) (lf 5436416071)) (node (lf 1062978719843958954) (lf 7305604284502109274124) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 819738705199775878) (lf 131950455947292) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8855301943827497320592) (lf 1008916274136809500) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714443) (lf 131948912230476) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 12819112095) (lf 1026930675263766600) (lf 12819112095) (lf 12819112095)) (node (lf 16711622839) (lf 8265042159511796252716) (lf 16711622839) (lf 16711622839)) (node (lf 6376087635) (lf 1080987064327864416) (lf 6376087635) (lf 6376087635)) (node (lf 3211535) (lf 7674638256163890004000) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143286557491204) (lf 3227973) (lf 130854232637528) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 8412526029114077249560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13356277955) (lf 9150666023434607001652) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 101164197281800) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 864785690750451740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 8486529200181396406336) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574767) (lf 747674509863337996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330573015638421438472) (lf 1035922481355735084) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 169328347856932) (lf 119852807929884) (lf 169328347856932) (lf 169328347856932)) (node (lf 132506252353743) (lf 1080989262411497548) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 6494019608349008805910) (lf 16712130743) (lf 16712130743))) (node (node (lf 87046200935750735069642768) (lf 131948912148491) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12684976283) (lf 9150566939844758159404) (lf 12684976283) (lf 12684976283)) (node (lf 794653) (lf 1117024657439916144) (lf 794653) (lf 794653)) (node (lf 3490073) (lf 8191246169420499304480) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3326235) (lf 999887084515426336) (lf 90117)) (node (lf 106113677910169) (lf 123154362794070) (lf 106113677910169) (lf 106113677910169)) (node (lf 104466222563498) (lf 1026915281496997932) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825498701911) (lf 7305541231908302716936) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13490004101) (lf 3227975) (lf 891817185730150462) (lf 13490004101)) (node (lf 15503581351) (lf 7084369463003828371480) (lf 15503581351) (lf 15503581351)) (node (lf 14161600707) (lf 9150449851752004452406) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 8191210127429340741640) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 1026915279751708700) (lf 7449485359) (lf 7449485359)) (node (lf 936859236700815496) (lf 9150620994035402981440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110620845065368920025317422) (lf 882806691430170636) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715631349911) (lf 819754097288069172) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916265447573) (lf 136347495612444) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898670280) (lf 126452293746764) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303956299961) (lf 792716003695263766) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1597573) (lf 3309863) (lf 101166210547750) (lf 1597573)) (node (lf 3422855203) (lf 1080987064931844192) (lf 3422855203) (lf 3422855203)) (node (lf 69823216672815) (lf 8412580087702768582708) (lf 69823216672815) (lf 69823216672815)) (node (lf 123160269275294) (lf 5903633718300100444168) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 95117487743109) (lf 3490135) (lf 1071965570348023878) (lf 95117487743109)) (node (lf 96768164659336) (lf 8043681219631762702360) (lf 96768164659336) (lf 96768164659336)) (node (lf 125907571875973) (lf 100064014549046) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040457) (lf 5534689831825006821388) (lf 6913040457) (lf 6913040457))) (node (node (lf 1220629) (lf 1026904284635267083) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 1116991671687872540) (lf 16040583343) (lf 16040583343)) (node (lf 128656686538946) (lf 1117002666804428872) (lf 128656686538946) (lf 128656686538946)) (node (lf 1076488969238724782) (lf 828744804740546580) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10404368998033136959498) (lf 900819990092513334) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107957911) (lf 1080989262411497500) (lf 101717107957911) (lf 101717107957911)) (node (lf 1720468) (lf 1035953265466703958) (lf 1720468) (lf 1720468)) (node (lf 17249018049) (lf 8191246163922941165590) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 1071957878195994672) (lf 2483200005)) (node (lf 55528894275619) (lf 126452897923174) (lf 55528894275619) (lf 55528894275619)) (node (lf 1441187619047604256) (lf 1053941275965358132) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140752589668512) (lf 6051252706886319079432) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1187975) (lf 3539301) (lf 1187975) (lf 1187975)) (node (lf 15771984035) (lf 1008889885857857560) (lf 15771984035) (lf 15771984035)) (node (lf 927851487757353094) (lf 1116992771602710582) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630361895557480490) (lf 5903633720499123699724) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 47832447049751) (lf 9060319260) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686383) (lf 981890277923356700) (lf 16174686383) (lf 16174686383)) (node (lf 6375989323) (lf 8855473093253559795784) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 6493992585651732906004) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214846487) (lf 900825487650652224) (lf 2214846487) (lf 2214846487)) (node (lf 9076626847213796245654) (lf 7379517379178834346028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 1035947769519194202) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 6493992592248802672672) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3309887) (lf 936857586492899398) (lf 319495)) (node (lf 15369281669) (lf 83571339657240) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 8412724202890844700724) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8634112179769926238370) (lf 8191102041038283653128) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214731785) (lf 3359091) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 8486529178191163850776) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852101) (lf 105561572606016) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177957) (lf 6272613637970259607564) (lf 16175177957) (lf 16175177957))) (node (node (lf 13745439023113) (lf 8455946251) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405331) (lf 1117002666804314140) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412361) (lf 1080983764853276748) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 8191075027137100775446) (lf 8523817079) (lf 8523817079))) (node (node (lf 12819095703) (lf 1117002667811340360) (lf 12819095703) (lf 12819095703)) (node (lf 12416622745) (lf 981879282807177260) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 9150639028225121796196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 891813892027105312) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3178785) (lf 855774095059959844) (lf 155655)) (node (lf 123705863905425) (lf 131950455947350) (lf 123705863905425) (lf 123705863905425)) (node (lf 104465551409306) (lf 7084369478396991160372) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825364451407) (lf 5682263782215928414216) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13490135177) (lf 3162443) (lf 936853182003937342) (lf 13490135177)) (node (lf 8486322024707295297670) (lf 8486322012608304431128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8338874188302428700867) (lf 8633977046484216512566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 882780299661443080) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5570207763) (lf 83571943637016) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 94566456066076) (lf 4228243495) (lf 4228243495)) (node (lf 1663051) (lf 981894675969966152) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 999900281742016524) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715094446217) (lf 98961147199499) (lf 101715094446217) (lf 101715094446217)) (node (lf 828761849185206420) (lf 1035947767908483100) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855446076609906933904) (lf 131949851967564) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712122552) (lf 936849887629803542) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 1335443) (lf 3244331) (lf 855775194571587622) (lf 1335443)) (node (lf 11208532131) (lf 123153758814219) (lf 11208532131) (lf 11208532131)) (node (lf 12953575607) (lf 900818886621462580) (lf 12953575607) (lf 12953575607)) (node (lf 6510338081) (lf 6493929528659879837704) (lf 6510338081) (lf 6510338081))) (node (node (lf 11543904397) (lf 3342681) (lf 1071978764487606360) (lf 11543904397)) (node (lf 1400875) (lf 8855337958876459368472) (lf 1400875) (lf 1400875)) (node (lf 47833655337027) (lf 9150566945342316298294) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121098341) (lf 6124985642184786214924) (lf 8121098341) (lf 8121098341))) (node (node (lf 83417800140907063963435012) (lf 1116976279532273688) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446959) (lf 100061329932316) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388921925) (lf 8855419050058031251528) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 8781325800401094754324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119857371898002) (lf 100064618528822) (lf 119857371898002) (lf 119857371898002)) (node (lf 101717107859607) (lf 1117019159478976540) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 126452293746774) (lf 52232775720983) (lf 52232775720983)) (node (lf 1157561459784024256) (lf 936831191771381782) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 1071953475720118320) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 136348502573176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691389105) (lf 981883680853770292) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 7010483398720960593928) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302663) (lf 3359083) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 1116976278525362200) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035941177349128326) (lf 8412616123096857378880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 828744804203675660) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84023517546408279781031942) (lf 123154362794012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686381) (lf 1053947873035026460) (lf 16174686381) (lf 16174686381)) (node (lf 7449862223) (lf 1053952272424058952) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 101165002588180) (lf 974899) (lf 974899))) (node (node (lf 4228112411) (lf 1008911878707740736) (lf 4228112411) (lf 4228112411)) (node (lf 12416639157) (lf 819749698637578284) (lf 12416639157) (lf 12416639157)) (node (lf 53332287234073) (lf 1117012562812010586) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 828753601639006240) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3440961) (lf 936859785516154954) (lf 1368199)) (node (lf 8412526040113556504708) (lf 8855211858086892765208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602263833815416992) (lf 8486529193584326639668) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 125909316706469) (lf 765686709349597192) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436088337) (lf 3408249) (lf 5436088337) (lf 5436088337)) (node (lf 103915460010125) (lf 8855473066865280729112) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 8855419045659984740416) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 720652912099065868) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 900814492534374444) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170899) (lf 123151745384476) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1035951066443415628) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 7305649325995941199894) (lf 8523800679) (lf 8523800679))) (node (node (lf 35736342749213) (lf 123151745384459) (lf 35736342749213) (lf 35736342749213)) (node (lf 16711688377) (lf 1053936877918847020) (lf 16711688377) (lf 16711688377)) (node (lf 122060489179290) (lf 9150639029324633423974) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162391) (lf 1071957877122252832) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3293473) (lf 828759099599880230) (lf 548875)) (node (lf 1008894837821472912) (lf 8456421387) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953559221) (lf 8412535051706494795828) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664121374) (lf 6493920521460625080328) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 352267) (lf 3178833) (lf 7674737355146901635140) (lf 352267)) (node (lf 12416589991) (lf 8265006119719660945432) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 981884780365316150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 891787498916200456) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013707411) (lf 900803497418096664) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 98961147199516) (lf 11879702695) (lf 11879702695)) (node (lf 58829979623499) (lf 1053952271081635912) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 7453376395475658784780) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828750302635278484) (lf 1026919680147488820) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 34638307581975) (lf 1026943867054456860) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 1035947767908483158) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 7305766419586253045782) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1089541) (lf 3391789) (lf 891803991590617126) (lf 1089541)) (node (lf 11476983971) (lf 1080989262411497479) (lf 11476983971) (lf 11476983971)) (node (lf 106115691372703) (lf 8486403092794760036404) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510288929) (lf 675614716802023432) (lf 6510288929) (lf 6510288929))) (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (node (lf 10994736873683535806474) (lf 981868287690899480) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 98531217785703672605851654) (lf 8855446061760190873654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621357445350457416) (lf 7010429357724455305228) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 99516071190661) (lf 94560953008139) (lf 99516071190661) (lf 99516071190661)) (node (lf 11215908654132681342992) (lf 1035927976698888220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388872717) (lf 8634085142770878251080) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 8191048004439824875540) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15944730714125) (lf 1008906378532012043) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841239) (lf 128651317035036) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151174) (lf 8412724223781565628506) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 7674566195271317061658) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 104465953390654) (lf 11074117765)) (node (lf 15369281699) (lf 83568655302680) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744801) (lf 1116991671688151092) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772459235) (lf 8191075019440519381000) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695903) (lf 3162479) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458380) (lf 8486484142194890063896) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 4899528773) (lf 105558888251456) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458690250) (lf 7674521151578461880332) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 100615985488019) (lf 126450682527755) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174817457) (lf 109956263641116) (lf 16174817457) (lf 16174817457)) (node (lf 16040730831) (lf 123151745466444) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 999880487445659668) (lf 2023651) (lf 2023651))) (node (node (lf 6375858207) (lf 109960223178824) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719513) (lf 9150449846254446313516) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691900403601495359512) (lf 8855473106447699329120) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260685) (lf 6494019613846566944800) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9739988966106397196292) (lf 3490115) (lf 999913478834339920) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 7379508360984463310872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033746499) (lf 8855473082258443518004) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 882806691161735176) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 11879456909) (lf 3539321) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 1080947481909264408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416009) (lf 8486511185782886891584) (lf 5436416009) (lf 5436416009)) (node (lf 69826572574823) (lf 828753600296828940) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48930482233353) (lf 94567060389932) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466531) (lf 131948912148508) (lf 1466531) (lf 1466531)) (node (lf 101553901350691461164236816) (lf 123153758814284) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798647) (lf 7305658333195195957270) (lf 7986798647) (lf 7986798647))) (node (node (lf 53330676293661) (lf 126450682920971) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819341483) (lf 1080958476085805100) (lf 12819341483) (lf 12819341483)) (node (lf 745549) (lf 9150666053121420951658) (lf 745549) (lf 745549)) (node (lf 3293463) (lf 7453376406470775062560) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 882806693175001126) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 1026943867054456839) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738356211759) (lf 7379562419573154644020) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160269373646) (lf 7674512142180183867400) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 80999653353768227677749252) (lf 3293521) (lf 909835982286176326) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 9150449835259330035736) (lf 11879620745) (lf 11879620745)) (node (lf 125907571876035) (lf 1053942375476985910) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720617126) (lf 936823495189987336) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161207443) (lf 981868290710913048) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 1026919677798285340) (lf 12819226795) (lf 12819226795)) (node (lf 129206509461699) (lf 981894675970048072) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913796782) (lf 999876089399148556) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269787) (lf 1080962874132037643) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 1117015860944044060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 1026943867054456918) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 7453367393773962166294) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 792726998811541546) (lf 4630585349)) (node (lf 15235113123) (lf 125353386295396) (lf 15235113123) (lf 15235113123)) (node (lf 1581121) (lf 981883680853688372) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 7305604282303086018568) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (node (lf 11611234467) (lf 1080947480969445400) (lf 11611234467) (lf 11611234467)) (node (lf 113812943986883) (lf 9150620988537844842550) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076604459) (lf 7674512144379207122956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 810731505810817156) (lf 105562176487452) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11216124835161333661712) (lf 100064014286876) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5436465223) (lf 8855464086054305038408) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 7305631310497920057364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1946329101) (lf 1080963975187660854) (lf 1946329101) (lf 1946329101)) (node (lf 135801968320663) (lf 7379508371979579588652) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 8486529214475047567450) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3514795) (lf 101165405241370) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3162431) (lf 936856486981271620) (lf 13221798021)) (node (lf 11611185285) (lf 1035911484024258584) (lf 11611185285) (lf 11611185285)) (node (lf 106115288670369) (lf 8486484157588052852788) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 8781388844198808289288) (lf 15504007363) (lf 15504007363))) (node (node (lf 1140957193) (lf 3342703) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511147) (lf 8486511163792654336024) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535120453641) (lf 1035933474257207360) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 7453178237092054122508) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 819742003801809030) (lf 131948911755275) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1466419) (lf 1026930672914726940) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 136347495612492) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763))) (node (node (lf 14966595743) (lf 1026930672914726923) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297241) (lf 8412616112101741101100) (lf 136901614297241) (lf 136901614297241)) (node (lf 6107521051) (lf 1117015861346893920) (lf 6107521051) (lf 6107521051)) (node (lf 3244303) (lf 792721501253402656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205143287027277830) (lf 3260741) (lf 1071978769453793374) (lf 9740205143287027277830)) (node (lf 11745419427) (lf 8486313005409049673752) (lf 11745419427) (lf 11745419427)) (node (lf 13624713411) (lf 1080962875072053300) (lf 13624713411) (lf 13624713411)) (node (lf 6913024039) (lf 999900281473581064) (lf 6913024039) (lf 6913024039))) (node (node (lf 14026940553) (lf 3359103) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 900814488306286620) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 8855464081656258527296) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 8781397853597086302220) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 88520954929301) (lf 1053936877918584843) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347856916) (lf 123151745466396) (lf 169328347856916) (lf 169328347856916)) (node (lf 132506252353737) (lf 1117018059967332428) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577781943) (lf 828755799991205910) (lf 16577781943) (lf 16577781943))) (node (node (lf 87046201075363972919820312) (lf 136348502523980) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819259563) (lf 981879285223211052) (lf 12819259563) (lf 12819259563)) (node (lf 630813) (lf 5460866824533992112136) (lf 630813) (lf 630813)) (node (lf 3162395) (lf 8781541979780278698016) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 828753601907441700) (lf 155653)) (node (lf 123705863954585) (lf 125353386082390) (lf 123705863954585) (lf 123705863954585)) (node (lf 104466222563482) (lf 1035922480751755308) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825498701855) (lf 630578720528236552) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 10268844169) (lf 3260743) (lf 8191246185913173721150) (lf 10268844169)) (node (lf 15503646887) (lf 7379517368183718068248) (lf 15503646887) (lf 15503646887)) (node (lf 15235342531) (lf 900819986133090358) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 8781505937789120135176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 1053936877918584860) (lf 3154468903) (lf 3154468903)) (node (lf 110514207752328) (lf 9150666030031676768320) (lf 110514207752328) (lf 110514207752328)) (node (lf 110621361578709332567638062) (lf 909828289194442764) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 101715094462601) (lf 819754091852234763) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973625493) (lf 8456421404) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229322158224) (lf 1117021358502264908) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17181909238) (lf 855785094336987158) (lf 17181909238) (lf 17181909238)))) (node (node (node (lf 1204359) (lf 3326247) (lf 999900283486847014) (lf 1204359)) (node (lf 2886000675) (lf 1080987063388209163) (lf 2886000675) (lf 2886000675)) (node (lf 11732417495893667069982) (lf 8486367063997741006900) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610177917086) (lf 6051207670890045292552) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 94567664820356) (lf 3178841) (lf 999910174259609674) (lf 94567664820356)) (node (lf 101166211170440) (lf 8265042148516679974936) (lf 101166211170440) (lf 101166211170440)) (node (lf 15369543813) (lf 8412697182392592056374) (lf 15369543813) (lf 15369543813)) (node (lf 8121098343) (lf 5682263784414951669772) (lf 8121098343) (lf 8121098343))) (node (node (lf 29138736029715) (lf 1035911486239457304) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 98964502642716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128657491869899) (lf 109959619199048) (lf 128657491869899) (lf 128657491869899)) (node (lf 1974385) (lf 7305586274501646270484) (lf 1974385) (lf 1974385))) (node (node (lf 10671579283) (lf 900819985864507403) (lf 10671579283) (lf 10671579283)) (node (lf 105015777091751) (lf 1117018059967332380) (lf 105015777091751) (lf 105015777091751)) (node (lf 14094467220) (lf 1080989262411497558) (lf 14094467220) (lf 14094467220)) (node (lf 17248952545) (lf 8781541974282720559126) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 855780692129726512) (lf 4630683653)) (node (lf 29140078338053) (lf 1117024658043895920) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926222913568) (lf 1080962874132234292) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564843680) (lf 6272613635771236352008) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1302673) (lf 3228009) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 1026904284635775000) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8486430125394151096454) (lf 900825483691229248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245323) (lf 6051207673089068548108) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 84022336846697872777953286) (lf 5100503051) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 1008911876090232860) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731147) (lf 9150620998433449492552) (lf 7449731147) (lf 7449731147)) (node (lf 9445818464107209818288) (lf 828753600833699860) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 4228128799) (lf 105562176585792) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651826838) (lf 819749695282135084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 9150639022727563657306) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 7305649331493499338784) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3350935) (lf 108863999901766) (lf 581639)) (node (lf 99517413499013) (lf 6641602569237720039448) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545760) (lf 8486511179185817124916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 8781397851398063046664) (lf 1876069) (lf 1876069))) (node (node (lf 3288473609) (lf 3391859) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 8855464059666025971736) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 1008911876090413120) (lf 5436416069) (lf 5436416069)) (node (lf 16175177901) (lf 6493974566855176880140) (lf 16175177901) (lf 16175177901))) (node (node (lf 48929945346069) (lf 810742494416699403) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282405043) (lf 109959619084316) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1117012562409111628) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 8781370837496880168982) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579351) (lf 109960223506504) (lf 14966579351) (lf 14966579351)) (node (lf 16711622837) (lf 1008900880974053420) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 9150666049822886068324) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 936849888300892192) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548871) (lf 3211553) (lf 891802892078989348) (lf 548871)) (node (lf 123708011454617) (lf 131948912230411) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581245) (lf 7379517383576880857140) (lf 1581245) (lf 1581245)) (node (lf 69825364418639) (lf 5903624711100845686792) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7379382255801213173892) (lf 3195211) (lf 8191291221909447508030) (lf 7379382255801213173892)) (node (lf 11879637157) (lf 9150404799263056248856) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 8191237149027105013768) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812127763) (lf 774702701744422923) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 819754091852234780) (lf 7449468967) (lf 7449468967)) (node (lf 50033081294923) (lf 1008916274136842312) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090831) (lf 7305766414088694906892) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715631349897) (lf 98965106901044) (lf 101715631349897) (lf 101715631349897)) (node (lf 846776247694688404) (lf 1080983764853276700) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1080987069898621072) (lf 136347898544204) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17181909176) (lf 101165136805910) (lf 17181909176) (lf 17181909176)))) (node (node (node (lf 1597587) (lf 3260715) (lf 8191210143922015158310) (lf 1597587)) (node (lf 11476967587) (lf 1035953267681312868) (lf 11476967587) (lf 11476967587)) (node (lf 12953575599) (lf 900818887292551220) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018385) (lf 828744803935240200) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11543879812) (lf 3162463) (lf 11543879812) (lf 11543879812)) (node (lf 10994466657705893576714) (lf 9150485864056349065240) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 47834058006599) (lf 981884782781349942) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584129097) (lf 6272559594774731063308) (lf 7584129097) (lf 7584129097))) (node (node (lf 10182728842672787832836) (lf 83571944439832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737416605713) (lf 981884780365135900) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388921869) (lf 981894678385999944) (lf 44535388921869) (lf 44535388921869)) (node (lf 7583965233) (lf 7305604288900155785236) (lf 7583965233) (lf 7583965233))) (node (node (lf 18143888236565) (lf 981884783385329718) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802102669479) (lf 126452293746716) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 1117024657037197398) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 8191291199919214952470) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3473717) (lf 882809992917844030) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 810731499300290584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389089) (lf 1008905279020646452) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 7305631303900850290696) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433735) (lf 3391851) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 83571340132376) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 8633977051981774651456) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 7231799293808627335180) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 87421443301523) (lf 123151744991243) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607917) (lf 1080969471201902620) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448523) (lf 9150666034429723279432) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 7453376399873705295892) (lf 811059) (lf 811059))) (node (node (lf 6375596059) (lf 1008911876090232843) (lf 6375596059) (lf 6375596059)) (node (lf 101717107974297) (lf 7379562415175108132908) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769369) (lf 8486529217773582450784) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 7305658338692754096160) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3473729) (lf 111063023157322) (lf 1630343)) (node (lf 1368103) (lf 774702707247513624) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 8855464075059188760628) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 7010555456314998652936) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436219409) (lf 3424633) (lf 5436219409) (lf 5436219409)) (node (lf 130303739076749) (lf 9150620972045170425880) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899512329) (lf 9150566950839874437184) (lf 4899512329) (lf 4899512329)) (node (lf 62129856929895) (lf 8191075021639542636556) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143619751945) (lf 900814488306286603) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499315) (lf 125351037075484) (lf 1499315) (lf 1499315)) (node (lf 101553310987325458780586000) (lf 1053965465221333068) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 738672808166719510) (lf 8523800663) (lf 8523800663))) (node (node (lf 35736342732825) (lf 125353386082380) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184537) (lf 1080958476085723180) (lf 136902151184537) (lf 136902151184537)) (node (lf 120410617757850) (lf 9150666050922397696102) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 7674701306558673305632) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 792724799788285990) (lf 286739)) (node (lf 1008911880453079192) (lf 1026940570868416602) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953559213) (lf 8486322028001467220020) (lf 12953559213) (lf 12953559213)) (node (lf 105785658223678075989245982) (lf 828743704423596040) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 614411) (lf 3211601) (lf 891820484265033796) (lf 614411)) (node (lf 11879637129) (lf 8412580072309605793816) (lf 11879637129) (lf 11879637129)) (node (lf 11953940559313576148996) (lf 1008906378532192310) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846502) (lf 8191246156226359771144) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161191059) (lf 83571944030232) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 98961818288156) (lf 12819243183) (lf 12819243183)) (node (lf 99739700883462732043010058) (lf 1080973869248512072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994831) (lf 891789697939456012) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 828746454143238280) (lf 1026919677798285323) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11437260579116744491030) (lf 1035951066443415580) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794259) (lf 1080983764853276758) (lf 1794259) (lf 1794259)) (node (lf 17181802684) (lf 855766398478565398) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 872488965) (lf 3440941) (lf 8191246172719034187814) (lf 872488965)) (node (lf 12013854883) (lf 1080989263955099748) (lf 12013854883) (lf 12013854883)) (node (lf 12819292335) (lf 8855337974269622157364) (lf 12819292335) (lf 12819292335)) (node (lf 53332287299617) (lf 8191029983444245594120) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 253963) (lf 3342687) (lf 253963) (lf 253963)) (node (lf 10994736874783047434250) (lf 1008889885857775640) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 98531217821732469624815622) (lf 8855464076158700388406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621361844068073544) (lf 7231790286609372577804) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 10268876933) (lf 98959536390155) (lf 10268876933) (lf 10268876933)) (node (lf 11216124826914795126800) (lf 1053942375476805660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436448781) (lf 9150593976835685220424) (lf 5436448781) (lf 5436448781)) (node (lf 141303419363537) (lf 6051252713483388846100) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 18143888187405) (lf 1026920779659116598) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642742935) (lf 1117024657037197340) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 8855446081551400173658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 720660608680460314) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 1071961177267748926) (lf 13221601413)) (node (lf 125905692565667) (lf 981868287690506264) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557171377) (lf 98964502921268) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 6272631650169745866760) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695919) (lf 3244399) (lf 1695919) (lf 1695919)) (node (lf 1351104630041640972) (lf 8855419023669752184856) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 40136939708425) (lf 981890277923455040) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690218) (lf 675616915825278988) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 6715326495144419672198) (lf 128649974218763) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686353) (lf 109956934729756) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 125351037157452) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 7305604289999667413014) (lf 2023635) (lf 2023635))) (node (node (lf 10805829787) (lf 981894678989979720) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184567) (lf 900814488574951468) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449987383320) (lf 1035951068054077536) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326221) (lf 7305676353091263610912) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 1071971072872398928) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 810731500911099928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5570650179) (lf 9150620987438333214772) (lf 5570650179) (lf 5570650179)) (node (lf 1062975421309026468) (lf 891813890416492552) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14026940557) (lf 3187075) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486540) (lf 1116976278928293912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286921) (lf 8855446067257749012544) (lf 5973286921) (lf 5973286921)) (node (lf 62129856897071) (lf 7305658327697637818380) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10330573015638421454868) (lf 1008900880973791243) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1466515) (lf 136347495530524) (lf 1466515) (lf 1466515)) (node (lf 123709085573321) (lf 1035953265466703948) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 747680007421476886) (lf 7986667575) (lf 7986667575))) (node (node (lf 53330676293657) (lf 128649974611979) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819341467) (lf 1116987273641639980) (lf 12819341467) (lf 12819341467)) (node (lf 745501) (lf 1080992561886003306) (lf 745501) (lf 745501)) (node (lf 3326231) (lf 7674737335355692335136) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 891813892429758502) (lf 1106053)) (node (lf 1335331) (lf 1026943869403299936) (lf 1335331) (lf 1335331)) (node (lf 35738356211743) (lf 864790089602433076) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708908190) (lf 666607517547266056) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 8781560015069509140550) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 864774699795087384) (lf 12416491657) (lf 12416491657)) (node (lf 15369543875) (lf 1080963973643862070) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 8191291192222633558024) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 1008889888475185176) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 1035926877187244060) (lf 16040452267) (lf 16040452267)) (node (lf 129207314800843) (lf 1008916274136924232) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 5682272796012252938260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404098780955983101962) (lf 1116991672695062580) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11437512784544503480342) (lf 123153758814236) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698569875) (lf 1080987063388209238) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 7674728322658879438870) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 891806190613872682) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 125352782102539) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356162593) (lf 1008905279020564532) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 7453178234893030866952) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 647199) (lf 3391845) (lf 647199) (lf 647199)) (node (lf 15772000427) (lf 1116976278525280280) (lf 15772000427) (lf 15772000427)) (node (lf 127007083520195) (lf 1035927978309894198) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098570) (lf 666609716570521612) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1237015) (lf 105557411463179) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 900825483422728220) (lf 11879702701) (lf 11879702701)) (node (lf 6376005711) (lf 9150611991234194735176) (lf 6376005711) (lf 6376005711)) (node (lf 141303419117745) (lf 7674566191972782178324) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10477894764999764770828) (lf 1080963973643681803) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7010591510958326464662) (lf 810742496027377708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 8855464095949909688410) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 999900282681540634) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3211583) (lf 107764488273988) (lf 1105927)) (node (lf 15369347237) (lf 1053925882802176024) (lf 15369347237) (lf 15369347237)) (node (lf 141300197695665) (lf 8855419039062914973748) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 828753600028393480) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731789) (lf 3375473) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 8855446045267516456984) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286983) (lf 1053947873035124800) (lf 5973286983) (lf 5973286983)) (node (lf 16175177963) (lf 7674539165976971395084) (lf 16175177963) (lf 16175177963))) (node (node (lf 819742003734659206) (lf 136347495137287) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 1035937872303685660) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 8456421452) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 7010483406417541988374) (lf 1728691) (lf 1728691))) (node (node (lf 10671579287) (lf 1035937874518523976) (lf 10671579287) (lf 10671579287)) (node (lf 12953526453) (lf 8486403088396713525292) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 8855473108646722584676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 8191147090228696973344) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9731907717) (lf 3342661) (lf 7305793463174249873470) (lf 9731907717)) (node (lf 12282290339) (lf 8855247886883911794712) (lf 12282290339) (lf 12282290339)) (node (lf 14161584323) (lf 1116991672091082804) (lf 14161584323) (lf 14161584323)) (node (lf 7449927751) (lf 1071957875511640072) (lf 7449927751) (lf 7449927751))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 94563100622876) (lf 3288719403) (lf 3288719403)) (node (lf 114912455598217) (lf 9150611986836148224064) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076833839) (lf 7305676342096147333132) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 84122774184073) (lf 1080958476085461003) (lf 84122774184073) (lf 84122774184073)) (node (lf 169328347742228) (lf 125351037157404) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085524113) (lf 125352782102604) (lf 123709085524113) (lf 123709085524113)) (node (lf 136356019617974) (lf 7305676347593705472022) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 87046201075363972919820304) (lf 136347495530507) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819259547) (lf 8855446056262632734764) (lf 12819259547) (lf 12819259547)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 909815091565248544) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 765702102512386084) (lf 286725)) (node (lf 123708011454623) (lf 125351037157387) (lf 123708011454623) (lf 123708011454623)) (node (lf 104466222497946) (lf 1080958477025542188) (lf 104466222497946) (lf 104466222497946)) (node (lf 52232909938767) (lf 8190984947447971807240) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 110511187435657) (lf 3293511) (lf 8781541996272953114686) (lf 110511187435657)) (node (lf 127005875298467) (lf 8264961083723387158552) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161633475) (lf 900819986804178998) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 7305793433487435923464) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 1080958476085461020) (lf 4228243499) (lf 4228243499)) (node (lf 114362699792520) (lf 1080969472141819968) (lf 114362699792520) (lf 114362699792520)) (node (lf 110621361578709332299202606) (lf 936849886958714892) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 88520954912905) (lf 900818890580885556) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571364) (lf 1008926169741606940) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1080978823360086160) (lf 128651317035084) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140754200477880) (lf 891813891356016662) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1335431) (lf 3162411) (lf 1071957877524906022) (lf 1335431)) (node (lf 3422871587) (lf 1117015861950873696) (lf 3422871587) (lf 3422871587)) (node (lf 11732696719620923834398) (lf 8855301945472603127860) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297))) (node (node (lf 9664831620) (lf 3227993) (lf 999913472794493008) (lf 9664831620)) (node (lf 101166882275464) (lf 8412616101106624823320) (lf 101166882275464) (lf 101166882275464)) (node (lf 1026930679425286276) (lf 8486484158687564480566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584145481) (lf 5903624713299868942348) (lf 7584145481) (lf 7584145481))) (node (node (lf 29139004465171) (lf 1080947482513244184) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 900819985864507420) (lf 1450033) (lf 1450033)) (node (lf 128657491845314) (lf 8265123239698251857992) (lf 128657491845314) (lf 128657491845314)) (node (lf 7584211025) (lf 675621313871790100) (lf 7584211025) (lf 7584211025))) (node (node (lf 14698143899) (lf 100064618446902) (lf 14698143899) (lf 14698143899)) (node (lf 105015777091735) (lf 125352782102556) (lf 105015777091735) (lf 105015777091735)) (node (lf 1605780) (lf 1117018059967332438) (lf 1605780) (lf 1605780)) (node (lf 17248952513) (lf 7674755344256643710998) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 891809489148756016) (lf 4630814725)) (node (lf 55528894341157) (lf 131950456062064) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421881) (lf 1116991671688069172) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589553824) (lf 6493974564656153624584) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 1433745) (lf 3309929) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 1035911484024733720) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 900825484362317888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407546245291) (lf 6272568601973985820684) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 84023517438318590189256710) (lf 9060401180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460909) (lf 1026926274868150300) (lf 12953460909) (lf 12953460909)) (node (lf 6375989319) (lf 8855491107652069310536) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011731607728) (lf 6494019607249497178132) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 6375612447) (lf 105558217064459) (lf 6375612447) (lf 6375612447)) (node (lf 9076653868811560468630) (lf 8855256905078282829868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 9150666044325327929434) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 7674584212968361459744) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122439) (lf 3375425) (lf 999907981276201030) (lf 1122439)) (node (lf 125905692565637) (lf 7379472332187444281368) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602264933595480224) (lf 9150593965840568942644) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778560549) (lf 6494019600652427411464) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957257) (lf 3252619) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577765) (lf 9150611964845915668504) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 8412697187890150195264) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 7305631306099873546252) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619768329) (lf 819749699241558060) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 5771984924) (lf 1482931) (lf 1482931)) (node (lf 62127843418185) (lf 119855223881804) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 6272631657866327261206) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966841503) (lf 9060401228) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 1026915279751970860) (lf 136901614280857) (lf 136901614280857)) (node (lf 122060489244874) (lf 1080989263351119972) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277077) (lf 101165807894560) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 999889283538681892) (lf 155659)) (node (lf 123708011454609) (lf 136348502523990) (lf 123708011454609) (lf 123708011454609)) (node (lf 1548469) (lf 819754093328646196) (lf 1548469) (lf 1548469)) (node (lf 69825364418591) (lf 6051198663690790535176) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 106507) (lf 3244363) (lf 999903577189843006) (lf 106507)) (node (lf 12416508069) (lf 7379562404179991855128) (lf 12416508069) (lf 12416508069)) (node (lf 55530505183301) (lf 900819989488533558) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 7453376393276635529224) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 819738704125280280) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 864790088797028380) (lf 7449600047) (lf 7449600047)) (node (lf 58829174317131) (lf 1026930672914759752) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192090799) (lf 855760900920426508) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6789122479188201341064) (lf 98961818288139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 1117012562409111580) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728595) (lf 1008926169741606998) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 999900282413105174) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597603) (lf 3309867) (lf 8781505954281794551846) (lf 1597603)) (node (lf 12013838499) (lf 1053967666190827620) (lf 12013838499) (lf 12013838499)) (node (lf 12953575583) (lf 8265042163909842763828) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018337) (lf 7010438362724686807048) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 253969) (lf 3244383) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 900803496814116888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687899719) (lf 8412724203990356328502) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121000009) (lf 6493920523659648335884) (lf 8121000009) (lf 8121000009))) (node (node (lf 10268876947) (lf 83571339624459) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446957) (lf 1008906378532012060) (lf 62126769446957) (lf 62126769446957)) (node (lf 42336231399437) (lf 8412724213885960978504) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792661942320) (lf 7674539170375017906196) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143888236557) (lf 981884780365135883) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802102669463) (lf 1080992560946429980) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470487) (lf 131949851967574) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 999881586957287446) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 891817192172601406) (lf 13221568645)) (node (lf 11611185315) (lf 900803493189877784) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744825) (lf 1026919677798563892) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181459523) (lf 7674566185375712411656) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695879) (lf 3457387) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 8265123213309972791320) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 9150485886046581620800) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 7305586270103599759372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 100615582834835) (lf 125351036682251) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030833297) (lf 1116998268757737500) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448519) (lf 1080973870188331080) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 891794095985967124) (lf 679987) (lf 679987))) (node (node (lf 4228112407) (lf 109956263641095) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297269) (lf 864785691555921964) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426767385) (lf 8855464099248444571744) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 7674593220167616217120) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3522881) (lf 999910180299456586) (lf 1122313)) (node (lf 56628540203047) (lf 6715425574329711493144) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294659) (lf 9150611980239078457396) (lf 4765294659) (lf 4765294659)) (node (lf 129757741859012) (lf 7305703361494888349704) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (node (lf 6936768500368374268044) (lf 1035911485635477528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973352521) (lf 981890280339488832) (lf 5973352521) (lf 5973352521)) (node (lf 69826572574827) (lf 738667310608580620) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48930482233365) (lf 94567060308012) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282388643) (lf 126450682920988) (lf 12282388643) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 1080987063388209228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 828753600967917590) (lf 8523800631) (lf 8523800631))) (node (node (lf 53328528777241) (lf 125351037075467) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622809) (lf 1116987273641558060) (lf 16711622809) (lf 16711622809)) (node (lf 999919527894007962) (lf 1080990362862747750) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 855771896036704288) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 8781442903887011250214) (lf 548883)) (node (lf 1008911880453079184) (lf 1026940568519524363) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12685058221) (lf 8855256909476329340980) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195727) (lf 7305577260705321746440) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1155085) (lf 3244369) (lf 936856480538820676) (lf 1155085)) (node (lf 12416508041) (lf 8486367048604578218008) (lf 12416508041) (lf 12416508041)) (node (lf 11953940561512800755716) (lf 1026920777310109750) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1071983720075411622) (lf 8781541966586139164680) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403111059) (lf 83567984181259) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 981883680853491740) (lf 16040468655) (lf 16040468655)) (node (lf 99740291179273090748661770) (lf 1117002666804346952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994799) (lf 8191246158425383026700) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 828750302635278472) (lf 1035926879402246196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437512784544503578662) (lf 1053965465221333020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 1117012562409111638) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 8191210135125922136086) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 8781559997477323096102) (lf 1409359877)) (node (lf 15235080355) (lf 1080989262411497483) (lf 15235080355) (lf 15235080355)) (node (lf 12819292319) (lf 9150485879449511854132) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738332016672) (lf 6272586614173472079880) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385035) (lf 3375457) (lf 385035) (lf 385035)) (node (lf 11745468587) (lf 1026904284635693080) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768226848774) (lf 9150611981338590085174) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621361844068057160) (lf 7305577262904345001996) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 12147957909) (lf 100064618266652) (lf 12147957909) (lf 12147957909)) (node (lf 91882494649641645491191824) (lf 1080963973643681820) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1695823) (lf 1008916276150272072) (lf 1695823) (lf 1695823)) (node (lf 141303419363505) (lf 6272613642368306118676) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214830101) (lf 1026920777309929483) (lf 2214830101) (lf 2214830101)) (node (lf 135802505322663) (lf 131949851967516) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511405016791359471638) (lf 9150593986731289870426) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 891820490707484740) (lf 11074183301)) (node (lf 125906229436579) (lf 1008889885857382424) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557171361) (lf 8265123228703135580212) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789603) (lf 6493992579054663139336) (lf 15369789603) (lf 15369789603))) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351106279510409228) (lf 981868290106933272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933703852103) (lf 1008911876090331200) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458493610) (lf 8191029985643268849676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 711652314142883974) (lf 131948911755271) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607889) (lf 981894675969933340) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972619) (lf 126450683002956) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 693636811892932630) (lf 2023603) (lf 2023603))) (node (node (lf 10805829783) (lf 1008916276754251848) (lf 10805829783) (lf 10805829783)) (node (lf 12416639129) (lf 900814489246040108) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 9150666047623862812768) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 7305703374689027883040) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 122058139484248) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 810731501582188568) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97322144410151951708749891) (lf 1035926878798266420) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 129757741613220) (lf 936849886690279432) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10805715081) (lf 3219847) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 819749693805658140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 1008911878103760960) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574799) (lf 7453232280287582666764) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573015638421454856) (lf 1026915279751708683) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1482805) (lf 8456339484) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 1053967664244621388) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130791) (lf 8191102048734865047574) (lf 16712130791) (lf 16712130791))) (node (node (lf 87045020344130017658339344) (lf 131950455947340) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12685041835) (lf 94566456410156) (lf 12685041835) (lf 12685041835)) (node (lf 794701) (lf 1117021358905032810) (lf 794701) (lf 794701)) (node (lf 3408153) (lf 891800693055733792) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 909828290939273254) (lf 1204357)) (node (lf 2617548835) (lf 1026943867054456843) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956087) (lf 864790090273521716) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269373598) (lf 8191020976244990836744) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 936857580050448454) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 900803493458673688) (lf 12416589961) (lf 12416589961)) (node (lf 15369576645) (lf 1116992771199696950) (lf 15369576645) (lf 15369576645)) (node (lf 7584145509) (lf 999873890375893000) (lf 7584145509) (lf 7584145509))) (node (node (lf 14161240211) (lf 1008889885857349643) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 1053941275965161500) (lf 12819226791) (lf 12819226791)) (node (lf 129207314768067) (lf 1026930672914841672) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913600174) (lf 5903633724897170210836) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 85232590831888008332066826) (lf 98965107228724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 1035953265466703900) (lf 105015777091763) (lf 105015777091763)) (node (lf 14161584277) (lf 1117015860944044118) (lf 14161584277) (lf 14161584277)) (node (lf 17249018097) (lf 882787996242837526) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 936849889374634032) (lf 2483134469)) (node (lf 1351717) (lf 1080990363466727526) (lf 1351717) (lf 1351717)) (node (lf 175926223028272) (lf 1026919677798481972) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589668560) (lf 693629115311538184) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 647215) (lf 3424613) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 83571340050456) (lf 11745452195) (lf 11745452195)) (node (lf 127007486189767) (lf 9150666024534118629430) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098538) (lf 8191020978444014092300) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 30238650343447) (lf 109960223064092) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849709) (lf 105558217064476) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449747535) (lf 1026930674659786824) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837136) (lf 720657310145576980) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1302559) (lf 1116992772206690358) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 8412526040109193527340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 9150612001129799385178) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 891797394520850458) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 3244351) (lf 999906881764573252) (lf 73735)) (node (lf 12148056197) (lf 1080947480969052184) (lf 12148056197) (lf 12148056197)) (node (lf 141300197630113) (lf 9150566944242804670516) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442819) (lf 7305658325498614562824) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288473613) (lf 3457393) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059301) (lf 9150593950447406153752) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933166964745) (lf 1080969471202000960) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726117) (lf 693631314334793740) (lf 15906726117) (lf 15906726117))) (node (node (lf 1253401) (lf 136348502523932) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 1053952271081603100) (lf 3557187603) (lf 3557187603)) (node (lf 16040845519) (lf 1008926169741606988) (lf 16040845519) (lf 16040845519)) (node (lf 135255098540210) (lf 7305631311597431685142) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12819095707) (lf 1053952273028038728) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 900814491930394668) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245066955) (lf 9150621013826612281444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 8781442900588476366880) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10268778629) (lf 3162439) (lf 7674728344649111994430) (lf 10268778629)) (node (lf 15503515811) (lf 9150395792063801491480) (lf 15503515811) (lf 15503515811)) (node (lf 15235326147) (lf 8412580088802280210486) (lf 15235326147) (lf 15235326147)) (node (lf 7449927719) (lf 7305766411889671651336) (lf 7449927719) (lf 7449927719))) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 981879282806915100) (lf 3288719399) (lf 3288719399)) (node (lf 114362699792580) (lf 1026926276613275712) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826438324303) (lf 765688908372852748) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101715094462613) (lf 1116987274648551468) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740181) (lf 126450683002908) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178546321) (lf 1080990361923141708) (lf 132505178546321) (lf 132505178546321)) (node (lf 2039929) (lf 765694405930991638) (lf 2039929) (lf 2039929))) (node (node (lf 87046201075363972919787536) (lf 8456339467) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819194011) (lf 8855464070661142249516) (lf 12819194011) (lf 12819194011)) (node (lf 53332690034775) (lf 6272523563778688778248) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 936836689329520672) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p41086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e291dc881111b23dc44652398622035a3ebc05f01821f5c47a87c100ee001c8b9434f869e035a8cdc0fd042518563cb8614910703048cd81468fb703043eb87db11ea239c3e0888300ea0024258523381821f5c3ed88f511ce1f044419233096148de035831301ad48d6273856ca453072c0489228a467002403b52318c4e15c2917c0fd0c8d48b62a88624a4570e4c4115229821a489e1c991bea44b00d404f52238f8a20aa910c0e50a82482a90ec53900be11cc90e521f80be487626d84b2a43703942a3868124154866449856e8fc31f8406052178f2e10a290ac0c10fae23d43e08076a427017c0b38146a4231aec28c520f8c624372906c7c5112d482e27087b180be1ec2904c7d7018145ce8b98272a3ef47dc06048e591f223943a8520380be480a903c7c5107d4816071807b80be01ea901c03900e548060b380e305fe208a8ffc6790e4547f602f9190a3f7017c01d84ed00e947e621e8338a30318c42b8482380be4694459882304e200540039180a34b017c3e487f3234946668cc8276a3ef1f74430c8d710c1460e060918303fd47d63f787fe905f22cc41751f3862e1c8a43cc8e710f147c608791c89113219444447d98fb2030286ec0c10ae243743eb51ef862e1cfa8f6d1df088947ae02f80db013601d48f4c7c50fa1479e0868144855b024c15651e58fde203a8f1c89d10ca1f528f0c20d0c8d477e43588ed91de23b23efc7df0181241645188bb120947760b0837aa3b70dec8ecc1230b45475e14683bea2b7456c1bc51d58eda180c3ce51d389f216828e8c0f122d123ee47e88fb22bd2fd65fc860917e9473e2a980d6a39b157c310481b81de206a8e5c0c522d1472603481e3074e05528c3c0c1230e20a2413c8f5104d471e21d8338a38b239c40f51c3901e1f1647387c4a377018c8dd51c182ce07da8dfc0610182466c0a551bd9052467c19a50ff809643fa8ddc03700e51f3e47b87cea2db45b419a51b9891a16828d4c09300c608948d482af103a46de47b8828a333466440f51b581ea02a28d9c0632351465606f82cf0669206e02480a48f6b153429247ad9036208c3d687b50f82221c8ca51b18fb603023d8c0c10fae1f6c3d687b10f82220c8cad19500ed46be06084b30fb646b64738882a357208c4598886a353089413951a788e616c425c51a580e600140a251a381360ccc8d0c7cf233f23dc41e519d8a9a035a8cbd19701811fbe47387eea3371fbc8ccc8e70fb5465e3ee90fb0289210e3da8842a32b002425947eb91ea1faa8c9c0610072038c0b3919180e645ae060916b0f81200646b8800a31f13dc253517da2fa206a8c6c1c90289462e47a881a8ffb23dc3fe487f91ea21fa8c4c0c10ffa461e47b87d8a30b202c0fc5183a2d6202a3f8c7f111ae20828c0c14500e645fe3f5917d91ea1f028bdc80d22f323dc3f151778f6a208a8bac8ff119b23e44665173904603043da87dea2e30894138516f866645b6060883b22d723d43eb516980a2029246fc3d90f0d1ee63dc88dea2cf127c2d0516584c244628b1c55b0c4921662ad863e8f7b1ef442c47bf8f7e23ea8b0c08b054d457e3b1879ca2bb1e041bd915b91d6212647c88488f7f1efc4748780a2b30c9c21f45b38ee212bc2d9515786ca0e228aac0d50c45454e3bc87a307aa1e228a8c79f0f0d453e3cf8784a29b1d8c3c0514ba1ea00c28a4c76f0f39451e0fa8440a28b219c428c8fd10a1450e1f38388a27f04f40c8484b881e44fa3dbc84b08821edc435514191f623f4423513f87c644e289ec35d06f544ee0458506a2730d9c09b8388a26f05041cc51358f460fac3c447f9823e04743af47bb8f761fe2899c79308cd44c60a08fa0a25f1edc42a8398913f23f444f512d900e0d5e477884a868b0d5c1a280d68cc700ac0168662a25708ec18e82c4a25305042da512786320b12892c75311bb1e843c2458d91f623f446e45838b0603242c651238ede107c1cb422f845e08b42045121880a1024116911f86360b1288ec381022604ea86cc48121b1446e2aa84810a5144661ee911788260e1a88ac10f027544468889113a2261a7c3558d80a22736243508d7ea22335ec6bc86a51ae93ffe8888ff709b23ffa888c4ef09ba3fd2886d10d1d361364749510f8f421e32886c4ef09ba3a42885c3352213206c47a883aa20f104420451058ab6079430e485b91ea216a881c4150f29440606480d30425130e03684c2a1ff019c07b8187011943f644290fb91ae1fc287cc40f06ce0e1a87bc0cf006143d611782310ebd43ce0368555098543c62ab8528a1df1cfc3a4831721db157c06b50eb8f461e32874c7770f15439e07b81d70302084a456c8f51159086e06180cb042d085610d80c50429439631d85510b15438e0688216a1c303f41ac50df8ada21fc86ec8f51125436e18b8720a1b31554290463d8c7a1e5286bc6390f2943561308676a1a71ea43ca50d188f6432230fc54f00da13dc23c84c48c37187c069861aa19f076c31d85510c414336033854f09f61312865c06701f613f404650c98a9a1482863c54f09f6130a862c7690b9a1e0245ec8f91179430e34790aea18315d42be80d6a17f1e6c85ec8e9217723f447d50b98ece171c3c050b78f420f6c3c450b5823e06aa859c7690f0142c62cb8599006142be1198319051542b62b3856b1ae1) (ReplayFast.packedGroup 6 0x49b22f0c5e121694cbe32c871ea65b1c9c33e8702a657026c96281f8a65343ac8878216a64f055c992c3d702b94c8e0e7839302894c8623c92b6a63f03840208533013d4aee36f92baa37b0b2411091bca63b0154054531b8b56052a98cc03900ed49d63309274a62f00b4089811509964c56342868b0ebd4c4e1128305056a20ac8e28393247d4c4618a8358a61f07641084485890a120c3af518781260c1c8c3530d89c21a0403c930ba2fa1f728f3c39323ce1fc4138445f8726041c91f87f10289116622f84590f294c262a784c4a60f17fc0fc5305843e480c8be8270a6071d4c3c351aba35609d2980c365070d4bfe2ad84caa5fb14f445d52fb80d2078c06b52f98c76086297bc4550f294bd601a84e70a6601d4979d1e901394bc60bf813aa5df060c10852eda28a10fa975c01d014d4ba6329866ea5cf0d1c40d525d80d2497239ec73d0e761e52972c6490cd14b8e01a8072a5c30c248d852df81aa161296ec5d703454b6e31d8216a5b314fc45d52d7821a0672172c0f300a60b9405452d5885e035a969c31503ce494a968c1e721d94b3e31a856ca59b11bc25852cb8e1a035a964c10f02b94b1e33c84c4a58b1f3c40652c38fba006425952c18abe4a5295fc3b907661d7a95ec2ff0cfe1ca438150ed864643b295dc6530db146ae8d584b6a573196434c52b78ab6130a95ac53301393c4e3408f12a56706cc09652b18a9e130a957c379109221a421f52ad8c6a07e200dc14721f6006a955c54f0b090bb62f6862485d70bb41758794a55300bc253510b85fe19fc394910b0fb94a9e2d8814aa30b22ec8c2521991764862952c02b04d54a8e09687e700354a8636c86530cc209aa94fc47909954a7633c84caa1eb43d4135529b8f8a01da94cc55d08f21312909c0e509e2484a94bc751108d4a561918720a52711bc25952918a9e132a947c1e3251b043c0aa528b8af61d22944c32305e7157406b42ef85e61e4c17751bd85fa46f41575287912615b2942c02b02320e2413552838fd64632940c7c500e549fe23c84a6a4af014405652358dc20bd2914c7e50259489607f8212a44321bc220447d88fe11f43af521f839a22ea90dc07322fe4632909c72b0a7e15ba908c323087148264288846a4031e7c3c651a381be00fc16791a2a3f303fc2c251f782ce46321e2c05123ed0ef61de8757078947ae13b91ab096546a61c88225247e469e40e91b70569182e0e9860aa347023c8d1517380c645ca8ccc0632331464e04a9220a3030bfc90d47ad80ca1eb247ec1c3232523e6073923491ef14f48c048f5860247e2477c095242118562a5861491cf0c2c91448e38a86469a470c08f23d5236e036925691b3070c90948d783864802469c53b243d233e047922491970c148d4407780be01da039c05f00e501e602f807880eb017c03a419d81220672138c06304e1027e047809e8567024c15942af81260aba0cfc091033d068e04881a2896b019425a44b380ca12ca04dc08f0135145e04a85168963019425844b980ca12e225bc065096d068604881a084eb018c13a427980c609e213bc06304ed052e030814a828f01840a3414980c205220a2c0610289145604a8514813b023c04e40a1811e028215ac0930569146604a85188563024c15848a191de228242ac8ef10a922fe47788be906723e4419480591f22012462c8e71189229e47388a69033239c40c47e591ce1f9245dc8f52411222e47a88d290e323d4445486f90e221ba427c871109d20e64388838901321c44044477917611da451c8bb1145232647088ce91832384460475191fa1d42463c8fd1195219643288da916b219446448b390ca22d2455c86511552276432889c90fb219443e48b191662362454c8b3118d21de46b88b090e7235c454481191ae20423d7c8f70f5d205e47b88768f6723dc40b475191c61d4223bc87308ed006e3d9801a8f5f1ebc00d523f80c648fa8c6c10d00c2463293ec40f2271447602b911ca18f01b486350e581fe4392861c06b21850a2e035828a898b01b4262415580d205520adc06902b50576034815c811b019c046415980d205620abc06902ad131e03684c6899301b426451f182fe47c293dc777229d43ce24090f2a15f01ac857527982e607e293bc06903ae060c0aa52758cbe00c23f1c7c311ee1f8c096527385aa213441bc8e1106d49c602880a6a37703948dd526f882a0bc2936c06903ae06040aa4829821e046c2d1427380c620ac1398828a4d70c04074843d066549a608c840aa33f467c41451e78396018c1c991e6a4cf012407780a6a3ef03c4053460ba3ee46fc0a5860b0fe6207c21451f78c12181c8fb8428899701b4265526583b618928b8c7ef10bd218e07f8586903f22cc43144698616018c0e5842522e2207c473885e88c311a43c884609123219444847fb91ea1fea931c08f01be0b3c01f809a84e7239c47b8819103e20f412682730d3e0cd2930c1e124a5497e0888030a4bb075c06b5187a30e0ad2865c04f2195496e18e87228fbb018c13940c18fba030292cc0630726466292bc10124ab153c06b5253820249462a880d6a49f0d0406b524d8686035a3f3c8d70fcd492e395856ea49310f40fb5247812646fa922c87f0f81490e3fe8880a4830f5c1df51e5a3ca07fa908c473242146668cc80c0a47f0c148b8523d8202)) (q (ReplayFast.packedGroup 6 0x1ac7bb877f019e030c03d87c90d0222a42c487250d6940b61f594989c6b52641f583d50b5a27240b5949914220f6403680cb00d640d4066890f072610e48424a1187de52624e4c06d00d2019c74f8e350b5a3a521ead499019a032c0338a03205a284474f83d51392526c48c83db087252244d5549b8196030c033815f03ea086472943d580d2019c71a83ed07aa24644d58169291211347294a11a9320fac508532f8d324cbc34d4a1180d228445019499019a032c4e4949b293a24641ed84391356107c7cb549d8196030c034815f03ea08647b1549b9392526450180cb01860fbc10c891903ea05ac801502d80d2284406680cb00d6019c81c8e631eee05ac48c83ed07b6272421c89ab083e40b2a4cd49500d201b4035907720ce3e3c81285ad0f161ddc3408a08a92b033c0658622a927033c0658069292652540b594978c463e3aa4ac0cf0196188c83b5493819e032c03386231cf5524673c81691c59523e13c87f10295523606580c30425522e06780c30b09522603480671c6a0e4c741548780da419aa42c06b00d21de41b683c2a907107c8a49481887e51fe4378906a8fb17dc48a547b90920deaa3cc23f064e0a8a4e1c9d7122607d44e154778d023d7aa3ac40d08cd51ce035806906ca0f0aa38c06d00d651be3288698a8db1f1c44284db0962002403a546b8d9e1b44349533b838a4ceaa34c2ff22e51eb63d687dca8cf1d643ae823ca8cb0b141b6946388221012a30c46f09a212c2a2fc21f28bb0c343ee545b8ada516694d8896a8af0124077808ca8ab008c014802f28a742c42d254518aba1312a27c0c9018e1c8aa26c47b0a41512e2ee81a2a42f074c1879216a8930724086814aa88f01840e887dea88b030c23d8059006105ee0bd8156a887178c86c5441860a09e23a3c0590a0e129a3a1c7430f1e1d1aa1fc11b02b9232e0e7814a8663025435d822522e61f74465882506622194381543d8ab21b2c2448522a76710349d9543b80d2035aa1cca8b0d422a22a1bc40d0f29440e3d49102a5231414948850891bf1de446f543583b24f32a19c6510cdd50c61b58131071950be376864d0d79126e24d84a3006150b620f8440a857015405654299cba406c26a901ca82f404480f86bb204d230e3bb9416909f213c461530b893e14127ced30b00ed3b4e04582a89d9b3e74769852b1d993e76296852f1f39509e3718794a84b1c2c3a0542391822132a10c35d02520deaa0fc545283b1c1c45887dea26f1dd489b53498a824d22a0dc769283544be8978900a83350641cc541b87321e04a0cc7bd11e547a601a807523d2233a76ec1b5035a3b72a0bc7a30f1150560d98eeaa82745fc0a25411847208ec3af540f81260bf43ef540d8c4603142c4540b8a8211cc25c923b0a3150260808588a80f151423986830971501634184b6a80704344415401812a150c45d53ff8616074c8d853fd81e60b7405453fb8ed61e6a9fcc0fd27ef076406b53f581fa076c06b53f3a1624f129f8c04d01194fbe35786ab1a8534ee35286a90d4234ea47dc8fb11d14fb63258668a7d742bc15153e98a5a14ac75a49f393e642ca998d33109614d1675e816b1d453e9607f80f11d751d2e7d2867f1ee50e7629d84db268a12da1cac3950e960e729f3c2c905594f9635d91bca7c700d49f0c52d01394f7e2ee8514a7bb13c42738f9ea7b71a3c14553d9862a10e296bc1c925ad4ef601f93bca7af48a43e853d5a41a15ba9e9d1e901354f4631d8584a79f011409647058d761c129e6c31b01ad1f8e27587e300e94f2e083810d1d49220e0308882a3eb06cc0e4819d23ea051a911d22305594f2602d8030a78f088416682aca78b196c3bd875ea7870324063871ea33f0bf4199919f05594f0617e822105920aba9dfc5490cfa12ca9dec52d059e027c8d0d1a106694eee3958338a773077408b815ca76f156c264539d8aaa4e729dac35710d54ece215836d08054e6e106939aa7630fac87553af84b20e1a1efc13707be0e229d6c7a30f294eae377879aa75316849d3c7590cdd4e9618d8438a74716542d053a18dba1e529cfc55f0e414e7624084c4a737191c321846b25a611929ccc6e70f294e5e3aa85a0a72b1e7c3ca539387ca1e329c8c6e30e914e3e3c287530ce1213e4278378a71b07a4321538b8b2a16929c4c5950b454e1e3d383530e814e1624f85a6a707104c130838ea7031ea431f537f8f4a1e529bec7a50af6191a9bdc35d083e0e629bcc4130f294dde2098388a6eb0af488346c18dde1b029b9c6530da54dc63c987910e7d4dbe0458508a6db1e9c1a9846aa6d34da41bd536b8cae195401853698e961e021a7c5950bcd0cfe19f834ea3bf10443ca49f3a3be11024a9c9f312a54d9e07e821093e717ec4f942d3865e0b4a41cc83905a94d961308386a6c70af436a5361857a100a9afc22d05894d5604a809326a94d761a38462a6b723b43c053598aa24d5e2c080d6a6ab192c361535380c6221c8d69177236200443ee5351812a151445d534f81e2035a9a6c0f52697015405352db81fe4b6a9a4c47309c24d1e2599345a48a01da9a1c1d50bc14d060ed80ff24a14cfe03085b111c643f40a5533d836a026a99dc301087a109299cc03b01ca13b403b53378cb21b4a99ac301087a1f7c40f8424a66700ec26a84b32663491403a526d822e) (q (ReplayFast.packedGroup 6 0x235aa72c7c100e5538e167809ea5ef0e448cc445d88ba4bdaa70c21f04e15376379841f27f540f60658025035528263b3878085b712b450484e1141201b403582db09ea40ca16dca0900da01a416d8f5389ea3e8216dcf53141201b416d8e6989ea411a16dc2db141239a4a5885fd099a01b481e816b02ce3d3c7fb94dd29b618f281ec2ff1412039416d81d11cd252c42fe882324560e4427a84cd00da3d3c84194dd207a1e54a6dd4bf1c3540f606680cb0f5210e2806c0e505fe22ec44187c1000a01ca734d4d9141301b403394db29620b6c03680671cd23a4c0348e330b6201ac73085fd207a537426684d30d023a2c50494bf0d2e1e5439a87a1201939a616d85fd207a537426694e1297e1374036806900ce38c43ca85ab0f421e9473454e180da019ca6fc4dd09d23a1aa6ec79112f2190a81ec06d00ce537222bc7a90f2a115c3214f5380da019c81e8f5329bb385c26e8e1c9ea740f4270806d1ea540f616d903d095a01b4a6e94b50f2217f426680cf018625e43218584a9bb1e442fe84cd019e030c036806900ce53744bc86430b161ce4a6f8e931c6239342d5862f1405537e035806d0d2e01a403384dd1c66398481685b114115376036806729b739d426e8e78a9b301b4a5a496780da259ca6c84df09b641c2a6cd06529a713c4831503da07a12b2a45c06d00ce1384886503d899a033c061873d0b0d403616d806900ce137471985b11cd3282c3588a0e9c3713b427a9094895b12b42708e1a895b01b4033910c85b712b427082da939308948b942db895a01b4a5489c9095a39a4a4584cd019601b403580690c76534c8328fa120663fdc0718167038613b484a94bf0f2a0b6c82382ff11ae48ac1c89083088e48443a08697214619fc3948a3e85b701b422a8299201a00e4036806b2066033406180730f821f0c8c587b305b60d6439c90a30cfe517a16dc21f058e0b6c126903d0d4646ce18291b2a9a713d425654bf819e030ca5185869cd301b4734548b80da138470d86391cd313d48504e1b80da52a2256c06d00ce12b488649798312009400e8973870604ea4b3c06d00ce39d473c84d71ced12b64e4897300da01a4033863b095a39d47168e791c92065ca5c44ad9392386c4b9863b2916133406780c300da01ac0348067005200742c384ad09ba13a47188e5f1c9a3a1c7d88169094e528c70190d712ce1ce434b8e970cfe27c44a88099082225e24b3c06700da435c1c1863b1c9a01ac72f80691c62009400e94d3297e0974a6c8e3b07f204ec1fa8e6907ae39fc165839312cd536606e806700da01a471881c3035e07e440687fd25ad52fe03594bea9af1ecc41e44ad80ce030c26680cf0b0e3ec4702863929ae0e0c208806b00ce39840368e930d0218e4a6b863b1ca2037404780691c66070c25694d30e721a5c750829912f2265c18685491cb209048b944ad80d6019c730806d1d261a043c980dd011e01a471981c3019a009c19382ff0e8212b41658e6b058a0fe43858e3f035e2542256c72500ba12b48b654d780ce01b474984cd0f2a528c2698e8aa9a701b403394d2a9ab0fa409d54d39cde137473854d190860ccaa67c169038607faa66c3ef0275532e16582cf1ca953261668e6692e7019c0368e9509ba3a7a256c4ad12e55316370852293935314270948b019e032c50186231391531e47588492279531626680cf018601b40338585298a13bca548e90a98b133406780c30b0a01b40338e93295313cc27a909e9c37386c033806d1c2e3d4e27a8f4e9c37386c26f8f53019e032c71ad3890c49386e0338e1f099a52a470d8e351c39386e03380691c12386c70694b91c39530e2f1944c844f08a41138750a97305a42d689189c3718ec70e84d71c3552a60338e1f00d23824a4594a91c1a387426b85ad1c3618ec50154a980ce01a40f48190a917189ca4554a789a63a22a45d4b907aa529ca5484cd00ce522c74d54c18ca219c2a5fc067054552f6185922aa97717e44af54b9a94e133403684e109ea522c84f54b78f4e50da34dc84906f91a5e34d87530d2d52d627a84e120c952ce26a905aa9631334a4552eb802612e27d8c0c325d53b6676c8fb103663b9a76cc1b5035a3b62a53c4f3294d52be3f58144a95b059c79354ab8ec61e62a53c3d5294e52a62e485bd141d529e26c806700da3a4aa52c21f28d1528e014801d0dc6129aa50c4730a29500e0e49402a93f25fc4ce824714714f5e9eb809ca93b1b742915499a91239d2a42c3d929094d1e00c8007268d5256371866ea92700ec03a8493102e1f0aa44c4db09ce415a508c1411f5d0f56a4c83d51422525403680671d3e136c8504a1187aa1584a448a112932032c06180691226524c1f583d90432270c4d18f610282274aa4dd2030f8209bc45d549987aa15845088e35291301b40338506a55f0d74957533388de4cca81ad29706f140b603680671d421a0c7494fc9a40e0cd21ead49507a93eb620c83c69f473db472c81671f913d8e035806900ce39847ba81671fa138d671a8f631406172c4e94f638b8217144eb4e35923a244c2de891887ab52641f5806b1c6a40e40348faf07aa2724a4c80cd0196030c50882192006059c1ec890f072610e48474e3587aa52640348e351f5a40b41f789c900d201b47d184df0196030c10c8f6301c605cc034806d1f46) (ReplayFast.packedGroup 6 0x1554291556d89fe013c2835221a442241aab5c25d05e155a6883840303be06aaab3c35d22b555963bb869caac707cc0f68ad88d371a6c3c055618d561abc61a555f8d561abc5b05521aa422d1aaaec0d30871497e2d085a308f6497aaadc6031b2155660f689f2a6b71d8c9ad5557822204eaaaac05d13c527ce20f89f2aaa71e843ca51eda3da1e02aa8c7a50c7d553e3b7841f0f3555361428696aa97122423d866e847708ec1168670aa93077408b81aaaa8f03fc2c547b78f6e44f2aa2c5590e3d550e1a39522aa831dac3798798aa7f0a9c16c82a4aa7b1ddc349553b86ae0df234dc69b11d554e689e93b5088948660769218aa6f1e9432254a9a952065aa9ac0d1043123ee47d8780a98f531c85955339192240c3cd55318de64feaa97c1d501ad54b611f837caa571aa46e6498780ba261aa94c25d0ced549e5b186ab16c1549612e8670aa47097417c552183de2a52896d12d06f924fe02e893eaa3f546434b551d863a1d02a8dc08b0321546618e871ea8b7039ca2d532b81ba4caa8c3c1cb230d4a160879284a9d7039ca75546d81ce51b29ddc0ed27754ffe03193fea4f3038c93c540d8aa250321cec0e707394cfe0e8933ea65b152499651e78616479a98bc55d262d54063ad9500a5031b8494052b382124acaa71c03f29c5529e27094a69c37138470d544b839a512a98dc1d1263550162a49404a7df1a849f752b581c24ad29fcc31527f14cf601e933ca5171e9494552f581c24bd247bc0eb11ed23d607488f491df1504477461583a61852471c06511c5238601a88e0a91714e4a45551783c239ea81ec03d207905ee0eb817a87bf104c1ef53db86424f6aa8ac41f2291544e0f39210aa2303d405352db83b64b6a9c1c3dd2705233e06d88ceaa070d9ca8153738dbe4dca2f0c1e10bc144ae366912aaa1f25342fd89ea9073023c0498955126620e44a745258a4a148c2ca847b0b49543614f8742aa171a0c3d653558abe0c7406b497ba6aa25dc36f897aa6ab1b9c3708a3090734d54123883911a154261b683beaa0f0fbc3c651358eee44d24c5c98b0bf624d2a82c7550f09540e20784028fb71f6c001801326615406202840b082244aa9a3d34704e953fe3bd83c329fb1d6c34c54fb8ca61b7c33854f982ce52f2a7bc0e50f5953d63ae83c2a9e745fc03a54f186ce103c20254ed88de12d2a54c15b25920662a20c0f501555056164926aa21b156418e86cf0e391eb69a387ac8c43157c0f386209f6b0894a204a01940250547da47718ee21d9c3b68df09bbf1ab435386b11bbd351688684e1295134ee34f86ad0d56351269ccd3d1a7634e29e9c03527a543b603380ef21d953ae27886350ae1536e2ca85e8a9b31d7c23e94b98cba00c2a5ac4792561522e238852b0a29517621c840d0811449e1199126a7a7036c9e98072a7a3011c272866709251c6e115828a8e331c6406a871aa5030af417851bb860203b486ec72d21b9435e10991030421063e341945c80bb063c02e84e100d2019c26e8e329f631f4440c824c9ea717a429447bf8f7e1e6276fc70b0d2d39ee2f181aa9cd3070c0748882855b0ab4417940e9c77033406183e906b128060da81ad1dbd063e02e84e1031d0b6e9c48620831f0b6c0c7805d0b5a048c4a393890bea28020c7c18f00ce0b6c09180691c7606447288fb11c0a06d44854e3b80ba522c26680cf01860b6c02e818f0b0a041c06580c300ce009400e86270c763a7c0e885470b6218e43fa88b3128e18442eb81ab1c7e06cc0538e04831f0b6c091818f0b4d259e09185a6831f017426682db031e057c03381611ca2522c06580c3297e523431d84570421063e16d8067031e259c0b181651cf1259e02e806900ce38b426f8f8c831f259ca6c805d05b6048c26680cf018601a40338585031e18ec73c81951cf616a448c418f80ce01a4a6c8e2d00ba0b6c091818f1c9252e473c463983a20fd62d8814680bb18e403694b50c720b6c0368e3b1cd2435c1fa82db0c723d4c09184cd00da52a4a5884f502c6039406780c300da01ac02e903321360bfc8dd87c127a24a0485054b1a7124342940c1d128013d4e03680691ea547d60e88144a1af18e40368e1a9eab0cbc2224e3b9c76133403694db295138ee0368123099a00a400e8e1b094e168c3ac84ad853219c21fac63907ea01b427a8ff688bf073ca5e43f5895a01b4034845f038607040e28f551f260fd4034863905b605b40338123296238ec0c8890a88bf133406780c308be161278bc30326a1117e31c82db02da038c01b845f1e234a04407445f8c4e18e416d816d01c601b4035806903f206d47d88ef51db23b3c71d83f507f23c3422f8efc9c7701b416d86391f6206d40b68123099a38eca5f8f1109d63c5271dc06900da3b3c03390d71e2e064478a85ab123118e6036806705b618e471d8e92a07b06d406e809c9c77019c03680691c62059409193891c763ec47014e3b80ce01b40348e31020e40f48fa8e3a8c73019c036863922194ace01e92b28c7353ac033806d00d238c416d812329da39340b094ed00ce01b40348e311d2606442d585c31d2a24ac31c878529df1d542d154ed80ce01b40348e310c763a542d58e92a9d7019c03680691c623a4c2d585bd0b860f5451354e98d020bfc07493530972004c00c9468a94f1364a5354e78726)))) (q (q (ReplayFast.packedGroup 6 0x1efe3b187bea01b018c80656dfa0a218d47f04d978c06365a671cce30bee33dab3ad053208210f47f34acfacea2b3c3048ac2adbb2b5cb6dc5ff15991f6e03287daadb3215448056d7822604543af56d58192034c10c56d386e20efab68c1db0c455b3e8a08798a30f08948c347658eca36aab66c6190c814b5621692d4ad971b8488156c998aa30e42e28a80ad8f366469685c515ad5b162ad8506ad871da445f56c18eba1682b5fc2470e9a20d416856bd8ec61d9c6d74cc18ec61da466056bb8d421aac63956b980ba25aa98ec0f526395ade3d088dead6b031c0628438ad6711e426353578af24d5ab58cc790d5a30dab57c2a727e20a82b56c6a31bd93eb63b68facad5715ec28351298c1244a2b54c3dd26d95a9e3d486e926f15a962fe9514ad475a3c1c356a1883e10fa894c59122515a7e20f92212a9d5a763bb88dcad3703243125699a24e540ab4bc5f7187d5a563578c1aad271d642cb9622a973196ca5c565b8cba596a7d6c89f2176164430485b50f3a04f47d649058eda0504a8a89050b6923ee3b188faab5f0f449adc7a72b5d40d68ea935b120122fe12390350b1e22fab3dc5cd0c5522fe123835d06f2213446091b90cd1213e42793ec8e9b22fc1ab837d06f2048c3a6967b0b494a5e123835d252d5a4624685a6ac970d74b25568f84a2097c018568d8ef60a1432d84bd0d315a2e21c8323063e1a5ab2fc3e926d945d641988688d7f1bbcb2f91750d7d5a268f1856c855b0bf4156568786aa15fc3a1568585560b42b41d20906f556b620f86ef2b595a0606088770c2140d61ae9034a9030cbca40567f8c12354a94bc775252e565ab3ec375223d59ee2468668acf318043018d94acef54548a09596ac97091cb2556758c02180c5605533aa6659ce32586beaa77091ca9d82d4a76b451c9da837a8fef21243fb42f380da0bcab38c485099559be0648622a17f42fc3c0566d81a61612b35c11b02b159a607f82192ccf034c2c4536587ca4d921f6c3ed21d55996377954eacc70f643c543db87b61e2a9d2c409274a1012251c4a30ce559861888402acbf1bbc3b78798acbb155c291565b84fe1a62b2cc22d2c65595e3288672acab0d741cc56538dc65302b28c6e30ced593e11d82c4ac9b098c33b564ba4e60de2b24c35d0ed20e5ab23c5570c45591602e8912ac8758d4201564189861a5ab1fc7630ed21d9465e563d8d321a4c141871ea74f16843c793a69897312c63085ff18a9312e3018601189558ee3588c32ac7358d4202508d8b9a16fc2e48aa09fe33fc42e385cf1a393fc655285c315853fb67f6908d0c6a3fc27f6c62f0c5a3fb2b1bcfef211618c4847563586e60dd4018563386220b12b18c2630ce558be23d8522ab935724291562d86e6195c3af562b8ef60a143288694ac531b8c9ca5627a9021e6ab12c58f0b414ea637193a8ac471a6434a96218aba130ab0fd54f083e5202b0ec12322b954eea9d8834ac371e442015619891219bab0bc03106e65362a84c7552a11585612990b0988723cc8594b1f963e17ec62156138bf635dab06d60d172d584637291deac1f17dc689560d8bee2dc2aadc6012ab5582e20f91d4ac1304a40f687b6ac0f0a5434b4ced995633b420f8dcaac0b1dec32e875eac0718243008d9eac0358046db85f5173558062f885f9171d447e204911f0809578eaf18b190bea315aaf1c5f10bf22c5a6b3d5e30be217dc6b355ff86ba4572af1cd730be636e2293d5e30a4e11ec24385a0abfb42c42d055fb89de13a426e9092abf31d6c20155f78b86366aafacb230bf6311aaf9c47b2be3016425355ef8b2a168423d84a700b2168aaf1d5e32af21b8c2ca954b0a46168425290f72bdb195c1298670abd717dc5ca55e98dc650caaf3c48d024657926bdcba50bf635eaaf1d5792bc55796a1193ecabc755bc2ca85a1271211ec02c8523094e04ec2a6913aabc3048c2d255df86da10d42014d719ae22dd42fb8b9a9ae317ec2fc8d70abbb577489e463381d25292314c41f0c5618cc314844128fe4522315c41f216627cc474862b217645226b4cd690bee17e45b655dd82464e22aedd5d72bb3335c2fd8b44abaf17dc2fc8b3e9ad335a42fd8b92abab1deca6c4b7796ee35cc2fd8b9c96ef17dc2fc8b76aba73744ae8c5f71af930f6ae88c3d0bf62c62ae8c5f70bf22c4aae7cc3f0bf62c6aae6c59500b6572e02b85a4ab931b8caa555c786da1de43af55c58872100aae1c36d0815570612395bf883e4abaac4c8b1110d2f2e142958894db2f2c5fb814114d956f61628402ab77026478555b98b623afaadbc57b0e8556d64548886ab67180c3cc55b186ba1dcc3a8515988324562ad7c35308c5508ea11837ca3df47bc3a455ada902553a8f9d1f30e9156ae1b695a98ef60f0aad3c0d1042156961239567aace42ca8adc35d22b61e02ad1c79f11bd568618e8402a49b0d5492640ad80a602b2acfc3270e855676375954eab3708343215599848e565e1ae8378ab2b5304ac9c697051a1d0a9d6c40d2759564632686fb0d79563e2bd873eab1b026416a558b881a0db42158404ab131deca84558780a6029aac2c54d0c7d560e1a5956a8f6f107c3db5581847e0de2abfc2a92afb499c17c557b8a9a15643a255798b3a06a42f455778a9a148aabac57b2aa155ce1a58748aae30db49e2556f8902) (q (ReplayFast.packedGroup 6 0xd7448ec5cd2ead242607181f7238601d239bc06d00d601a47cc8f710d063e4a2dad4bb04450fb62fb89f087ab0fa40cb422394060f54513806b00ce088c4a58a2107da26442da89b1028224741f182a504c2287439b86ab14451cde0358067129628841f68991044616d44d88141123a0f8c153835314521cdc20f89ca8b6b1dec1e5947287db252c5108f7313621dec11183d5144e1d9c036806b0d2e5cb4bbb85b50dd6242420c891d07a2171c4e5878107da23cc8ae886f02c211027b9c94b1442088c06780cb00da01ac1ae86970dd628a4311873707263dca39bc06b1296288403686970dd60e4411183d5144e033c0658a290c4642fc2d585ad290e421439b968a9ee7088c7b987371396553cb6c91229ee701b4035901d0b6240924ebc6530dbe127c337494b87aa289c35489d70d42287433c80670052127c948490980d601a43ad875307851cde11183e907a224740a089b08b6b01b4035806907ae53fa1f6c3d5144e01ac034835b078e106485f8a2884470f54513806d00d2088c7d085c70b860fb43b385b5024624222dac91d00d201b47c383e313220f5c4d8835d07d2272c1ea89d700ce38c45138f2506f606244238f5f10a2038c1cc807b083610f43e08f810a0a462c14c849f1ed6287410f86a10fb9088e39b822307d20f5c1f189cb136226441ae85b50b522424091837b108e42eca8a8a2892130f5402e89d7144e01b403585a3270a1d543ac8a1d0d421a6451045b58e6e088c1f1899107ae26c41ae83e913960f540af83ed144e1d9c03480671c66456ca0d821f0072106c98642238e6e0f545138069123a171ca468f6104460f744e581ed1295088e034806707aa289c48e85c71c660fb4a468f6101c65c3402e87671212264485c915d0d3623a43a782230072227c03b85b50f821f142a38a2923164ffc0c790be8e6f01a406780cb1f1a16a4a4b43ed80d601a47b783ed00d201b40358f7307aa289c3b380cf01960f5c1f189b113220d741cd88530f7a2124479837b0f02048c2d493890c3a3dda1f6c06900d60f54513891d0b8e3dd21eac06d00d601a41ea83ed14061cdc7b985a91ee91cde1ea8a0307da01b403585b10b5640ca1f6c3ed290a26c21f6c3ed07aa01b450185b10b56050448e83ef20c90fb61ea80cd019601a439b891d290a26c4514947b07da280c4e584390b52107c7ca547b8e6e24741f7806d00d23e1a39bc06b00ce51ec4c883e5054a09640358067054e0334061806d00d23e1c3408a210eee5dcc89a87870e6e0d62a3dd48513625dfc1f589cb02be030c065821913620d74066806900ce28a421c876f083e4dec7178f5d10a605b4a3d577f80da01ac0348067054a3e1c11f8a290d021dbc5109209226a272abbec6e50f4e0d343a0577b814e0be2bbcc49f29295dde036806b00d21decb96875b078d4d862089360aeeb1deca39577380da01ac34b53638dc24d8abb8c49f27455dbe3719433893e50caa32c31d28225192aa1c4152a854eee18193baa0771b7481d56a988265aa2bb6c6e72a5143b60f390eca503104494054e381be538a99ec0dd267936de3738db6ae2f103cb8b417b821e05ea85bc779216d4fce01793f2a937018ca4d460b80c2182a139c2ff04e5507e04a941ea32f01848cb539b8f524e6a99ac1c526695dae273803b00e951b641087c700e6001c3ee533182ce51b426d90fb11b2005c0029330a8070244a0157698e16148abb3c04d22955d96025808ca75f105c9d7576385560bbabb0c66f2bda126abafc0fb0116161abaec0ff239d5d6e09b85a2aeb31b8c338575782524572b18c31727e947ce8f9873ea8e30dc41b7877b28e21944b46849b2c625b927a5cf4b1cf2058c7c6575581a2034c38f56fb9c365bec74557538f221d22ba8d0a109c23a7aba7d0770b624192ba6c2992e6d5d2e0a783c2ae930a441e1574786861c4c3a157458eaa1d5c09057438ca25d063bd82852c455cfe32a849d0cdd5cf60b681611c555cee3719739894a5932b9bc3bd051a19c43ad875307815cd63ac85a0ae671ff43e157318d1a1d7ab97c5fd0c855cb63bd8698aa6b03ec1534db78cae09543384d97818e54d23b8d6031b2e36da3b2c7710ec95cae0ec93a49b57170c6d55729875e1d7a830d17b0259417e63b86a91871413624e9454a0771c2c36a5009a09a417c3cb9060a00f513c3a14f0183ce101277fc7910e813bbe777903b1e020b348044eef9dde0b241678efe9ddf3bbc1659006ae4f154431157258eaa588ab91d0f30d2d5c8618883170da959b6062966cae3f513c3a0571d83ba055ab8dc05b0cdd5c663719424a56b010495a571786ce0e22b8ac1dd022e0552b89c47b00615c4623d957b0a4152b6b868f3f295a3872b87c107028d5c36b858e3302da3d82b85c16102c63942b84c6bb055d121e2438520ae0f0f0c1df970583c6055ab4dc0c52d35591eb2385ecae070c8c39157018ede4deab7fc5b128055bf60ab83bcadf7134c74956f9a0a641dc3cb9078adef59742f65209ab2e48249bd56f58eae51c4b1a56e78e925b9c3a054198ec650648a656f38ef65b943af508d88f25baa7f8d08d1fe15bc61e196ef82361d7ab76d6e5077d5bae1b4836b00615b961b796e4add307940cb56e78aa61612b72c37100615b8e2a88584adc31c8c3a150bf8ec642fa198c30d0661) (ReplayFast.packedGroup 6 0x5fc5cbc10f02b12d160f1815a9633185cac285e695fb103496a95032472118a4b7c40d0bd217b42ab847b25aa58e245fcb45079f2fbc1e78bed0d561a945f38be90ca222fc339823f163122fe5a28bef079e2fb43558b9717cd0f3e45f8b4517de2f843b383cf177a25bc5ea86af0d522f9c5f486e30ca2594c11f915b178a5cfcba0496f92de2bf42fa93a317c52f3e0728fc900ed2c665a28bef17c20f3c5de88bf0ece259c34d4a6986421c6a4b7cb4517de25bc5f486a1163125be45f8b4517de0f3c5de896f178a2fc48a688eb11d2212485d9151179e0d4c3d38a692bba2f8a534cb4517de22fc8a688e9113e2f843b38609225223ec534841907d25e3a4b7c499094225bc3bd82852dca2f945f18bf1117e2f845a28bef1f5a23a45044be5893212844b796e50ef61654aea875f0cb219340889388917f2f845a28bef0b7e2f942e38a690b862f544b788bf17da1aac3528be717d2194424f93850ce6168409a9614917f022c3d2857b26fa22fc31f8507040a082c2ad80d72e8e4a7a7bdc5390add2fae02d826a968b2f845a283cf177a2fac5f287a10f0a1d543b0877917e2168c5e2812306ba0fbc1f58a69179e0504b41937a97d72d141e78bbd17e23dec5e2835d07de0fac5348bcf02822faa7bdc3d916892fae20f8a0297371c4434a4b458f1a1e7c5f68b4517aa1a9c5cd4b458f3e2fb4874878b17d21d5434f85a11633127c5f343cf879e2fbc1f28b1917ce2d143cf8bed0d3e2e6e8748be8968b0f3c9c98bee96330f941308b19070e1e4c3c893030ce12c663ab875b0f0e1e3c33843cf968a0f3c5e28b9b17ce1aac3578bed17aa2c648b08bcf17e22f9c11f825104be4fb44b7841f17d629a404583e31ef62f945f08f898b7e40d27bdc57b117e4dc428384792dd600c4097838897d725bcb3d8be50af61e94ba393710e861cfc14682990dba1a5c5f582c5097a55bc5f0803102824a147c48f910d763dea9f6c96f0e1656045f588ff117a4fb424695fca2c325bc20983532d520f749ad81d92eb61c4438980d7041e4582badd6870e8615dc06b831f0d2e13ec1534b1996322f3ca17c36722312c665e2942f16315606375954f17e12c665e28b1914d22f843b485c7217223a444f85a10b2a2f8c8948bf0a867103c1c6542fa85e1d643ad875312de1284a6c81310b4550be3b49433285e1d545f085c72eb629a2a17c4a112de1264b758be717e2107cac086eb0e162faca9982ab285e08f49b2542f92de50baac0c6930d2a13dc3a1937105260e1aa19d0b311d242ec8a8542f84fe4d96858875ea2a32f845f8960b2a2a2f942fe95749737098432886732ca62fb45cbc6b1093e2f521e7cb9b17de0f3c3bc87870f224c048ab8057172e2fb41b2896f26ca2f9c356869f17aa2fa4b4682852d1e4a141e14b9b97362d165a28be897370f2c1b2896f0ef60a141e18b9b17ce1abc5ea968d21f2097cb47840f25092e6e1308651070e1e4c3384b97879e45425a2c6a10d521a945f38bd517da0984371849f0ced2c6657e808b117e17e45f248bf8af61422326c7590bd217b4244965c8bb32d142ec93b1173517662ec8b95286619343528b988c9b1b8c3508b928bb350cc2ec8793168a44d45cd87630c9a1b941a986e30dba2c045c98b970c9622fc9b6935b0552076407b821301165e445ac464d968a50cc2ec8b99226a2e6c3268b932f3e194424f86728c9b1aac5cd45d9968a17645c9864d172a44d45cd8b190d562e6258cc64d172a44d45cd87630f261e3c11186e506a61b745808b970c961abc5ac88bf22c2118a45fc3d107ba2cbc45f8b18a2c30d4c9b681d922c21d0cba3871101ae03dc283868f054d193632686a121d62e6a326c3eb0d422e6a2ecc7930f1e1b9c36f825304c21b8c5cb8b1917325dc45ca85d906ba2cbc1e8842b276658cc23145d98c9a1dac1308b192b02213442388c921761d44a1795410b1e176428585fd0bce2e1abb8cb99226a2e6cbb8979f8d622d628b0c1d90aee03fc06b8213063e4582bcec327054d5e6e32c8694aaf755ec38686d28407080cbccc43308c15e2e209978aa86750cc5a257978ace2daabcac41304c25e2abc9c51f0bcd5e4635186af172a44d45cd5433a8662e549d88b9b0d421aa45c98b592ee32dac2f99771170d5e3e2068462a86744d45cd94b717321ac43558b5928662e4abc6c3c922ad5e2e1e49300af1303b429e916eaf0f016cb8957858dca52da904c76f24115e0e2ee8fb6a9ef0bfca7b512f8ede44bc8a4578183aa03fc8ce524b81da492a90ac05f24295dfe01b8109035a038c0cf973300e94f4629593d0aeef07442d5970eae1b151ca30561d8a7616b4a30552581f6019c0f39250a9ff0c6406b54bb8a8211cc258549789ee4c82a46c1090382067aa43c62f038e49e2029c54d2882029c01180532502148a3f1c0370fc5114e0e481468893114c2248794a54f0744953547b88de134424854738d9e5462790c16d02ce3c827eecfdd1fae16c47ac541b8dc247563299524a2bb194c36a4f9982ce3db27bbd0230726414a7b9c0e500ed28a606d9348944f1064bbb4a2390f2124a510c23f0549287632c936294071db489791d4932326441e349f186ba58724e5c7a72741250e4a1822293631b3c2914991883223ea4a1c5f90bee250a38ec0cf019a1b84372871c9297))) (q (ReplayFast.packedGroup 6 0x5fe06e9303034205fc158845d03d2057c3d486430c8e01640dc843b0c4e1154163841522061b2437882e7070a2c1470b84670276079c0128111218238fc17d81c106661f360fe881110811b2606e803f01361f343e98827102207f405d81c50382070c71f93c70d9205cc7bf83ff1f291b2671783ff1c511156981817f0562117422a8e2b0de11176a48817302ce3e3222ace590f5207a432186471cb6189c21d80dd260606e40d081e90f52191c321817f0562396401f8931059a388402c808f0932127c9be84f708aa01840e1816702d207f47358e791016112c22e8e810dd20a4c3648e61061638da22ac15f1c8238b4225845507ba04ec01281112c71390621d81731f1a112c03b8f950f8e0714720493181ba24c404d92d30fa620440fe81c5038638bc0b98f949cb30ac40bf81b9260610ec3138e171cb207a43d493ed1c570684158815f00b21ea41c2813b00562fac33694369c4307a498181a102fe0ac43d486470c8606e42668f11296a388270bce1702e6059c7c14e179c2e38aa788c4cd1cb71544206873c9c43388426687a903d210ec31394370f2611ac5828e599cb21bc637881731f31396606e926323461f4c05d8e41902207f2710ce5b02ce385e0b48e708de339640b48e2485630ac41eac7a9286d0ace015813a856339041ea8e210876189c0dc80dd040220343e787fd02fe07a43d481a10c8e190c2a893030f261cf42358467085a2c1415992631cb64b5c158811107fe1bc470b4e5b9f0638ac26f8f808567154402c81e71e2e161c3fe80dd05660ffc15892d71eda389426f8f6a960b01641c2866d29a90ace3e7809705de0acc25386df27863c4404d8b05160e2c2c01a86ef1cb50ace04b82ef093a1ba435c8f110f9e46dc04d8007006a0acc72a4f17a97e4d62788c0971dde137427a94cb1cdd39063d481e90c8e3884a5a4e3d821a051a1eac1b91c4205fc0f4930307aa293a710c1b902fe07a4981849f07aa07a49be8e209c6f38cc7498e990386150445d4e2194b2297c35593b114c1387632986df1c39387eb6b813a921304340cf417f8f5207a40d0864302fe242270ed72124a505fe0f2810f02fe055a484c7a912123866206846492131ea432181e500d210344844e17807e498ca64809a92131ea4323864308d60c5492941a1a60607a43d4971d034224240b786431c7a52b2705c5572985242606e930303720684313843b20c224240f4971d0f52080440787e52566190cbd38e3d1c412426313843b01ba068401e81b902da3c4410041a183d21ea40d086468a63155ca2641a183d24c0cb8e81b90f52068429880351212382c0e081c71c6e456c7994e0b8f52037498181b903d25c740d08531006a10ec31381fd2536203a484c43b1c1607a43d48e3d2f4e3c9c78e817303822422705c1c302ce2422298c1e90c8638f470e8e191c1205a470b84f7149d06860f487a92f4e1334a5a81e901ba4c0cb8e81b90876189c70581c103fa20343fe87cf0342385c01a809d1c3e536c86885311e99387e71e92d71e49068621d80dd0372189c98181e92e3a382c0e081fd101a1ff40d08e1909be4b5c7934e199c3a38240b485ad14a5068621d80dd0372189c98181e92e3a382c0e081fd101a1ff471e94db21a206842708e1f0bba386271ec1e51c73168c2cc81569c171334a5a8e0b1e5a137c7984e37838e070c79448138bae06aa378d1f100b21bc401a80dd102605cc26f94cf00e607fc7c08f7d0f9202ec16594d0902700d406e881300e607fc3e480bb0386210c7c18f7f05960cca409c15f02ce04ec7c18f7f070a467c7b646f1806a47c406e880f10261f14421807302e6059c7bf8f8305960bf4199433788fe129a158d1f1099a52fc0f380dd0c4e3d5c71f8061038607fc407880d1026202c3e291b710864b8c2a88e39056238dc9ac86f10d921b1c19b46f1ad061c7c19bce3d1e2e3902158c08f05960bf415888bb066e1ae437887250e3e3902903d20706653d5e7ab84f51c4138febb88e3f02ce3d5abd3c6430bc2168a8c1c30123055356253802d29a95e9626e84e11c7d1cf639e97a38202161abd0c6810f595e7e2d685d0af2313dca5a52f1821e4bc2bc7c03500e95dc60b981691c415d6e3b48767190d5cf606280d30b0d5c763d481990c8606442d183d303ca50fab41c54d2c5d59ee5ef80991a31562600f9588acc707940ad4f219e425cf47095637908623d2b0ac05b006212745f5530383d21ea498180fb0c8d57763fe880cabab19ac5f5519f84420b248cf5061820e4182ac4c02d094d4c4e7598ea31d564c4c7565061838605840da803d20c207faac2cb2d0be62ca28f2c1c323ca0512ac0c1611d6145be04982fd059245ba9c9c2fd06714c0e0f487a92606191c1f4864327264fb6206846aa727154427e83530b0d4dee80e8393209d4c0e8658646a59f21f43ea52ad8ef2598a937cb9514b607d45a451618f42191a8aec0eb25593fb67f69636a2b7045cb8e5115809644528a8c5550902132a81ac67f28be209445a86b29f934d4c2598cf780262fc600c917296a3180c548ca9103ea07cc5294a91952207bc5a04a9d97e233dc54e81ef16a12fc65f88b9d03da2b825f8c1f503e6298a5f6c4d7259d2fa6ac4870297cf1b8c9c34be58dbe45725f1c54b0e112f86030806307352f16372926e977b) (q (ReplayFast.packedGroup 6 0x3dc0ed855b2d36188c28485df0416112498a83b302b51b163478eab05fe19e418e87171d5a024c11286c522e55f1675d853921e63ae2362c1db0ab6188c31d8ebb0a7255bc75c444988f21a3c342868b2cba1ae436786c52626076c191844908720db43af85df22c55efe0ae943f02324c52915cea3268a48aa996c67d09b21cac076853b265a12cc8d697bea65b1cac07684d90a764cb4bdfc8972f7d4cb600c80090e560c0c07697c5066a0b1c33e84d90a761f148e280770fba37ec75582911d520b2475691270d724cb444588932f7d5f1633e84d906061cac076853b107e20ec42291ad111622749df84b7265a1c1c2b8846d08e6180c35c8eb92cba3afabe0ceaf060603b426d8e591d565f04be1c28f1d615f0675784db0e5614ec0768ea9007201dc3e5889d2f7f492c2fb8570af7b137475e57bb9d625e6e0c296cf9bf65b2626f8ebcad8f1524a1e8ec0acf706fcb3d8ea70306056ab3dc1c127723a92a66d4cd1d5d56360c28eb0aacb1c9c3948ebb1d5e0c5446d55078d0611bc2a484b8a99b08849f347cd887a07143e65459a8b23a2c26d9096a8b3133c26a8e9aa38317d46b0435f8dca0d2c1af4f698e360aa2724cfe71c9205ac7ad4f1f82d605c40b98f1e9d93038c8e04a77882229da762cec5059a0b247644ec59d8a0b2c7b44f51a8b23d442978ebaa8b314cc2958eb8a60f132c94f91e9890616828eec0e728b230a2898cad10be62ada883c1c30b5a05227bdc53b0c6a135c2b84f0d820e465a710c0db23d131562958c290d7622544468516985314ac7bd4c1f861a1f5a605c1c921f620044088147260e067a602c0e709e215c49068074829b05340904bf7a3c615ba382c3090e092c560d394f0957f1c2cbcd4a81802e12c253bd10703be100a538c75b0d9a5172537d1dd0881299632c95648b7703ecbb245b38f3e541a2c8c6dd0f3e1e143ca97b92f7624fc3cf87532e424d6430c81e70c761ddc9db87790ec21d542fe86dd0b42434436986d90dd61ce471085a10b4601643c683830b220b7ca7d84a7005a53322c8d0af055616842d180592a220e0c5de812307de432c151823f0b2216cc2dd8a731872306c5368b108b770df44268847106e42ec3cc8b6517be59ec16a45b3991e3034b67837c8b2316cc2dd859106fa29bc60a8c0b161a171425781ed1fed16464268847106e227cb678cad0b2232f22ddcc910bf62caa2d9c5b30b76299458a8c1f14ee29b60f6969e94cb29b453a8a6514e229ec526841f095e02647864a6d8282171471984e11f4116ee54096c918aa30a4592814103da3d822d9c37d109a211c41b90bb113e1e642d985bb095e164456b96c7226116ee5d68c052b1a360a2c8c5b3095e16422d9cd5d170a56345fb45918b2216cc2dd85c514da2afcac68a62ae431b74b90870f0e815eee2a8966d0c455ee649f86dd0f3e1d2439f91ef0e1a1e143c6875527ea458430d862303c217b4af7829929f55ede2fb8d18af6b32142fd8b26aa7304a4a9c57b389ca427a49fc05d13a217ec49f532583324c940c857b1850a0a9a500c4f70d251bc650086f0af5f08fca6055438dce550abd6c75d0b4538ae71595149e870b341658f42ab631b743914ed98eae1d6c34946b7806a1adc72088b50f953a5e3c887869caf1644ad84e018d023a5a364ced90d9137fe37194b69bfb37fc72b8dfd0592380272bc2cb059a395abd5c29d0ce15ea63c99638a9fb1d5ca7e57a785923ababb8cea90cce3ad2bb5c1af03f14d7620a935cae3b0a1434c875b077d490e20684069ccf238c72ad243289537fe6ff8e55059e399ab78c7910f2655cab6ec6e527295aee5c885f91b71597e20896310576590ab18c031035258e295dc653005a0af41ba93632576441c2ac81a90a41542e15e841125020bdc07980a686bf105c12c82f0824f0d7c093837aa9ab1db40a0841f087e228443554d181ee4fc2a67d6bb18d61a9463654cb889a544a13ac21f04e9532643f88a4a9872fa425b5245a48a52eaa5fc0f5173b15342c345d98bb22e72a48c53b28f7437ca5d53c7839e5c3a981c0e72ed54c06296945aa5c70834b2f52d780560a2a962c41f225d4ae6818873ea5531c4cbae529b808a51ea567cacf2dba2b82931c77b078d47c637086590da9466e0ea919aa3d70f749ad51a3877e0f0c0f196f102ad4476a0882c4a13b00849545061956a17ec52b503b84ba1b9c338503781ee084a818c55f2c61405e15082a301160fc27d8c55f0aae4cda780c1e11e013e0602f8f809f330c2418282fd202d3e0603080651c61092e07282fd044200e4164833329ae092a7bfc0e50e5a4e4a7bec63103f93dae02f80e505fa03027abd20724053d3630094aa9e7f01642d04f3b8dc20af420384030eb60474a8b86d89e67015c88e813b03521012798c65920753cb608881150bd13ca61e593009e4f1c2c99b4f25863a5d7278ec30b04ed3c5ea8485a09e231a047e44e6b8d020c2c8f54e5b8d9e0b1272cc5492a15390606d80769c7f153c2644e3787a20a1415048a190aa22841cc874f0b6d38aea3f942c9c430fac3c64b058c7e03fc3214931926240c433e903692631a0433f909c8d931b2475b47d38e3e4ae439046f19d7a3cc40d78f3e8d933cec0d78f2c88ab03740da903d258a0802173c03f059e3ec4a7142b1807201d20d0c3230e3d) (ReplayFast.packedGroup 6 0xb2419a8845113a3dec75e439d844208fc3478eb70cf20364064803909c201dc9a487c10f863ae4413839d0f663abc16493c1049a1ae4b179770873b040475d839d0a7614fc75b868f1d810e7607e8ea702023aec06c80c9018a1fac43f80390cf2024c9828eb709b60e74469943b002e1f1c408933101760c1c1848eb31d821a1c34696ef1d46059c2d881451d7e0e44a8986230876189c0ff56ef876a0574a75c1192ddd4cc602f88fd11763a8c0e081c51d4a3acc1da93b8a60b03f475381011d7600e4279943b0cf21f043e5918b113a4c14755868f1d821c9ca758ebca60b088418287dca2fb45f403b43b182023aecc1c80d901f237ec0808ebb01fa3a9c9828eab0126032406393311d6e60ec14588fd060e3acc1d883b72ce14cc607e8ea701f237ec0b381c30126017c0808ebb01b2032406284db266216c41588ebf0f821f2c3e288bb113a60641848eb31d824b043929231a462188ac1dc02f0192132ac1cc5390a7660de75c91511d6d4c16049816703860c1498288fd297a0e4429e853f1d623acc75f8ec1306b112ca89583382be059cc18c1551d454f9e17e93e6b01316c4c01526d83a207340e38ea31d4a3a9c93698091bf560be43f83a5218642bc75b86792d9212da907c53d241d60b626680d91d763e9407d8ea71bf63af4c15c17300f55f1e86097c7305314fc75d57c78606133431390c11d761cac2b897c70e05609e0f398258d9e0bb2a66ceb1051e3aa20a4c067103a20848db90fb0292051c1c993cb1d623acc14e81df279a3aa406b8ead062a5332c11d7cb1d51608600b8019028e1fc43ee581f910a221c87d9177028e00543ee581d80ce03e406b581b838a0c0445d581981260c1c8d8558d810e5634c0bc1831d614c9605980bd0a7614e429e853f1d6e3ae475f8ec122a240c42248eaea47b0bfc1828eaf247a3ab2043c181010e3aec9928eb307660ee4b768eb70a92471c1918ec0addb12148634087830a01a429d85390a7e3adc75c8ec10902454487980870ef61a3c04096ecab1b06641d58eab1bf6057c1c880b30a6e3af40cc83af07460e9c75993251d7614ec2788eb700f659c43e0867930314c960a781512b1a03ec992558d82a201a40af8391016614dc75e958d1bf606641d583af07463aacc0b8eb72ce2121433c92b109ee3ad48fd87c13033462c78e5817816602fc29b84df0a923b0406b831d1d5a0894138917d00f5605624090c6810f14dc29d853d0a7e3adc75f8ec10902130c04392d0b0273ac41d58eaaa79311f49e4581180d6480c0398ea9006608ac01d803108fa3ad2c07ceb107563a8ac06c1e502ad602e34084b2b0135fc475780ed007201dc3e0887f2f823b042af85591d7e3ae4bf394bab00f03dc7d28dfb2fe200e4a1d580580724d22c01c15d1d45600629f8ec0ab734b44adc51c78a8e471c75f57ff802a09c2bfec5ad1d795fd6bf38ebea877039c03b418d831a3ac28ddc0f72fe2019c29d80652ffa004c00c84731d725ffcbfa855928761a04755832101ae06fc0ed81d91d7e3acc31691bb2ff550ee07b97f100ce14ec25b85ad0b523a8c75f81d70302456ca1d903125a23a941908eaf1d66072c75580ed28d15ff6bfe97ff9d824cb4bfd57fd81ee5fc429d97f5096612c434085ad0b523aac7518ebf0642075c2af943aafeb03dcbf880670a76221c8d69177112e5ff4bfc8eaf2fea5fdabfed1ad112e5fc429d855f1d7e18b4bfb97fb9d5e5fe614f8eb0afef03b43968570afeb18b475f81db01ae0bec18e83211d5a3aac11297f38d021f72bf8c4d71d795fbe18e85592fdb1b3c39157eb85920cd2bf4c3ab1d6156d633e8eb52ee2134c9df95b50d655f9e2d48ebcafcb59c475b57e383aa3a9a1d2c3a51d615f8603187e122e6224400c85189393024c4e457df84ee46648c5800329c95f36bec97ccafbb1a0c2a491ad238a12ccbedc019031d5f66076830d09b63962bebd6831d69549603380fb25a1471e29d95251d75457e2f1911a916b1064394867f05fe4af438085490a7e152c2a28eb71d763afc75c806d03ce22d400382251d5a0c6c9a095251d4e37ecbeb807704ee1f241c88843238e10e245ac4810e5219fc17f87dd116a431c6fd48b5904a22d435a915f120e21bc8e2883f06721104bebc825231622d43e086b500f605cc47d57d58e5219fcbe897d38126024475683ff1d495f4617f806322e61f7c8b6821d044a22c41638ead0e060fcc1ff86b907f6447a60fc67f0d8a307abe7c55500da1ca433f82ff279a3ab48d9882510ca1c0c35c956eaf9b37ecbe5c29d1d613e76394867f017a06fc17f8ebb265a3adc036855509024364be48eb31f3a4f3475691b3104a219438186b90a455f260e981cb1d7e178c75257c79162226a7cecebb265a3adc240806d064e1ca40df82ff04da3e7475281c1039207347538ea31d7e177c8a897c702ae056c00f96f30c9b196432657c781ee060c1534f9d8cfe02f42f18ebf07fe3ab48d98825113a21942b886050e0d1b1600180111f39112633c81db0ab601b43478eab05fe1b149a080d71d7603dc6fd84f32f7e3ae422490f2af7f025429c87d688933aec07b8dfb09e61a3c755867903b65f1c75997bf1d4611241c98eb51e3a45f499c57bf897a1a1433c806d2f7e0e4478e918b0f8201ec03b815f0066055c08d96f2af8f))))) (q (q (q (ReplayFast.packedGroup 6 0x77cc284c1f861a307abe7c6590d9e1a52bb4c0d3018a02ccc298ec129f23afc2a385431d6e3ae424097cf099a4e74bb48586af9f614c76080b329f23afc2a38eb72f9e1f04c26807aa9f30ccc75581bf03ca079c0ed8ea329f23acac29c0b3017e0ccc75581bf0a963afc0f281e730a348ac7595845817e0ccc75586810a8e09dc75f81e503ce3a8cbf1c3931d655f3e8c587fb0fd602fc1998eab2fc619e48d987dd04ee3ab400a98451d460e4c75981d903ce3a9cbe78ebeb08b06fc06981dd03ca3a9475f85431d72120436792dd0a515f8e05983331d5606fcc228eb32fc63afc0f281db1d4653e6a7c8ea6b08b079c75f97e38a8647f68a88eb89cb74d146fd460789e6614a199d84b309a6124199841b81d203941cecea708d237ea199d85f037e03447588297051e37ec754805f30ba61443e48ebf10860e74759830128023ae41998ea303ae3a9c21e941524d656d475682c71d8208cc72d43339d620a5c1ce8eb3060237ecc2e87c91086614475f87c500be5f8c1478ea930be1fec3f591fd308a3b0475381d508364f2c199863905923adc8618eac873b617c3f597e3037e078c0ef83f51d464f2c75b91fd028e3b041ce93da883706fc0eb81d503b246347518ea527963acc20d81470122068c30391b087eb06fc0f181df03ce3a8c9e583f51d7d617e3e0985d309556d618195b4b0bb6124072985b80f6616627a8ebcafc75f0cbf1585780e601e407384ed09c23aec75a861f1d6d5f8e75497e3309146360eb81d51d46463475257e3831a37ec01c839101ca01cc3e087eb308e3ac41d58ea324366114bf18ea4b08f07640f181df1d4e611c7515855874a3acac29c53d242961460f281e703b63a8cc228ea6b09f3af4c268dfb037e11a475381690c5e3a8c75881dd052e0a7c7528eab1d5e0244031843d01d2606c40581b103f921de43b8884b09b3af49a2817303ae3a9ac20c5b1096d47f68fe81d91d4e61040b3984b831a37ea8fec18d1bf647f40488ea503aa3a9c0b39844a3fb37ec759830f037e47f40b38eb11d4e0a4c14781db1d5e3aa475f80e50e5200e42a58797288e485445884e109da13cc3838eb71d6a3aec33c861ea3fb37ec759830f308a3a9c0ea81db1d4a3afc2a5984b00723aa414691fd01ca3abac25c1db1d7e152c1878061037e46440729849b0863abac20c18d03ce3afc2a581df1d4a37ec071984128056116c219844b08f47dc7525845b08a3b046fd80e31d6606fc0688eaf1eae0e448d2881f26753d5e6fd8eb3087a0c0407197c31d5200e47ab82c705923ab411990c3215e0b1475b86790d9e4d2475c58459bf6038c75998431d5e1ca447a883f2f861f149018ea8b0870a4c75855b58e520ce28fec091037e56d48fe584181a603140658dfb01620c2418783031d5a3acc757943503c6077c0f38ea71d464f2c75f8167051a3aa401c80730f821facbe7d2bd11b1500ea0192bd8b563af2944c06d01ae4f3417d831f062a3ab47558eaf044a4a243ee882510ca4af435d97cf1d71181618685370ab6153c2aa87071d7e3aec75c84f301ce5efc3028570ab73039c90a439d84663ab41158ea9004e6104347839d2b723adac20c02f307a5ff475b583f8d1e60f62ae84ca87630c2476082fd1d5e0e741d857a789c202fc05882fb00d611ccbd38679215e0a2c38d8ead00563aa417e80391d5e01dc3e0887f096260ec75185b107624b4475f583b83c60572bd3c0b1269256d601c94cca68f13843409346a9db15a42fd81f8a9af03f492e531b8a7211c428b51ff9d6a11bcada51bb852a4cb475747f1852a1182234c047031b0a5c75840479d7a60ec75580f700ce60f475a84e9008e3aec2a991bb1d6e11bc0c68ead286a0c74759934124ba3afc7518547072639aa0c6ceab23763adc340983b008e3aecc1e8eb509d203dc03387f101a20c8c759818d23fe46cc7518825111253b42d4815b22b63afc1c88ea525f210ec23451ff872648fc41288890b5a53b28ddc0471d7613ecbd347f19d56089418282ab0aa65d749a0925d0fe1011ec1e983b1d5603dc03391bb1d6e157498d8ead060a089402380d724ba076c3f8c1d903aa3a8c75f8eb31d4a4c4c2d583930fe21ae48ff4047b0763aac18b8eaf01da1cb4be58225060a3ad47549771008e0b24bf594d704995e9e755983b26363ab4112983d01ee06349f8808d1d525dc4011803328a219e48d9881d0f663ac4126829f2f4d60eec1d983d831a3af402780f7011a432c27c8ebb23763adac1dceab1d823ad4c1d8ebd09d25f2cbe6583b8e525feabe6cea92ee240d2a70c4cd09da131423c8eb4a637157407b8067286a0c7475980d724ba0c2c0ed81d51d463afc1c993cb26361fcc8bb94e130454c6e98d8ebca5131a0433f8eb725123b02a47c3191d5a024c1898eaf06423b0403082fb01aa0344076853f0e561f843ec88650ffa1c0c38386bb0f2e3ae475f86250bae178c75293cb034509e60e780610726523c8d891bf238a005413c548f801e0044a4751098e5603b417d831f06363aac75697cd1d5246cc88497eab073024c1129468a8930bec18983151d563acc11283930fe309e43f89448a4331cac90c43318a8a0cc2b77d83303fd4cc60e181c5260b3a8c1da8eb2873b1a3c75b80d901920314063839d1bf603ec07b981d1d763a9c757872d05fa) (q (ReplayFast.packedGroup 6 0x483a302c67f061a1f74412889d10ca1812a79c02b008e600c33c94f304fe3aaaa79d4f3073a08740138047061a53e404980951d5a3ae4188822d0aaa3aa4c0e80d71bf603f475387dd02ce462c3e09202a9f30c3429f839d043a45caa79c02703a2070c0e78ebf1d4e3acc2ad93f8a8c314fc2a48ebb11b63adaa02c3071d59500e0e78061073a1f0400788bb06160c04c248eaa91a719e434788d31d6d4f4601c93cb851a3aa292cc53f061e46c2886c8891d6a133431a839d008e463475b80650a763dec237961d28c21c9439584b31d4616a476086791d7e50f488692c11d5a3acc04981c5087a606c40581ff02be055cb318eb106e2046cb94518d8902155403684cd0c6a158402385092fee14fc760956f307a1c5c04480d6a19b0e742b08eb91ea214e42b64f1d8aba011c605c31730390cce755821f1d6e063c412888918165fd40af83331d763af41ce8eab1d6e087c0c78825113a11a475387271ef5302e2a486832f7a12da5eec317239d2aa607188e782e601d22b1c6eb09521a5a1fac825231622243e084b3001201e2184c3092e110cce75e80fb0aa209bc75b84691d4e019c02384dd01ae5fe475780e906665494190831d1d663aac75681c5087a1a048d98821238a204441f81ff2726189c392858a86673adc760867d1d5e019c07d804701ae0bec19994ff05220a0c75682ef1d520b245ee43339d6e3b0433e854908d23a9c75780e91d561a5cbe58fc915520a840e181851d4509be95b847928a905268bb8fb4808f06fc1998eab02923aec1ce804711ce37ec2348ea707ea3afc0f281e703c23a8c7598ea527960c2c1c980911816465c2b1826e98170fd475f81e51d46239c6fd89db88d2276c75343f591ce37ec02384cd02923aec06283f502be023402784e51d690fd60a48ebb11ce37ec2348ea70c6214f41ce83331d56018c0df83f51d46078c0ee8eb31d4a0c2c04880c1102243340ff43f582923aec29e8047099a0fd475b80d31e3a077c7598c0b0cf2132278ec8e71bf60ccc7558f1d05fe5fea78ecea502923aec29e839d2805239e02381491d76114e2788ebc808f052475d839d008e14f475f845329f237ea229cebd06663aac0a48ebb008e14f475f81e71d660794751839303b63a9c0f093cb073a18d40b4826fa19a4792023c1491d7606fc0238ea704de3acc0f181df03ce3a8c9e58ebf0c62276c75e85ab096a051a137c1491d760e7413784531bf6239c0238ea706663aac03181bf061603044088c0b1d46079475f8631219a3c740ff510780460232866c43d2ff53c760f2984f1d7d302e1998eab02923aec1ce88e7037e0c2c92c49db82d23af2473c1491d760e741998eab012202dc75281dd03be07847518eb31d7e4af413c4453808e3a9c0a48ebb073a0ccc75584530122000c0078ea503ba077c7518eb302ce53cc9914453808e3a9c0a48ebb073a09bc1998eab037e53e43eb8ebf06163acc0f181df30ba3a8c75293cb00f61f1c0d88c0a808f052475d839d04de0ccc75581bf008e07540ec8dfb1d4a3acc048830b0fad0e7607380eb073909be33c83f51d6e052475d83331d56034c068826f1bf611a4753845309f23ad475e867f0c6a3b0447383f51d6e45440a48ebb06663aac03181bf01a23ae47a884710ada225c44a889310f2223445d93d10a2e0c1417f8ea90d723ab4757822d05b20b12229c3f51d6e034c264426f88a60ccc755830b04de3accc2e985f308d114e75e984d08a6000cc2848e78126025475697ed1d7122ae03a800909650fd645581491d760fd475181d71d4e079475f86311d7a190426b85a91a3922ae0a48ebb0a760fd475181dd1d4a02440df83331d56018c0eb8ea701d6078c759830b236246b40f28ebf01a60344266920f0e4a3af42d484b7280a19e43908ec087eb3af40a48ebb0a760ccc75585ad07ea3a9c02381d503b237ec7528eb301ce239a1fac5ad02923aec26b863502d20fd425ac7f5115617421fac16906663aac88383f52fc505260a48eaf1e3a5fe46fd41499e3a37ec2348ea706663aac0df82ff01d2052426684fb09fa3af475b8eb50d0211bc7e498450a8e209475f888903ca12d42d68ea282935cf478e8dfb08d23a9c07483331d560bfc03181bf018a1c94be58ea9231a087c0a490cb011a5dc4b28802313b62a9cbb4883f1076471445d87dd308a19e48668eb6aed33a9c07483331d560bfc19c81ed16b505261998eab1e3a37ecbe58ea9043e0c9c15084691d4e03a417f8063037e034c062815f030a3af47519769107e23d475981df03ce3a9475f80910b5646c40a498450a861f7475b8eb90cf24e72bb4c3331d560bfc06991c50fba19e434091e789923ada8c6d18d1d7a1374a5a8eb6a31b3ad42748ebc9e3b0ccc755976901c63a9c0eb81d503b23a8c7528eb3072661348c691e70fe643ec00391770f8e615c33c8f1ca3571ce42c54e6b87261a0427085b11cd600648d55769aed20ccc75581bf30a63adc34084e11f920c2c759985d07ea617e8bf807ab0a76134c29585d83b2078c75381671d45614ec298eb9012a5da475e845386663aaca7c8ebf09ea01ec3e087c50fd64ffc75981e303be3a8c75285ab2796114ac29c3331d565da40df90f3099a13dc75a803b183e3b04c2883051d5a1b3cab75851b09a0ccc7558063037e46440488ea503ba) (ReplayFast.packedGroup 6 0x21de01280470ac6035c06c86911d56045c75283050a8221040e08ea708d23e94bf887ad1bf52106bde8fc8905b018c04881cd01822004a254615874e3ac22f7c3b928b9158e30a86911d56045c752811b073a1c2475d8ec10a9e15442a68eb71d7e17bc75c86830bba3af42d485631b2518562ed8eb30c2a3ac41d3967a8c2b14dc3488eab00c6045c7528091060a03043ef91b1100245dc8d686151d8220b42aa854d1d6e3aec34197db0a6e5fc4259482d822e3a9404883050a6e1a4475580630182200430a8ec1236246b40828eb928963afc2ad8eb70d0611ccbde84b28c2b041442045db822e3a940828615105a20042ed88418abe1564b8445db905a200430a8709022e3a940e584190d223aac048811b02320c1401580470bb619e498a8eb710ee3ab472a88410d721b3c75f8eb90a8e1774bf0487783960c14082802d044a27248d981a30a8220742eb8eb9236e14a435c82b49083609472a45db804a011c06b882d1002185438481171d4a072c3488eab020a00b44208bf10bb63ae443b92dd21e1176e08b8ea5039620b440081050bb6068a5f8c6150e12045c75286911d5600b408d8025008e035c420882d1002041475f94651d4a3d4c43bc0630d721b3c8c38eac9083210475f8547307a3ada420c047307a3adc29d8ebb0e421604311482d8c2a1c2408b8ea503961a4475580630122046c08c8305018220b429d85391d6e3ae498a9150905b00b408c811b0c2a1f1c08b8ea50396024418286911d56018c38480c1004a011c29b80d710ee3afc4208821083200ac75d8fa524a63a9c757843d06721c944168eb70a823ae4390867923663ab43678e5490ef14f42a38eb7105b4c54c1694508e13009402380d9073a035c2a98eba8c2b045c75286911d5600940238ec10e1203641ce80d71d76153c2a8854d1d6e3afc75c85dd2fce501c43b86148e133b04384882c97c72fc425c48aba1b23ae2416c1171d4a024418281cb0d223aac03194050fbe22c44558ebf0cfe1e5c1828be30d7220b2455d405005a4bfc75b8eb10d223aac3418063022e3a940488305039646c43e291ad25ee598c0af81852f3622ac6fd52f78d223aac34181171d4a024418281cb25ed50162a48545306d1c2676086911d56018c08b802d004a011c33c882d0e1214dc2a5853f0a923afc75d8eb70c46430495847098d7219e47608ea5039610640488305005a007c01287df018222c440087090f2e3afca0297a91f6150160e58105008e4b74312482d822e3a940e584190d223aac0318119060a00ac72a8ead044a20b415a86bb1d7227249b2c02d0a6e148a416c091060a041441691b710021f640d185490a8a175c75b911b1d713956a3182c48d235fa434847b18a9246ec6fd84db0cfa1ec2348c11b023200ac1458e551d6e1a2634486910ebd395608d811900560a2c3438ec10cf2045c752830509524d940c68dfb1caa50140e68ebf0aae154475c8ebb2c0e5f0272ac549020a0e7475d854d0aa23ae475f847309c2395425954058d0e06346fd8ec10a9219e40489404a6cb046c08c802b05161a1c7608025008e035c9b28dfb237603ec75d5365804a011c06b80d902360464015828b0d0e3b042a48679022e3a94048830526ca5016b6487b0a6cb009402380d7039a070475f8ea71f4a4fd4be0430580560bec18297311d825fb414593651d46046408d8686a6cb0bec0128047280a5cc4760802b060a5fb4145871501ae1c2c33c93651d6e02fc05d81052ff2600cc028dfb09c2602c0a08167096e3ac47538889051e1f2cc038ea8b0175ff40a3580588d20a5c14a80fb011202147538eaf1d76560439684d91555600ebfe814aaff30bec0128047280a5cc4760802b060a5fb4145871501ae19e49b28eb7017e02c43fa90fb11121f1cbfa84d92ffa12dabfacebb1f4a03ec7538dfb02ce138403d57ed860a610c757830130a9581e75b828b051a19e4b038ea9300a37eabf1c02d307d5cc6b988304a6cb0c149b29855060a00b4187983f1d815dc601280fb24a94d96a02830505f600b400f802500560a2c32c86912c6a4d92a02c305280a3b04b98c30330915c2675f9465a8963ae287ed0fd0295501618282fb020a00acb8485530aba157c2ac8ebb1d6e3afc75c973105160e44bf894051d4616c495390fda1fa52eaa02c02b060a0becb98828b022e046c1dd83b51d665194a025731ae12157475b85591d7211cc2af8ebf0aa63aec18280bf020a00b400f80250cf2136425988810ffa58d4a258687023e3a92b84c2fb004a0c14016801f2c6a5c2439186878d0e5cc2b84c02d060a0bec08280470236167408f8ea30a523a9475c87230cf21a3c75b8e670a33189475f433fa8c6449c205430585f6009401580471d560c3417f83051d823abc75697090a320b1419f871e8a333aac1828ead06163acc1ff9709061a3b0402385192ed33afcb94d8270b3a189228cceab060a3ab41868ec10d9e3ae435c830b1d660ffc75282ff1d5e011c17d9709303a37ec01293f91d4e02fc082802d0bba512c3ff88030f8a224428c800908e63adcb108ebd099a2aa2b84ceab061a3b042ac8eb90aba3adc239855f1d7e009491e8ebb060a3ab41858eb3017e04141ff8ea528961ffc8d697f1301548f61868ec1008e154c91e561d83a659ec1d38eb2aa4b175c86c54f9838e))) (q (ReplayFast.packedGroup 6 0x3a8c18281050a6e156c2aa854f1d7e3ae475d81d1012a0e7422488830dff1bfc751444982363a8c2ad92bd1d7d109608d8ea3060a041421285370ab615542a78ebf1d723aec0e88095073a4af48df4425805a130c08d84cd084a43ec3e388771bf6210475584491d5e4d1420d807a919713dc9a291fb1d69131629f84c48893011c224831328c21312420c8771bf6109487d87c70fe645dc266830510c2210475780b3089121de21287f5113a133423484fb09f23a9c75d8eb51d7a18d4866910d1d5e112478e980090831334182884100ed21867b98841800e09c2212c4cd02363a8c016804710c23acc42080af017a07440e181c91d7e3a9c752811d023e109475584cb10ee4c547d288aba5123b0243bc4491d5e0c140168047099619e498a82771d822094395889d2461210608d8ea3020a2102430c11b1d4604140e78841828a1bfe4ed8e5a8c171b148cc444982363a8c0308305020a00b4305831706260c541888ec11d563acc75681cf012611248d8839d1d76130c33f8fb522ee13ec3f98dfb268a4c8a305c11b1d460c140828025008e035c46d981d01b203f475d8dfb1d4e059c0e18145232e43ec00187c708a601d2212c11b1d4600b40e881c303923afc7538ea526860474305433186623abc21286cbb0863aaa262d7e31d81109608d8ea3039e024c03083050726109429b855b0aba030475f8ec110c2485a212c11b1d460e4c11283311d5e073c0498061060a00b40128047089220ac42f91b1056a10a437f8ec1062e3c7406b8dfb01fa3a9c0b388228663046c75181cf01260184182802d098a3ae41988eab07261b2c224885f2362109499d85390a8610ec7538ebb25b63afa365c5370ab61574a078ebf10823b02198c3311d4a047c08e811b1d46073c030802b0d121b2c06a85370ab61574145940f1d7e3b041c88841903e485a365c3311d4a047408f8689005a132a262c3311d4a047c08e802d0aaa1314755860b8d12132a262c55506623a9408d8ea3039e024c0308305020a00b41128393089220ac42f91b1056a10a435c915f247e3afc410860d21f6232a224d1c5253a3ed2198c11b1d46073c20c82ab020a1b2c0d185d7107a13141988eb922361ae49894331820a046c75181cf0d96068c18280930bae20f42628eab0726182c75f802d099619e41988fb51d822084224886126763a9a41ec55b0aaa3afc2ee8eb8898b024c182811b1d46073c030883d281e22c401688411d82131433c90d91d721ca435d8702898b046c75181cf00c20c148d887c5005a13142668eb1052e0a3c6fd93191d5120f60168537107a210634784ca907b3b042a288aa8d97046c75181cf0126018418287ff10021f1406086911d561b2c1908ec10a7e3aec29b811b005a431c2618dfb099a20b69a2807a8d9714dc0168025008e035c265868f1d8214fcc1684c28d231ffc8e282250bb70e4c13841cba896150c8c4411b8236072c760831d0646045c93441cb8236072c7578117062a0c4493441cb83963adc2ed8eab0236035401682830995072e2ed8eab0d2237ec02f81171d4a046c18f8eb30836072c0638091060a011c2a487df10861b2c21d843d1d4e4bbc75846cb883656d2348c11b0bb63aac18f83191d5a3acc2348ea7087a106c8cf82911d51176e20d81cb022e3a9404885db1d7e152c3488dfb0cfe106c36547d788361a0c365d4a53045176e20d8305005a007c01580470bb614fc2a48545280a3aec75b8eb90cf24ac4a4b9815099a3ad46fd872926725f343e087c92316210c4548277066a1acc1c882c70cca056c75883e304d5176e031841b0396046c08b8ea501220c143ef884322ee176c75986911bf611a4753872911e91a460e58063022e3a9404883052362046c06a802d0d223adcb6497dc8d23132c26186790bdf13343eb45db81aa031c18d8ead044a063c1dc8eb68397046c06a80c7022e3a941828025015e02f40e681c103963afc7538eb325a211a418f8ec11bf63aac1dc8eb70ac75b2472c43b9808e4a2208dc02d004a011c3488eab0ac6035c06c83b91d82046c75c85ef1d6e1b2c75380ff29ae3abc2ed84c3099a3e722edc025008e158c06b86cb1d4e3e941dc8ec129ae3abc395853f01b2176c75986911d56045c7528091105a5f42365c5ef1d6e046c75c83b91d820094023856301ae0364016882d0d96152c29f946126ca3afc75d8eaf0d724ac4be3857f281920b61dc8ec10d2219fc75546cb822e3a940e086911d560ee4760867f0d223aac03181171d4a02441828025008e158c06b80d90fbe22c406088010bde3adc08d8eb907723b042ed8eb3020a00b40d185d70a521ae4ab287028bdf0ee47608025008e158c06b80d90d223aac08b8ea5060a1a0c2a485ef1d4e070442045ef81b211a47d282edafe239646fd411b87723b042a2850b004a011c2b180d701b21a4475581171d4a046c1828105105a0bb475f43b9808e176c75986911d56045c08d8119060a2fc435c83b90ebe1b3453891a91d590ee62b188770e421c9402381170232046c2ed8eb317e21b2c75c802501ae03647528305020a0ee42f7843908760d147578339107a1ff4a25976890ef011c08b81190236176c7598bf10d963ae433c931510ee3ada365c6cb0d9e17bc3af4bf18ac6176c759811b023200b4b818679262a3adc43b85231d71) (q (ReplayFast.packedGroup 6 0xb421286831d82111c25cc093012a3ab475c85590d9e06a4294444782363a8c18281d106623adc2d88105268a220a212d35319ee12e20cdc3311d6e046c7518061060a02440e484251d5613147578447083619e40cd8ebf0b62151c3f0888917c5066e2628447084a046c0cd974506623adc28c85411d725b1c34c4519898a3abc28c8025008e106c2f780d702363a8c0e4809100c20c1408287d90ffa068c2eb969a898b131476084251d56046c75181c901220cc475b8305020a009402383170e1217bc06b981d01fa04046fd8ea71d76059c29d8eb12dfe465c75f8391072660d475945ef898a3b0408d8ea3039202441988eb700c20c1429b85590abe154c3f08eb91d7e3aec44485ee888f1314760811b1d46072404883311d6e01841828eaf08361a443f08889088e15642af85531d723afc75d85ef88e616c4bf884b0888f3abc08d8ea3084a3aac2f783931d660e4428c819b005a007c01280470d0a046c7518047033613147608eaf0a3217bc1c884251d560e4c7598eb1088e3afc01280d708360724182809100c21a443ec87fd020a513c3679464888f009406b802d003e513ca8984472c6a5ca4204469182363a8c2128eab0bde0e4c75983911d5e14642628ec103360cc475b802d003e009402385370a82035c75c944f0d9e1a16b1a945c8bdf3abc28c84251d560cc475b811b1d46009402386851d6617bc29b853b238e035c7d28dfb11ae3a9a2f7ceaf083617ba342c5190836109475585ef06623adc08d8ea3004a011c29b853b01ae3aec07d8fa51bf6539c75345198836131476084251d56046c75181c906623adc1828105008e0354191831d1d663ab41c986910bde068c2a385d70a3113162128eab02363a8c0e483311d6e0c1434185490fae20f4757841b098a0e4c3428eb2907b1f5c1988eb7084a3aac341811b1d460c4475697fd28911f5e1988eb7084a3aac341811b1d46041401280470fae03641ce80d71d7615442a68ebf1cce3ae23ebc3311d6e15242128eab0d06046c75181c90122018418287df0fc245dc44484c5107a3abc3eb818f1bf6006400384b90282464241ec11b1d4610947558eb106623adc2a481c9060a024403087df22ee1a0c14c945f1d5113161988eb70a92046c75181c9060a02442128eab0d064662224c3311d6e046c7518105004a011c06c839d01ae3aec2a8854d1d7e4cfc75c442586623adc08d8ea3020a00940158047084a112406c839d08363aec7578313246e2f74929828b0a9a3b0475f83911d7219f499f444983361094224811b1d46072404883311d6e0c142628ec11d620a5c6fd867d24151316048811b1d460724182819b084a11241988eb7020a00ac190828b07221312224c3311d6e046c012802b008e14dc2a485471d823afc190828b01ae0dc4090859d2d3510960cd811b0662109472c8ebb0336112418f883d02363a8c0e483311d6e041401280470aa65d7406b8ea72fea03ec3e08dfb0fd6059cc054e59850a610c757819b08920c7c41e867902363a8c0e4809106623adc03083050a761ec43ef87e11d82210c44484d90e5a610419c8ebf0876544a41ec33102361c2421245ef86623adc08d8ea3012207240828305098b5ff48df444983360cc475b811b1d460094023842506421c2422485370a76035c75d8fa52fea040407d8ea70f823abc6fd87eb23ee059c1c88f568893046c198819b084a0c84384867902363a8c0e4809106623adc1828eb1052e482c6fd4425ae8a3b64349875902410cc608d8ea300c20c1421284490cf20cc42628eab0d1e3b042f78ea50122072472c87df108622c441e8eb330863abc39495b51cb7107c383483d82363a8c03083310892131475585ef1d4a072418280911cb21f7c45887d90ffa1a3c7608679020a00b400f8025008e5594b1a86890b3a068c381883d0d72446c31297089cb311242628eab0506009402380d9073a035c2a78eba8bdf047408f8688898b13146fd84490cf2109408d8ea3072617bc75980af039204fc75283ff1d5a46cc8c587c130b517be08d8ea3084a0e4c7598305089219e419886850722011c75885ef1d5e1fe622584388bdf11243fc855d060a106c1988679098a37ec4e48ead02363a8c21283931d6600b41ff8ea5098602442f747f988360cc408d8ea3084a0e4c75997d51d811a1618a831b1d5e3ab420d89c8898b109408d8ea31cb2364c02384490662046c75184691d4e070c26297711d760e7433c8eb1053e0a747578ea9294a5f540488ec11d4a1a2c34287f8898b19e418a828306363abc7558ead083660e2198c3311bf6109408d8ea3098a396675983931b27063475544c5866237ec29b802d004a011c26280d706463b048639828898b022407d97c48663046c9a283310166616a198c06f0a6e10941c8811b1d4600943e0918b06623aec29f853d264a3b0475f84c51d560e4c6c98eb31d6260d40814331805a14dc08280bd02363a8c3e087eb028e130c0238ebd0b563afc198857d05b50cc63e0918b016614dc012804701ae364c755831f29fe3acc1988eac9b27112433c842502363a8c0128047072646cc75993cd1d592fc608d8ea3004a011c5f84449805a11242654bf1a5a60404759923707263aaa538c03b23ba510c75c49dbb0be051a43bc3ff1d59210618290af1d5a024c90a44498236) (ReplayFast.packedGroup 6 0x35c46d80d91f4a0a9c60f8ea7038a070c0e08eb31d463a941d393b883373aac33f85451bf6011c06392891d66066c75683111d5e0a9c20d9339183e1f040e7918b1d4609dc1c8967a833708948d986bb234d052e0368eab247a37ec27b8eb50076133408d80470a16052c760867f033608a475783111d5a46cc8c587c100f209e60af8157268908a6755867f1bf60c9c20d93390e520a8c3e087c9047e462c445884323661f7413b95b5066a3ab4114831b05aa3acc418841f118e1b0c380419b89ee3ad401d84cd0a9e01b42b0804701ae236c06c8fa51d5e55bc03b8ea70e521ae43e087c91116210c45a88f51d65052e240806d09ee3ad46fd854f008e047c75793390f82462c0a580d70afe55bc3678ead236619e4390414b9bf613dc75a804700da047c75793390f82462c18e8ead236619e4c1e411f82022f7208ecea71bf6059c05980bd017e0474035811f1d563abc758814b1d6660d41c88822829702cc05e806b029352f4755411d808e047418b9252823f059c05980bd0236011c0358eab11ae539c02e83911d6601eca8987c708762044b778627023d04767538dfb1d5e04740b380b3017a14dc02381491d56052c759843d04f20e440cd862726b247940ff8ebd0e420014407868f0f8a3adc2708aa884f337ec08e81671ead066e29b804705b5052e7538dfb02923aac08e814b271218820a5cea71bf6059c09e804721824d6475e819125821a3c75b84e10b5a2a820a4c11d02ce02cc05e80bf0236011c46b94e707223acca89843b023e189c9ac96ef2582204433c946c823f14dc311411d86420c8c75594e71d65046e01683311d6e066c752811b0a6e151c2a082791d7d046e0cd8ea502363a8c1828105004a011c08e8ebf0bde05240a58ec10972157c06b811f1d763e9493080fb1d4e3abc6fd81671cd1047e0a4811d1d7e047c2f784471d560cc475b811b1d460c141768ea703861a0421242ed8292052c76084b9023a3afc08f85ef088e3aac1988eb702363a8c0308305004a11a481897f11bf63abc91982ed110e22248bb87cb10c204fc03d42ed86623adcbf8814b1d82047475f85ef0abe066c752802d297609e62248eb88297052408e8ebf004a066c752814b1d5e498475d83311d6e111c7558683023e17bc08d8ea3060a10940e18ea708d20bb20a5c3311d6e111c7558683023a3afc0a4811f0bde046c7518305004a10940e18ea708d24d046fd97d91d7505262f784471d560cc475b811b1d460c1426a81490d0a3b0434182791d660c5418d8eaf1d5a44248d98ebb104a2224a0395071d72434475a414981aa17bc2238eab023a3afc1988eb702363a8c08280af073a106c75d8eaf17e20c5c188814b1d823ab43f9868302911a162f784471d56046c7518305020a0c8c18e8eb31d5a073c1c9924689ab17bc2238eab023a3afc0cd8ea502363a8c18281050bc63ae404a84d50d0a3b041918eb3039e489a342c4d503363a9408e8ebf0bc63ae42eb85ef088e3aac1988eb702363a8c182868304f2502c75986bb06363ab226ac0d50bde047475f811b1d460414057839d08363aec7578bf1062e0c440a58ec11d5a1fb444684d4888f047475f844706323ab41908ec101260c141898eaf0836046c7518061063e3acc0e787e11122135406a80470c4913560cd8ea506623adc2eb85e311de3ae2223c11d1d7e066c7528025008e111c760855f01ae06a4b4d4447888e13546fd83311d6e610cbe045ef86623adc08d97fd1d45135619891bb1d6d112e2ab84498bc61482223c11d1d7e047c1988eb702363a8c01280471d764d042a88ea701ae070c07d8dfb02ce5ff408e8ebf03363a941988eb702363a8c182810511061f6c04a84d51d723ad42f190d0823f009402380d9073a035c2a88eba823b111c755811d0836612208ec19b1d4a17bc22483910056111c755831f0516047c08e868707fe3ab40498ec10cf2046c75181d106623adc2d88061060a041401288830fc21ec44448ebb3082238c2258eb92b025e047534449888e3aac2f7831f02363a8c0e883311d6e16c40cd8ea5060a041422491bf012621da224c3311d6e1c2422445ef888e3aac1988eb7004a011c2f7868501b20e7420d8ebb1d5e2f7418984499d8219f422446859d660cc475b810502363a8c2f781d10b620c148df84b91d821e5c50945ef888e3aac08d8ea303a20cc475b85b1060a0e44c218eaf1d62106c14b828f089637ec754803900ee1f2c4209215111219e4975444b852e5b3a223c44b1d4e111c75783311d6e1a14760868302363a8c1828eb10d22038c2f7469183a216c4212444b8d0a3b042238eaf06623adc08d8ea3020a112c18a8eb30726485c8b892a68897111c75780fd06623adc3428ec10d06046c75181d10b62066c7528305004a011c348839d08923aec1c997811d663ac475c844b11c608440af981e8d230cc475b86851d821a0c08d8ea303a216c418284248d0b111c757811b1d4607441988eb70b620c140828047062e1c2425c8883237e1a140af83931d4e3acc22893668973066c752802d09711a162238eaf062e1c2408d8ea303a20cc475b85b1060a041444181672b0217be14f8dfa888f046c75181d106623adc2d884471bf611a4a748ea68a331a0c21244c5a2e24cea223c41b02363a8c0e883311d6e16c40cd8ea5060a)))) (q (q (ReplayFast.packedGroup 6 0x21c6fd804701ae154c760867d0606464c179c2f31d6109e603580b1064e021c6fd804709e6035c13c84491d6e4cb476084b30abe15641458ebf1d720e44223980f0b6243f4a5d800511121f2c1374279810e37ec058841b0236011c18d8eb70d1e156c2aa8ec11d7e3ae4142827f02ba09e4212431b8cf214dc0438dfb09e602c4396841b008e4cb4760855f0ab21c5475f8eb9243a221c8d688891086225c3e597f711ee01ec3138ea702be086421d8f7f06763ab4163912686270bf4bf542f3ac3a09e60e88ea2816302c4757426f89b650ea0c7c56109ce3d448ee847128761bb43e088710a2d0636c198ea681631b2c05880470cfe1a047608eb7062e0bca058c0871bf60634034806b00da3a8c0588eab1d6e1384137827913720e4c7598eb105323aa410f803900ee1f0443f918b031e1f7476080bf306a610475f4279831a021c6fd806d1d6e13840358eab00d202c41c882791d520a64758426f810e37ec0c6806d1d6e13840358eab00d202c4a7e826f07221dec1e182991d5209e613a803922f909be758818d04de033402387f884df021c6fd806b1d5601a40588eb306160cd20c6c18d1d82021c6fd804706263aac137923901ae3ab413c91b323161f0418d808730b237ea189c331031a3b040438dfb0236011c91b83131d6e13841ce8ebb0a9a3ae423982db11121f2c142828d1d5200e41998079016211a60af8154873b0e7419993ca862714dc189811b008e236c2ad84c11d763afc234803321ee0a1ca794469810e37ec189804711b63aec2798727073a50ec3e5889d0ae218b475e433186621b2a199c0871bf6138401c85370236011c9a480771d721f042ab887f1d7e12dcc20980f30110cc60c68ec1010e37ec023830d04de48e406b8ead04f246cc8c587c106623adc2a482ec8663021c6fd94e1010e37ec18dc07b02be0cc49a2426f861a021c6fd804701aa14dc13782ed1d6e236c2ad85551d763afc75c872709e65efc30281cd03a6089475288771d650bb627087ac84df021c6fd82ed016106360438dfb008e047c18b8ebb01ae0e7427985370aba15642af8eb71d723afc90e8095110e46b444491770f964d2401c8ea9051a3aac0438dfb0236011c9ff934700f63acc1c89833087211447534185806211e42408eb51d7213946144087aff65f2c0c68ec100ce021c75d80fb008e06142a780d71d52364c39482fb083611a4753867f043e1f7488591c5059220fc75688f506363aca0c6c067010e3aec07d8047030a153c06b841b08d23a9c18e83231d5a3acc21e97cb233e3aa20c2c0871d7603ec2348ea700ce011c75b8185031a3b042a980d706420c741918eab1d5a3acc8d991c5107e5054c11418d9d6e021c75d87292f963aa48ff90cb09fa0634199418581f6019c02386810cfa3aac7608321239d021e6c9872d0236011c1378ea309aa0614422889d1d7a13bcbfb815d010e055a0c2c4691d4e046c47a8eb31d6206148e4462185fe14ec26c86812fee225c8d691c5258509be17f841b08d23a9c0e1826f1d6e14ec26c8f1084df135475e862108d23a9c0e182ff00c61cb420d806709de483c75f826f011213e433a853f0a723b0475c92d1231a3accb1b889a8ceb0bfc03190dc8c430bfc04a80b900223ae424085551d7a13bcbfb8897238a4a743ee45ef8ab2302a26ac4691d4e18d475e44b98a76133c94944b3864e3b042af8ebf043a01941ce8537045608cc7548ead05920ab4223926c88933abc396841b0aba15547608eb9089208ac1198ea927ca3ab2224c5551d72156c75f855d1d82106c08d828b088e612c212c4f30849111e0e881d32609109602f8095060614dc90c921527d200cc23c90f68843610c2ad8eaf099611e475a803b09023ae475e84f10e5a47721ddceaf074a3acc21093310722106c08d836d2676217c40f87c5234a60441dd8ea28843059cc0743b58236011c2d68ea3076a05720c7d18b10fe063c00c93be87eb0bfc20d811b008e1f148e2807b10c2057c9a2839102a90cd675181cf24550c16329867485db038c19a8ea68163106c757839d1d76011c037827911b63adc75197fd268a3a8c20d8eaf073a3aec023806f04f2236c75b84e1016602bc05882ed1d7e494c0358eab0d026084c0f84b285db4d14751841b1d5e0e7475d804700de09e446d8eb709c202cc18282ed308201ac3408eaa860b1384442888921f61f2c31c800500f109e66fd841b1d5e02cc08d8047062e0c4c1888ec11d563ab433f91b3060a3adc270827907e90c166fd80e31d4e0c1419ad8170663046c0238156860b3a8c9a2841b1d5e0c4c75583151d660e4c18b8ec10cfe0c4475691b323161f0441090fb073a3aec0578145000a01e426684ed296a3ad2176c04701b20e7475d841b1d5e2f7476088db01ae3adc2a682db08e63ae216dc4e1277d066e023806b29fe3ab43e488430f82222c02f80d7246e0c8418f8eaf1d823acc20d87290a8a4d44ada84210e09052e27b8eb51bf6017c036811b008e3aac91e814b1d72066c760811f1d5e0a9c99c87c123160b6c75982ed1d4e3c94756923f07220e4c93b8ea285db106c08d8047038a4c9c91542db808e01b408f8eaf0836153c191975d01ae4304753857f0452503475f4229838e50020cdc14b1d7201b4755923d1bf613dc75a84cd0a9e158402385450336) (q (ReplayFast.packedGroup 6 0x9dc00780030722061475181cf016203640438dfb05123abc08080fd1d763a9c2738167282601d2144c277001e0e440c28ea3039e02c40438dfb05123e947538167098a0512144c3270722061475180b101b2021c6fd856109ce040c14487eb028a057c15a87c90f96210c44e872d2fee0ce4313843b04290ad604382ed1bf50a260438dfb0f820bb213bc391030a3a8c0e780b101b2021c6fd805f11761f0413c827705da3ad213cc0b101b2021c6fd805f1d763e940808ea7266a3aba13bc1851d46073c0438dfb01620364061811b1d620e841d682771d5200e4229921484ef08ac9e44225830a3a8c75981cf016203640438dfb297a066e0c286fe831f3af4278982a830b046c023815d3026061475b8681031e3abc17f80871bf6061475b811b008e05740ab958d01620364bdd87ac831f046c023815d031e1854759418f830a3adc08d804702ba055cac68391031e3aac34080b101b2021c6fd830b01fa3a9c0e281011d76136c305418f8236011cbf4815c830b046c023815d02ae56340af83910162036406480871bf6061475d8fa502023a9c0cc8eaf07560e9c1d783a31d563accb3882ff038a19e4bef41859d7a046c023815d02ae56341c880b101b203240438dfb09e2061475780fd1d4e066414983a7075e0e8c7558eb32ce20c2c0e286790c15061604385610236011c0ab80b1064e605c08140b183363adc11280b10ab60bcc75f40b183363adc11280b11d46073c7598279008e01b415a40b185123aec13c819b1d6e01b405881851d560bfc0438dfb0236011c0ae81570722057c18987c1231648fc13882771d5a001c33c9151253e035c75c8eb5063a063c760431385123aec0cd8eb7010e37ec058841b05da01ec75a84cd08f2130a15ac1d11d7e4b44455422585123aec13c819b1d6e02c40c28eab05fe021c6fd841b044a3ad401d84e7242a1b1404a867923f908961128ead04f2066c75b806d0162061475582ff010e37ec20d805f008e11e415a91b1012a3ae42aa80d7063a3b0418986790d8a13348794313830a3aac33f8952856b066c75b831909860c641448ebb04f2066c75b80b1030a3aac20d855d0aaa3b0475c872b012a131c33c83132fa23aca112c2891d7609e40cd8eb70162061475582ff010e37ec20d805f012608944e4940f236219e441787c505da3ad423c8319273a514475c8ec10d760ad218cc0871bf602c40c28eab099a0fd2176c03b09ce50ea144c27903363adc03680b1030a3aac17f80871bf6106c02f80470a9e0a2406b831d1d5a024c17691b113921f1433c93390c3e3ad2176c28903363adc036854f008e035c19182ec862709e405881851d560bfc0438dfb0836017c08d804722e646640038391072646442348ea285130a2475c80951d82066c75b854f04f202c40c28eab05fe021c6fd841b00be011c394867f25123acc176941f26a2466420f883b2b690bb6759854f008e074c0e28ebf06263a9a144c19b1d6e45440c2804703363adc036919d01620c9c7608289064a3acc13c8eab05fe021c6fd841b02360bb4266833502ba307c3bd97c92f9e446a176c19b21e63ada144c19b1d6e153c1dc827983363adc03680b1030a3aac17f80871bf6106c023853704f20cd49a28eb3279a3ab41448ebb05da0c64760861f1d6a00ec03987c1231619fc8d9428985123afc05881851d560bfc20d80871bf609e419a8eb303363adc036853f25a23b0218cc04703363adc03682ed1d82151475c85370162061475582ff0836021c6fd8279066a3acc9e68ead0cf246cc879918b0f82232a176c2891d7e02c40c28eab05fe106c0438dfb04f20cd4759819b1d6e01b496842898162061475582ff0836021c6fd8279066a3acc0cd8eb700da011c29e854b0a863aec7608eb90646467213cc11b008e0a220cdc11b008e09e405e819b0513055cac6815c84f30614755868101620bfc0438dfb08365b243d6413f8722046c023815f027e60c20cdc19b1d7602c40c28eab05fe021c6fd841b008e3a8c13c867905123b042a982ed0a8e3afc08e83138c76188a144c0871bf602c40c28eab05fe106c2b142799d4602c40c28eab05fe021c6fd841b00be09e476086830a9214644a99173233222ec003814129c909e6751819b1d7602c40c28eab05fe021c6fd841b008e1a04270895329ee464c8c08eb91d7e047413c8ead2366462c3e0882c84f33c9436780292cb9066e05881851d560bfc0438dfb0836136c29d97a0830b02c419380871bf609e41908ec106263aec0c297c11d6d06160c2827901620c4c75d83191d5a0bec20d80871bf613cc18d82831d524e740cd418584f20c8476080b106263aec395853f06323ab4049831f1d660bec035841b010e37ec08d8047099a0c6c754822b265a3adc0c28ebf084219e4144815d1d46073ca474185810e37ec02f811b03a6181c45d80331126061218dc039059208849118076862709e418c8ead06423b04058841b010e37ec39497c31d5246f418986b90d7620fc75c87c52d064ce475a419b845602c40438dfb04f20c6475683211d820bec06a806b02363ae435d819b26723ad402d803108f211fc75b86db09c219f41418d4084f301ac02382791d76467475c833106363ada198c2791d7601ac0239254863709e475d806b008e0c6c9288ebe863709e475d806b0162) (ReplayFast.packedGroup 6 0x45b213ac6dd26e60cdc369427188ba3922132c35d2ead08ae24e85a0844b0e642d59148833705042e39418831f453420f88f3217e21bc375959f087d063615e8f30830b1d548b3414b83ce188a0a4c6e1057a1b620a2c1392b9a004a09fc26502720e3208ec75b0ea60efa08dc6e704ba5302081c53d03a622ea05fc32327ed02f618b873906b102c607592fc810f104cbc640719a724fbc69d8d4c808f1c6439085590db1001600280bd1d56011c75983013091011e05e8eab3086046c1c880bd1d56061475180871bf601c47538167000a02fc05880d91d5e040c18182fd008e3b047568eb7215e5e9c33c868d1d724ccca3597d68237061475180871bf601c47538167000a02c406c811b1d5e0bf418080471d5a3acc75b84e100f60ffc3e092831d49046e05e8eab000a061475180b102363ab41d893ca8237046c75980bd1d56061475180871bf601c47538167016203641ff8ea527a2486a08dc0b102023aec05e8eab030a3a8c0438dfb00e23a9c0b38005017e02ec06c93d100e61f04a0194ae817b3ac4002830b1d660c3476080b1018648f475d82ff1d5e061475180871bf601c47538167017e02ec06c80bd1d5200e490187c70f96204444e84f3023660d475f863111ee53b4a2d411b800a061475180871bf601c475381670162036405e8ea924061f048c5830b1d6602fc064839107520e7c13a93470cf25f9205ec00505fe0a647574071800a02c407e8eaf06023acc17e8ead06063b0417f8eab017e021c6fd80471d6e01c43e0982f076a3af2038c0b101fa3abc0238eb7000a0bfc75598072999011e00283011d660bf475683031d820bfc75583a5218500160c280b101b2021c6fd8005027e011c7d2853d0a7e047475f8ec11d560cd475894cb1d65011e0028087008e02c408180711d723a9c08d8eb7017a052c8794071830a3a8c04385450a8601c205ed4cd030a3a8c0438dfb02ce011c75780b101b2480c3e08827017a00cc75640bd8f92210c0238eaf027e001408d8eb7016203648618ec10e5256d447a843b2d6a3aca023c13f000a02f40c28ea30162036406380871bf6011c08080fd28c23aec7538ec10a7a04740b38ebf1d563ac4c1a94bd1d6504fe0028391027e3aac05e81851d4602c406c80871bf64d14411413f8162021c6fd811d1d763e9408083bb1d4d047608d8eb7010e37ec29e853f1d7e3b0434784208237061475180b1010e14ec2a485471d763e94038cec1023a3afa009c367286500160cd8005031a1f0441381851d460724752801302363aacbe980711d5e0ffc75694cd006708849f340058026046c75597d300e23abc0c28ea3016203640438dfb00be46440198005007600e48cb8eb51d520e44115411b810e37ec08d8ea9043e02c406c801302921f048c58271027e209c0a28eaf27ce3ab43ee81851d465f4c1ff949b03923a9209fc11b1d52087c0a487c1231609c400980b101b2021c6fd805f027e5f4c45d414982363aa40438dfb0072061405880d9268a01ca08dc185010e37ec9a28013030a3a8c05880d9010e37ec08d843b02921f1c0c788111d4e070c76485f903fd052605880d9010e37ec039818d000605220c7c44d1d61046e0a28eaf0026061475180b1010e37ecbe98149039207440e18ea51d7e3a9c7d2818d0f82462c08d8eb72fb23b04a898391247e21da08dc0b1030a3a8c0e18ea71f4a074475f81c91d4a032406180871bf6046c0c782251d6a1cb4538422580b611e4018821d0fba19e494f418f8162061475181c31d4e3e9404384531bf5063605881851d46070c7538fa501b2021c6fd845300f505260a28eaf030a3a8c05880d90192021c6fd805f117646c48c8900d0f824714003807b0fba1334257867923cd051600997d300e3061475180b101fa3a9c0e181011d7603640438dfb00be22ec3e0818e8027061475180b101b2021c6fd8eb3039e004c75780fd1d4e059c0a49849002702c406c80871bf6017c0c28ea31d66073c00991b1238a22ec3e082250192051475a818d1d560e4ca5e919910c209e433c807104de4a7c75b418d844a06147518eb3039e021c6fd805f0162036400988bb0f82051475a818d006600e4754822b845602c406380c3010e37ec08d828b0cf200c4b8984791d72464c75b418d844a06147518eb3039e021c6fd805f0162036400988bb0f82046c023919130663a9c15a8fa4828b021c6fd803b0289004e1128eb3030a3a8c05880c30236024c04a800300223ab475c80131d5208b4bc38eb5028a1f048c585db2f863aaa0a2c0b101b2021c6fd811b008e0bb40398fa50319004e0c28eb3016203640438dfb00260cd4755401381623acc11282771d4e3e9407f80871bf6024c756801300060c9c0c28ea301b242bc33c814502d61cb427980770f821f2443f888b108622a446983390d6a3b043a1870713e626f20a2c679010e37ec009800f030a3a8c0e780b101b2480c0a287c10f9221fc445884311a63b043948e5b277509de0438dfb01223a9404a8eb9001e061475181cf0162036408d804702ce10f490187c10f8e545c42d87eb10223afc46c96ef0c06109a112ceb3044a3aac13b82891d6a046c0498ead0466025475c80b101865e1c754800f0722061475181cf01b2021c6fd934502890ad60438dfb016203642298076828b05148bf92028513))) (q (ReplayFast.packedGroup 6 0x41268548729209144566f88df90d3e37a2886d635274944262d694baa1fb00dc071816d00e543de04982fd2361217e7f88d350b822ab2422c85f10893bf6049808f1df943c6758923b2975437615e8be4a19b4884a9850c79fe22b2c69185cb1b3d430e2d485ab1f25424e3ab875b0d29149619a8524a11b17cc5c7500d8cea1a72800c5a10b4e4dbc7efc59902751f263e484409ef70d2c7bd4fc98bea31727bdc7910f2609747bd4fa58bf23e927cdc5f51f353ed62fa8d269f4b17c42fb8b689f3b17dc5b74f9b8be62daa7b9c5fd1ee53dfe2ac85209ef759449c8934d10793de63db913d03d2211c32190bb2d493dce0f48e2a9c1305a47044cd58f22153c42c4b3f99aa2d0c2f98b3e99ab17d42fd8cd48307190c0c181d716093dae38b93369ecf02442ee85432d013d5e127825b00612c1658282110c852e965d286ad17693d4e0f4972e9ea31104434886b109223b49b44f4b8bee17ec5cc4f3baac25ac2793cf271fb21ca48004f278e5a1c9c7ef4f258bf22c72183c30b060e4042791cadd153207cc52f4f1d80ba270a788cb3d03ea2d62764d55f17453b1e08c983a99471da43b18ca29d8b1dc46e543a38ad60e8a760c12f026a00c26f9c1c11be522a607f88a88d6b070435a4ebf8a8e610275ec0eb1ef53aee3b695b29d73104479d4eb781263daa03dc0e500f503d60ed92f880a703d40294eb58a7e492a759c6dd2af5396e3ac8e5a9d631504a504eaf8a564c6a420c10110813ab63d4959a866f15f419b413f882e04fa05ec10101793aae0be9114846308c4aea4bc581b65e3a1a6c34d1789390601a8e409d531564a394ea782ca5dda752c5a92e193a8e0d6948c84070f4c10147658efe1d92749c6df25d13a4636e8f269d0f019cbb34e698eee1a52733c0df2779396e2cd97249cb31db48944e49803e4a1271ec1652e151d963b187649c5b1b9cac14e1586de5812709c6e32b29346e68d8d2d0c06349a708cf69054d383e078934a9bf713dc9554df780ae452a6f9c0dd2ed537b609d8059274537ae0e48e3c9bbf13ec6dac18b0b75364e3f791c52ffe4c8a69dc061039e1f7a69cc057006209ac24e95fc99ef043cb824c1f80d207748604c0b83be4f325f8c31d0d9e4d7a5f1c6cf2aed2f7606f91a101352f5e3aa94f49787074c3cb941c95a715dc3718711097e565213cd4a704f22b4c27584e31d212b4e84984f11d0d09e613c909495a352648314aa38f4218fa550d329295129c623c918e942721541cb48e38c06238a4e4c1411f5520eebbe883b077523d61f790e891df142494f850685e7076c17948e383e638aa3c4c7a10f112366a3f879c905320a40ab48d7a87e4b242d148d389321682465c55f0e3d16363cd858d0e5d22d61f7910e91574e8cb41834e9153154c05f4891abde0d3a445c25308491c1e074870684f309e484f48878dce10541a3956a91072c142c3863e90ef1f8c857840290c35ee48f9485f90be37b437d8df290bf1bbc3798dea908b37c46fc86ed1bed21062a991aa907b104417c483b8aa610549ad936d01fe02fa416c6d90da6209618e872090471ea49bc4821a5721d22341c6831d8a3b1a40fd6df20a51f363e68bbb255a2f0c1ae812327622f341bd884710922144434882107de299c40f835d06f6211c428913717ad20865ef841f224610fc13683270541207e20f8bde8ff305041cd47f7828211a23f9c26d22451fc6161823c8fdb3f2c7b781671cb91f8e18f828a8faf077c21c47cd87ca43e23e4d145072d08261048700860b1b7c18247b180821244967809c8f5b17248a6411d823a1a52384c5bf14111c1e3e688f48e0b1ab43558d508e030d4423546ff8abe4b0422e97028d97059c0b48e048d8b2a8c2f98a9e8d87070c0fc46bb82de4f3a35ac16d2efd126e3ad837106de126ca4a469180da4232342cecd1f351a0e04b8ec51ece0b3c7bc4675890a130a30ac0c72b4d182e07880aa8c0f151c31785a909621816a6485d0816722043e184b1016601d22edce111c260b24707456382de45748bd93ce8a3304243f144d58a864f7a262c411057a4aecab444c1a4b65c0c20144b3822206aa251c0512a2111fe08881d5035511a609481750fee44f222ec7a52741114e54e82151fcd1136b75875e88931b64223c5592899109e3b88dda80e301c46ef84270d5e1aa46ee44279bbe37943328ddf2d5910969b5867288431b8415e841105ed106e2cb974087eb5d84af6936b093659321e6d5972282553a1ddc7a70dca0d343a443b98e1e4b2a1dac6730cee1d6c3c9838c8763194425143af88265e2c02b978c82670d941e6813307150eae02b804d03290ea63b387631b310e9620b82591e510e8e2b38d5e873f104c1b2978b0792475c231439d970e17ec6af43378416190219ac02d004604ea18dc78f0f26118a18cc31906350cce3008d9c864b17fc6d74319864a044418c81ab03aa09c2198cdb52cf2372218cc31b02220c643d481ab03aa386218cc31b022210ec0d581d506da1034230846507821e3c3d3877b2e6e0c642f885f50bb10c96025832502221ea409d81ab082607542324325877a1fc4191c1d5206d0c6e15a85a286332b4456a869f15a50c4e7a583131e4605c4716431382d6059470a42f3a202188a15ac7550eba0f02144c1110b4509e6a2c84e71d2509de04782fd0596) (q (ReplayFast.packedGroup 6 0x268c4e9841f02823dc43408f928e6f16d44ce8679122a24ec06780cd01961c843a58921147628d4a4289b50872107c866891b0e6d1d2e2da874b07b2086a3a5c74b0b6a086c1f280cd019610e433c80cf0e4224ec036869f148e26644dd876b06ba107c3e4896b8cfe25ca3a5c0cd0cf2033c390806d00d601a4033896b1236270c3a581730d02389a4b5c9150d3e249a48dc16902ce246a2dac99d12d628e402e89e30d3e29145eb85b493a301a40338f1f1c460594706499d80da019c985899c938701b403580691eea1a047d0499d92d6245410d805d1276033406595552c8a0f94a4289e5130e268c21c841f133a27843cf86e3271e274c11f91b2933b279433c80cf019a01b4035872513be1c844bcd02f12e71a04843496b8d4225ac352899c92d71a8402e897312d64ea44ec49738d4224544b99645093e24824b9c9151276032c061806d12e62f5c11182190b9a07d471d8f6292e7086c02e94a313a2270c9bf89d30b8e17cc4ea938912f2245410d806900ce009400e89732959270e48a805d0196030c036806b0446270c10c85cd1fa238ee3408ff697af01b403396aa933b0174036806713c24c2c51a496b80da019c282491b80d6019c8168e60922b086c1eb821b00ba246c48a83ef13c5245610d891b133a246c02e89a306ba24ec3b4806b00ce2454151823f2b2e559c42390bb10a2279420f822513a5245610d891b00ba268c49d83270532245443496a113c9245648d805d134624544b597590eb2286642491d9227925ae02e89d900ba24ec036806b00ce1a844ee869713ca1bac1e6823f048e0a8c1a5896a933b0f8c4c3491580ba246c4f089150d56276248ac91b043601744f089a312760f8c4c38915047e0974b5c832f2b7e279248ac21b123601744f0806b00ce1a94151891513b9264e8428f9692b301b40358ede9237286449b895913ee086c1f783e3047e24ec48d97730dd6264c4ce83cd1495264e49d8993079a291c3558a3a9327264c4cc491b9236299652289e71471286600e821b07c6256401389f704d60a648cc894293ef01b4033930a92b3086c0358067121e25641518e3b133f1b9c24f952892b3267c487893704360f8c1f7806900ce25640c849a792be17ec4fd4959824601b403580670546141c1938561134e25642fd89f6934f01b403589a7227a21343dc872f0dd61a5c50c8a3914431a945164a198d56279e34f8a40934f26744c9c6ab1325267e487821b03124e242d1938504360fbc34c8a191237246c49fca3f0d5628b248dc6a50d4228d234cc7590eaa01b40358698922b046c71d490f80da019c283857b1285086e8ff821b121e4e8c48d85f31229243e8f291ff043624ac49f849f12421a8449291ff043624640358069125a2994ad5890e930724542fd890a8437086c4a385fb13cd086e4d38069127e46f410d806b026e267c532898317ae1684ad5849f132e1a844c949a78436019c034893f032e07a48de812300da269c8278f8714425d3a7c3c06d00d23e1c7c685a91f1d413e036806725b6141a510c93b03d2288403591ff00da019c2d685ab1cea407483392db20c6039c22f4a2180da01a47a8904f1f09269e49d806b00ce10645104937926e17ec4d3421ba3ca01a403391bd032e04dc0f4821b141e479449f893b1496299490589bea41f071c0fc4a1993f617cc50c520b933a01ac03483bd17ae56ac20c85a11482110424f90cd10d628e4522874d0f4a5844a4f4a65927603340658391083e10e453252099eee3e32901c06900ce0c4a8ffc15f0196030c108806900ce09c2510c44110d22124510837ca3fb171c4e951fb94ca01b4035937b072647de2d6902294cb01a48fb8f850b5a414a4efc06d00d61bac37986ef13ba29944ef51f780da01ac034937b1f25479e06780cd00da01ac3bb932ea3cb443c4a149c5a10a3e5249dc93b0bf627128f1c5c7229947761618408a3af0af49ba84070eb60db40f3921126c542d62ca90b4a39f10043af51c78ece1da44d551bf9e961aac6b4420987d208228dec06700d206521efc1372f5a0f7a8ddc49f274e1e128d9c141241146be371879f271d412eb6b859f1bed3cf629688ce98af315c0d981af1e79315e00281ad1dd13136393872d2095312e6258c4d18ad44ce3d391330e8146ae23c84f90192130a8d4c4d32f65469e85084d9214d450607691409db7023c04a8eda8bbf177c2ab8486a28303ac7eb4fbd8c624502785cfe91e1606bc7de51a597722e3c3048b82a343152425b519f8822100a651c7671945027e29c852d0ada478c04f51998dca4a2a842d0850b6216ac8415085a10a16b4847519780ca15248d751939d82169224ac04509293e9e3c786469da31d7c766c59d0b3600c2342cecd0d0a3b442998fa6a09f16b4827519183b2085a8c7c03d03664f828c6c53f0e5615c28c5c0fd08a20d628c4c64703b618fa7b5cf6b1059461e2bd84fea2ff05242ac9362a2fb17dc2fd85d8a2f7173c2e18ac88e8b16043a251779d465ccc87e49db82d6276a8b9c411057a48d28b8c1ab08153d2e7a58b730bf235ba4d8c5591361457e0d4859d0241452e048921ea28b16ac6f551418a7203ac114928698d30314069858a989b31a43048c4ca25318042ff8d24a237103420150bda16642f4aa750a98a4e0d3a687cd0f0bf62d6a7a1cf430009) (ReplayFast.packedGroup 6 0x321e64685c7190d1fde0f785c10fed345668a8b609e07244c2d14ed19e5a37b25abc1ed1ea92d4e5ab85f316a5343676885fb0bf23432777c6ab1e953b465ac85f716a53b3619e834901ad3b2e3558d158bf63452694c5f51a513b0606390e29cd7345c2fd8b629ca32cf42fd8cc49c77075c0ad4e278192034c1084e1d8bba43c26fbcfab1f3e14ac7d44d399a7237dc296852b1e0537de82c85331e0934e6783906b0a5e416a685cc3714e6171c6164c0b9a7a2a9c2e38d1e97af385c7ed4afd84fe519a532c27f2c45292e15282a1009e03e40464a478b2e168220dc759083529163ac875d201927561a889d494872c4459395a515f529061078646947f083c06b40ab81e602aa00ec01d209528ee00e9452947300749aa4a35803a54ba517c01d1da128b600e8ecc944f00748c94a21803a37da50ac01d1ead283e00e8ec09417007488648a9803a22a2502c01d1815208600e88209077007441d49fb803a34e24fbc01d2499109600e84248937007424d49ed803a52e2226c01d08990ee600e83b893cf00748ce49e5803a4f224f1c01d2f0d047e00e811e817f007405f49e1803a597a4efc01d2de5277600e963093b300749b549d5803a493a4e9c01d1c39274600e961493870074afe49bf803a4aa24ddc01d2c8526e600e975c92df00744b749b5803a2bf24d6c01d20610fd600e83f493570074b8949a7803a4b524d1c01d2dd5267600e935693330074b724997803a5a3a4c6c01d2c69261e00e963893070074b0b497f803a497a4b9c01d29b1257e00e943492b3007491c4951803a4fca4a3c01d27e9250e00e93cc927f00749fc4937803a4e6a498c01d269d24b600e9358925700749684927803a4b4a492c01d24c1248600e9252868b00741a24919803a43ba06bc01d01ad245600e90c0806300740184913803a42c21e0d15b0781242e1899362874f0e9c5a2488bab46321242fc5fb0bea342a3e9c41123ad1c763ad836d2a261b52368c2bd2bf2052234cc6d10811119600e8ecd2f2600c222dc37506ce04ea189c01d24e9033600e96a28197217c86340c387d21182036c01d111501a60ea821080cf1e94ac74029820248da013c10f02ad0096a758156803b032c00e83eb019643ac00ec067003a009403680290276480c4d3806d004e032c1a9892706265912033c06d1306269c06583d1238e009c22d801d004a01b4014813b00ce030c4d5406780d2019c0618947131a099409487d28187171c066402981960f74014806b86ce4dda014c0cb07ba009c03597952f165dd4014802701960d4c532406b80da007406583dd0186009c1a380a500d201ac495897f12be283c4df81411d9602644fd40cf88de1242035c06d0196009c1a9806b1226033c493831393ee1aac49040cf80da244c01380cb06a6171c50589f70d562812035d1c70f0223c43dd893700da007406583dd0186009c1a380a500d6242c48c80cb00d23e3478491fb08a206e47f3406b8246032c1ee802700d2019c13880cb00d607a42288f7702e90336065806900ce0c4c22d94ac80db032c1f48915128500a613080cb06a601b40148a2100db1a843558a3e80bb1ea410684648053032c1a982611469009e01380cb00d6019c1f482a6804f00a44a1806d00ce017403582a30a0a127c51c8027124a2fac06580cf019a2f5c8818a450dc2279c38f977280530174492894317ae01b4033850500d60a8c012801d004e127c5f5892d00521b8409d93890b461a6449f871d0d4224c44f68a150a2628ba02ec925019601ac03382a3054e08fc1e8805d2aaa261c4d189132acd24ee3d39390925b032c8818942924b032c035806707ba0a9a489c9130b9e170c48c4913a3fa244a014c0cf0052531248dc6e10da90806bd6838c83f7080405781fa922b032c0348067041a065a3e9cf1f1c1227423a5ce471eb205ac7ed45b59bfa3bbc0b5868287db1e94a134223a9de237210dc5d70a41032e11185b500d601b434b891500ba24ec06780cd0196030c03480670fa6479c3bd84390436278c4958a4b137e283c283841f02823e5471790c302e63e5c07a8f5c8437245410d91e7019a01b40358697019e1f4c3bd83f10eaa1c7c3a58a47124e282c2e383ec8e9701b402e80670e96246c4e985050d56127c502491b922a171c4c1474b8ef61d541f686ab14761cde13094fa87db0334065843900d601b434b86eb1276019c01487bf217a0fb42fe89ab0a0e18244d6950317c6179a2dac2230b6a0174036806713ba28fc282874b14821aac39b474b8b6a086c5218915124a24ec1f29485132e26e4b0489508e6f127c51642238b6a245402e806d00ce1cdc11189e5148624b4282850717ae5dcc4ac87392d061d2a111c5b5122a01741118bd72aaa59144ee91fd07db01ac03686970dd6017449d90bd217e289c4d142238b6a245402e80cb018601b4035806900ce088c10c83ed2aaa591478e89dd0b9a1a5c7b18f611ca23fdc37587bf217e243e2a38e6a87db088c2da8915019e01b403580670052141c1f689590d2e148c39c947d0e97032c48a80c30432088c2da805d127607d43a585cd0b82283a3a5c06d00ce3d8c7288ff71ffa3f6c2a094f68e6f017493d890f13b916d602e87370b6a243c4f245b5819a032c2da87370f3e1e143bc8439122a017449d806d00d601a44a18bd72c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431a531d14d11d2227c85d87631f123aec301841914c516e60bb85b91ba21abc69b45b982ee574435797b68b6f2ba43578aae82ef01fc0bb85b70b722b365bd85fb1aa516e62e685b88b6f01fc0bb85bf0b8e41820bbc07f023a1dec14281770ec64534479886f0b6e106485f843f0dd60c9cb43954d0d2a1d0c3ac8dfb09f60a8c11f95e10d3516de8a688f10f761d8c14285b7159a2dec56181292eae07b40ba835b218d2b368a688f310de23c43dd83770ef60a1454884450be20c9c2dc85f916f20db4382859524c640c409e902d054516e62fc8a528b6f4534474889f21761d8c08e877b050a2afc8ce8acd20c216dc1b692630ebe456ca8045b78ec642ec44f8acd050a1decaa690930952498c7d6813d22b616e42db85fd0e9e536cbab8b86959b0a1475d860314c71bacaa690930952498c09e85b882ef01fc0bb8419153a3d44220886b11da28245668129170905deb46807f050a332c03780831332498c09e8a9d179e282447887bb02ee2b842fc8a62999701fc08e877b050a2afc54e8bcf050a1dec3b38a0923da23ac47483271092227c151919d047e0de43a7835b24c61d7c09e915b0b6e12a4a80954c979f36842fb8d5c80ff01fc08e87150832338caec8f89079317e45a0407f823a1c541eb82850ef644341e4841b06da0f0c70a92bf278a289c4f689e500fe0a92520c5c90d5e57da1e4c71508320f5c142808b2f620a941938355047e10fc434884906fa048c1e4482980560dbc1df90e307851c561eb82850ef64904b8e83bd212615740a8871301ae27dc04297b0879346440cc43afad2e318a19bc1e701ad047619b86a10d5604743bf8ccb175105e63c984048267245452080d6823b04740bc83c9050a1dec19b86ab02660d941e583bf0786078c41441338c9a3f2208ec179075e0cdc3bf811d0e2a212c79d411d87ae0a143bd910d023a3cec1b2813313da412a0bcc48507920ddc3bd83af066e1aac35781791a42047432685f51b2905e619b86ab075e0f2469483770ef605e42e3864d179d05e619b86ab075e0f2469483770ef619340bc85f519d505e61e483370d565af43578a0911e223cc3dd886f179e04a40f68178979f17d456a41798d3647b422081790492091c1808bce9a530a143bd83d7221a047468fc41b0b46168409a89ed2e8211e4b9643c9890a0cdc3558b81066e1aac1e48a5f217223a468f83a51641347e3558a5f0b8e0a143bd83770c9a2e341b68fad176d2f2e0bd85a287930ebc19b86ab023a3b221e3c55f062e035a1d7ceef066f0cdc1d7877f19962e8a1d7c3c7066e347c5d18d290ef619343bd836507920ebc4a88285010d0f1e19b8d1f15ca33ec5d181ed1b4a42e4479886f0882106447887bb0b8e1dec1b6828517960f1c1e5813d18da04a40ba4d91826200c268fcd1f1ad21ea41e9820d17b5347e19b8ba31a3e34a62fa8dbc9a3f396c08e8d68866f1a9419b8b9f0efe332e2fd9110954f2a9c5be4c0b971217cc5b64bdb885638625adc6470c86186448a4337890a0cda38ac77b050a0f44886820d2d1a1c540458759054a28840cc43378d620cdc5be8d1f23262a9e2fa8d908e0b0db48de83c6823b43c408e43378ef61ac43b3833716b60a143828e5b1a511c163588ccb16b61dfc3828aa7181607b41b6906b23da106419783c717b646f68ad94629cb70a1472d93891c2a55c450751318932283a19bd193066e2d1c2fa8ce6866f464c6b4811d074a0cdc842c5c722610cdeb4682850ece1dec50488e911e6227c4378337083242148ce85a30b4212844cc92f1078d46763bd858f0eb21d74b9683c7095204f42db4337a0d611045d381ed15d10476b4682850ef60f5c045910d2f620a9450a811d06b25a6c19b411d8ef604728c9c77b21e20e94326d3891bda044432696d6874b0f2c1d250f1ad1a0a143bd83d7011643c4152411d862a0c5c08e510d86e25d2a878c595271204bc51050ef8be635f2871c43302ad40c6ae690f48e2b0f4c04597b106820a1438a9030a18f04f493150c18bee2ada858c5f71aa9421614283bd0ef60efcb69968d1332055c04180d1018a5ec41528a1506b141ae8a688f310de42fc82cc729087d40b60378176890b10ac1e88bca874b43e412f83a5081e0db43bd82850786392406689ed090a5cb2043c365010e40b4827c10f078540c63bd869520625cb2825d72d090a5d02818c4bf0e3d1c563bd82852f621a541a083510e2a40c421980d6a0630a9c1de835102a2035a099c25f026540be30185bf0f7d40b64cb978a945f217cbda8e51091305142ca840f08ba0d9caa79515285a1bac2fe81e90bd20d3ca9b81a721e655dc0178489145e1df4b91968b2d313ea67d48aaaa01b343c3558d149ffb1ea41b3840d22320f7489081a7136a1c0610787009fdf344c5afc5fb16bd3f6eb078d329fa30d9c1ee93ae926f0fa449b4ecb9a1e3b2ca934fa98b8e34827cfcafb0bf62f527cbc6eb047e0f327cac35323f21d0a7c9c70b270d3e3e20991ea818708340614f878f4a190a7bbc51f0da53dc668d86010c1234727b1c141140534fe5b285fb1a311c1669f87051a9d1c5e38a871701ad3d867ca8e8102ce3fba292c5252cb90cfe19f83c688d307b42344f57818e1612796c1df29b534261f4883a96a717ec684485f90be2d4a78eca4f0bf62a7a782c64b2d85) (ReplayFast.packedGroup 6 0x1aa468a4ba99a86173c34d81291751289e090807f050e3a4c36f973f2bda53ec1318913093e289c35487051555289e090807f050e3a4c36f973f2bda054c33942878242289c03f82872d7a34842e38d259ab217ec5c04d21893e1e044758849270a048ca9683f4944f0a1c0908a270d52351c6908d4f0df6171c8f187bf11d617f430488cd1a560d3c2859590850f01fc1438a47893e19562d083f50b2e166456943d7948e4a42143c2870242349409082870e3201fc1eb8a270d52351c6a786fb0caa129424e96b320d21a04813827d0935195603f865504c6094c4e14a27850e0484339cd7f0bf62ea232ac6730eb219545134d2595d61aa45554287824201fc3288287083608acba04287ac561dec142946f0aba0684a389241050d2f8e373910287170e2c3c98f2895a7098c12980308937244c38242878ca21deca378695097e0a1a1fad7350ce50f0e33983b50caa195c616433f818e03542c442878ef65d540d0802524c5054e32884a51b29048603f86e3050e048494583550af6019c1fa849b0f4a47bc19f83c329f61c341dc8299051a054c1de80bf03ce19121e1c7a517c647ca19fc3550dc60fd43bd965315a60a1414c83c301ad048614387a500fe1b8c090957300fe1b8c143973902421604053834b1ef6548a090c07f050e1e9437181210e7e0cfc5f1c55f0c7d0cfe3d286e32e725cfcaf680310e920d548f780d7067e054c685974c8ecb1864322412180fe1b8cb9f82870f4a16042bc95ed2e760e2c48989990062475c3b293a9067e08fc33591e52e42035c0a98d0b034a0484ae18123141e5d343a086eb17c617b48f3905f0d3636ac55785c71a4936ae3548daaa3cf217c35491e70b9e170c56351e78d361efc628860918b5479603f82870dc65cfcb9d95ed1226475c01885a30f4a15e48f285810222342cae151e5858a496c1888740867f1b8caf6973f2e7600c44cc89130ce253ec3a98d0b0b46043c088833ea3af19444ef50d5985619de2fd8b108787054c1e14287850e01fc371849f21aa0fd400f95ed1226475c0a786770b49475e143807f09361b8c1fa802d2ede127c8eb5007a69a401a8ebd65125220a74371866f2ca24a443a99748a00f4d2c079900687a70f4c219815107790e2eaf683cb06ca0984338838b0caa30b20f9d26f03da07cc56d42879a1a0a1c7cec6a91f3a40c233bc10f0276015c33b51c78c4657241a751bdacba149a17ad58705e946761a28466944f195c51346778cee19c425289d8a3331a6c625511d8bfe3752816c657141d24ee1a9893a850f01fc371877b2bd2594c328805b050d3f2606480d3042d0a1eb9f9623050e365258ecb1d0bf631026bacb49023b17ec66d407fa3324474816811d1f9201fc8c98d74a3334474816807f023a21646bacb9f0d52343a5cfcb9f0bf635d288ec6af0d4240b47e4807f023a447488691938f4a44c62bd937d2312389c4fb857b26fa4a2c3a186152b61447608e807f205a1abc3508859221b2d742fd8d10a1e350ac40d850890b315ec3d2913b26de216494f50e38d5e54aa863c9f7054542c69c49131274540b68168d68a12737342fc8b9ea0d717dc66d504b9baa17dc6c1502d80fe1a848169031972a17ec6b5502d80fe1a847cec5f91f393f2608e8fad881a10acad74f518e1a0d127a6c3a502753cfe3d3831b0e813aee9be8ebb2aa13cee062966e9dff1c443494ec98dba1c2c39f4ebb841e114449587429cb742d48904e378b2a1d7a32dc6950d2e1d6432e865b09ee289a70cc7932ea5020604084a10a09368624c848a9b2b244c4ef4d918942142402585a69a5315dc2bf80d69a3f1a1c3a14d1d8f263bfa685c435086e035a1dfc3bf078610d497d4ce599e23d34673495180462542671d15b29e1332e6b486af1a1925fe1d2897e925b1e9449680d7245e1d0a631d6112d3130b609c8d90905319744144a638c46260e0f085ec90531d6432d8705941e168a1d2cf3f0b45080e9c68440810f1d0c86582a280ff04743bf80870406298c4c183a507921c1403f85c31a151c16b4a8c2280ff04740438a630406260c1d283c9141223a444f8177185a1d8c03f87a5050a1c1441485790e860c9c32281e923d91c163b183c9023a1dec55f86eb0e2642fc20c919d06da1c14931915b223a102a616c2850bfa1efc37586970ab620a25cdc5270bcd298e1bb82031306106c4c8c5a30b420cd4af8498384060f5c142877b221a347a2dbc5b70b8e173c6924829850a1dec84986750d2d1c561a59198840704741428715010e01fc10183a50ef615ec3d2863f26fa193493247158e2212fc34b42038af65d1c1eb8715011644ecbd884bf06aa24fc97d8196810f0a143bd83d106a620ec71b97b1009a021c101882929a25aa4135420387a20d4cbd88e37009a0a143bd910d0e2a080c04289ed08622e6c06b4087809a0f44142877b2d1a022c043882904d516e661786af18c50f2661686af189d05de61c86af18e101fe03f83a5187901fe03f8177079233920bbc17700fe576414285bf14c505de671807f80fe05dc2dc89831322366c3578d1c932342c435785f916a9260e7f8914d11e21eec474876306ee04743bd8285157e298c66586af08360db4ab88fad0b42168c6938059130642a408785fd1321332e7f8828515b22e4c094975703da3d440ba835b0832)) (q (ReplayFast.packedGroup 6 0x2fa255c14d09561ebc3d2812500fe27c4207937f145e29042db885f028a4e8c44884a70bfa186423c8e2b2d1607a463186470e621a5a2dbc84b0b6d2906663884b0b8e2a3a517c07f0efe321c4258a8493e30494687807f024a1ebcbda8f9f10be42a42fe8e511a7e545447f88492b324352255c1250f5e053403f877f09565ed43b4878111d223cc69f90bb10de28ba3d7c9f10f5e05324f8c125029a35fc42f89578b2a14947a693888f5f0f7c1b3840d2d520f7488c87af2e2e11fc89047af86a65aa41ee8ffd1a42081c4ce864f8e221d0a255c1251a1e108c03f8a430bf63e7cad28c2a884701fcbda414d9a1a0496092811b029a0e6e35886af174617ec6bc4125829a1ac409285c31a4904960a6839b0956108c09245938a222dcc2f98b8c8a2317ec2fa8d62824b01fc3588cc11cf204941b3840f04c20f0c1c3801328562ef43c088f310de12942888b0714be2e045db81412d423db41678ed48a2317ec55d95591b15129666f85fb1699108e0a686b10956194403f86551096129424e84230246353c73c44ab873601fc358814d19821abc65a8cfb174617d46de84ab15ca07b44f98de68957212c9c489f118d911de56a85f514bd108e2d1875514ca244a1cdca41029a1ac403f839b22f61ea48f08ead041a5cf42a8858701f60fa4a54439b829a29041ea86e9081a24dc2dc81258d6201fc73c8cc1189619e41ae94c72ace39fc3c08043047e256c5d78b0712ae2dcc52f8bb711d223c4b2b8241024a21445c0848d226e0504211839b0fba20743d7864f0956164c28884769cff1da42fd8265157539e664e85fb166d353ea638c4b988a2db62fd8b20948305343588f4a8b730f0c9c1916508a712741b48c2c82a717dc64e414d82a605341e4c7a52c21064626e8e7e82ef24ac321414d82a6046c0a9814d04b2054c0a684170dca0d9c009813f026e29041a5835f05f20aeca2b891305461a1c3448743269a5bea0a6c1910d5e054c03f8a4119461e0447490bb029a08fc0bb869b0246093c12d8f0282ef01fc6098c2302ee16e4b0583c8829b1abc0a9807f03222904651878111d2214485d841106961b943bf82f105f20adc15d845316da1c440a680230b2e1bac93380a705463cec136868721520d6c6258ce59afa17ec5d34c4ba9563394891955b195d0536b108a0f1896244c4c68031029a1a1c06b80850545312e02a80a30092161413c4b6d8696104437282f105760be403f874316da165c9a685a096db4ac45078ed916da4d3451d4b6d88220154b3685a5216a4e9259dd06509c239e2229c3f128ae0aa20c8d78502a7064437195e92ca6114c3d28b6d1b2a1c4c9af8261017f1b8cb9f95e9094a01fc3bf87a52ca6365438896f50e2657b456989130e0a1a1c1f88153018a0694b57840b017a544c05f953682a71e940a9452583521492589cb130be62c5a4dfc5fb0bea324a229c4530b92170c56644538322594c1308b6d0efe064459d82152bd250acb29823f0dc65cfc03f83f1194626fc2298fe71e121e0430d88eb20ee21246258b5106fa559c0da8b2e96770644b2982610322594c11f8ca103221b8cb9f95e9094a5bd45b6965300fe2cecaf68ad3141e244c0a68d4f01aa1c449af84392c3636526a7c6e32e7e57a4252807f1a9e1bac64a8b2f205e2caa0a6c1a5029932562fc8c949a9f130cb2995e90dc63654b208e130f22449cb36968b13753286ab38c3c937f57a42ca89bf0e2232842f385510ab6384a650d56f2aee384a4dfd62f137d32562fd8c9496db37fc0c84b3b994217ec59d49bf8b2a179c2f681e1238d122664b85f3194906464df819116da1abc4258f9510961abc03f877f20be1da43c088e911e642ec4378d4f168e2e9c2448c0a9a9f353c2fd8ab72ab235f26a7c5fb19b1064635781911a9e3e562e185cf1f2a29626a7c191137e417c3b486af0cf21e0447488f32176214443795cf2ace475c6a78ba683232db482f86af105206442e18b7d1f2b1abc72dc5fb1aa906463b4878111d2573c428835d2bfe048c2d193890b4e1d543ae85970b32129cb11804f04da449cb24839b083204f48b8820503212db63578d688a4b1654a6d85ed0c2e14924dfcb6d07be26fc1a996a907ba081c1078d2101ae1c442bc8742937f104c1ef83532d523e3c1ee81d922023e5405f89bf01ee0aa415383671cb6347a5b6cb6d0b9e29043578d7f2207440c52c51e38be63162665ccaf0bee325a5b6c6af20be332cae7840d0ed257fc091893723ae2db42f993891711475e3b48265220717ec55b505f8d5e01fc794cb310bf6325a3b1c7630f353c9620f96a128fe4eaa6d5c84710a2448a6cac741051a1cfcbc886969aff10349714d4f86ba2df4581894f168e090485e89f32a2a5a84891854b01d2183ca344d478d5e1ac46f34d438f4a1d02695c9970025348606382832d5d30d64f686949753043cc06441b81920d621c5d57d0545054e06b89f70b024e42090cf2518c901fe03f8a4702a6048403f838b17525d0c24e841a871709841c54ba997521a94b1d4ba9986a1aa463943c384c20f0a0a9c07f148e054a5bfcd570bf62dfa0a9c1530d621a9403f8ba9093a5d0c8864ba982a61ac4352841b2219289e2fd8ab88837106c2d042878bf62d720a9c12100fe0a1c36f94fb1d265cfcaf6823f093e5af40a98a271752) (q (ReplayFast.packedGroup 6 0x154c38f408180fe063c040838b017e063c040877f00fe1b941a5850907765bc457c82f104b6093c24545138efa1d7a284c0bf031e1c54040857f0aee144c68484150a11144e28987352c22063a289c18f017e02042dc857f06961b9403f877f1a3a0bc4532825b0917244c29385a30cc61df4b6b435f83be48420d2c6970d2a5e449cb413f8942015c2d34081817e063c04096f106961b940d2825906be0d9c09f943105f20aec0189267097a126428141a5831e0d2c04087430e221bac3729747017e5bc41dd871500fe1dfc245825b049e244c21183f10a4e0dd468f82a7011200b42918375042a035cac3894b034a3c0420c8b9b0a26297485f8b768a4f244c211813b0062126451d44238846168a245d0172afe1a3c89d83f08847234c5074081831e5e140c78411017e15fc1a586e5010209641b3813f2ef5020603f877f017e063c372857f06961044532808104b615dc17a842312be0adc97d8d2903ce149c24583f107fe536c20c89132b0e1c543da851314bb17342e38acc8a272b3c785906f14a229542898a5c8f6b1c548ec823f16ee328c8cc88fa8917244ca8d812f141e27b425e8da08847096c4898411129628544f684bd0932122c3da90b11e664e2a040c34b0dca01fc3bf957f05f2405c1f880a724e20204347842295f30d2c372811b04ba54a471682f1215e0eec27e82a285e3405c85782f087170d2c372841707160d7a57bc11b0b710e2e857825907152b560d385ec94cb0084127977a92971044016801f1376261c15b81a501ad1426284977c90b30c7c80b46918d422b12315d56f2d0614120c7c691031e18ac05f885923251a4631580bf0af61a4475d8f8e8d2302fc0c7862b0f4a15ec53283531c321d0c8c4863f0dfe28e46c89001093226ea315cb77017e291c31545098e465c0c06885088c57063c315807f1ad2576c0cc86a10c5240c2315c0bf031e18ac03f843b0e361a4456a807f2c7e35a48be8c3d0d422ae46b5894b16dd2b5603f94390b9a32c43508cae8c5702fc03f862b093e0f0cb28823f14b732840cc462b831e296c03f8d692bb60664350862b20612996a27968694b7063c21d8d6922fa1a84513cd6b0bf22dba4f8c1a92cf9220e1ba915e8e37022c1f486548d235aa41ee8f8f03b219540458089042519561a982a9054e1c6c190831f1e7d14263d382132339082625084991345065630c89f6831f02fc4418209031e15ec3d2955126fa212c32a97471b2246241088e27125a022428485070b3e1a4498a418f96ee082405f88832bb601fc0cc8195083e18a44f88b6b14ae17cc5c38b7b0b8e063c47d85fd115527c631485fb156a07b44f985c71aa5066664a89f0832b0f8c0ca835503311d9610387649403152c5e1419587c6022c769813703320a9c128825f032a108c062891302ba04643434199811604dc0cc819503ae085a3ebc367081e43e432787d72241193e1b3840f21f24d7c20144238e86168c2d388290eaa2802104c883017e104cb5483dd1f1e0d4c0ec90f904a2097c10484231226084c2bf8089144d08261a987a70116082415382831a52193c06b4a43840e4df2517c42f2a05289e15383671a3d220e05f976f017e01fc4418c3d0af64df4aa8842303d217f451385fb161a2c3c7158b24944f303c6248e2b183927c659485f7165d220e44189f1017e01fc5138a2f04ca35a45d3857b26fa3dccaa84a418bfa38aa517c0bf145e15ec9be955103d217f45208b0b1c562be2520c2471e0a2d2cb3b8bb2945f583478288bf0bee2c02513cb2916622cd457b85f70be6091c5978b2d0caa579c9d149f1817e01fc21d84231ad245f445f8b291e0a2dc2441c0bf0bf217ec45f888313e215ec9be9551084607a42fe8a2704ca38ac6be4a27848e3c146c3967719b927c66b48f051ad9220e2fd807f137e325c64d8595048e168caf385a08cab4e242bd87a526fa55448c485a324ca458c3aa87591dfd108e1a987a70af64df48c497470e86083c211426599b217ec5a34125a88243c205fc0bf024a1ac405f86a90ca902fe1328883017d26e6b3689b8817f27c405f910d0d42343a4f8c6a90d5e099405f8b9f11071b8cb9f82612bda30b400946738bf657aa132c67304ca049605f81251a2a17ec3528d108ce7099433986e31106217c2ca97392e7e57b401887050a49220e1328d0c8ce719cc35082651a1d19ce13280bf2219099605f82650d522c72132c6b10d52099432ac0bf0ce516e6372834b1ef654a412e900705f1099605f85b90dc60994b9c973f0d52173caf689130e0a289c52d4265817e16e432a88830d521b8cb9c95ed12265cfc3828031017e09945b785f30a4a2e2a132c6e32e7257b4489973f0e0a02fc3b48265144d220e354807f0f5f2ccc2fd8c988cab02fc7ce45b9817e1abc3548b9e85eb0bd4178412596ba1a945b040bf817e046c05f8125201a1b94208937f1a19108e38880d6829b17f444840bf829a049403f80bf2eb6108c7cf8e511fde34541978f251a7d16de24e8030829b049405f900d0b72049486a8d3f024a02fc806842310be16540a687a906ba19549c48b19074a048cb17888306f617b42fe88470222103485d813b229208348f084192f46119a255c5950ed24764aff4423824a108a05fc4ab2ca6098409284ab2ca657a437187af1a1a1e946ca871326be) (ReplayFast.packedGroup 6 0xe264d18388957715942b58aba8b973fc42e543a3864a0e8c2b5967e98073eac84f86ad0d6216c46d34beda04605ac7b74bc3ab72485406d8f06976f40345564bb3976619fc34090689767407433e902696e32dc472f867d1cc9236e2c3973d11b6154c34b44dba03a136c8104bafa01a39aa023c0470da90e9e1d38ce28f470c4c36a43e188260f843d1846a974343fc1c74b9f86a60aa25cdd09709e63a2a31ec63d24492e1e01784c296e319fc7004b69a00a3bcc166901096c3031c068821285b30b64b2c4b559ee2346c8948d3696a70a9c3f184629697038c0ff4b418aa2190a59bc28f2c452cd659a86ad1b4e36fc3048de8966b36b46e386091bf12b469f8808d02720e3a380c7a90e01095e5688257296639da2e5cb350b9616f45654b3595be17146cf4b2f965e39dc26b8e74965f137ca6943318b063512192c32506610e266168388965315946c44b258b0641c2198cd9d1bb218241984325acf20c941984257a912133c73940bf893e02fcb2b838504ad2c4eb609116961f0f84875425b8f72096c2fc85f51abd2c363d2857b2aea461c8c4916296171654560cac108f617b24efd3c513da277a12bc25714751ee62fd85f30bee2e1a20ecb130bf61ee20a1c41d02860e62560c5952dee536a362c6c50b862ac42f98ac096032d4c5aa4a5394ae16fc5294afd95fa17ec55885c3153d2bf652985c3149d2be60f681f2959b0c04bc44aa78bee362a544ce55081529d64df958494cb2d042fd8cd294a317dc5284a4d949a17ec53a4a5fae7e131a52ec1b71ea9096e12d8b6883e72d340fa8b98823b49bc0f9811c8fe71fccab1952119e129668f484c68e8b1e943a24a2981c2463a507c0ed231921660758858905303ac41446d188221b424f0c315231503d607f80f492bf024476d43b387663b1a112c76d0449112622486d492af14e462a427781be09da450c775114109ce10f827292971384bd0451982e21462058c1c7016122f6370950a90b314ec5f64829838e3df23f9cb4714b207d45c947b98bea30ea39ac4110e690dae5cb815906d64dda3dac1ed28591cd653b95c48afb15f42d0472f842603dc07f8d1f054d1c7e128825f070a3c0a334c25f00b20e3a331c5f9171118ce6168997071d183e1ee84130eba16642cb80cc8afb128424c8c2d1e0511de6269048876309fc2be42f1996217dc64c402985e201fc1d886ab00523ca2040d0c115b100a623b8081109600a2040c2f1076202043558269a206171c72d8b7c81030bc41d880290d560204134860f2c262e82307c26519ca1bbc85e43b18052212c1d843d79bce1a846f743b185e2020403f83d70762297c59b8b4d175e2e8c32586a1170242e40a085c711d623a447988bd21762144437859312b64e8c2468bb70cd2107c4f995152d42183c306863307290ec6040807f1cf202041eb83b10bf635642e384a52ab216e2292c159172e16642d143b181020ec21ebc029010209a41eb43b18bf62aea134c7a9286e3f44374415382a632ca05fc269076100a605f8a470052149435595ce8a4b00a40408c4a805311dc05f8a470a4a1aac01489570a13196c605402980fe02fc23b8029148e14943558f29011615dc13287690cc617ec6bb85091af9198e3b48ba70a122e8232dc5fb2381149605f84770052020403f8e790b260d749c4812306f6211c85d85b90cb614946f6465b8b2644ec2bb956f094a5a941a745b99b1617ec5db457d857608f21ddc3bb122515de3d491e08a130d743778f252a9e0f341938901047e0a8c42a87f288ef020405f8f4b0d56291c6b4402980520bc652380be84b717c45b5402984b61aacae7807f1e520d746b4808100521ba417888ab271217f409183d506f6099442390bb2a2a3392178c07f0d563ca41ae80bf1ad215d43528b9f0102158423b84a1093213dc2bf85a30246531c1bd85b9109a211c38287b9217609fc178869688ef01fc3558f2906ba02fc6b485750d4a2e7c04085610b4e168409187550b2e531c1bd85b9109a211c50787b9217609fc32d82f18dd6063c0d083170e5e030c132832f2a9e300a12dc25b0052020437483d51e95096e040802900fe39e4252859311564e242fe8123189644f442390bb2a2a301c6f38f051be900a612d85090051096e12d80bf0052105403f82f1126e18ac2bb84770d5615f42dcd085154d15f6605857d23c630fa2bed1d7137d11de12d80bf0052105449b82f10c5611dc2bbc5950bda4e240888dec84b700a412d8509aeda4d34aa144778102164a1ebc0811e9500a605f899f010200a43bf9111017e096c178862b07ae128424c84770bf617cc5c68b890d3e2e2a23bc07f0efe16541a793890bda18640888915142a278419e88588717420c740909120163c3c84480390cfa28a2127c7550eb258f2014c081023602fc03f877f071615f42ba82f1049e12f4bc885a10b4e4e8c3ae8599142a14241f88b97054a0aa4014847704e2076423f9462849f020408d80bf0a0a128424c824f0afe15dc2d1457f8eaa596c489457780fe1dfc1f880bf0a0a12840408b97027614944a5968b03b209c423bd1030d5611da127c8292c7a1d543ab8705049e09fca8f823c8a131d54507827f28ce546432d448b95d22a2420f8a9487770aec57e438b8236096a178c08b010613f42d08fdf0b4d096e04091be831f)))) (q (q (ReplayFast.packedGroup 6 0x37f25f7c38d17af04e493f8d4497a7196410483670b4e1c7c5558af584fe1fc254dc68d04120f941c08e6a951b2bd4546948315352f263568d05197e107c6fc438d8b460e6c6a287550eba0a3c33a8cd507191a363468b2f0411291652282a28d1b2f2410483e500d63b2c014813924fe35149a6838508421a341498a45817a1a5a346c209070a01ac0148bc907ca3b2c1bf81390b3e49fc6a2934d08420f8c09881590cb21d7c19882a304fe1a344d586d32e7a1e3c58292db14892f26104837f07ca3b2c1c083e10b42153c3aa8674948b159c35886af0b9e0e8c5ff469d8eb21d54522869d0ab6389c2a786448db71b6c6f24baf976217ec6c247d78fae2bc25d0c1ed1a092e6e6d88b9b15e92e7ebaa88d29737050466143a387463e8c1678bd696c32c245e48bd3181207b47154afd8b9e2bf25a9d6b5145e161a597c71f00250e6e2d187552d250cc6035820907c60cc414e840f06ce004c025808d018a4e9408880c503563cec448433184120f941f18b2f213a562459a8479074e0cc41cd4b35985a34aa1cdc0cb201a0e6a597c58327460e0442f4387abb60e1c5bb4b13809e0232573c08921962b468c482110c8d2aee09c838e955704e44e14a9fadd252a2104c40f04112a0e7e4954694cf2ed42fd8d8894c303540d095a0945f0354aae4a13a10e138474249e58cfe19f481444d389a641f4272908093b7098418249cb818e032439049c9862e0d62397c76f0f36284c480457dabf646a484b84d9212912ee24084bb105911ae01488451be2340caa78cba86d742b41b54209a27208221ebd0452056422c310908284e30f5c88a420984e208241dbc25104be0e3e489857c870f107c0cc429180525802104c271070e0824b604271871e09c41db8ad101f601acb5a80c501f243e4130829104b2191c3d291610e5e2ebc23589b58ace218e2e285cf1ab617ec5c144d389b2134c83f472f9c9205522b3c5670e5d1f5e65f81411b591cf66c48d5b193e2fbc6c68ce1065e53521a1cd5d1922107c6694271871e443c87c825106ce4ebc1c7806b04e21e949d087d7068626d2138d717026243e41288367071e097c48985a1185a11e4130806b04e22edc39e8e2710c6351239ecbb713925cf446988910c2e1cf42c396b508262bf43579675152927266a28bb684e343e412f825112265c5c616826106ce01ac2d084790ee209c471388631a8a2eba4dac2a71a4221da2b3c6b10d5e2b921c7c567071e01ac1b390f92e2e1f5c130813101a2035446986231121268e0148d709047035420d438f8ace0e3a235d2092cea31fc3578c82871f0e3c36e939521f2097c12883890cbe00b4489826100d60d9c3af877d1d221c2caf784812b2659b4469438fa1f2094412f83890cbe00b4489826100d60d9cb8b875f071e2b440628f3b08ca234a1c7c02d02b2244c10a838f0a3e2b542328f3b0c465c9c2ad80d508720d6413888230eee21dc235967524122a0a411c215019659d4aed438f805a056410a861b11a6034c8e58c69134609c43bb8acf09920e3c5978822934700b40ac80cb04e2208c5db495181a203141ac48d383564e923b8d715251e101236dcde90dde378a1ebc3d70d4a1aac6f046cb9b1a17ec5dc45f596ea17d46b2463388c60a341de441394c217ec55e43dd867e23ba035c3dd082601aa307d6470bd1104ea17825107ba01f4209860f0262234c31946699b0217ec5d544278ee2109c76285ff1b61159e12c90f888d72cbc686445f821a276a22cd0451f0640545eb845e87030e0427a84e909de3a221f0d6fb1c36537a1efc6dd0e910edea688ba0876b3eac9ee8e328737160c1cd43a39daa1b2c775439b955a348c646836b13910e065cd84e509da3a6a1b5cd4d1a2e15a469a407d87ba01f21b4caab153e15a45524325876a04e421240cd8eba165c616838c80fb104c30785a3026201f40178369019901f61ef841306d62b44062835101ee183c38083e10b4604c40ab85a1019211840a580cb2d5201f407d8389288a11e424e834f175e469c1928c030ace15ac1d18d7286d7104c1c089cb21f2104c4da825108b20dac15382610cd243ac1c083df0c1e0e2432f8479076e268c1b38687266e1b6c3c7831b08d60ffc2f68baf1a8a43941cd8b352ea2137483343b78cbe00b4209836512a227941db846108c60c6c3d4910110591166334847b07110dae1a88341051a09441308413136a19a4875838107be299c1b58389005a11e422c83670d8f1df44f2445987be1a5c46d87171a8a2edc51782710d8e11624d1c2a716a638443f187a91345299e1ef828d149f562c21588c3a2b60ef2411c61b073e2b3c85344538b563b3a1cfcabb15ba159c55a438f94ce2a7cadd8a4e8703104c7e88381073e445c1c788231186114c5cf86e891872c4c1cfc38115ce0e7c1a9860f11860a9a26dc4db1cb9230eb54820706a63e3c128831f06ce267468f87e2873f2b9c1c087a91fa2104c1cf9427213a230c9d9439f87021ea42d0875508560e7a587cd5b1b1a18246b24ae7936a0e04573866d10452b9e7e896a7070126d630785a091870b1406380d101aa26d2397caf10d5a2b9a2e5cbf518110e0687c83df0b965aa47c7835316c244040ec91f90c1e1d0c2d1872307021cba2e5c5cb161e098403845cb8052230c6b840cb8b96032a4d1cb6108c1) (q (ReplayFast.packedGroup 6 0x103c10483e307ca01ac14182710e261c441d3935f13461e949bf937d2aea1ccc93293a315ce0a8a138c06b010e02fc10483e32d0e09c4148c57b0f4a2b42138c20907ca03344d14087817e0d9c10483e3010e09c412c834b0dca20f4009945700a20a8c1dd868684e301ac2078367017e021c38983a705561c4437580cd005208241f1838b07ca0a0c9af82c52256004cb298021005e5884b11876104e21e949bf852324ae42743988733054643fc04686452d6a17f414882b70f3223fc4669673175d0ade5cd86851b190a4669e838d09a509c60358367019a103c05f80870e260e9c162802f04124d7c010965307ca0a4425393a2810f02fc207808704b20d2c372801305f2128c3a14087819a02fc1b3840f04120f8c03582830d2e021c3d2937f0dc61a742d083a524fd049606882c503bd021e0358367019a103c14182090e3e08241f183e5024a02fc34b806b019a00a41b3840f002650c409c8201069e4e8c780855b13ee021a100c0cb042a0e2c469861b084e031481c90a52156400c8078faf011a0c3404a854511fa3a7a092c6972ade033605f82091e623a4438582c1019a04941b3840f05320a3c3a186971a5212f48648f012af2265a092c0bf0e1603341048f310586004c20b8c2d097a1a5c14b8504819b082405f870b1d225c8c79882c3051e004c2079431027203344d585a0817f049405f82b6824b08241f2806b040200a40928d051bf232fc1f18af1108a0dfa092c125040200a410483e50d950496207812504c209c424f9431064902fe09280bf041109c6138812504c2004c207806b040200a410483e307ca0adc42282b9093a50c42cf8b352c5a1d84177833d083e1a9c646433d8f36241c353886f06790bbe014846b28fe0bba19ecaad191a1ed45b142ef95da32ec3da8baa85730f0c09242b7824a09840098367081e080410483e300d6595c08d805905061274a1882b70b3e590434b80c9011a0e8a138c06b040208241f28596840301ac09289db04c2004c207865306ce11dc02c81310b6d0496035820907ca0f8c1008125057209c417782bb04b22aec00942ef84b2004c1b3806b0e6a031c19e927105dd09c6014884504e22bc46828cbf1bf20dfeb4f81ed176909c61bf8271005221142cb869f15da32ec5368baa8b2f00a45a785fb19c1159e1b3806b04b20af4940833d0e690ae60358209024a08041f2814507ae0edc009414580d608241f1840f06ce0e2c0a280132716220c24c8996828b16540a2836704120f9409882b888ef1fc4161840984f60e9a1ebc367081e04c409c88d30626077c16183b19226144a1c5d715274a078c2024125824a09641b3838b00262aec100438b8cba0ec2092c12504be09441c7820087074d7c1d3437f80521b6c1c68de5180232dc6f48cfd2902553a092c06b06fe103c1b382830412004c01483e5040204c4092838d056e1a5c20c8403055600a41c5838309f24e8c2f98cec870700a4151824f12a2141c469956f069e17f42fd8bb116722ed45dc864b0d7d0496035837f081e0d9c14180130262049434b82b794c25d54aa288cb047b0d3c469412584020dfc092820907c601ac20783670506004c098813908121d544f6877100520f9425e956f185a08f415f91d305460c9c1c1895121c2234c1a785fd151a063e0c7817302d238ba0c7ce4b02d63d72092c20907c601ac20783670506004c098813908121d541f2812514c25d549e1818f262a232cb4589c904223fb41eb4125824a1dc414180290d2e12a4ab782b70ace0a8c6ef84f908ee1f5c6fb4567849e0e0c8458f0f0a5a4222204c9ed1c6e2e7c61a42838506449c1d3437f86fe004c128825f1e050e9e201843903bf100c0ef840886ff0804104838506fe0e9c55d4417893230b21d3c65915e90e0eb5a9310840308241f2820100e10cc69ce92990da50bdeac486c685730c4c28942018412080414e801300d608241f283e30662080414f829d052e0ae4a2b804b21fe0dfc1c18db5011a031c06496b527860bdc7d382f88717327c670841f1b190bde34b8403170e0b1215cc39b009643fc1bf83831b6a023406296b50cb2189c3f893a50966044423285fd155649fc34b86eb057239ac17b838d0ace2e947ff86ad17410bde4da83d685733b2c57e87bf1a8d0ade39e8abc849f0404988966106b10806127825900260e9c104837f049e096420b8201269a0ae4b41806b07ca0f8c34682f72f222d4c20182b7031e0e2c5e4838c8717159c50986db07161ab42e28dac849f080415c824f0b460e9c10082b92f2208240358385148a449c104838306fe300c20143a784020ae412785a0871b33f465b841f1bd1093e3aa87590b2e4ac412785530d250806035820907ca0f8c34682b905ee0e3412c841707022f5c100438d85720cc4346820907c60f9403582f715360e9c1c682088837035451795bc874f08241c2837f027204c42cf8d45074711e40358b350d1227b4261823d057e106c15142f7976e35345b18ccf1aa232346a486ef14d90ae61048bd317de4d341d18259082e1b8417b82f905720a4c08088da87470824597820907c60d9c1d3840f00d60f943468e6b17a62fbc9a683850262300c202840305825cf420988d310c622442fe92db124a0e8c5b04c0380d62d4a5f7cbd306621a3410483e517de39aa5fac68302c6) (ReplayFast.packedGroup 6 0x9a40148287002630f42fb85fb03321ee41ae86a10d5e19cc6868f3116f62ddc1c3819b14ae0b0c8584287850e004c13484a50d56337c64e8c4506ba164c9c48d8b0246107c89e94c7108e42ec42882251ab1129600982690d5617ec2528e790b262c842dc841f06ba4e24091913d298e16de42390bb10a208945c0428784d200a435086af050e165c6c182611a31165e35786a100521b743d280130b2e09847988567198a321461582bd064e570445f45978026336c6208c991a221c5403388bf0dd6091c1e642878d5e1e940098029050e0984798856705560af4193867710be3e7c2ca96be850f00a436e87a5050e15ec033928b0e1a46244fb42878d5e1a841434579834e536a2b3c6dd284914a62fd8bac871b004c61e426984d20a0c6b486ab005209a41c685290a423d2a294c6a104d2289a1c6c2690719148636e8f928957499c9a5850088cf0d4c2bd95b72aea4a2c70c86ff063509a603f801302ee09a41f484670aee3ab42a883b10b0d09a60bb82830a36573c134850909563ca228dc0290f521aac357900d0b26165420493a3271237b41b383a50222186409980c712dd0ec610683e90761134e1f4820d0aee3ab42a8975f153d0d46009841c86830d441a080d70b0e128a233c08506a20aa21d8cead01162a7a0bbc7a906a600a41ef85790dba4e1c387858101ae081c0bb87a906a600a41ef85790dba4e1c387840d0f520ec423344498cc21fc2036c02100d90e4e1c98448894f17c47cd44a38f521d920c2c185237511f600990f488ef07347b3446b861e2802232c0eb29f1118e238895688bb0fec38e44498616364a21ac5fd06cf3b449c4432583aa536a104c2bd117a0d9c192801f00464e2c21a875b04124dd221ac14922fe1482213cf010c45106e2bd8ec8881f290c2074417a7462c321a2c40d068a269c231440f8af61ea401486dd07be3d44033409f81c2027a204c6170a3a0d3a1facb410c8d0f963af902d0b450f8e9d1825a87af06a4585430586ce0c121e5c295032d0f0e3d4840d0856562c2338207216a0eee2d183a52aad0ade1b6840d08564ecc89382b6876f4afc0cb43b1840e28fa1d1caa71bb10e7e091913e871f1ea4321846103ce1892107c20f07710e3621d917c871706a401843898aa6157c9c04385a2f63ea21bfc2bd08910d9e45e80550841082e102820b07710a0ea7d802884c31b74385806684bf0314b3342598dc64a2a128c60b2882191a104ca77035504c652985cd0261080605f863e8273245432341318b8e2dea092c1010b0901ae7498028802701ac207836700260f2c3bd82852b52455c087884b2e0d02feb6288ee80d702fc09882090402049403595a31ae101ae03580bf21f2103c1b393af0412098412897170dd21e543d587790271049609880bf21f20d9c9d7837f081e44840d4820924fa049421a828304c2097c1288a2d071e09643d28b191122130449642598dd2554c0384131817e43e412f825106fe28b4b8b840f02620e241c2845d04b10e1605f90f904a2097cb8b8385040209845338d7b0d3e19a21bfc0bf081e43e41bf971704a2097c1b393af019a0e1609889130626571c009437f86fe02fc1db90f886ff08046b880bf06ce43e412893af2e2e103c066826108ba01c21b4c49f07e90d562b59796869717d42fd908c867b0f142518646864b22f4028842085ef3c8479c8e4702c63d62137c39f06d100e601c826e85df3d0c7a042b98ef60a1455f42b79186101212cc6dd04b2119428f8ad50e1a188a141c437162909c6146874084b30c4c7bb8030847b217c2e786c4827304c409c803108fa2aaa100c07f002504961b2840f21f20944092864f05025bf20a2c55f105902fe1e58012810f05a42204013828a0964009840f017e1b941a582f900a2159c0438201014e513c3a24201828a159c0148282828b021c0358201047a1cdc0a2423d86ce103c26080d3083615642af802b04790516100808706ce103c05f806b0dba1c3c1d386cd26fe051415b82711a1a172487142b7817e1b74207937f050708241f28d70828b01ac2078367074e0b0c043820907ca0514009825f076109c603580bf0dba103c9bf80872c7e1e0447490bb04021bacaed8b772a9e0662100c0bf04025a1c10483e307ca01ac1388291134509c6104871f0402004c0a2c08700d608241f2814507ad08060438367081e02fc104806b056e080413086e329f657b415c4201841202fc15b808706ce0f94141820104e20e14128825f05ee28ea138c0bf0f4a021c1b3840f04120f8c03582b905de4dfc151873b04e10806104806b050602fc20783670402094414c838308363d5c3a1420184120f940358283017e0adc0438367081e0f8c15c82ef005e00ac0108201213a4e8a100c02911a6034c294820085df42bc20442b990ee106c09290c68507082405f82b7081e117414142b7853a54346da8012850702fc36e806b04120f8c207836707160a0c1c2825104be0a643a182b71476434413a42b784be220c4cb83131eed0a0e05f86dd010e103c009943102721e8c18990af05861b4c1518c2d0902146c1aa85851a8a3432138c647231218549d290b5074e168484e82c4819b447c09284b2810f02fc1b3840f010e033412c834b0dca004c17c805104e20eec3439267054509c6b439270819b021c05f80cd06ce))) (q (ReplayFast.packedGroup 6 0x1ef44838237015246d406481f2846f31d463c953118f901b61e887e3005608dc1f5801318ea0a3c346806d2eb231e4353849f186d1a3600983eb07d229fc1e88687002604c460c814118a51a261a6860e8d0f0fac0098c6f00260f44098828f094a30fa342c09325c119de9ed802f307d12a62548677052a2eca33bc67d1cf919ce37e85168cbb1c9c2b740718bae186a02ec40d0856004c1e8865d00ba01c232ed15300fe35c21f3c13707ce168a101c141226e44bc42a85fd10d6080a1cbc76f072e5b648a4464d86ba107c9da463d8ca21ddc59b462183da54e230bc25d0505178e36e94b68b7f08fc14143e78eba1d548a183e71d2d146e08391f4832b2634205401d803a1b8c3d293910e7e47bc2ac943d292a19c4a26805b032a178c28d9536832b06542f48253145916e68158e812106423c8c09044803b1b8c2dc94fb04a61b8c2dc8e930a9a51342ca801d12fe536a2dcd5772d06586200ec54d1d265134329938908f653ec00e87570b72274c2f185bf1362102a2dfce9329f6016c68e89868b731534749944d0ca61864bbc966c8b6f1b8c3cf886083e70f7cb7041ef83e607bc57c8cf48aef016c24f84b887c30e0498483e0897308b4009826a89374dd43ad81488867091c97244318a66437c25c43c381be43da1b7c0e505fe252a1b5c5390a5623e21a3c87129150c963f5887f0b62151c5408638863752b478f831b1c7a05bc711431b9e3e3824706431995c22a1c20f8a92831f063c7b042b7a186264a142ca9115850a06b95946284d32abc542969f151d080606392de828b3c440f781ed199104e626484c70192441a065c3350276266482740ad8aa61c82038c3d1149e01c4523807f07a201c40658be302720d4c056413980e2032c14083d10b6e04e4371937f133a386209cc3d101962f8c05640cba2a60f440658fad06d62c92038c3d1028a1ea4313807122a60c9415b820105e616e41d28467027600ac08783bd086210cc09c89150266114431f83890ab60a842df96cb04d201fc4224269a086409c834862120e908060a28201052a0f0a100c14500e210ac142828104fa0f4415b87a926ba16fc1348201122a081c5ad915306950ade2d185a70eaa1664250836f0a4d05160a283d1056e0a5452742b7828a10ac1e884610646562a15ac2f30b45051603883d1028a1dec14297b106de0d1c152864d04d505161e88a4f06360ad41e8958b085610341e0915b0ea60f441a382b70856562c8cd8bdb0f1e05140d38318828b0d4c4ea84b30a3a051218dc27d00e20f44215840d07821d54206842b0b4a128424c89dd04b50bce3aa865c856b10ac1e88461056a54245e583bc856b0f4423082b505e6096a15ac071056a10541e8831b08c2440431e88ee856b0f4424d82b504fa193c154449b87a211840eb817b1c711216015801f04d50f9680e8547204901c68a984851f5a01c21dbc5e704b50d561a7825a8683315c7d98c571dba3cba115cb5906aa2e620a8c49b122608aa061d151069d02b606186728157206c05580ad0551030e10685771d5a054430b859507ca0d04baf8753076e030a339c3d50dbe0ada1f2c59527460e9424e899907c90f061b683c10809193e1358beb2b9516e63bd85b886e315ec3d2864f26f90c963ae8371074a04ec2d14005800a3d0c1678f4685e70bcc1924145828a0d3a32ec7590eba468a327c8212ae91936142877b003e020c2509707054a1d74ae5460f98f21a7c63a45c986da4d821e9cbdf048e30e21e5c9cb13910dae1b58dd7165235321c7c5950c1d054610687a90c8615dc2a8820d071e18941e98151079516fe02b826a8b7356a408797068b6f081cbcc459781a2034c391436f80560dbc13e97068a3703f451a450984d608b49504145828a1b4a25dc4bd0975102615e83a6841f21c494341318cca004c0984177840e083a098c19b047e04c4284840902ee0664acb88472ace0d7428d85f919ae35cc20f82251aa5146e5b585bf16cd14260bb84090262066c11f86ab0d421abc2848d6f193a559c2df8d588a1300a429085092c7e35ac5b78d1106ba247438d8ab882ef1024098819b047e1aac0bb851b193a337cab3835d2b2e211c6ac85c91b15146e35080290b2e106c6c141778d5e05dc28d900c8a13148464c4409987a00a409886ab0d421abc6228c4104c230aa098c19b047e00a432686ab0d5e102428485fb0f723d2c68681991e62559c11690b10261142635086728813066c11f85090c9a1abc35586a1081217ec73c85b906ba565cab3841f0b6d1026014819b083600a436e819b0bf617cc5ae8b8b251610242bd829b11dd193661e86ab0d422db4014819b163a106e3d2856708363a44385828d2e4519162d28057254a04ea2fad09d17d514262fd85088b9b1b741a9928a8a1300a48be86a10d561abc2848b4d2abe146e1d8851a8a1305dc5a482611ca1066e009807f03360a0c13484a519b230fc64b85091aa91296009807f0bf61292224c3730891172620f8224894b0a0c0cd84a516362cc45be850999ca0a0c0cd850906ba107c9c48123298e44f44238225a176214411244a584d20a0c0cd8264870f4d848ac9280833701fc0cd42878e0a19320cdc2871dde0a1c00982690052066c61e81992bb61a843578d0d16ee129c3148b6b1ad6357cb048f310b2a2ad416184228337) (q (ReplayFast.packedGroup 6 0x3e43969012876b10c415b90210a7a183c72e80f920260c0417e901920220ed444a888d0f9e16d480f84730a5a13541ee45b5856e408406c80c70d9e195ca71900526be0b1c1ff85b50141195e29989b108f6406a307c2b7204214f41b480d9089e225c263c5350ad9113e01a83690f8a113a218c065056e408429e836901b2409c263901301fa03e47e58e5d0862407c239852d0ada3ef444b88950cee22343394431a04e131c80980f91cba03f47e5806506d20adc81080c50c1e10c447b88970f8a2f140af86570fd910c6263901301fa3f2c0e380f91cba0adc810853d06d2036406486f50df210c480d8677115e184c341c5d7289919de1b480c5235a1f1475f8bc51ede057c32bc16d0525183e72e80351f96023c15b902106d202c43e0844e898f023c03282b7204214f41b480d906061cac5078465112e224c7e587c51176452c07b81d11f6e39747b78bc502be456a17bc5a9204501ee07980ef054d00e672e80392009000e812800300f6407c24084c71de603cc17b44c7a04a000c03d901f0902131c72e80f905ef404c18182fd05ee409a263c2b7204214f4307901301fa131a307c369076a225c2edc7c51c81131e03d901f01760adc810853d06d203647e584c70f821f1c3e588ad102222742b890d90bae184c37c9151204e4c5481185e5290e16d60d78fb6898f3f2c01a8369089d01ee15b90210a7a0da41ec8897112a1f14446807b202603cc07e80f91de63f2c72e8035089f2aa4811407b86d20adc810830105fa4064808807b1de6113c80d8e4123563972227d48b0bba0f761ff8fb680f70da407780f11cba3f2c03d90fd02be1fb467b8f4487b30da415b902101b215b42968ef301e65fdc8094003856e4084812853d001a3bcc07780f301e2404c1da8e5d1f960adc810836901b20acc02f889711261f14058800300e90ed61b482b72fee4082006c2b72042409429e836901b2023c0068f6f00c2074445d87e1112622cc2b6852d203e43642eb861100ef16ac811400d856e4084812853d06d2036406480c7001a3f2c07b94d71cba404c01a80770f962274bfb43a19cba00d415b90210a7a0da4980400d811e0adc81090250a7a0da406383a110e202c402f8001001a397407c9013076a407c296809f0a2e0b1c16782cb0d7240149af9010876b017c72e808921e50e861b482b7204203643e088930ada14cc296901b203e43cc81184f91cba00d44734369856e40841a6c4ef20450cde7a2831f85de407a17bc9b120210bbe0d78fb7022239ea166d5171f6d0b2671094e3058e0b2c8028bf120210ade07d8101054d0ace0b990228527009c7a2427b9f9639743f6816d251a3d12125c773083e1bccb134237908e44f210cc32f2b7d07be0f78f2282c3071445d414d856e271209ec0492a2104e62a8833680db133409c96b3098e38fc016815907690016009813d029a01b41478219027a0534002801307de061411b8160846b09ec11a83a6846f0f641f78297002608dc10a824b004200ac09d81590635092e14580d507b908de85788dd04461d543ab83a5027600ac08887e3081508661b481f282c329e453d869f14f904f609e814d07de00140099193187904f6009806d029a311c0b0857b027905860a682930e86058433b855d07420eb4b384161852e141a0a6c06d029a004cafa414d800a0a4c147801307de0f640a68161056608da0b0c28f052600141f783d9029a0a5c00982190516035406880c729f6161c0b088dd15461d548b085a10c4a01a45604219a15e09ec11a95ed0f260e9a0b0c719163e0a2c3f180c701a2035410c84c904963c9c0b086a7183629cc0fa8c2e829b09b4009879f029a5d649c88657224a0804145414d8f3e053461c8c1b186630345398b01083e05041ca87bd120e0b220a6c79f029a1a8c6388c2314f2304c627841f0b8a12bc0a088a112020b269fd86eb0df61d0436e8b1e829b305463b8c2514f631443b7841f0b8a05041ca88570f7a228c4838e590f3a053462d42b3856630cc34f8c3085671ab43538c6a846f31b411b8d14849731ec60b8c2718e6345437d841f142508de35686a318e507ce3078c6e82c3309453d81f518c904f62fb8c6680db0a3c0cd4005851e0f44002813105061a1a002c3d1215e0fac1f48293051e004c03681f3178200141a6828f07d60f44009829705260fa403681f30c160582002c28f052e0a4c1e890af07d20fac0098a7f03e62f0409e806d02c208dc3058bf5000a0bba11bc01314fe04f45e090af23a216d20b3c021056505865e08a7f215e10ec18f81610496059c11b8dfc84972f04857824b1f863f4c16682371dc9092e5e090af04963f0416782371dc5092e5e082cb059208dc7704161827a0bdc0b0816702c63cd41258f3682c304f417b85db02c239141648e42863f2f0453f90af063e113c346828b0d061a2417b8e25059238a2346c23522351a2653f83210d060bdc3448729226631e2344cf6502da3caa341c0d1018e055400f80a4889f42bc1a6c6832e2a490a18fcbc1215e08dc341928d01a20a2c01092f0846f01448b4813b018e4b5a0f9c3eb00260f44857828f069a221c307868680db0fac00983d1215e0a3c3f1806d178236dc344868680db0b1c1f483d10fc600ac8e48021089e0c7c20c83eb002630648578293051e09b40368683072a) (ReplayFast.packedGroup 6 0x4c7c79e901b00f7513480f4077801a3d1406280c7019224c477980f71cba0da43e28bc5004b05c4811400d8012001c812847f1f6e073400180c5018e03244988ef3011e03dc72e803501fa404c15b9021000e409429e836917860c0417e901907f64042004c00700061d742eb85e9056e408400390250a7a000c06283fd203210041b681d32022002477980ef01e603c472e90131f963adc318843d10222d2c0af827a8013000c1fe901908024044003902503a60adc810853d01b2002480980fd01f23f2c72e805f089e6062004c00300121004808809307fa40641838007204a074c15b902101b2003472e80f71f9618c403d843d036a07fc7a2815f0096116a006c2b72042001c812853d06d200d4adc4009856e40840039025055e027c7e580f7004a3bcc0039025001202ec00683a1203a045c80f4009856e40841b48007204a14f40128ef3013e3f2c07b8e5d01fa404c08180030c2201dc7b783b320320c0400441038bb622ba04fc2b72042001c812853d0006036431881c7013e40641d98f6f00ee1844459881503f205a48114077800e01dc81240c18a665a2495a409f800e409415b9021004a3bcc03d8829087a404c07c8e5d290e408a03dc007204a071c15b90210c62023c29e836901b2202c40a88ad113a184c47b856d0f2e1c9429690272786407c3678307001a22ec032901c804b0adc8108007204a000c06c80ef01e603c472e90131f96017c318802507664064230843d060220a440581030c822732012c2b72042001c81280f11f9618c407780d91ede1fb4361880f0f8a07f2003d69b2746408c08c8e5d01de3bcc07c9013000601ec7e5823906d20adc81080d9018a18d401281af01823edc80f820f0a72027c2008001000e0ab48084025804a046472e80ef1de6000c03d8fcb04720adc810915d102a2274149815d08f211ec80e901f0a5a2162149c2b72042009403d8fcb000608e48ae880d0f9e18d408c8e5d01de3bcc07c901301b24cac04e831f0a5a11ec80f4239838a070c80c83b31edd05760778ef300061d5c3ae803f007a40147a281131d0d009603d8fcb00061d6c3ab80c502be05a40128f6e823301ec7e582b720420314037823902323dbc0e190230c6a07f43e387cb1022227493c815d203e03041e18ef2818306d4060415d856e408429c83d88233000c062811906da057211cc07b00061d6c3ab80c502be00943f6407b80061d6c3ab80c501ee3974149807b203603240638947202603144988ef301ee397400187570eba0da415b9021178a1f0441382ef0a5a407c23d844b2cba3edc35c831f11c206cc7a2811300b200c45108239200a4f04808431f80060b3c802805b13190bbe1b48bc50f861f3c00187570eba3884a7182c7200a016c23e849d131901ee06480c7128e404c06289311de603dc72e80030eae1d741b482b720420364299807b1f6e0bbc97a8e2103660b1c1678f45200a044c02b8a2108fa11b4332949285df031407b8e5d00061d6c3ab829382be00945f6407b818a031c06489311de60adc8108533128e404c07b8e5d00060da41078e2100f62fb2107c0030eb61d5c3ae82cb041d087681181691edd083e8e7901083fb39741b49204838321cc2e840cf8896407a03dc15f06da5c52004ce5d006a023c1b480d92429000e001807b1de5000e0cf80c90006031c0678fcb128e404c0048e5d20460da415b902103822f1471087cb058e0b3c165889d200a4044909935f204e1b3c10e8539203d07060048e5d204603140af8bed02e20a4a0cfc2b70a6a4082067c0091cba00d4811800306d20adc8108635155205cc3e187c70f961f3c408889d1be63edc067901b033e14b4218419f86d20adc81080d9018a40f404e856d1e8a14e418f40cf80123974811803506d22aa43e5889d0f861f3c15b90210c6a000c0628533256a0dac81e833681830bbc7a24009a046000c1b482b72042036406280ef01ee3bcc7e586350012406c29980c1036a06bc7a28fb705de12cc80f85d70a72083ca4540c181de3bcc15b90210012406c299902301ee3f2c31a80f920260da406c92b50faa22743968572801300248d5901c801303bc779808f01ee3f2c07c90132046000c15b902101b2033c80d80090a5a407c23d85310896175c7db81af03820304751819f1e8a04140868f6f02fa6032060c53b00ca18d440188010ff62274060880b1d7a0cac0fe4009856e408429d80f71f9603bc779902300060da40628859112e22548d6888d0f9e40f47a283dd001212c42d68f6f02fa009a1eec0ef1de603dc7e5903d1e8a0364062809d07ba06bc2eb84d589663eda067c0f71f9603bc7798369056e4084299804110b2225c43c80ce88cb3edc218ce0b203d0f7606c80c5207a02747588336878703cc15343b58a7e1972001c2b72042409400182af8c5a408a10ec369056e408406c8e410e5a4f52001d0250006407403d8ef3076a3f2c07b81170742407a08bc0f71cba00d421882b7204214f41b4945b01fa404c07b8e5d011e019415b90210a7a0da406c80c9018a14cc32b901b202211ec17e85230d72087441591b7105e1f143ec9447178a07347b7815f1f6e045c0ab421d85960bf403282af2782087480289e30bb60f0c0e681d11f6e045c7b743b5811e019415b90210a7a0da406c81c7076a11948d8844f1cba))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c3e58811113a02bc2d485ad204a3dbc0bd8fcb0c6a37cc42c8fb70a5a033a057c003178a1f1c43987c10fd600e42e8901f0c6a18b47e5902502f6112c0578f6e804f009c020913b004e01049b78027099a010481080030002167c24c934b09f23bcc72e80e1178a1f2c44e80c322a260f480f90270a5a0ed2061c4cd1cba000c5e287cb113a03842119023097e385406190250a7a18b426340c3ada22a7a013d0230082408400180f9093e046427c80c3004e12fc0ac86350c5a3f2cb68902482b32b6456f80f180fe04c2013d023000623bc05f800d01a6409401385ab1edd030e87480f1017e030a08cd02300824084001901d022e2ac4561856915924804565800d1dbe00a208bc5a90b5a40945d48f6e820718d47e540f9a0464084001901b274613fc86c901f0a562ad4065c6350c5a3f2c81281db0ab6187205dd0f3203d010600080bb2036010495596e3204a407481184d10b522c02020c0bb2036032c80f847100060004266902301f204dc9388ef3008214bc248887510fa21fc3e58bc51cba13ec755901d22123dba07cc0bb274603c6001861b159e4092065c54d01764e8c24385a0817700046fd9023203a02ec26684fd0932032c86896830a9a162407880f30af206fc72e902308963edc0ed81e51f963dbc071845e81e71c9435c901d0002035c1dc82fb204e2ecc2a494c281e316b42d48f6f204a0794b9340cb817613f472e84cd000237ec80e90230b3e407c06590250c36260cb9340cb88e6000c2d4860700723f2c1e28ef2818353242e940bb800237ec02c966d0402160c2c289e70aa609d49008697176600a433440b182fa432a01cc4df007102be6f58fb68143137c2d68039a48a2f12006cac70d222b2a001c0031f96003472e902317da05c40bd8f44801b0034810815f219600e47a2804b0026027e09d8051822a168201cc00d2042057c8658966804b0b94152400d801a000c7e5860b02be00040018fcb01420144108809f015e02ec3d4843b001a499c012901d058e435c17582e92026481c01c4051801a499c00180511f95027e00680031f96182c000815f00063f2c00680a1040e499c72e80e70f5210ec012901d0a76019417590d7200a0b8c174809e8143009480e8065001a000c7e5815f0002084c10a81bf03aa076c0ec843b1f6e409480c80910142206c97382c7159a404a050c0031f9600040af821300a3075c7b7800d1cba058c028409fa02645bc8084025801a000c7e5815f004a515c27c83c50b4d009600680031f960094028c3c51e89003604f800d17da3972006c0031f9601440ed902503aa3edc069809f1ede003480d8ef302be0004027808d2046133427c85ab203a536ca26901f0a5a3872028c09f1ede0144006901b1de6000c7e580a120462fb40b28e5d1e8a43fc26684f90162406418a8451087102c680e85ad00ee0184070808f039e02c481289ad204e2ecc92c91ad234102c680e80e1011e18b405885ef203e14b4a3d40b1a04e2ecc393846a8143057c00080031f960ef42288210813f057c0018fcb03ae056c1798bca813b0c5c2ac925c804b009472e4051a026003480d8ef301c2023c0018fcb02be000400982a7009e408cb5782a10e5a13e480e80650a7601447b781651e8a167c09d802b0222127c7db864f03920b1c13b916d20220c04170901903b2435a028c00d203600040af96af093e000c7e581d7001a406c153800102be5abc27c901d0a76404c39682a1009e014477980e104260844313843b2fee226c42193930676404416384b880f703845fb809c80a3057c00084cd2d5d00662789022801b1394779800d00323974299804100063f2c03b82ed28b61f0c3e785f9256900660068e5d20263bcc2ed85330fa2223c44b88cf29c63ad416382cb200a409c808822d17e20c74162901f0d724c6a006cef30a660104006804d009640147a2866700a2404ca7182e70fa2006451140518a6601040018fcb00ee014429980e100063f2c0af87d1112e4ad42b681b30c4e0c8c7db400d82be0004006808c80ef14fc29e9027135a4092028c879092d0036009848d0ac24002001c0030439002629987b08007057c8ad8002800f409c2f7901e8007000c7a2816f2045000e0af810f301a057c1598e5d0002012c046810f000640740f4902529b6001c86590212046190431885a902b2363c956807f2c06376a003c10f02be33dc78b8158800713e42d082f32cd5000606280030eae00347e580011de603bc72e800702be05b413d8f4506ca0144065400780023bcc0778e5d01e6404c0039025001a3f2c15b902106d2036403b8009202101de02f81c70a7a43dc3e292048013000477980ef1cba017c0799013000e40940068fcb038e0adc81086310a7a000c3ad87570eba03648e783fb1f6e4064048843d230500060039025001a3f2c15b90210c6214f41b480d9011e067c2b68895112622643e78811001220a404e8001007e00d405890051cba0a6c80983290141002603b8f45001a3f2c00480c5035e135203bc2b72042001c812800d1f9618c429e836901b200f40da80c1203601dcb44809c80ef002415b9021019214b403d400d800e409406480c5018e24c407e8ef3202600347a280770ffe027c1078fb7039a06cc084819c813f01dc3e880c5018e03244988ef301ee397400482b72042) (q (ReplayFast.packedGroup 6 0x1ea03cc079001a02ee9c490d880f3408c392902101c200347a2803d203a135c29d807b0a5a407c23d80791f9602ec2ef85a28177408480e853b2046135c3928003204a18b460285711cba224c1928f6f2aa2439a03cc53b001a3d1401e84d700f614b480f80e1000618d475e8899102207e46f981c700f102c60068f45036a18c407c40799f6e112c812407781d2492202cc5e909961d5434a4051800224ac812800d1e8a000c45485531f96281407481c71f6e06b42ee81f92bba3a8a01dc727180900d60068f45000607940ed81e11ede3f2c7db81ad0d85009e981920d06d50036013800d00b2407401a8f6f00764e8c0bd864103ca458a01dc059203a003480d854f00a216843aa875d2dda19d472e84cd007601e2028c059203a153c02884c300b2407400691e880a31f0c40b8059203a003480d80270002133427d857b1cba49c4887803b1de601442368481097a407c29791130925014602c901d09f600d47b7810f00a21d743ab8a210549014602c901d09f63974000802724e23bcc06d805f0f8e20443e287c10a9e00d47b78627000605ec7e58df31f6e552460f82fb00ee409402882290bca407a03bd3b925fe1dec1df4051806a3dbc0138c1f05f655240008059203a05ec7e584fb1cba49c477980db011e017c81286430bce071c3c887a90c5646c4160854b2bbe100c1af9026806b00d40068050806b003480d902309d2016480e800d004e030c7db8077006a39740258013027616843aa875d2dda19042ad808b0ce900d67e5800d2036408c01386270006000401a80b080ef003480d802700020454812863b2042033c08b8e5d00ee02ea08bc04b030e004c09d411581863edc81180270c4e000c2d584b52289030e00680c3274611fa061c0c3204a408c2d58059203a003480d80270c4e000c7e58641022a397405881c10f8d045627d8b00818700342f085a0816300ec5544059801a406c81180270c4e000c26885a1022a01647b785ad2f3e229443f87eb064a52ec6f59025059a407a02cc027001a168408a93a3203611bc81184d10c4e000c000817b2a923f2c7db8607204a60340be8e5d0076038c03a80358f8e20446f980ba801b408c0138003000200d480e8065001a40849a68ef3011e016480f8541018602c472e8bc501b600e43e085a90b5a045c8128f6f0aa218ec0f28fcb153e035c68582fb02c24062058c0c3006a40740069021204613f40588f6f0b5a2c02061c035203a02be26e902280b300348108035203a408c0578e5d09be003481080af1cba4d347798035203a000c5e287c7102221cc81180270c4e000cbcf85d11ede16a4087817b204a545c02c40af88f65a0c86884fd219657bc0978ad329f5003601a800c80b33edc6f98fca801b000402c802d08f6407c9a58ef30a5a01dc0068e5c80b340740068e5d2046135c0ac80af1de5003680e902309ae14ec2b080270c4e000c0618b010ba2443c24f88a5114e21fc44b97f7297612dc809901f0cf22ecc00685ef088e061cb66403580b2408c0008479006a397427c808d02fa3dbc0659791204213bc5804035806a5e44810403582b23bcc01a806f026e11e481180270c4e000c2788bc50f96227403b852d203e155486c956f02ba301439281630e4e409a0b1c56108f2189c00097f720260c5c06b84a313922854152415d800214f429f9025204e186438b84ca80ef000c81184f1178a1f2c44e87c710221f0c3e780db004e189c2b6853d0a7e14e48129027203e545c1648fb7202637cc03b8fca826f000405d810f1ede04447db81c90122018423c9023004e189c001800102ba133427c84f71cba408406d8bc5026e1f040d787eb1f96451481281db0ab64c5c06b902705f64b620aec10f1ede04447db81c9020a408c01386270006032c0a387ef21f6203c3e38df31f9643fc72e84f517890566000927081f3036c0018bc501f21f1c8128811241d04de0e4803501b6000c2798135178a14b43e087cb203e1fec44e89090bae51342238537204e1c9c2b8411983861b0c2d68119101504d65e280db25e501e672e800300f1046643f87eb0962005c0a340f981d6000c5e287c30f8e1f3c40893e31be61192067c0010a6602ee9388ef280830d746d5913c804f048c00180412042408c01380cf203a03e47b784ef0232397407380bb08f204d45528137032e30bc5ac81e90196174445288730fd61f1c6f58bc5056244b40de40cb8b56032a09ac0cf203a02ec23c80412042408c013862d01974adc81240bb8232397402090212046009c067901d20364e8c065800326061f2c44e836b0175046602090212046009c277800121fe012c046812f0232408c8108fcb0c6a04d414d90130e5a34549008d3500fe04c40148e931a5d04d680d9005084a199c6974119808240848118027019e407427790ff1f9618d423c8119053604d481387271a2a480469a807f02620a0c697413588f2588208cd02120261cb468a84c30aba1d0a07cd0230082408427790230082408401380cf203a0464812862d21e603e208cd3212746441207cd01f204a0d3c69395492f05033e81180412042135c0138b010b5216b408b90251ede04d4097817b03ca4b247e5863516b23ed49d1859506da277c69886231a6e155c2af90270df61bcc69982751a29030e2d6811702fa3dba057c003178a) (ReplayFast.packedGroup 6 0x18400580651ede40740589021013a406c29580448163019480e80a5801a525c27d94552561025e07580dd204204f47794049a04a00f4813855f00aa40640e29023004a407c04a800d1e8a00043ec87df11761f3c421880b014e3bcc0248097035a02947db82c703c2035c18b926b2025025e0e28025203e02543ec87cf1176202c0538ef3236221e4001918500ee457431390132042210427e80972035029e0e2800d1e8a000c0da8007267a01dc0fb82c7202610ec05e403d80aa40640e29023204a009480f8095001a3d1400186eb061e026c80d80a71de600f406e81b5000e030402f9497203a0194239919726a212a440580772025017e02f80b08183029c77980070136406c81190250177525c26e901c816345ac55440a78136029c80d40a9a69a4082053c0012695027627c9320808b009480f8471001a3d140228003092221d443d88710fce145409685d7035a55247db409b801a5a4204bc025203e11c40068f45092a199c172900480ab0154039c00d0b4d015681281e7000201542a889432022408c012901f292e407423984dd1256249c81394171f322ecc80993bf0e522fa202ad023204a009480f800d1e8a000c0009021000e18d4779892b204e01cc72e8037004e13c45548c0520361f043958055104e404c05493fd05ca0b1c808900504420c22039d0232042000481280071de624ac813807b01d618d4039901d004a407c2398727277e46b444b8ebc80e70004495902703ce009480f855b00e6035c4a182fb062a40448098a0f0e56226c23188b120361c0c23c84f9258d01ee81184cd09c6135c80d9321203901ce012800121da079c4a19416800f00347a281b5000d016e000872d0e4e404c1e3902680b3298c30d40518c7216c43fa88892599009602c8ef3004a012400080a6804b01cc81280591de6408c2858e5d00a2016c072902120260094172901d09be01e62d48003269a066c80d80c11d4901ce2ef806f801a168a02dce5d01ce014200fc00103ae0604046801f02ad016600680592962169a02cc00d1e8a06ec00340258002016427d8e5d01ca0094809405989021554a5f85850f4a52749bf841104a10146811901f001a3d1472e80370006014481084f100ea1f043e3887f10e601bc02d805880df18b480f80030aaa40742d485d080b700349c4944c80a317f4811800d1e8a397401b80030002153402885850b12133403a87c110fe1fac7538f6f00b65a0c6fd901d07ca16a407984b7037e078c5d987db20321b3c183405ba046003402cd01b1d4a02ec80e40518c4e15342fe9023001a3d1472e80370006000403987c10f8e21fc3f588731d4e3dbc028901b09d63a942ea901d2ade436424091510bae196403f93b91f6e01642f491770e2e59ac1028fca80a30034a584019a48a01d2004c0191cba00241524019858e001c04b800d000213f402790cb00a22da4150831100320d64106817f1f950066188873b003242747814051800e13f48658051221e004c02782c7053608c480982cb202212e43368d43097219b4813872900022e7436980291769014631382c7000e00042a9805b0536404c165901117e20c7480f80d700a2081480c8fcb0e0e1c94baf405b8aa6025c0008b690542256439c973c8013002427a9022803353ecb274009800e00347a2803d00b6002472e84fd0536404c00c902706061ca45ee8d15058e0b2c68e901109722f9c1f69629167a2d645b28b6300fe18a45934019800e002472e80190aa613f400697911602407417b902503c238d200cc0091cba0a6c80980df001a3d1401e8019058e01bc04d4019800e002400c8e5c80df00347a28fb700061f443f292b28033004c86584fd00b617d400bc25302a10026003800d1e8a00f4001806f178a23843e087c30f8e216c43f87eb22f22044bce800925663eda004d013058e016c0068f450006002400c902700f229c480e82db002e04b203cd02717ca5a0c80f8079203a13dc23c854f2c82187a03cc47305b5006600180010aa61ce418b89c9281228d421d862703f63f2a004d013058e016c11f800d1e8a000c15584b905b208b41ff83110cda19ac80c8925204a006409582d1106a0d5cacb851b242e3dbc0049026803300347a28105020e26ac7b786d30013077408f4007819e0a9c0678e5d2042006406780c3058e3974004800700b600347a2807b02123edc0838f6f0016041403c902101c200f40018001026a2f1429687c5203e11ec4d5844b045a4094808853d01623f2c04e89e1204e40640e98684819f001c0068f4500f6041c7b781091f6e01e4810829b20261cb4067834d1a29001e0068f4500f6041c7b781091f6e0774082800900f2408404b8001200a0a9406d82c716d20b3c809831106b210ec003808b149e0552003c00d1e8a000c525818120463f2c27786351a2a1154393852d000d036e1529005001a3d1403d81091f6e041c7b78015001201e481080e1007a000c04d87d11032229c12680cf1496408c2778d150d56060408185d4819f022c8ad40c39cba000c9e9407ba04214d481080e1001a3d1401e800327ad0026810901b09ca408480d8003001a3d1495a87d10fca03849e78017001101e681080e1001a3d1401e8003204601e480d84e3256a00243e88017245101e68118725204200347a2803d00f2407c296853909de))) (q (ReplayFast.packedGroup 6 0x11442f84f51f02012402a819100a21374718405181be0c048d880510b8a16ac1c98e6280a301441a1405589ba39ba028c30101be34ec8b6884301320ce4595969f1709012626e8e950a863a3a022c049160209a40228e0702d63b5a024c4dd09ea380a022c5a908a500f64af85b9008a3b5401e8f1a808b01140248e9e808b3e0402280510a8e16c47ba8e3306de3e0a028d0471f42426c7df830101be04340e5404596020114823909b00b63efa022d7a509c2398474c8e7106160152003c581077200e40df84c90f4a1c94313877d0c864974105808d1f02014402283ad000e41dc8329053208241b47dd8f8d0b62016e180805581be11da028c23d069501164af85b900fe011474f8f1b00935d4435b40458b96469458780991daa00f67028f15121e3be201dc6530f4a4e84371801d0db20fdc01a82592e3208ec489875f0e821d242c083b907f200e42c8877d00fe0d2a01cc6190bd5007601a86e30f4a1d043a485810772194cb90866f003a5c4409c8f2c806b00d437187a5003a4dfc1f98be50e1a1ce449f8646806f194c371971b29f500d69b9870d13ee4dcc39c87a52311009e2179474804b00ac4f84023858a58cca8e401f8e2e287200cc6530292095413392bb0a3e00c2006c23f0335002e017802304d50026a6781f2800f0a3c7844003883e589a000c025203e001c7e580090016026c80d84f72042011400180011cba002c266800d1e8a00dc004809b203613dc81080e700ea1f2c44e8025203e14e481180071f9615b42b7862d204a076c02d400b8012002c261848300dd002e005901b000239740048025203e000c2a7855b204240942739303004e2c043e085ff068d002e0068f450002397401b8009000611e4bc884c32c42408429b855b204e4094811862d007500060059021204613bc811800900e613e423c80071f960004027808d03023dbc0658b0080170024bc880728013002c004901d000e3f2c012901f001a3d1400180352042007c8738e5d09b600dc0738018803f00d4810800b000e3f2c004901d004a407c313803924ce3bcc070852d2922133400f4039806a4084012901f203a150472e84db009100d60058009203a001c7e58025203e000c01a8627204600e401e81811cba137c30294ba807b001c71d8fca807301440038fcb006a18ec81290230016002480e8025203e000c00081811cba00e426f8ef32b0e01e201ac00b000e3f2c0048025203e4074239800d1e8a000c00090e71cba00dc811803909be3bcca5d80b3269a221440b901b10e64a6c2e995870949002e0038fcb203a003481185a9204a002c8109389219d002e80e90230012001c7e5803521ce397426f800d1e8a00dc2d49025004a407c001800b01ce406c03a87c30f9e01549dc8fb7145200f202ad01d204600240038fcb006a439c72e84df000600347a2803701ce01d43e087c30f9e21c42d490250016406c00081d70426053c01e80071f9600240eb901d004a407c0068f45145214b47db88131d6100d680e90230b5240940038fcb0012075c012901f0a82189c31d902109ae012401a8e5c80a30bcc0374049800e3f2c012901f001a3d14001803701ce009c03a901b0f9622742b680458a5a00f67078ef2806b00340c082b502b5002680e8f6f23ee00247b78025203e407401a80af297500d60068f45020e009480f84730a82000c0008881110a223487d85170c7237ac9e390251f6e406449583ff282d002e0038fcb03b6009480f854100064c0c07387c10f964ccc438889d1d5e522c61486ed0bae47348134009801a3d147b78107004a407c80e8541000e3f2c00180092042002c80d852f1de6499ca148051204a076c31d972680173dbc0049021203a001c7e5800100163bcc01a8e5d09fa011481281d10079011631d96e2807b408c2d6800d1e8a009480f80032e1e1fd444484dd297500d6012901f00060284811400b81520026012901f000e3f2c296852b1de6383c80d4007800200240038ef300164d2c80d400b8012001c779800b204218c4012901f0006009c9338e5c801301cc01a902309ba002201ad79120390026811803d0016071c001862f001207e406e8034801320343e7934d001a3d1400581c7007a18bc0228e5d1de64cf427e800916b1011601b8aa9238649e201ec00d1e8a06d401ad34d1de5002e012901f204a002c2a08539203a408401a9497203500d68128025203e002c2a0901d0a7240842a29027006a408c0068f45007a397401b8aa90f86205c3e08827000211c4248852f0a1e143477986b51f6e078451c811f2022404c9e09587200900f68128025203e002c2a0901d0a7202948104035a046133499084e92035002e812800b006a01ec8104035a046002c812809b0176406a005c03d204e015480c81c520464094012901f012a00347a280010016397401b80e31552017c3e187c706020c1c3e78811202628e4053803503c23bcc31a8fb705ba40840d68519263a406a005c03d204e015480c9023204a07a4012901f001a3d140008097001601241808307202628e414d81e103ca40147db8193021206b402290cb2036199c23886bb092a21f43f44045801a3d14812803d204e000402a9019012e002c0248307147207847db81ad021207947b781c52046000c81086350ac6046480d809d2039002e8128025203e) (q (ReplayFast.packedGroup 6 0x24408f812b21a5047e048828304c6094c328811b023e04ae36f8028823f1034337973f13a227740d4842f071d04660488c4b00521ac4072c9d71311029e054883505a9025604a8fad0205025608180a7012a2f9c49d80910c2e1b8c014828300d6194c2908a6906624c744a980e501c5029e04881030262025468780290d521b747c98952812b024403f8039020602440988dff136e00a42e68521143e1c6c86289228073040c04a80a7007227bc2fd894e822f26dcacb899481f302440758fad026103ae50b85f313dd029e00988eb109201746ff80911336029c4de40958206037c47580eb012a024409880f914625b2c089ca1f0bee27ba087c79b2a621bac8f8895281f3024430b80ea812b10540488131119a025404986c1147a4e643d480aa81d7024409888eb119a025404980eb0d8228f40488283047e233404980950d82260441980f3811e024c16a40eb812204c4075897b12e217dc1ea897481d723ac4198093011e0b54073c23f03360242070c2830121037e03f8090807300e404840b180520246073809101f202c2048c0df01c2024404dc01312c9024607080df016202442fc89748123038405880df0136024404780eb121a07b409481bd100e0d5ca1096b712d103ae45a809a81c302c404d808f012603ac07980e105a620c485d85f911ea254c51594dd255a26ca070c09b01e603ac07085b3144903ce07580b101e6043c2fc891e821f03ac0098c3d016207b4075809b0122023c09481bd100e0d5ca1085f9144a568c4d940f381d602c4047809305a620dc43685f916ae247a075c09b01d622d407996b7122103ce04d808f021e024c07580f305a622d4b4e8953106242eca6e892e81e7044c08a88b501e5045604780932c95044e08989bd0b662442089d5a3216e24a2075c10f0162026c048808f012607b409480eb2a7606f440383572842044cad18007136d044eb5b89bc821f004c4c5410b865e023c04982d3106e21b4222883506ae06dc1be4109a4e6565a058c10901be042c087895b000e02c436e8838821f043c4a485f31289043e04780e7127a037c499809305a620c4463883506ae026c04a85952712048c4b1913d0d8224e44aa95c72a76194c4a740b18136001c058927b129e2504351895281bf037c08785fb13fd043e06f8962821703844a641058026268206fc1050bf2037a084c0131269037e06f8105820a1b8404d84112aa6543a082c10502120384085809b012a024c36088d1119220244819665021e17ec4a696b71271043e04d8091011e25144f589a9216e245c00981ed131604a40de410b92aa17ec4fa41098822038408489eb079227e2084c09b2dba17ec4ad410581ce040e49e80f98bf6271a075c08f012603aa055c0ab145503ce4918007125103ae16991751ea9039e9d8809b81362582072c953011e024c0728ef11dea5fbc33e8efa81cb023c33f86811e321b3c77e40e3812a023c7898ef681c317e406fc5f7128902ae2fc8962813717ec4fe408d857a1b84368849b06be1b5a013c3530f4e057c7d6840d26da4d6c217808d013624ec41d83df0e86084c81b80ab289e0a9c154913504fe1a3c5f5800b04ae140c8de8d39004d026e206935b085e48949b6408d881a4d6c217842d133a057c1a98743081a4d6c217842d011a119c388809a811b0d4c3a1840d0e024d6c217842d1f5a1e9cb5780df011a0d1401087110515037e1a98743081a1c049ad842f1f5a1e9c32a8711068903762dd90cb0b4901b6292806d1f41036e23c95f0804f343c0988d16803b007401340d78daa3dfc36c40cfa9b6096a066c5e10775032e7af81731c61030e6a296b3070103060098c4a817b3c742e38b00817700ac08980cc81674df4aba85a30712165493240b1a51615ec887969d053e02fcaa840af80260fc2054c357014f16fcacb40a5943a3e5c94040a18dde107cb32835d0ede23fc4838849119a2394437913d0d7a11d40858441036e4a8a04fd423086502763b4965480ef071403b409b8f5204ca04cc3d10c65025e370837e80f7197c25d40798eea050a03acf630e9e2412039d7b500df4ab4032c07f1cd501862fd8b3c80b736dc02d405f9962375420f8cf280b7194c0a492bb13c5015e12e91ae80ab1044204405180a2091c19782d700aa06ec1be4055909221a40dc8f5480a3091c41a883706ae21b452e837c803300641824049a9c6068c0de40458bf2294201ec013149900ee24f806a807301740984023893e4e1402b809e800f1b8cb9f80230dc6165400385ed2bda5cec1c540078dc6552c0034027a11241147409083205615041b74007804e001cb2e95772a6d00de7768ee70b623b0a011c023004e3e1a011c6e30f4a57b40038af70046009cb9d973f0c8e48b40f081e7032900d622c8e70804f1b8c3d280270c762082013c0070f4a18fc4558027000e00a41a540278dc600d400387a524f6009c887863b08ae12b43a085970b662c1201ac6e30f4a2084aa840278f4a1d4c3c24007806e00d43d286e30e821d242c083b9000e05dc013401d89ea0642003c0350dc61e943a087490b020ee40df86532e4253ec12c97191d66132433293a12a22007436c823b05be0fcc1fb83f90072244c3af803b000e237c85787a511be1dfc4af86e30e821bac12c86650e4a189c88785b30306190c14e81e9007a) (ReplayFast.packedGroup 6 0x192cb32841f079a03cc47f89070492090c424886f14de003a079d6652db25c0205ec0bd0f260194b6e8d1500de1e3c69f86ef0bf62c045938b3d10be1db4ad6841f079a4e241939533047e0cf4bb140eb8f1e107c10140bd8dc22d7a037d3b100cb39ac014806f1cd60194079406f80de39ac00980bd11d62124bda8283047e565c86a40bd9cd65ed436f87692bda1e040758151017903ce0988d0e81d7098c14140e786e64772072c8472b2d038e20e956714e9038619a904c81bf04c46b4401d803a1e7c00386e301be3cecb93891881bf0614069927b003a16dc2c8879f000e1b8c2c281252e3d02e60a68b7f00af27944bc401d803a1b8c3cf938f05321e3200ec6e30f3e1d04003927b003a513c0c296e6803b1b8c3cf8057271e57b40098007003a27ec01bc111019d007601b81850f3e1e143a997210dc61d2493d94950c3e1d049c7878d051e0a749d885b32b46154c00393892dce26e405c944d2d6a007456783192ea216f426e82851ff100de0c2879f0f0a1d4cb9086e30e821e349c7829d0b66568c3a480071e3a00dc05cd66d1372056c18d4037830a1b8c3cf874924f61e143a994950c3e015c98e938f0f1a0a749d885b32b4657b4009877f000e19943928bbd13f60444a6d8b55006d02de2088ec11f9228d410b8281086e1012013c3eb004d02d635883848143001c12d4037842a2c0478e81451ca61adc01b400f801e028200dc00f003502c60078f0c8157003c8c240a9801e511a053c00f28d1026e00787e0812f003c3ef4095801e23f2049c9cb0e3202b42a98b9d1ed5024670b874a811f28bc0a540678dba019a043cb890bf63582036c3272d0901ae61d85fb162d01266b3806b1b96012469681851b82004c630806d195a5a746e188dd04461d5409185a1227a123442688c10d3e10cc6e4871517f501b603592ad1b9501ae0248d2d01e200ec6e0404980da372c02485b31b921a9c035406d8026318404386b100fe00a435486af1b9232b436e8dc31b825ebcab34049809233bc0368dcb0d6200a43548dc90a42370a024c01318c201b46e58ad7010e0ea43c088eb11e223cc40288490f7621bc5c8942103da04a409391ed02ea110434d81cf060208fc21484a510ba1ff43e7804880db5aecb4e96b71b32370c2578ad7010e32b40a0806c810f023c0438dcb07de443c6cc85bd1b71023e56b85c51b31021e2e18d9880d723d46e1405b81fa256201cc2e1097100663bc83da802357a48688e12801f024403f800f00d6016c058941b1301003e0488039002200640358283047e016c00788ff0162107caa786eb0e524374957809a80d7016c00780910072004400c86a512a61aac47f80b112ee2874ace8a3c80b7003c0488039002200643558869065e5a8451e8091007200440078013011e024c16988350d6202c405480e48023003c05880910072004c4c28011136e506c4b48283047e042c49c4011801e1aac048400f8122003c0088131136d004600789bd003223ac0588091000e26cc4e087ad13ae2692007c01911fe23ac43488530162024401c843b0efe003c05c80b52166016c20f954f2a2a1bac2fe80110cf219fc04a9649072a01ac9b98be50b5642bc00080af02be051c3fa88b3285a07a43178611071a175c8688640802300644758039012242cc434885301621ae4008800f017202d405b870311aa1fbc8e287dd072a16ac0438146812b024400c88530d4219fcb24810880b7024404a89530d4228f404880b1050601ac02d810513020244141823f014d025652480b1031a26040828115147a001c05540198026039c05880951092037c04b89850032038a04bc84901be02c404a86e10122565c09891d51329025600980e1012a20cc048809701d625f4355897681d700e4047809305a6266c1238a36812f20cc04b40e190660244141823f0026025e079884901222594acb8096812b025400980eb012203c40898283047e21244198c3d2b2e01fc07040eb8162024400380eb01f2254c1308d0f140e170c50440f9800e02c436e80910d520dc468740eb81e20242071c0910262045a04ac01301c602544198091011e024c4b2800d05a9038e04a88e92176004c61e841101620af4370803901224dfc4c78c4b13421d9c0878419083e17244c24095812a02440cd8849106608fcacb80df01c303cc4b4409780fe25a204ac0b1109200e4048843b012a066c11f95cd06f20d6c9ba93610352242c03f835e812b00e4479886f109202c404a823f070e1d741ad875b06f6025caf0409581622124048801908221b84acb80eb0d5602544f489f90be24dfc4f54095812201fc2f989ae80330c1411f837906b60064262403982060254070803901f1025604a809101c203c451b40e1812a0384009899b012201fc14189bd047e0974053897c81c300e4081809112762f9c30b80e1005201fc035852121a2187c98e895314d2038a084c01313290256048807f026200e404a80ea814f023c0498108812b1c94048807f02621ac4352895300260254014808f012653ec11f811b023201cc053896c823300ec04840958232265201cc0910206037c09880950072103408f8a370256434c5128709141904ae0958090823f024408f86a512a5047e048810301be04c404a8039023e281c85c86b10e12248c80683b1143d047e081840d0026)))) (q (q (ReplayFast.packedGroup 6 0xcb5b8b2c81370d2c04d8087001a003c38a8b8d2d3a2e2c052869f1711026e0098063010e003400787152d3a1e84024809b1842316c62e81ed219a107c46f8c10814b1e84373825d271d0286006800f00c60614673409b80c62cfc04387a10092582446f89be801b026c1a580a106a204a41d485cf001a1a6a050c0a101362e3c04386af0d6200a45c48b8d083653ea050c09b171e1aa45c5409b813602845c580a5171200743538b8c814b026c05086a317150286b4e808681370274043809b2d3a5adc0249609194e1a9c3518ca9000e329204ec063167d026e00980870136001c93d8c590d46316a04dc01318ba004c04387a10f0a1ddc3538c5a8133433462d40639f4a0e743d4806327620d2c0cd842b2b161034aa4809880d7004c03540879f4a0e72031d3b1069601e403180678d62019a03cc131010d018e9d8807900c6371c0988dbc80c701e403181310136198c6d9409b80c601e40988029081e148400786a91b75018e03c8063276236fc04e83c90135027604d93b117f2091c655835d0bc63714427848d082e003c2478d6481374ec4b0040798142164a031c0132762317462f813100c63162033c03b001d018e00980072bc5014e004804382623ca2004c39102620024132401b8026308a004c009072204c46724015802631c2004c3910262004c03380290d72002436e8015064e006c021806304da01e4375805280f31b7420f839102621d043a187a501363e2403c8da28137373403cc6590349018e1ae83270e4a107c3b480ab0e5e1f2437580e90e8201e43d28a1a80870e44014813100ce004c0048015064e31ac2b387a50719006e20f830305fe0ca4397835d18d606345df40158e4a107c35c839102621da4a4180032d4221ac47688552166005418683952c9216ac62740158a96107c3b4870311aa1fbc8e288c50d66173c2e1801b03a2051c00a83630fba448a00dc39507320d843ee4009872204c40098067083e1da4004948300065a84434886b10ce212447688552166018c37c95cf013a074420f876906ba56fc89e9649013a2f84112821f02ca010c083801a80c70e44098801300125a8443588ed21662154434884910ce1da400186eb2906019c20f8029174628cc6ee8c4b143a0d74b0495bf024e592404e8bff044a0914120830d03a2006ec10801a8013019c20f80290d72002485990bd11f627cc47487290606071c2a580e910a2018c3814009872204c4009841f0ed2002404d80970e520cbc3b18b03177e241c89e886f036e110204dc009072204c40098067083e00a435c87691466312c5ff835d06520cb403c809b1b4a170c112903501c9026e0098c4b00a700341e64009864e004c0338391005204c40048ddd014a312a004c39100521b841938013083e1da43bf80970e521d8c483886f088207a48ef9173250202343d58053047e1904acb87d31d7200240f096b5003d018e43288b1013602a4031839480cf0e4406f8679083e00a43b4877f002602f400196a10dd621ac42a86a90cfe003cb248067001102f605e86a9001d02f619380130d4a0e4409880bd1746312c1ae841f0ed203cc33f8041036e1f22079c6a9001e107c352876927f6589c47f8901120e0c9c424885510de11040f481ed002602f46258ae5227a0274045839e817b1b7494540ab86ba107c3b487c9072e592431787bd1885025e4238849217621a482c879a80f31cbc3e483970a961c0c0e388b1012d01ce35386b10cd101be33e8b7e80cb138c007405181fa085a007c00f00a20192030cf530881003e007910c80a35a746864027883e214c43488ff224644dc03c843f2a2a553c18680e90c1a02aa007cd3f001e009c00980611775003e039835d004e003c0328061275a01445e68d15083e537486688ff10920dec0db8afa80c3003c03284112aa63432028c0650f3e58447cf402780e601840288d0f004e1a7c68a40278c92004c3b580650b663c740138c1b2b320d7442688470ea223042c791b9086501860288d0f0026019434f8d150b663c74030954f2d3e23fc0f688492b322c42030c06500a2343c34f8d150b663c743cf841f001e1bac33f8741064e10fc4358855072a050458040518ed6019400e8d150de60144197800280a301bc728400f802643540378e510f26003c687878f273201842fd8afb00a21e4c0078d0f00ca58a468a86df065e01cc12595ad1fb65a746a0406180a21e4c3c7800f1a1e4e6403296291a2a1b7c6898bd5065e56b403940518f2601940078d0f2c5234543c7939917be01cc5b2832f00ca17e43108d37116a3c72007c00f00c22f7c0378cd1017a34540288b64817b003c0308bdf017a323c1ae837707a61b746a5864b109e12345809625252d02f63c780bc80c301bc0308cc500c201940798d150dba344c07c86fb24f6344207cc06100ca03cc68a800f17aa091c1e6888a81e701840078bd5048e0864030878f00ca237c64240bd91be0192030c00f00de01940308d152b461b742fb85b31e3a2c0405e8bd919923224075c247236502f60328665160201bc1bb800f0446237409187550b4212342fa87cd048e57946668c8b06ba03aa030c0610f1e01942fd88df001e3e7c19782472b7e2c9a030c06f00c1003e686800f2d6e0192007c79300ca5b7468a86e100de02f46428d191a26273c662835d0dde) (q (ReplayFast.packedGroup 6 0x50406ccfa1015e38ca01ac0b32762443c11188dd0ef244943d0973d006a18ec58240358f420fd4005800d177a36d42c389cb2d6a036401a80a90cfa02bc75040d995ca379c67d8cb5083e063a01ad03b006902f631d80ff00d201f201ad31d177a36d400987a10c4e187c1fa8587018e036408089cb2d6a00d433682a302ce0a2a01ac00d271e57b414789fb16e2015c088809f1f7e3fdc78a8035035e1c1a059c0e90212003400380bd000e00342fd80b281c3153410d40df87f2000a06bc03b0131003e267800e819b136400740bb89ae003a05ac4f3001d02be270800e815713bc00740a989ba003a053c4e5001d0296276800e814315ac007409f89ea003a04dc5c5001d01fe2de800e80e7175c31240038bda000a036c51d000501ae0d3800280a7147c001404d8c32000a020c1a9000500e62ce800280471dac0114025804a02ea013c233004d006600c8aa0804f09f411a400980e6039c2ca80090ef60db401c86590099002600485fb0026037c070835d01ae039407380a500e619e401380eb2842582442380cd10a244dc20c9389081a004c073859500d9009e07080d72712048c0138d7f09a5009e06f876d019a107c02087b7227a07c40f58847109242ec42888692a2a5c0421f860d0b5e089c05340098026039c2ca8073001201fc3bd8e1501fa0a1a004c0a10012039c2ca80e50722009c05484d3081a014c20c806b00db0cd40b383a513b901ae9c480e680a7028401380a901ca027c05280e70722002426980eb02820d7421a912e804f0d7404f80e301ce165405280e50c4e026c20f8869004e1102004c0b501ce165403980e5079202bc00980a1015601fc1ae80070012091c3d2874d106a01ac42780531e6201b42b340ab81ce03941e480af000e002400980a1048e01cc05a85950572014c03591d92bc901ce073859501ca040c00380ab22ce01ca081c107001203940738595020603a408484170b461234091810b0bf60f3c009801701bd042e004810301d202bc00b801301410426074800b0011041e07480090d3e02aa082c6ad001d040e07283c90156040c074407380e6003a081c69f0012267c00640ab816617ec05e40a5814a17ec05540fd8b3655c205cd727017103e627f857d001d030e061800e81e7561c10440f18aca003a004c0091af503ae004841281d3002433440e780120d2a072c0091ae1038e004895c81c3002464f40df8012311a06bc0091ab503360048ce0817b00246c440b580122dd2059c009176902be0048b08815700246c640a980122d3a052c009177102860048b22813f00245c1407f80122ce2029c009175d002e351800e8013002c03f8008801701fc0058052810f004c4c8405d8bd2000a01dc595000500e61b6875e8013291c004400b80160174004400b807603c46b4800b1f5a00240cd8353002635fc38a95b7090a04fc09d80b28017002c04380f11ad1002e03f80f11ad2004c0cd84850016002420687a9286e04fc374803904d626ec0738937085e03341b381aa813b0f84007409b9092476a04cc5e7000501f6a6d800280f34e24001406b891a01e2031d2ed226d01362ca8e3727460e941eb89ec805309e4280800e802f091c04f40118eea1fe2004c063002e002411f801301310026031800904a600240318011009a0544008806327e2534407d86470012018c008829b053a4fc4a688029009a094c489801301c25ad456987910512261a014c7a927d9004600480290dbe026c1ea80090026005c0708063002208fc03595cd01c501ae00480630052194c36f806b00fa4e2406b407d845a3c0a035c0170efe02bc00480130052194c70f86df001e01ac03e8a5e8023003c00b80110169026e00b8ff100c608fc0098a5a81333fc452d407d89861a2c2aa9372802f0024031801700c6098c00440798be64e8c001406385060022008c00900521dfca7d8e930022194c371973f2e7657b4489898d0a25004612982630dbe3a44385954b13565c8c13890f300c60042004c1310011010e6ab8ab902823262004c04300123ca2021c0430262003c7ca813100f2000c877804300f204c48a6807d000623a444f85f31aaa396455b407d8262122203cc0430b2a01f404c819b0bea1912021c07d01320fa403c819b001617d4021800f09de1374274905b2562415a021c19b047e559c021409981be021eb65802880f304c403e95ce80d72cec26e84f51ce9019e3bc878680c71e4436f898d2af206a47d884271e02434c5054049a0d633ca011c6f30b190036353800e800700341a58003010e42dc0118b2d0bf6324a011c08700061e84035809d0092008c030c41f108e212485d886900c25452011d13d0246168c1f787550f11000e0018a550bf62aca006c0f1010e00345c4800700ce2e32006c65b010e001c03385108007004c0af800d001e000c0cd802300fe01e2001c34b000602840318003001a003c043834b2d3a33a40af869f19d615ecaa8969b0521000e001809b010e5adc1a54003814a000c0f6808706965a7402480132c12107c04c40a5800607b41a580a5001a003c043804900263174ad1857b18222904aa840a58092000c043834b0f42582446f809b937e000e04d834b0092021c0318013162e2d0c57f8003171a001cad18b89165a03ac5bc40038092021cb4e8b8b0ed6018c5a186f3065e) (ReplayFast.packedGroup 6 0xe4887808b009a01f201cc0091fca00e4057910f01160134052814b0c4641440df81e103ca3ee47c5810d03461ffc3fd83931016000414a903f036201da01cc009255a019c00480a9015e020c887808b009a02945179051063200b454e8b5120e6156c2af906320ea19f408e89ed2a7900b606a802b005a010401c8375130e0654544806d01bd02be00480a9221e022c02680ad801243a43c58507017e1d548a88098811700240548019811643a447780c901a60062054d071015a02a483140ad8136029e8748008809b029402b804c814b00240528fe502be41c40b4816f1f163d249568b96814b0024887806702be0852051c98d0576467a04ac0d3019203542a8809480a70014029409bad662962039c0671c4e076c03940978012019cb4e87a1226102564f380d681235d942d24081810202d40538e8c81033a74052909880cf4ec40044035801237bc6808b7f0c0600d43b68cb90ef2019c3c883c1083223648a3407f9f2241ec2d5907880f741e4317907a80af015cb6d8ae080af182402b407596fe32c43018cbc80c31c6403d983c80af180456140558012061400e858280a700243c287770185014646e8008809b01c4839404981a24552022cb7f0c12447200fc2bd0dc21044022875b06ea1b640268407003e03cc06280a31026014c4c6401f857a1d6c48d917f084245cc14690db06921d6c15e86e10db2007c024806a809b0af4022875b123645fc37086d92d6a0ff422e929500fa03cc2109173051a0126a9294fc808b0af4370841100aa4d8453b80c727b20bd201ec02b06e608bc11681df1025008e015802f0cc200c416187a30db2156410d40038eb21d6c34c8002802304444094007800e3fd40578e4e800f033405a8e4c800b0044002800709ee15fc002800911ea001c00480050b460044011877711ba126401e86592d060eda01ec44d1c3d008e3bb914f11ba5032003c007001100563f9810503dd004600484a1000f00143bb88dd229e160a002c009000e123400880050f3e54149d88023002a00f4024804d006a16cc022404da76201249d895d680931e7c0248cf3002616cc61e8a930bb204a400b961117a1012600985b3187a41841ae841f226e2864429403d800e2dda00ac005002a12843cf95050022001c5e793b114ca00f400985b3187a2b0cb048b7a807b4ec453280130b662a442f885a302760444520807c804700149d8879f2a0a00440038022806b1704301841f00e9008e00e80130b6602041d7802314ca366c6d491d90c99008e01e8dd10fee2e9a00ac005003a00441c880070ac2004c2d990cb002a008c01a8049158a2ba42458a4d152a2b641ae8603072e59dca41826d28f1012661e877306ba01245328d9b1b52107c0fa87c90cfe5a7a024c141013600f467f8469174d00f601e8cf12c122e4a01ec14106ba1fdc501841f168d00d65bf8de11b9a31ac5718cf90c060d740a092c48047002c5bf802315de31dc6ea87f71759008e0118cf3187a2b6cb048b94804701fc301811d0c6e22e445b88492176545454b806128422d22002c007000a160a00dd6b5145e162a002c0070022001430f84fd27620e4412f833f0872006cb93815b2cd2008c01a8cf51a0e299454c85c10c06284201ac41f0745008e0a6818f1591006e9d883ef295201447084011800a4ab4008800702a50046ad18010802b0fac32a4011800e0662002c007000a004434f92ad05e1004600280070022127c9568cca80231c940038582800b1c940038583000e187c27e849f000a1a7c825869f0e4a4ec41c8825f067e10e400886f70e521be40248391083e0054a8a8901120e2154437801b0046110c01a95bf012a5c0201ac173007a0f9c61e4023a08a2484847401b9d06248473640158bfa2dfc46b814c80231a7c39293b10722097c19f8439015a0044030841f21223a1400a803d07ce048200ac1732d3d00463b7869f06ba004420f83cd2c3e025c3979091210e3a141218249065644f40b8930c80234ec402440058e4a4ec41c8825f067e10e4002826521261c9419f80ad0722097c9d8843906ba574c379841f12d61cba002c725015a0e442b0801b00260054635841f0022008c00283271ed1004602b841f0029001e30f848d000e13f424f80350022013404880132b9d024634f8013163901860098c24809b15ec06040118af615d4004822302464ec43d0804d002233ec7bc8de68023088c09193b10f42018411b93b10f4242ec00894dd2a8229942fe8609116a02f4321401190a20d741c88223221e2ef49d88da9116a2ba4048867b0021018667c8f791bc1013611181230f42013434f80b3227a01842948d8281671a7c9d88d74809b088c0918391221e2ef49d8804d1a02299432488b5153208dc048c14106ba214472b8011017a1a040658fa0809b088c0918391221e2ef49d887a1227a01846d78def0c92005c60388b5024644f4423885121760d7472b80bd0c8617f402695151d9a2bcc0488141226e004421e9476806b001c24f803500874ab400440358af61ebc794869f1cf1001e05988b501661e84a828013006a001c4c8403581664ec48878013044623743bc8bbd1b6a1d8430f803516fe03940218cbd01c62bba021c123008629345458aeb227a107c04b404396fe187c04d80d90282010c2fd8b3281cb2a5c64080e38136))) (q (ReplayFast.packedGroup 6 0x2d404b813502f220b2028c0050932291c3a38001031201343ab80ff002600040c48069021e059c09a8a88809b040c0288130800b43fc02280050185012605a807302250116000804d01ca00d40794039809a000201ac0eb016900be0028504803300646e7401b8822041a00cc0d9174632d46d288e31bcd00060598755000200e4007c0050b41000600d811f020200bc000800f01a21a7c057400f8086003c2b08019008a004c08f801b020200bc0008035187a01246578d9b1b9e0d7439680628093047c34f8dd91966004c61e811f003600d4b04869f173100d656c869f15b9000608f80430ac20114017804901fa1e4401a80a71fda049c94a805d000219fc03d8fea80bb009c3f140498086158400780192cc6047c05381010092023c022803520a63f8440f8f8520aa05a43938adc805f0114007811f0202010c2b08019006a029c017805f00ba023c024872720a9017e5a2801d1fc1017608f80a7001e04040218561003200bc5bf804501fa1e3c393807f00c205340939294805f00bc6e940458086040401a80a700ba01c4032805f008a41dc31a8fe880cb019420c800f01661d5c07e87910086029c08f8403215e019c27c929f054e54fc03640678086029c85780fd0f1e158400d811f002655b4283808900de2ecc38c831d011a142406582a080bb019420c800f01661d5c3aa80fd0f22010c2b080a7023e02b427c806701320174201806fa15e3aa45d9405d80861584007801901fa02cc3aa8065015a13e4033805d2e2a026423d8089010610643ab8791023e040401a80a716fe017c017840300821cb400e89ab1fba0afc05180ca80cf003c059875701fa047c08080430ac20064053804900ce01bc83290790cfa1c9c017406f8086158400780192cc6047c0538101009202cc3ab80fd006a019c31a8fe31fd63d6c2d6806e80cf10643c8805f080642bc5d94065a72e02ca024c049273d003e05580a7001e5acc0669064801f010c2b08035014e019482e800f20ca13249db855d024e1904b7c8b7680cb010c2b08035014e019405d905709924edc09386410176415c2ae855b20122dda02dc583018500d6080804301fa1e440598757006a016c3aa80a728c6100c0ea90af2a7e019c81b405b821602da01ac043020200d4085811c806b00d4059875701fa1e44021801b014e047c2018405215e4ee40ea8075054201b402d4075875612e2033c1870b4500d608080b48037291c07e878f2bda029c02180b30eae1e4443b8101023e006c20293b9006a02146348f0100e900d602180b30eae03f43c8801b080a4ee401a84030f1e029c52f95ed10ee1d4c337903b0ce2047c009831d012604ac4e58825273e030cb57806702be14dc01c93b921fe02740559209214240cc7d090471e9e074c18580ed016102760668038810b029c080811f010a04cc06f80f70185021602180b30eae03f43c8801b080a4ee43c795ed014e21dc3a9866f207619c408f808501aa0324036812d2d5e1b4c0c9811113c5021602180b30eae03f43c8801b080a4ee43c795ed014e21dc3a9903b0202047c3118075024a54d42c5407581fa1e3c52f8039019a040405590a324124284819867f00e9006e059875701fa1e44021801b03c64ee4083401b81fa1e3c05987530ce2029c080811f0086006c061866f02162c4c81d8127252a023c3c887572bda1d54042805d223e1a0c369408580260ffc090811700cf064c08889d0806b03f43c780a714be57b402180b30eae1e4443b87530202047c2028035277200e40498c69017100d605580cd210500be01a8aea8043008403380130109008603380ef01f60274010802b13b2032409c810d018a00bc26185a3216a04fc050803902121e3cbd540a1845603c40508b72827f1bc436480bb0681027684e809c810b02140b3409d8192019c07d802f098603e2023c02f0042263401583130586011c201406780ce02740048021002604e4062802b0186160c03b813b0186160c02880e7027d0276033802f213a027209fc04d2951019e064802f0986019a09ec60916ed04e607f80f7019200bc26180c300cf0394b2d4029805216842ad875d0ce900d60338034823b019c8c8401b80ce006a00ac0670029007e033801e816f019c05b401d80ce0472004c01d001104de7348008826b019c987408f80ce023a046c067011904ce0338a8280bf019c02f402780ce009a098c0672cd104be31e8008825b019c1c1412b80ce0f2a094c06712a1049e0338a2e824b019c127412180ce0e9a08fd2010011046e03387f28233019c713411780ce3b02034c06700d1045603381ee82272a8c004410f80ce185207ac06701e904368b080088217019cb5a4109aa0a0022083c0672749040e8a780088203443c00440fd8f1a0022079c785001103ae3d0800881d31e0c00440e78ef20022072c7770011038e3cf800881bf019c10b40d980ce33ea068c06719e1032e03383588183019c21c40bd80ce084205ac067042902ce3c58008815f019c67a40a9866636ba052cda90c02366a045c03f059e20748e287b3107e0934082919480ef088c004406d80ce208a026c3ef0011006600c8008808f1e4c02340398012019c054910f01160134057808900725b546cb8a352da201f201cc009007202a40578083221e022c026801300f2010409d40398012) (q (ReplayFast.packedGroup 5 0x48c2d0848d0006001401180171e4e1a7c08d40179896006400b8bf3160e29ac5e387f717f9008e00385a30022017400d8021002a017c0318003000a00747938f4a802b001c2d084990b460e943908719104a0c8422481952a060052010c05f000203cc3ab800300ce38641ef84c08037001c00080f301ce023c2d183a50022018c0099557019d004600880070002014c2d040118042001c00080f30b42168c07387570932003c477850701a660f4008810726e2000407980e7024e034c3ab80070b42006c205806d0aee0122007c007001d00860038001004201f406b804100d64544011850509421264079897f0a0e55dc18980e7012a0094b908d28804b162419f810b008d008e01080d7000e030c01185a100aa57ca011c0070b4500860108095017e030a010cf3b004200bc05f40218b0a030a002c0070b42168c0228004800f00040844003800213f49cb80f28003000400384a1002600e401180790006008409d4003804600ec0308001000e1264250898d0ebe01e400980390f22555c001402381d6129a010c001000e008c27c808900be017401084a10f221e3c0158f03004a12ac41e40238042000400384990942010c07580610a0e00a4093808f260e008c2d1898d006e25ca011c0210002141c0218029024e4c1c003849909421e44071878f0eb2166401d80310046009c0d081368053000400384990942004c01c879101c6261caab80790b463c0c01e90b50146009c09482a28043000400384990942010c009879101d60184071825f067e03044c389bb216a50442d180158222149a003c0eb07c5000607580e30002160c00a40018072001c03280e3013600041cd804b01b65d9401089c2802b001c02e878f00be1e4401c945705f2010c07180f91626013c063810b00420054b9f94fb058a26ea00ac0e30072001c5898021009e244c0434007807200d407580e3009a00040288029002a001a014c0430a4a03ac03080e321e6016c1378057264200a202bc0eb01ae015c853809f1d39016e01a80eb00c2038c18d80db0b4200a401d8081027a029408280a880a303ac0718582809b03ac071805a806b00e401a40018f1e291ca60973f000100be983802e8093010c9f54045807202d403b8499008a014402484cb0c3e4bfc08991008093014402684fd01ee01a4024807d03b602f2000c12f0001019ea86800080cb0a5c000406383160002030c0e90001017e14f800080bb0a74000405183120002026c001000a12645238189009a1d1c07f80f500d201f2026c005093201340708506809b00040028499148e0624028874701fe01343ab8753023200040c48069008a) (ReplayFast.packedGroup 3 0x800301ca03ca001c0050006003c0864003800e004400180630b45000e00180110016017c004400b800e0372004c0030016002400e400b8022000c02e945700261324002800d1f8e3f647fa8ee900ca002a006c01100060174a2b8013099200140668ee71f8a3f5c8a0803f059e1cb40328fcd04e60bfc10f80331cce442c7ea8ff32fde3fea005cfcf05fe087c04597f28013003400581150012046a009c0030022001c064803916260242001c011000e168c1d2801b00c6000c009813b094e00b2001c0070b42000cb17805906a9000e009800101e6039c52380110042007c00385a300ba006c00a805f00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41086 : (runProg 6 (evenMask 217) (s41086,get4 s41086 0) p41086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h69 h78 h84 h93 h102 h106 h107 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,Z7482,(R u1 Z3 1)⟩,⟨Z784,(R Z4590 u107 107),Z784,Z784⟩,⟨(R u93 Z1490 93),Z5301,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2404,Z6720,Z2404,Z2404⟩⟩,⟨⟨Z182,Z3644,Z7777,Z182⟩,⟨(R u84 Z948 84),(R Z4798 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1698 65),Z5438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2623 52),(R Z6852 u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3883,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z4930 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1866 u108 108),Z5644,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2847,(R Z6988 u108 108),Z2847,Z2847⟩⟩,⟨⟨Z577,(R Z4251 u127 127),Z577,Z577⟩,⟨Z1322,(R (R Z5026 u78 78) u107 107),Z1322,Z1322⟩,⟨Z2076,(R Z5745 u102 102),Z2076,Z2076⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7241,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3503,(R Z7592 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4654,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1563,Z5344,Z1563,Z1563⟩,⟨(R Z2451 u127 127),Z6748,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z271,Z3719,(R Z7827 u108 108),Z271⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4840 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u106 Z1753 106),(R (R Z5463 u102 102) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u52 Z2668 52),(R Z6880 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z436,Z4026,Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z4949 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z5677 u107 107),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R Z2876 u127 127),Z7042,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4311 u127 127),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1369,(R Z5043 u78 78),Z1369,Z1369⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5801 u107 107) u127 127),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3302 126),(R Z7274 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3548,(R (R Z7693 u28 28) u108 108),(R u1 Z42 1)⟩,⟨Z869,Z4702,Z869,Z869⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5368 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6778,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z317 7),Z3780,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1064 93),(R Z4868 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1803,(R Z5507 u127 127),Z1803,Z1803⟩,⟨(R (R Z2743 u54 54) u61 61),Z6900,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z503,(R Z4075 u78 78),Z503,Z503⟩,⟨(R u84 Z1213 84),(R (R Z4982 u78 78) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1990 7),Z5698,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2926 u116 116),Z7083,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4367 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1390,Z5206,Z1390,Z1390⟩,⟨Z2249,(R Z5827 u127 127),Z2249,Z2249⟩,⟨Z3351,Z7399,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3610,(R Z7747 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R Z4749 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1653,(R Z5396 u127 127),Z1653,Z1653⟩,⟨(R u121 Z2551 121),(R Z6814 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3830,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1109,(R Z4888 u127 127),Z1109,Z1109⟩,⟨(R u52 Z1828 52),(R Z5606 u102 102),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2807 126),Z6932,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z547,(R Z4115 u78 78),Z547,Z547⟩,⟨(R u57 Z1250 57),(R Z4999 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2030,(R Z5726 u102 102),Z2030,Z2030⟩,⟨Z3018,(R Z7198 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z746 71),Z4502,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1433,(R (R Z5259 u102 102) u107 107),Z1433,Z1433⟩,⟨Z2334,(R Z5856 u127 127),Z2334,Z2334⟩,⟨Z3390,(R Z7444 u28 28),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3458,(R Z7518 u108 108),(R u1 Z7 1)⟩,⟨Z801,(R Z4602 u107 107),Z801,Z801⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5312 u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2413,Z6731,Z2413,Z2413⟩⟩,⟨⟨(R u84 Z186 84),Z3651,(R Z7783 u108 108),(R u84 Z186 84)⟩,⟨Z961,Z4807,Z961,Z961⟩,⟨(R u65 Z1704 65),Z5447,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z6858,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z392 1),Z3947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R Z4935 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5654 u102 102) u107 107),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2851,(R (R Z6997 u28 28) u108 108),Z2851,Z2851⟩⟩,⟨⟨Z584,Z4267,Z584,Z584⟩,⟨(R Z1337 u122 122),(R Z5030 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2080 u102 102),(R Z5750 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7251 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,Z7598,(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R Z4670 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1579 u29 29),(R Z5351 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u46 Z2455 46),Z6752,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3729,(R Z7845 u108 108),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4844,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1765,Z5485,Z1765,Z1765⟩,⟨(R u52 Z2674 52),Z6887,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z452,Z4039,Z452,Z452⟩,⟨Z1184,(R (R Z4955 u78 78) u102 102),Z1184,Z1184⟩,⟨(R Z1923 u69 69),Z5681,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u52 Z2885 52),Z7050,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4327 u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1374,(R Z5048 u78 78),Z1374,Z1374⟩,⟨Z2194,(R (R Z5806 u107 107) u127 127),Z2194,Z2194⟩,⟨(R u126 Z3306 126),(R Z7279 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R Z7723 u108 108),(R u65 Z62 65)⟩,⟨Z884,(R Z4727 u127 127),Z884,Z884⟩,⟨Z1635,(R (R Z5372 u102 102) u127 127),Z1635,Z1635⟩,⟨(R u57 Z2509 57),(R Z6783 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3800,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R Z4873 u107 107),Z1077,Z1077⟩,⟨(R Z1816 u107 107),Z5591,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2755,Z6906,Z2755,Z2755⟩⟩,⟨⟨Z518,(R Z4091 u78 78),Z518,Z518⟩,⟨(R u84 Z1220 84),(R Z4986 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1996 7),Z5703,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2930 u116 116),(R Z7132 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4434 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1421,Z5220,Z1421,Z1421⟩,⟨Z2259,(R Z5836 u127 127),Z2259,Z2259⟩,⟨Z3357,(R Z7407 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R Z7753 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,(R Z4773 u102 102),Z910,Z910⟩,⟨Z1657,(R Z5402 u127 127),Z1657,Z1657⟩,⟨(R (R Z2585 u54 54) u58 58),Z6822,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3858,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,(R Z4893 u127 127),Z1118,Z1118⟩,⟨(R u52 Z1832 52),Z5627,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2821 u102 102),Z6941,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z553,Z4195,Z553,Z553⟩,⟨(R u121 Z1270 121),(R (R Z5004 u78 78) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,(R Z5732 u102 102),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z758,(R Z4523 u102 102),Z758,Z758⟩,⟨(R u84 Z1437 84),(R Z5263 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5862 u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3420,(R Z7450 u28 28),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,(R Z7568 u28 28),(R u1 Z13 1)⟩,⟨(R Z805 u78 78),(R (R Z4618 u107 107) u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5319,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2423,Z6736,Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3670,(R Z7793 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R Z4829 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1734 u42 42),(R (R Z5455 u102 102) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,Z6864,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z418 65),Z3991,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R Z4940 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1877,(R Z5658 u102 102),Z1877,Z1877⟩,⟨Z2857,Z7009,Z2857,Z2857⟩⟩,⟨⟨(R Z594 u108 108),Z4286,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1341,(R (R Z5035 u78 78) u127 127),Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R Z5790 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),(R Z7256 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3527,Z7612,(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z847 65),Z4679,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1584,Z5357,Z1584,Z1584⟩,⟨Z2463,Z6757,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z305 7),Z3754,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1047 u29 29),(R (R Z4850 u102 102) u107 107),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1787,Z5489,Z1787,Z1787⟩,⟨(R u52 Z2683 52),(R Z6891 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4054 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1198,(R Z4960 u78 78),Z1198,Z1198⟩,⟨(R u46 Z1933 46),Z5688,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2907,(R Z7064 u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u46 Z656 46),Z4342,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1378,(R Z5052 u78 78),Z1378,Z1378⟩,⟨Z2207,(R (R Z5816 u107 107) u127 127),Z2207,Z2207⟩,⟨Z3322,Z7300,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R Z7736 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R (R Z4740 u78 78) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1640,(R Z5385 u107 107),Z1640,Z1640⟩,⟨(R u121 Z2535 121),(R Z6789 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3809,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4877,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1820,(R Z5597 u127 127),Z1820,Z1820⟩,⟨Z2764,Z6911,Z2764,Z2764⟩⟩,⟨⟨Z525,(R Z4102 u78 78),Z525,Z525⟩,⟨(R u84 Z1225 84),(R (R Z4990 u78 78) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2012 71),(R Z5707 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7158,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4470 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1425 84),Z5240,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2264 u42 42),(R Z5842 u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3375,(R Z7419 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z156,Z3620,(R (R Z7759 u28 28) u108 108),Z156⟩,⟨(R Z938 u20 20),Z4786,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5407 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6835 u108 108),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3863,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1124,Z4901,Z1124,Z1124⟩,⟨Z1836,Z5632,Z1836,Z1836⟩,⟨Z2828,Z6959,Z2828,Z2828⟩⟩,⟨⟨Z561,(R Z4211 u102 102),Z561,Z561⟩,⟨(R u121 Z1277 121),(R (R Z5008 u78 78) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2055,(R Z5736 u102 102),Z2055,Z2055⟩,⟨(R u57 Z3032 57),Z7218,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z772,(R Z4534 u102 102),Z772,Z772⟩,⟨Z1443,(R (R Z5267 u102 102) u127 127),Z1443,Z1443⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5868 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3427,Z7458,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,(R Z7588 u28 28),(R u1 Z17 1)⟩,⟨Z809,Z4642,Z809,Z809⟩,⟨Z1553,Z5325,Z1553,Z1553⟩,⟨Z2431,Z6742,Z2431,Z2431⟩⟩,⟨⟨Z267,Z3692,Z7809,Z267⟩,⟨(R u84 Z1007 84),Z4835,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u106 Z1740 106),(R Z5459 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2663 u116 116),(R Z6870 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4014 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z4945 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1897,(R (R Z5662 u102 102) u127 127),Z1897,Z1897⟩,⟨(R Z2872 u127 127),Z7021,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z598 u108 108),Z4302,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1364 u28 28),(R Z5039 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5795 u107 107) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7264,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3534,(R Z7627 u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4686,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1604 u127 127),(R Z5362 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2488,Z6768,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z310 7),Z3759,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1053,(R Z4854 u102 102),Z1053,Z1053⟩,⟨Z1791,Z5500,Z1791,Z1791⟩,⟨Z2719,Z6895,Z2719,Z2719⟩⟩,⟨⟨(R u106 Z486 106),(R Z4063 u78 78),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1207 u20 20),(R Z4964 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1981 7),Z5693,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,Z7071,Z2914,Z2914⟩⟩,⟨⟨(R u46 Z667 46),Z4350,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1386,(R (R Z5056 u78 78) u127 127),Z1386,Z1386⟩,⟨Z2214,(R Z5822 u127 127),Z2214,Z2214⟩,⟨Z3335,(R Z7357 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R Z7742 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),(R Z4745 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1646,Z5391,Z1646,Z1646⟩,⟨(R u121 Z2544 121),(R Z6802 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z334,Z3824,Z334,Z334⟩,⟨Z1103,Z4883,Z1103,Z1103⟩,⟨(R u52 Z1824 52),(R Z5602 u102 102),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2770 u125 125),Z6925,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4110 u78 78),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1232,(R Z4995 u78 78),Z1232,Z1232⟩,⟨(R u71 Z2019 71),(R (R Z5722 u102 102) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7191,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4490,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1429 84),Z5251,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2296 46),(R Z5851 u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3384,Z7439,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3635,(R (R Z7765 u28 28) u108 108),(R Z165 u20 20)⟩,⟨Z943,Z4793,Z943,Z943⟩,⟨(R u65 Z1689 65),Z5415,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R Z6844 u28 28) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z366 71),Z3875,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,(R Z4924 u78 78),Z1128,Z1128⟩,⟨Z1848,Z5638,Z1848,Z1848⟩,⟨Z2834,(R Z6967 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R Z572 u28 28),Z4234,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5021 u78 78) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2064,(R Z5740 u102 102),Z2064,Z2064⟩,⟨(R u121 Z3048 121),Z7227,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z780,(R Z4543 u102 102),Z780,Z780⟩,⟨(R u93 Z1481 93),Z5290,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5872 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3437,Z7471,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,(R Z7483 u108 108),(R u1 Z4 1)⟩,⟨Z790,(R Z4594 u107 107),Z790,Z790⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5302 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2407,Z6724,Z2407,Z2407⟩⟩,⟨⟨(R u84 Z183 84),Z3645,(R Z7778 u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z950 84),Z4800,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1700 65),Z5441,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z6853,Z2632,Z2632⟩⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,⟨(R u7 Z1139 7),(R Z4931 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1867 u116 116),Z5645,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2848,(R Z6993 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z578,Z4254,Z578,Z578⟩,⟨Z1326,(R (R Z5027 u78 78) u107 107),Z1326,Z1326⟩,⟨(R Z2077 u102 102),(R (R Z5746 u102 102) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3104,(R Z7244 u108 108),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3505,(R (R Z7593 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),Z4662,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1571,Z5346,Z1571,Z1571⟩,⟨(R (R Z2452 u107 107) u127 127),Z6749,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨Z285,Z3722,(R Z7829 u108 108),Z285⟩,⟨(R (R u84 Z1019 84) u116 116),Z4841,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1754,(R (R Z5480 u107 107) u127 127),Z1754,Z1754⟩,⟨(R u52 Z2669 52),Z6884,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z440,Z4027,Z440,Z440⟩,⟨(R u71 Z1175 71),(R Z4950 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z5678 u107 107),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R Z2877 u127 127),(R Z7043 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z625 u29 29),Z4322,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1370,(R Z5044 u78 78),Z1370,Z1370⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5802 u107 107),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),Z7275,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R Z7696 u28 28),(R u1 Z43 1)⟩,⟨Z873,(R Z4706 u127 127),Z873,Z873⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5369 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6779,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z319 71),Z3783,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1067 93),(R Z4869 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1813 u107 107),(R Z5508 u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6902,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z512,(R (R Z4078 u78 78) u102 102),Z512,Z512⟩,⟨(R u84 Z1215 84),(R Z4983 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1992 7),Z5699,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2927 u116 116),Z7084,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4422,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1391,Z5210,Z1391,Z1391⟩,⟨Z2250,(R Z5831 u127 127),Z2250,Z2250⟩,⟨Z3352,Z7400,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,(R Z7749 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z4750 u78 78) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1654,Z5397,Z1654,Z1654⟩,⟨Z2556,Z6815,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z339 7),Z3833,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,Z4889,Z1112,Z1112⟩,⟨Z1829,(R (R Z5607 u102 102) u127 127),Z1829,Z1829⟩,⟨(R u126 Z2809 126),Z6934,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z548,(R (R Z4119 u78 78) u127 127),Z548,Z548⟩,⟨(R u57 Z1251 57),(R Z5000 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2035,(R Z5729 u102 102),Z2035,Z2035⟩,⟨(R u57 Z3019 57),Z7199,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4506,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1434 84),(R Z5260 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2336,Z5858,Z2336,Z2336⟩,⟨Z3413,(R Z7446 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R Z7535 u108 108),(R u1 Z9 1)⟩,⟨Z802,(R Z4610 u107 107),Z802,Z802⟩,⟨(R (R u93 Z1499 93) u125 125),Z5314,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2415,Z6732,Z2415,Z2415⟩⟩,⟨⟨(R u84 Z187 84),Z3661,(R Z7787 u108 108),(R u84 Z187 84)⟩,⟨Z969,Z4808,Z969,Z969⟩,⟨Z1706,Z5450,Z1706,Z1706⟩,⟨Z2656,(R Z6859 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z396 1),(R Z3974 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),(R (R Z4936 u78 78) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1871,(R Z5655 u102 102),Z1871,Z1871⟩,⟨Z2852,(R Z6998 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z586,(R Z4271 u102 102),Z586,Z586⟩,⟨(R Z1338 u122 122),(R Z5031 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2081,(R (R Z5751 u102 102) u127 127),Z2081,Z2081⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7252 u28 28),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R Z7601 u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4671 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u93 Z1580 93),(R Z5352 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u46 Z2458 46),Z6753,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),Z3732,(R Z7850 u108 108),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨Z1023,Z4846,Z1023,Z1023⟩,⟨Z1767,Z5486,Z1767,Z1767⟩,⟨(R u52 Z2677 52),Z6888,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z461,Z4042,Z461,Z461⟩,⟨Z1191,(R (R Z4957 u78 78) u107 107),Z1191,Z1191⟩,⟨Z1925,Z5684,Z1925,Z1925⟩,⟨Z2888,Z7052,Z2888,Z2888⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4334 u107 107),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1375,(R Z5049 u78 78),Z1375,Z1375⟩,⟨Z2196,(R (R Z5810 u107 107) u127 127),Z2196,Z2196⟩,⟨(R Z3315 u127 127),(R Z7283 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R Z7729 u108 108),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),(R Z4730 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1637,(R Z5382 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6784,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3801,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R Z4874 u107 107),Z1079,Z1079⟩,⟨(R Z1817 u107 107),Z5592,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2757,(R Z6907 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z519,(R Z4094 u78 78),Z519,Z519⟩,⟨(R u84 Z1221 84),(R Z4987 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1997 7),(R Z5704 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4442,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1422 84),(R Z5221 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2260,(R Z5837 u127 127),Z2260,Z2260⟩,⟨Z3359,(R Z7413 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R Z7754 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,Z4781,Z915,Z915⟩,⟨Z1658,Z5403,Z1658,Z1658⟩,⟨Z2596,(R Z6825 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z343 7),Z3859,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1119,Z4895,Z1119,Z1119⟩,⟨Z1833,Z5629,Z1833,Z1833⟩,⟨Z2825,(R Z6942 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z555,Z4206,Z555,Z555⟩,⟨(R u121 Z1271 121),(R (R Z5005 u78 78) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,(R Z5733 u102 102),Z2047,Z2047⟩,⟨(R u57 Z3029 57),Z7208,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z761,(R Z4527 u102 102),Z761,Z761⟩,⟨(R u84 Z1438 84),(R Z5264 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5864,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3422,(R Z7452 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3473,(R Z7578 u28 28),(R u1 Z14 1)⟩,⟨(R Z806 u78 78),(R (R Z4619 u107 107) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u126 Z1539 126),Z5321,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2425,Z6737,Z2425,Z2425⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,Z7798,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),Z4831,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1735,(R Z5456 u102 102),Z1735,Z1735⟩,⟨(R Z2660 u116 116),(R Z6865 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4002,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R (R Z4941 u78 78) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1879,(R Z5659 u102 102),Z1879,Z1879⟩,⟨Z2858,Z7016,Z2858,Z2858⟩⟩,⟨⟨(R Z595 u108 108),Z4290,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1358,(R Z5036 u78 78),Z1358,Z1358⟩,⟨(R u57 Z2097 57),(R Z5791 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),Z7258,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R Z7614 u108 108),Z35⟩,⟨(R u65 Z849 65),Z4681,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1585,Z5358,Z1585,Z1585⟩,⟨(R u46 Z2467 46),(R Z6760 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1048 u29 29),(R Z4851 u102 102),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1788,Z5491,Z1788,Z1788⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6892,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z480,(R Z4055 u78 78),Z480,Z480⟩,⟨(R Z1203 u20 20),(R Z4961 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1937,Z5689,Z1937,Z1937⟩,⟨Z2908,Z7065,Z2908,Z2908⟩⟩,⟨⟨Z657,Z4343,Z657,Z657⟩,⟨Z1379,(R (R Z5053 u78 78) u127 127),Z1379,Z1379⟩,⟨Z2210,Z5817,Z2210,Z2210⟩,⟨Z3323,Z7302,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R (R Z7737 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),(R (R Z4742 u78 78) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1642,(R Z5388 u107 107),Z1642,Z1642⟩,⟨(R u121 Z2538 121),Z6790,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3818,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4878,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u52 Z1821 52),(R (R Z5599 u102 102) u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2766 u125 125),Z6912,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z531,(R Z4103 u78 78),Z531,Z531⟩,⟨(R u84 Z1226 84),(R (R Z4991 u78 78) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2013 71),(R (R Z5718 u102 102) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z7167 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4478 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1426,Z5245,Z1426,Z1426⟩,⟨(R Z2266 u42 42),Z5844,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3376,Z7423,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3629,(R Z7760 u28 28),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z4787,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1672 1),Z5409,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6840 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3864,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1125,(R Z4902 u127 127),Z1125,Z1125⟩,⟨(R u52 Z1837 52),Z5633,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2830,(R Z6961 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z564,(R Z4218 u107 107),Z564,Z564⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5009 u78 78) u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2056,(R (R Z5737 u102 102) u127 127),Z2056,Z2056⟩,⟨(R u57 Z3033 57),Z7220,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z774,(R Z4535 u102 102),Z774,Z774⟩,⟨(R u93 Z1475 93),(R Z5282 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5869,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3428,Z7468,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7589 u28 28),(R u1 Z18 1)⟩,⟨(R Z810 u78 78),Z4649,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1558,Z5340,Z1558,Z1558⟩,⟨(R (R Z2448 u107 107) u127 127),Z6743,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨Z268,Z3694,(R Z7819 u108 108),Z268⟩,⟨(R u84 Z1008 84),Z4836,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1741,(R Z5460 u102 102),Z1741,Z1741⟩,⟨(R Z2664 u116 116),(R Z6874 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4018,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z4946 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1909,(R Z5672 u107 107),Z1909,Z1909⟩,⟨(R Z2873 u127 127),(R Z7031 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z599,Z4303,Z599,Z599⟩,⟨(R Z1365 u28 28),(R Z5040 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5796 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7266,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R Z7639 u108 108),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z4690 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1606,(R Z5365 u102 102),Z1606,Z1606⟩,⟨Z2489,Z6772,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z314 7),Z3763,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1054 93),(R Z4856 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1792,Z5501,Z1792,Z1792⟩,⟨Z2735,Z6896,Z2735,Z2735⟩⟩,⟨⟨(R Z487 u78 78),(R Z4070 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1208 u20 20),(R (R Z4965 u78 78) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1984 7),Z5695,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,Z7075,Z2920,Z2920⟩⟩,⟨⟨(R u46 Z670 46),Z4358,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1387,Z5196,Z1387,Z1387⟩,⟨Z2215,Z5823,Z2215,Z2215⟩,⟨Z3337,(R (R Z7358 u28 28) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3606,(R Z7743 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),(R Z4746 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1649,Z5392,Z1649,Z1649⟩,⟨(R u121 Z2547 121),Z6805,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3825,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1104,Z4884,Z1104,Z1104⟩,⟨Z1825,(R Z5603 u102 102),Z1825,Z1825⟩,⟨(R Z2771 u125 125),Z6926,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4111 u78 78),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1235,(R Z4996 u78 78),Z1235,Z1235⟩,⟨(R u71 Z2021 71),(R (R Z5723 u102 102) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4491,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1430,Z5252,Z1430,Z1430⟩,⟨(R u46 Z2304 46),(R Z5852 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3385,(R Z7440 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3637,(R Z7767 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z944 84),Z4794,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1692 65),(R Z5416 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2617 52),(R Z6845 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u71 Z367 71),Z3880,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,(R Z4925 u78 78),Z1129,Z1129⟩,⟨Z1851,Z5640,Z1851,Z1851⟩,⟨Z2836,Z6970,Z2836,Z2836⟩⟩,⟨⟨Z573,Z4239,Z573,Z573⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5022 u78 78) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2073,(R Z5741 u102 102),Z2073,Z2073⟩,⟨(R u121 Z3059 121),(R Z7228 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z781,(R Z4546 u102 102),Z781,Z781⟩,⟨(R u93 Z1484 93),(R Z5291 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6713,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3441,Z7473,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z7491 u28 28),(R u1 Z5 1)⟩,⟨Z791,(R Z4598 u107 107),Z791,Z791⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5306 u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2411,(R Z6727 u108 108),Z2411,Z2411⟩⟩,⟨⟨(R u84 Z184 84),Z3647,Z7779,(R u84 Z184 84)⟩,⟨(R u84 Z952 84),Z4801,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1701 65),(R Z5443 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6855,Z2651,Z2651⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z4933 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5650,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2849,(R Z6995 u28 28),Z2849,Z2849⟩⟩,⟨⟨Z580,Z4255,Z580,Z580⟩,⟨Z1328,(R (R (R Z5028 u78 78) u107 107) u127 127),Z1328,Z1328⟩,⟨(R Z2078 u102 102),(R Z5748 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7248 u28 28),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,(R Z7594 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4663,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1574 u29 29),Z5347,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6750,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3725,(R Z7837 u108 108),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4842,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u106 Z1758 106),Z5482,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u52 Z2671 52),Z6885,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z443,Z4030,Z443,Z443⟩,⟨Z1177,(R (R Z4951 u78 78) u127 127),Z1177,Z1177⟩,⟨(R (R Z1921 u69 69) u102 102),(R (R Z5679 u107 107) u127 127),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨Z2878,Z7046,Z2878,Z2878⟩⟩,⟨⟨(R u93 Z637 93),Z4323,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1372,(R Z5045 u78 78),Z1372,Z1372⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5804 u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3304 126),Z7277,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,(R Z7701 u108 108),(R u1 Z44 1)⟩,⟨Z881,Z4722,Z881,Z881⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5370 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z6781,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u71 Z320 71),Z3795,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1072 u69 69),(R Z4870 u107 107),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1814,(R Z5587 u102 102),Z1814,Z1814⟩,⟨Z2748,Z6903,Z2748,Z2748⟩⟩,⟨⟨Z514,(R (R Z4079 u78 78) u102 102),Z514,Z514⟩,⟨Z1217,(R Z4984 u78 78),Z1217,Z1217⟩,⟨(R u7 Z1993 7),Z5700,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2928,(R Z7097 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z713 7),(R Z4426 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1392,(R Z5211 u102 102),Z1392,Z1392⟩,⟨Z2251,Z5833,Z2251,Z2251⟩,⟨Z3353,Z7404,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4768,Z907,Z907⟩,⟨Z1655,Z5398,Z1655,Z1655⟩,⟨Z2560,Z6817,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z340 7),Z3835,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z4891,Z1114,Z1114⟩,⟨(R u52 Z1830 52),(R Z5618 u107 107),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 Z2813 126),Z6935,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z550,Z4191,Z550,Z550⟩,⟨(R u121 Z1265 121),(R (R Z5001 u78 78) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2041,(R Z5730 u102 102),Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7201,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4510 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1435 84),(R Z5261 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,Z5860,Z2339,Z2339⟩,⟨Z3415,(R Z7448 u28 28),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R Z7548 u108 108),(R u1 Z11 1)⟩,⟨Z803,(R Z4611 u107 107),Z803,Z803⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5315,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2418,Z6733,Z2418,Z2418⟩⟩,⟨⟨Z189,Z3663,Z7788,Z189⟩,⟨(R u84 Z997 84),Z4811,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨Z2657,Z6860,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z398 1),Z3983,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z4937 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1873,(R Z5656 u102 102),Z1873,Z1873⟩,⟨Z2854,Z7002,Z2854,Z2854⟩⟩,⟨⟨Z589,(R Z4278 u107 107),Z589,Z589⟩,⟨(R Z1339 u122 122),(R Z5033 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2082 u102 102),(R (R Z5752 u102 102) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7253 u28 28) u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,Z7602,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u93 Z1581 93),(R Z5354 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2459,(R Z6754 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),Z3750,(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R Z1044 u29 29),Z4847,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1770,(R Z5487 u127 127),Z1770,Z1770⟩,⟨(R u52 Z2678 52),Z6889,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4046 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1196,(R Z4958 u78 78),Z1196,Z1196⟩,⟨Z1928,(R Z5686 u127 127),Z1928,Z1928⟩,⟨(R u52 Z2897 52),Z7061,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z653,Z4338,Z653,Z653⟩,⟨Z1376,(R (R Z5050 u78 78) u127 127),Z1376,Z1376⟩,⟨Z2198,(R Z5814 u107 107),Z2198,Z2198⟩,⟨Z3318,Z7284,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,(R Z7733 u28 28),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),(R Z4735 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1638,(R Z5383 u107 107),Z1638,Z1638⟩,⟨(R u57 Z2518 57),Z6786,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3803,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R (R Z4875 u107 107) u127 127),Z1082,Z1082⟩,⟨Z1818,Z5594,Z1818,Z1818⟩,⟨Z2758,Z6909,Z2758,Z2758⟩⟩,⟨⟨Z520,(R Z4095 u78 78),Z520,Z520⟩,⟨Z1223,(R Z4988 u78 78),Z1223,Z1223⟩,⟨(R u71 Z2007 71),Z5705,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7152,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4443,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1423,Z5235,Z1423,Z1423⟩,⟨Z2261,Z5838,Z2261,Z2261⟩,⟨Z3372,Z7416,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3617,(R (R Z7755 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z4783 u127 127),Z917,Z917⟩,⟨Z1659,Z5405,Z1659,Z1659⟩,⟨Z2605,Z6830,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z344 7),Z3860,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1121,Z4896,Z1121,Z1121⟩,⟨(R u52 Z1834 52),Z5630,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2826,Z6943,Z2826,Z2826⟩⟩,⟨⟨Z557,Z4207,Z557,Z557⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5006 u78 78) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2052,(R Z5734 u102 102),Z2052,Z2052⟩,⟨(R u57 Z3030 57),(R Z7211 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z770,(R Z4530 u102 102),Z770,Z770⟩,⟨Z1439,(R Z5265 u102 102),Z1439,Z1439⟩,⟨(R (R Z2346 u110 110) u125 125),Z5866,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3424,Z7456,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,(R Z7584 u108 108),(R u1 Z15 1)⟩,⟨(R Z807 u78 78),Z4626,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u126 Z1541 126),Z5322,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2427,(R Z6738 u28 28),Z2427,Z2427⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3690,(R Z7799 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),Z4832,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1736 u42 42),(R Z5457 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2661 u116 116),Z6866,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4006 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z4943 u78 78) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1893,(R Z5660 u102 102),Z1893,Z1893⟩,⟨Z2863,(R Z7018 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R Z596 u108 108),Z4291,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1362 u28 28),(R Z5037 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5793 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7261 u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3530,Z7615,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4682,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u93 Z1590 93),Z5360,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2472,Z6761,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z308 7),Z3757,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1049 u29 29),(R Z4852 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1789,Z5496,Z1789,Z1789⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6893,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4059 u78 78),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1205 u20 20),(R Z4962 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z1939 46),Z5691,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2912,Z7068,Z2912,Z2912⟩⟩,⟨⟨Z663,Z4346,Z663,Z663⟩,⟨Z1384,(R Z5054 u78 78),Z1384,Z1384⟩,⟨Z2212,Z5820,Z2212,Z2212⟩,⟨Z3326,(R Z7303 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7740 u28 28),(R u65 Z68 65)⟩,⟨Z897,(R Z4743 u78 78),Z897,Z897⟩,⟨Z1643,(R (R Z5389 u107 107) u127 127),Z1643,Z1643⟩,⟨(R u121 Z2541 121),Z6794,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3821,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4880,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1822,(R Z5600 u102 102),Z1822,Z1822⟩,⟨(R Z2767 u125 125),(R Z6913 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z540,(R Z4107 u78 78),Z540,Z540⟩,⟨(R u84 Z1227 84),(R (R Z4993 u78 78) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2016 71),(R (R Z5719 u102 102) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7181,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4482,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1427,(R Z5247 u102 102),Z1427,Z1427⟩,⟨(R Z2268 u42 42),(R Z5846 u127 127),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3380,Z7427,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z163,Z3632,(R Z7762 u28 28),Z163⟩,⟨(R Z941 u20 20),(R Z4788 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1677 1),Z5410,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2611 u122 122),(R Z6841 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z3866,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1126,(R Z4903 u127 127),Z1126,Z1126⟩,⟨(R u52 Z1838 52),Z5635,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2832,Z6964,Z2832,Z2832⟩⟩,⟨⟨(R Z569 u28 28),Z4227,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5010 u78 78) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2061,(R Z5738 u102 102),Z2061,Z2061⟩,⟨(R u57 Z3034 57),(R Z7223 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z777,(R Z4539 u102 102),Z777,Z777⟩,⟨(R u93 Z1476 93),(R Z5283 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5870 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3430,Z7469,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7590 u28 28),(R u65 Z19 65)⟩,⟨Z811,Z4650,Z811,Z811⟩,⟨Z1559,(R Z5341 u102 102),Z1559,Z1559⟩,⟨(R Z2449 u107 107),(R Z6744 u108 108),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z269,Z3696,Z7822,Z269⟩,⟨(R u84 Z1010 84),(R Z4837 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u106 Z1746 106),(R Z5461 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2665,Z6875,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z4022,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z4947 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1911,(R Z5673 u107 107),Z1911,Z1911⟩,⟨Z2874,Z7037,Z2874,Z2874⟩⟩,⟨⟨(R Z620 u29 29),Z4306,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1366 u28 28),(R (R Z5041 u78 78) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5799 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7267,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R Z7669 u108 108),(R u1 Z40 1)⟩,⟨Z859,(R Z4691 u127 127),Z859,Z859⟩,⟨Z1614,(R Z5366 u102 102),Z1614,Z1614⟩,⟨Z2500,Z6773,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z315 7),Z3776,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1058 93),(R Z4857 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1794,(R Z5502 u127 127),Z1794,Z1794⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6897 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z493,(R Z4071 u78 78),Z493,Z493⟩,⟨(R u84 Z1209 84),(R Z4979 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1986 7),Z5696,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2924,Z7077,Z2924,Z2924⟩⟩,⟨⟨(R Z673 u30 30),Z4359,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1388,(R Z5197 u102 102),Z1388,Z1388⟩,⟨Z2247,Z5825,Z2247,Z2247⟩,⟨Z3339,(R Z7359 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3608,(R (R Z7744 u28 28) u108 108),Z88⟩,⟨(R u84 Z903 84),(R Z4747 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1650,Z5394,Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z6808 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3826,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,Z4886,Z1105,Z1105⟩,⟨(R u52 Z1826 52),(R Z5604 u102 102),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u126 Z2800 126),Z6927,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4113 u78 78),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1239 57),(R Z4997 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),(R (R (R Z5724 u102 102) u107 107) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z7193,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4494,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1431 84),Z5253,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,Z5854,Z2310,Z2310⟩,⟨Z3386,Z7441,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3641,Z7769,(R u84 Z179 84)⟩,⟨(R u84 Z945 84),Z4796,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1694 65),(R Z5417 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2619 52),(R Z6847 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3881,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R (R Z4926 u78 78) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1857,Z5641,Z1857,Z1857⟩,⟨Z2838,Z6975,Z2838,Z2838⟩⟩,⟨⟨Z574,Z4243,Z574,Z574⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5023 u78 78) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2074,(R (R Z5742 u102 102) u127 127),Z2074,Z2074⟩,⟨(R (R Z3069 u107 107) u127 127),Z7231,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z782,(R Z4547 u102 102),Z782,Z782⟩,⟨(R u93 Z1485 93),Z5295,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2401,Z6717,Z2401,Z2401⟩,⟨Z3443,(R Z7475 u108 108),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,(R Z7508 u108 108),(R u1 Z6 1)⟩,⟨Z794,(R Z4599 u107 107),Z794,Z794⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5311 u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2412,Z6728,Z2412,Z2412⟩⟩,⟨⟨Z185,Z3649,Z7781,Z185⟩,⟨Z958,Z4806,Z958,Z958⟩,⟨(R u65 Z1703 65),(R Z5445 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6856,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R Z4934 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5651 u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2850,(R Z6996 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z583,Z4266,Z583,Z583⟩,⟨(R Z1336 u122 122),(R Z5029 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2079 u102 102),(R (R Z5749 u102 102) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7250 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,(R Z7596 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z4666,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1577 u29 29),Z5349,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2454,Z6751,Z2454,Z2454⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),Z3727,(R Z7843 u108 108),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4843,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1761 u102 102),Z5483,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2672 52),Z6886,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z446,Z4038,Z446,Z446⟩,⟨Z1182,(R Z4954 u78 78),Z1182,Z1182⟩,⟨(R (R Z1922 u69 69) u102 102),Z5680,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u52 Z2884 52),(R Z7049 u108 108),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4326 u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1373,(R (R Z5046 u78 78) u127 127),Z1373,Z1373⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5805 u107 107),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3305 126),Z7278,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R Z7714 u108 108),(R u1 Z45 1)⟩,⟨Z882,(R Z4726 u127 127),Z882,Z882⟩,⟨Z1633,(R Z5371 u102 102),Z1633,Z1633⟩,⟨(R (R Z2506 u108 108) u110 110),Z6782,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z321 71),Z3799,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R Z4871 u107 107),Z1076,Z1076⟩,⟨(R Z1815 u107 107),(R Z5589 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2749,Z6905,Z2749,Z2749⟩⟩,⟨⟨Z515,(R (R Z4086 u78 78) u107 107),Z515,Z515⟩,⟨(R u84 Z1219 84),(R Z4985 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1995 7),Z5702,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2929 u116 116),Z7107,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4427 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1393,Z5219,Z1393,Z1393⟩,⟨Z2252,Z5835,Z2252,Z2252⟩,⟨Z3355,Z7406,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,(R Z7751 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4772,Z909,Z909⟩,⟨Z1656,Z5401,Z1656,Z1656⟩,⟨(R u52 Z2576 52),Z6818,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3854,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1115,Z4892,Z1115,Z1115⟩,⟨Z1831,Z5626,Z1831,Z1831⟩,⟨(R u126 Z2816 126),Z6939,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z551,Z4194,Z551,Z551⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5003 u78 78) u102 102) u107 107),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2042,(R (R Z5731 u102 102) u127 127),Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z7203,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4518 u102 102) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1436,(R Z5262 u102 102),Z1436,Z1436⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5861 u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3417,(R (R Z7449 u28 28) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,(R Z7561 u108 108),(R u1 Z12 1)⟩,⟨Z804,(R Z4614 u107 107),Z804,Z804⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5316 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2420,Z6734,Z2420,Z2420⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3665,(R Z7791 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z4826,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1724,(R Z5453 u127 127),Z1724,Z1724⟩,⟨Z2658,Z6863,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),Z3990,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R Z4939 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1874,(R Z5657 u102 102),Z1874,Z1874⟩,⟨Z2855,(R Z7005 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z593,(R Z4279 u107 107),Z593,Z593⟩,⟨(R Z1340 u122 122),(R Z5034 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2083,(R Z5789 u107 107),Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R Z7254 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,Z7604,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4678,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u93 Z1582 93),Z5356,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2461,Z6755,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z304 7),Z3753,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,(R Z4848 u127 127),Z1046,Z1046⟩,⟨Z1773,Z5488,Z1773,Z1773⟩,⟨(R u52 Z2680 52),Z6890,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4047 u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1197,(R Z4959 u78 78),Z1197,Z1197⟩,⟨Z1931,Z5687,Z1931,Z1931⟩,⟨(R (R Z2902 u54 54) u64 64),Z7063,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z654,Z4339,Z654,Z654⟩,⟨Z1377,(R Z5051 u78 78),Z1377,Z1377⟩,⟨Z2202,(R (R Z5815 u107 107) u127 127),Z2202,Z2202⟩,⟨Z3319,(R Z7287 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R Z7734 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),(R Z4739 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1639,(R Z5384 u107 107),Z1639,Z1639⟩,⟨(R u57 Z2524 57),Z6788,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3806,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z4876,Z1088,Z1088⟩,⟨Z1819,Z5596,Z1819,Z1819⟩,⟨Z2761,Z6910,Z2761,Z2761⟩⟩,⟨⟨Z522,(R Z4099 u78 78),Z522,Z522⟩,⟨Z1224,(R Z4989 u78 78),Z1224,Z1224⟩,⟨(R u71 Z2010 71),(R Z5706 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),(R Z7154 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4469 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1424,(R Z5236 u102 102),Z1424,Z1424⟩,⟨Z2262,Z5840,Z2262,Z2262⟩,⟨Z3373,Z7418,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7756 u28 28),Z141⟩,⟨Z935,Z4784,Z935,Z935⟩,⟨(R u1 Z1663 1),Z5406,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6832,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z3861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1123,(R Z4897 u127 127),Z1123,Z1123⟩,⟨(R u52 Z1835 52),(R Z5631 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2827,(R Z6955 u108 108),Z2827,Z2827⟩⟩,⟨⟨Z559,(R Z4210 u102 102),Z559,Z559⟩,⟨(R u121 Z1276 121),(R (R Z5007 u78 78) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2053,(R Z5735 u102 102),Z2053,Z2053⟩,⟨(R u57 Z3031 57),(R Z7217 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z771,(R Z4531 u102 102),Z771,Z771⟩,⟨(R u84 Z1440 84),(R Z5266 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2347 u125 125),(R Z5867 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R Z7457 u108 108),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,Z7587,(R u1 Z16 1)⟩,⟨(R Z808 u78 78),Z4627,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u126 Z1544 126),Z5324,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2429,Z6741,Z2429,Z2429⟩⟩,⟨⟨Z247,Z3691,(R Z7808 u108 108),Z247⟩,⟨(R u84 Z1004 84),Z4833,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1738 u42 42),(R Z5458 u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2662 u116 116),Z6868,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4007 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z4944 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1894,(R Z5661 u102 102),Z1894,Z1894⟩,⟨Z2864,Z7019,Z2864,Z2864⟩⟩,⟨⟨(R Z597 u108 108),Z4294,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1363 u28 28),(R Z5038 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5794 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3231,Z7262,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z7622,(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4683,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u93 Z1591 93),Z5361,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2479 u64 64),Z6767,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3758,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1051 93),(R Z4853 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1790,Z5497,Z1790,Z1790⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6894,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4062 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1206,(R Z4963 u78 78),Z1206,Z1206⟩,⟨Z1977,(R Z5692 u127 127),Z1977,Z1977⟩,⟨Z2913,Z7070,Z2913,Z2913⟩⟩,⟨⟨(R u46 Z665 46),Z4347,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1385,(R (R Z5055 u78 78) u127 127),Z1385,Z1385⟩,⟨Z2213,Z5821,Z2213,Z2213⟩,⟨Z3333,(R Z7322 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R Z7741 u28 28),(R u65 Z69 65)⟩,⟨Z899,(R Z4744 u78 78),Z899,Z899⟩,⟨Z1644,Z5390,Z1644,Z1644⟩,⟨(R u121 Z2542 121),Z6795,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3823,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4882 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1823,(R Z5601 u102 102),Z1823,Z1823⟩,⟨(R Z2769 u125 125),Z6914,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4109 u78 78),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1228,(R Z4994 u78 78),Z1228,Z1228⟩,⟨(R u71 Z2018 71),(R (R Z5720 u102 102) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z7184 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4486,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1428 84),(R Z5249 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2295,Z5850,Z2295,Z2295⟩,⟨Z3382,Z7437,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3633,(R (R Z7763 u28 28) u108 108),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),(R Z4790 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1680,(R Z5411 u127 127),Z1680,Z1680⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6843 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3868,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,(R Z4922 u78 78),Z1127,Z1127⟩,⟨Z1845,(R Z5637 u127 127),Z1845,Z1845⟩,⟨Z2833,Z6965,Z2833,Z2833⟩⟩,⟨⟨(R Z571 u28 28),Z4231,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1288,(R (R (R Z5011 u78 78) u102 102) u127 127),Z1288,Z1288⟩,⟨Z2062,(R Z5739 u102 102),Z2062,Z2062⟩,⟨(R u121 Z3046 121),Z7224,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z779,(R Z4542 u102 102),Z779,Z779⟩,⟨(R u93 Z1478 93),(R (R Z5284 u107 107) u127 127),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5871 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3433,(R Z7470 u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7591 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4651,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1560,(R Z5343 u107 107),Z1560,Z1560⟩,⟨(R (R Z2450 u107 107) u127 127),Z6745,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨Z270,Z3716,(R Z7823 u108 108),Z270⟩,⟨(R u84 Z1013 84),(R Z4838 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u106 Z1752 106),(R Z5462 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2667 52),(R Z6878 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4023,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z4948 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1914,(R Z5674 u107 107),Z1914,Z1914⟩,⟨(R Z2875 u127 127),Z7038,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z621,(R Z4310 u127 127),Z621,Z621⟩,⟨Z1368,(R Z5042 u78 78),Z1368,Z1368⟩,⟨(R u106 Z2171 106),(R Z5800 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3301 126),(R Z7268 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R Z7692 u28 28),(R u1 Z41 1)⟩,⟨Z864,Z4698,Z864,Z864⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5367 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6775 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z316 7),Z3778,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1060 93),(R (R Z4858 u102 102) u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1797,Z5506,Z1797,Z1797⟩,⟨(R (R Z2741 u54 54) u61 61),Z6898,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z499,(R Z4074 u78 78),Z499,Z499⟩,⟨Z1212,(R (R Z4980 u78 78) u102 102),Z1212,Z1212⟩,⟨(R u7 Z1987 7),(R Z5697 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2925 u116 116),(R Z7078 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z705,Z4362,Z705,Z705⟩,⟨Z1389,Z5202,Z1389,Z1389⟩,⟨Z2248,Z5826,Z2248,Z2248⟩,⟨Z3341,(R Z7379 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3609,(R Z7745 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),(R Z4748 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1652,Z5395,Z1652,Z1652⟩,⟨(R u121 Z2550 121),Z6811,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3829,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1107,Z4887,Z1107,Z1107⟩,⟨Z1827,(R Z5605 u102 102),Z1827,Z1827⟩,⟨(R u126 Z2803 126),(R Z6928 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z546,(R Z4114 u78 78),Z546,Z546⟩,⟨(R u57 Z1245 57),(R Z4998 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2023 71),(R Z5725 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7195,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4498,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1432,(R Z5257 u127 127),Z1432,Z1432⟩,⟨Z2332,Z5855,Z2332,Z2332⟩,⟨Z3388,Z7443,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3642,Z7771,(R u84 Z181 84)⟩,⟨(R u84 Z947 84),Z4797,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1695 65),Z5437,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2620 52),Z6849,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3882,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R Z4929 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5642 u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2839,(R Z6978 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z575,Z4246,Z575,Z575⟩,⟨Z1317,(R (R Z5024 u78 78) u107 107),Z1317,Z1317⟩,⟨Z2075,(R Z5744 u102 102),Z2075,Z2075⟩,⟨Z3071,(R Z7234 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z783,(R (R Z4551 u102 102) u127 127),Z783,Z783⟩,⟨(R u93 Z1487 93),Z5300,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2402,Z6719,Z2402,Z2402⟩,⟨Z3445,(R Z7479 u108 108),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41086 ok41086)
