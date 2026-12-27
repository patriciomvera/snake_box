import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 7969714090555602108424) (lf 57349)) (node (lf 53328528744465) (lf 1117021359777448042) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933166948361) (lf 8634085131775761973300) (lf 48933166948361) (lf 48933166948361)) (node (lf 135255904018598) (lf 1103478674856214536) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 13490004101) (lf 1116976279532273688) (lf 6493947545257412608012) (lf 13490004101)) (node (lf 1368201) (lf 1026904284635758616) (lf 1368201) (lf 1368201)) (node (lf 12396716465226540187664) (lf 1053967664244621370) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1076488969238724782) (lf 1103472078725873686) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027071633) (lf 1080962874132037643) (lf 1071938082557181972) (lf 14027071633)) (node (lf 62126769446957) (lf 8412580074508629049372) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106505241) (lf 1117002666804412488) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056381) (lf 1130525563267301412) (lf 2056381) (lf 2056381))) (node (node (lf 119307817394327) (lf 1080973871060746312) (lf 7674728330355460833316) (lf 119307817394327)) (node (lf 8523358267) (lf 1008900880974118956) (lf 8523358267) (lf 8523358267)) (node (lf 123160269340878) (lf 1026938371241181270) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211559) (lf 1130522267282505802) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597573) (lf 3309935) (lf 6494019600652427411464) (lf 1597573)) (node (lf 1008894837687255184) (lf 8486204919017992585240) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1663051) (lf 9150666023434607001652) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1130484879725854732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 85767544340491) (lf 7969786150348663422988) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 8412724187497681911832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085524113) (lf 8043681241621995257920) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153054011597390000) (lf 1103512760656707606) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7748434236364146507923) (lf 119855827861562) (lf 8191102048734865047574) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 1035913683047972892) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509721) (lf 9150620998433449492552) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 1130525563401519142) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 136347495596043) (lf 7674728333653995716650) (lf 50031738724379)) (node (lf 17248559281) (lf 1053936879261270060) (lf 17248559281) (lf 17248559281)) (node (lf 141302345441489) (lf 8855473103149164445786) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244337) (lf 6124949611188743929864) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 972852292208869384) (lf 4630585349)) (node (lf 15235080355) (lf 7379508360984463310872) (lf 15235080355) (lf 15235080355)) (node (lf 15906513099) (lf 981894675969933370) (lf 15906513099) (lf 15906513099)) (node (lf 1941739) (lf 1130514566540247052) (lf 1941739) (lf 1941739))) (node (node (lf 385055) (lf 85771236130844) (lf 6051225691885624573972) (lf 385055)) (node (lf 103915460059301) (lf 9150666008041444212760) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973385285) (lf 8265105220901695832128) (lf 5973385285) (lf 5973385285)) (node (lf 1859795) (lf 1103472079396962336) (lf 1859795) (lf 1859795))) (node (node (lf 810733705035423890) (lf 131950724382778) (lf 720660607472500762) (lf 810733705035423890)) (node (lf 169328347856932) (lf 1026906485403975708) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 1035947767908483156) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 1130511270421233712) (lf 3178765) (lf 3178765))) (node (node (lf 1946378253) (lf 1035947770123173978) (lf 999917870841004102) (lf 1946378253)) (node (lf 13490495683) (lf 8265006135112823734324) (lf 13490495683) (lf 13490495683)) (node (lf 15772459235) (lf 1080987064327864416) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 7453151213295266594824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 900803497686532120) (lf 6493920523659648335884) (lf 7231862348606289805445)) (node (lf 15369412773) (lf 1080947480969297944) (lf 15369412773) (lf 15369412773)) (node (lf 7449747535) (lf 1008923970718318650) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 1103478675661520916) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 98965375107124) (lf 6272631656766815633428) (lf 2214731789)) (node (lf 7449485359) (lf 9150395794262824747036) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068439) (lf 8855464081656258527296) (lf 135804653068439) (lf 135804653068439)) (node (lf 974951) (lf 1130525562998865952) (lf 974951) (lf 974951))) (node (node (lf 18143619768329) (lf 1035933476740448320) (lf 7674728328156437577760) (lf 18143619768329)) (node (lf 1581209) (lf 1008900880973905964) (lf 1581209) (lf 1581209)) (node (lf 69825498701915) (lf 126452293746772) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 1130517868833275972) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 1035953267681312868) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 1026919677798547508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099004218327990436) (lf 1117024657439916144) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 8781325793804024987656) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548869) (lf 3457381) (lf 738665110377365512) (lf 548869)) (node (lf 87046200935750735069642768) (lf 1117024658312331376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416009) (lf 8486529193584326639668) (lf 5436416009) (lf 5436416009)) (node (lf 6913040457) (lf 134699301781512) (lf 6913040457) (lf 6913040457))) (node (node (lf 7379382255801213173892) (lf 83572212875288) (lf 720652910891106316) (lf 7379382255801213173892)) (node (lf 1450121) (lf 83571340115992) (lf 1450121) (lf 1450121)) (node (lf 14027448521) (lf 1053968763756265530) (lf 14027448521) (lf 14027448521)) (node (lf 62129856716849) (lf 1130496975025029142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 98965107228724) (lf 8781623037976501747732) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 864776898818342940) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 963880279876485192) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007277) (lf 1103478676869480486) (lf 2007277) (lf 2007277))) (node (node (lf 88520954912905) (lf 117656804573268) (lf 6494019617145101828134) (lf 88520954912905)) (node (lf 483375) (lf 9150548925446248644652) (lf 483375) (lf 483375)) (node (lf 6510338081) (lf 9150666042126304673878) (lf 6510338081) (lf 6510338081)) (node (lf 3326247) (lf 1130525566220091472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3506547) (lf 7231916385199915925512) (lf 1597575)) (node (lf 1335331) (lf 6641602569237720039448) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 105558753935418) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630361895557480490) (lf 1130491476795719692) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9731940485) (lf 1008892087766876188) (lf 1071933684510670860) (lf 9731940485)) (node (lf 1417261) (lf 1008889887871205400) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 8855337980866691924032) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 1130494776270176282) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29139004497941) (lf 123154631229498) (lf 7674728322658879438870) (lf 29139004497941)) (node (lf 12953460881) (lf 8265105201110486532124) (lf 12953460881) (lf 12953460881)) (node (lf 123709622395033) (lf 9150666034429723279432) (lf 123709622395033) (lf 123709622395033)) (node (lf 3252619) (lf 1130500274902138922) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 981902375571374166) (lf 8781650074967428808752) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 864790088797077556) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 1080983765792981082) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375413) (lf 7453115184498247565320) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483200005) (lf 126452897726475) (lf 7969903241739952013320) (lf 2483200005)) (node (lf 1351717) (lf 8855247886883911794712) (lf 1351717) (lf 1351717)) (node (lf 14027366541) (lf 1080973869248479290) (lf 14027366541) (lf 14027366541)) (node (lf 16175177901) (lf 1130525561656688652) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 94567328596012) (lf 693635711173345300) (lf 1187979)) (node (lf 103915728511117) (lf 774704903452196892) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544182333624451366932) (lf 8265123235300205346880) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2040053) (lf 1130496975696117792) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 8456192011) (lf 738675005982015514) (lf 1237015)) (node (lf 12148170917) (lf 8855491083462813499420) (lf 12148170917) (lf 12148170917)) (node (lf 1126021967331868874) (lf 1026943867054456916) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162383) (lf 1130514568956166192) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638235) (lf 1117012562409111563) (lf 103914654638235) (lf 103914654638235)) (node (lf 13490495621) (lf 8855301945472603127860) (lf 13490495621) (lf 13490495621)) (node (lf 15504007363) (lf 1035953267077333092) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 5682272789415183171592) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 981868290979348504) (lf 7674512144379207122956) (lf 319495)) (node (lf 8412526040113556504708) (lf 9150449835259330035736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 1035947767908483130) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 137998641971220) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473609) (lf 900818890849321012) (lf 747678906701889556) (lf 3288473609)) (node (lf 385063) (lf 85767544586268) (lf 385063) (lf 385063)) (node (lf 1108004270019068054) (lf 9150620994035402981440) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781975) (lf 1130494776941264932) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 1116998268757737483) (lf 999887084515278880) (lf 48929945329673)) (node (lf 3959840811) (lf 94566456180780) (lf 3959840811) (lf 3959840811)) (node (lf 69825364451407) (lf 136347898544212) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522841) (lf 1130534361507938372) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 1117018061242564708) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 1116991671688134708) (lf 48933166964805) (lf 48933166964805)) (node (lf 6913024039) (lf 1130484879457419272) (lf 6913024039) (lf 6913024039)) (node (lf 3375445) (lf 6493947543058389352456) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3309929) (lf 6272640657369000624136) (lf 286739)) (node (lf 106113677893785) (lf 136347898544139) (lf 106113677893785) (lf 106113677893785)) (node (lf 119310502109321) (lf 1026919679543509044) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098341) (lf 1103496267042521096) (lf 8121098341) (lf 8121098341))) (node (node (lf 352267) (lf 85765799510027) (lf 6272640659568023879692) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8855401009271242670104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132505178595529) (lf 1080992560946430010) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 134700241305622) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 105557411708939) (lf 8191048005539336503318) (lf 10403094675)) (node (lf 11879702701) (lf 8265042150715703230492) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 9150593976835685220424) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523735135) (lf 134701315047462) (lf 8523735135) (lf 8523735135))) (node (node (lf 14563877013) (lf 123154631229524) (lf 936839987327451174) (lf 14563877013)) (node (lf 1040415) (lf 9150593961442522431532) (lf 1040415) (lf 1040415)) (node (lf 53332287299617) (lf 8486511200076538052698) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260715) (lf 1103512765085892696) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3408249) (lf 882780298453483528) (lf 1335443)) (node (lf 3422871587) (lf 7895981166252251250712) (lf 3422871587) (lf 3422871587)) (node (lf 15772278987) (lf 1026926274868150330) (lf 15772278987) (lf 15772278987)) (node (lf 129207851638955) (lf 1130494775330652172) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95118293049477) (lf 1035913685531148316) (lf 6272568606372032331796) (lf 95118293049477)) (node (lf 26941055082509) (lf 9150611964845915668504) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 981890277923520576) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 1130511268944838682) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 126450682773515) (lf 999881586957139990) (lf 83418980732527781374738436)) (node (lf 8855301943827497320592) (lf 981870489130188828) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008925627905540248) (lf 1008923970718318676) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 138000118366250) (lf 3514795) (lf 3514795))) (node (node (lf 85772310036618) (lf 1035945571099918422) (lf 999906875724578884) (lf 85772310036618)) (node (lf 6644392003) (lf 1026919677798334516) (lf 6644392003) (lf 6644392003)) (node (lf 1153045214162190496) (lf 8855464099248444571744) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3506485) (lf 8781280757807751200776) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074084997) (lf 774702708119928856) (lf 8191327221019652587528) (lf 11074084997)) (node (lf 11611185315) (lf 900803493190123544) (lf 11611185315) (lf 11611185315)) (node (lf 114362766885004) (lf 119852807913530) (lf 114362766885004) (lf 114362766885004)) (node (lf 1957999) (lf 1130488178797658132) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 1026915282369413164) (lf 6125039689778361270292) (lf 1433739)) (node (lf 8707655931444491223180) (lf 7379508363183486566428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 8855419045659984740416) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 1130511269347491872) (lf 8523817079) (lf 8523817079))) (node (node (lf 83573018345606) (lf 105562176651328) (lf 765696603746287642) (lf 83573018345606)) (node (lf 9002857884217955877012) (lf 810742496564248620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794715) (lf 123153758814292) (lf 794715) (lf 794715)) (node (lf 3293455) (lf 1130522265537675312) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638229) (lf 1026943869403299936) (lf 103914654638229) (lf 103914654638229)) (node (lf 47833655337027) (lf 8043681235024925491252) (lf 47833655337027) (lf 47833655337027)) (node (lf 8634112179769926238370) (lf 1117018060370149476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 6272568599774962565128) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 1026904284635267083) (lf 5682272791614206427148) (lf 1368199)) (node (lf 15503515811) (lf 8265042148516679974936) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 119855223881786) (lf 14966989007) (lf 14966989007)) (node (lf 132507192058031) (lf 1103500665894404116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436219409) (lf 963869285364187188) (lf 7969759133148945661972) (lf 5436219409)) (node (lf 11879702695) (lf 1035913683047759900) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 1080969472141819968) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018103) (lf 1130500274499485732) (lf 17249018103) (lf 17249018103))) (node (node (lf 10330573015638421454856) (lf 105562445430848) (lf 747687702794911780) (lf 10330573015638421454856)) (node (lf 12953559221) (lf 8412580083304722071596) (lf 12953559221) (lf 12953559221)) (node (lf 105785658223678075989245982) (lf 981902374967394390) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 134704670638150) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 1080990363735162982) (lf 6375596055) (lf 6375596055)) (node (lf 5436416071) (lf 963869284760207412) (lf 5436416071) (lf 5436416071)) (node (lf 56631493189671) (lf 1103469878763061256) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 7674539163777948139528) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 7674593206973476683784) (lf 1106053)) (node (lf 123708011454621) (lf 7379400274593406222360) (lf 123708011454621) (lf 123708011454621)) (node (lf 114362699776136) (lf 1035926878798266420) (lf 114362699776136) (lf 114362699776136)) (node (lf 1621361844068073572) (lf 1130525561388253192) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 1400971) (lf 864776899690758172) (lf 765688907164893196) (lf 1400971)) (node (lf 129204361732267) (lf 8412697165899917639704) (lf 129204361732267) (lf 129204361732267)) (node (lf 16175079633) (lf 131949851967546) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837104) (lf 1103496267982045206) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013723795) (lf 9060384826) (lf 8191075027137100775446) (lf 12013723795)) (node (lf 16174686383) (lf 900805695837372444) (lf 16174686383) (lf 16174686383)) (node (lf 103972048106303450790821912) (lf 9150611991234194735176) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17248952545) (lf 1103496269055787046) (lf 17248952545) (lf 17248952545))) (node (node (lf 14563877001) (lf 126452897726548) (lf 792726997603581994) (lf 14563877001)) (node (lf 12953559217) (lf 1026915281496997932) (lf 12953559217) (lf 12953559217)) (node (lf 123710025179297) (lf 1008926171754922074) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 5534653800828964536328) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1089541) (lf 3539321) (lf 8191237149027105013768) (lf 1089541)) (node (lf 12013838499) (lf 9150359763266782461976) (lf 12013838499) (lf 12013838499)) (node (lf 129207314800843) (lf 1116998268757737530) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224435015574619766954) (lf 1130500272888872972) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 6346382602072256233604) (lf 1116978478555529244) (lf 7969669061156398088212) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 1035911485635477528) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5973385299) (lf 1080969471202066496) (lf 5973385299) (lf 5973385299)) (node (lf 2023603) (lf 1130517866014703642) (lf 2023603) (lf 2023603))) (node (node (lf 99516339658901) (lf 128649974464523) (lf 8781623039076013375510) (lf 99516339658901)) (node (lf 12148170915) (lf 9150593952646429409308) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454455960) (lf 1117010363385823316) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3227913) (lf 1130522265135022122) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 117656804900950) (lf 972888576092618822) (lf 1286173)) (node (lf 15235375299) (lf 98964502691892) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1035951068054077536) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 6124985639985762959368) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 83572212318232) (lf 5903624713299868942348) (lf 13221601413)) (node (lf 12148121765) (lf 1008889885857628184) (lf 12148121765) (lf 12148121765)) (node (lf 1695823) (lf 131948912214074) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 1130493676355878932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695919) (lf 1080958477897957420) (lf 7674566191972782178324) (lf 1695919)) (node (lf 1433647) (lf 8412526031313100505116) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 8855446067257749012544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 1103496268653133856) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 1008911878976176192) (lf 936833390257684506) (lf 1253401)) (node (lf 1581237) (lf 864785690750566444) (lf 1581237) (lf 1581237)) (node (lf 794653) (lf 1117018059967332436) (lf 794653) (lf 794653)) (node (lf 3162391) (lf 1130534360165761072) (lf 3162391) (lf 3162391))) (node (node (lf 846764701413228692) (lf 1053965467436007520) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 56630687948871) (lf 8855337974269622157364) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603336999258325028) (lf 1080990362862747750) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 7453160220494521352200) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760533807327459983364) (lf 1080947482513244184) (lf 675616914617319436) (lf 79791760533807327459983364)) (node (lf 1368229) (lf 9150485864056349065240) (lf 1368229) (lf 1368229)) (node (lf 16040845519) (lf 1080987063388209210) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317913796782) (lf 1103466581167652886) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14026940557) (lf 1035926879402246196) (lf 909808493555925012) (lf 14026940557)) (node (lf 16040452263) (lf 7379562406379015110684) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 1008916274136907848) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 1130514568150859812) (lf 2056427) (lf 2056427))) (node (node (lf 10268893333) (lf 981894678989979720) (lf 7969759141945038684196) (lf 10268893333)) (node (lf 12685058205) (lf 8855337969871575646252) (lf 12685058205) (lf 12685058205)) (node (lf 122610245099727) (lf 1008923972731666518) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178789) (lf 134706147213382) (lf 3178789) (lf 3178789))) (node (node (lf 53328528777241) (lf 126452293746699) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899528713) (lf 9150566944242804670516) (lf 4899528713) (lf 4899528713)) (node (lf 135255904018658) (lf 1103473177297993736) (lf 135255904018658) (lf 135255904018658)) (node (lf 3277145) (lf 7231844327605877866504) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 8191075019440519381000) (lf 90117)) (node (lf 53330676293657) (lf 128651921178730) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899512329) (lf 8855446060660679245876) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365720846502) (lf 1130500272620437512) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10268844169) (lf 1116976278524854283) (lf 693631313126834188) (lf 10268844169)) (node (lf 1450149) (lf 1035911484024717336) (lf 1450149) (lf 1450149)) (node (lf 12396716473473078771728) (lf 1080989262411497530) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974385) (lf 1130493676490096662) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 1080962875944468532) (lf 7969903248337021779988) (lf 14027202705)) (node (lf 62125695672337) (lf 8486367050803601473564) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882073) (lf 109959619182664) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105589) (lf 1103512761596231716) (lf 2105589) (lf 2105589))) (node (node (lf 10268893321) (lf 1117002667811340360) (lf 936838887815823396) (lf 10268893321)) (node (lf 532527) (lf 1080958476085788716) (lf 532527) (lf 532527)) (node (lf 122610177982670) (lf 8855473100950141190230) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227943) (lf 1130525565817438282) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138823) (lf 3482023) (lf 765686708141637640) (lf 1138823)) (node (lf 1008911880453062808) (lf 8855139800492854706200) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 58829979639883) (lf 1080962875072053300) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 1103464381473275916) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9887580933094851559428) (lf 85771235786780) (lf 882782497476739084) (lf 9887580933094851559428)) (node (lf 1053937981860438154) (lf 8486511163792654336024) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 132505178546321) (lf 8265042170506912530496) (lf 132505178546321) (lf 132505178546321)) (node (lf 811091) (lf 1130534358420930582) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 119852807700491) (lf 6494019608349008805910) (lf 1220629)) (node (lf 106114751766673) (lf 1080949679992766492) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762043081) (lf 1035937873914544200) (lf 136903762043081) (lf 136903762043081)) (node (lf 3187075) (lf 1103512761730449446) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 136348770959444) (lf 1071950177185087530) (lf 50031738740763)) (node (lf 17248559265) (lf 9150666019036560490540) (lf 17248559265) (lf 17248559265)) (node (lf 123709622460577) (lf 1035947769519194202) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 6272523563778688778248) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 999873890375745544) (lf 1409392645)) (node (lf 12013887651) (lf 810731501447970840) (lf 12013887651) (lf 12013887651)) (node (lf 14027415693) (lf 1008916274136809530) (lf 14027415693) (lf 14027415693)) (node (lf 15906726061) (lf 1103496267310956556) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 810742500255236140) (lf 6125012668180596998164) (lf 647199)) (node (lf 95119232770189) (lf 1116976278928293912) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973385237) (lf 8412679173491640680512) (lf 5973385237) (lf 5973385237)) (node (lf 1859763) (lf 1130493677161185312) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 136347495383051) (lf 7453205266386399789082) (lf 810731505810817156)) (node (lf 169328347856916) (lf 8634112140179386712092) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066955) (lf 1080983764853276756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 134701986136112) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 1035947767908483083) (lf 1071975465952673862) (lf 18143888187405)) (node (lf 125907571876035) (lf 8412580087702768582708) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 1117015861346893920) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7674512142180183867400) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 83571944095768) (lf 7231790286609372577804) (lf 1105927)) (node (lf 15369281669) (lf 1116976278525132824) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 1035945568885194810) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567638062) (lf 1130500273425743892) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473613) (lf 864790088797028363) (lf 6493992585651732906004) (lf 3288473613)) (node (lf 3154468903) (lf 810733703289798684) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568621101266) (lf 9150611986836148224064) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 974935) (lf 1103512761327796256) (lf 974935) (lf 974935))) (node (node (lf 48930482233367) (lf 1053947875249963072) (lf 8191237162221244547104) (lf 48930482233367)) (node (lf 2040001) (lf 1026915279751823404) (lf 2040001) (lf 2040001)) (node (lf 69825498701911) (lf 128651317035092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 1103500669115629636) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 1080989262411497483) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 1035926877187506228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 1103458883646619656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 5903651732698609958920) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 7453223270889304653832) (lf 155659)) (node (lf 87046201075363972919820304) (lf 131949851967495) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973286921) (lf 8634103146174271488052) (lf 5973286921) (lf 5973286921)) (node (lf 8121098343) (lf 137997836664840) (lf 8121098343) (lf 8121098343))) (node (node (lf 1138699) (lf 774704907143184412) (lf 7453205258689818394636) (lf 1138699)) (node (lf 96768164659336) (lf 8265105198911463276568) (lf 96768164659336) (lf 96768164659336)) (node (lf 15101206735) (lf 1080990361923141690) (lf 15101206735) (lf 15101206735)) (node (lf 7583965233) (lf 1103478675795738646) (lf 7583965233) (lf 7583965233))) (node (node (lf 1812111379) (lf 98964502642699) (lf 6051225692985136201750) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 900805693018800156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865737) (lf 8486484168583169130568) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 1130500274633703462) (lf 2007229) (lf 2007229))) (node (node (lf 10805780629) (lf 117657073008724) (lf 765703200816054310) (lf 10805780629)) (node (lf 1040443) (lf 963864886713696300) (lf 1040443) (lf 1040443)) (node (lf 53332690018385) (lf 1080981566769725526) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 1103512764549021776) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3539315) (lf 792708305905909768) (lf 1204363)) (node (lf 2617548835) (lf 7084324427007554584600) (lf 2617548835) (lf 2617548835)) (node (lf 12175328519692063694858) (lf 963875879145439290) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407546245347) (lf 1103472078054785036) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 95118293082253) (lf 1026906486007955484) (lf 5682272796012252938260) (lf 95118293082253)) (node (lf 26941055131685) (lf 8486529178191163850776) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 9150485886046581620800) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 1130496975293464602) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 125351036928011) (lf 8191237156723686408214) (lf 46731190542357)) (node (lf 16174817457) (lf 8855401011470265925660) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930329) (lf 1080973870188331080) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260675) (lf 1103489672254357546) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897477251082) (lf 1008923973335646294) (lf 909834881834991684) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 900818886352912436) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 1117012562812010586) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391797) (lf 7674476113383164837896) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 702645113813434392) (lf 8191264170624869285896) (lf 4630683653)) (node (lf 55528894341157) (lf 9150395792063801491480) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906513037) (lf 1117002666804314170) (lf 15906513037) (lf 15906513037)) (node (lf 1941733) (lf 1130534357749841932) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 900814488306286603) (lf 7453178241490100633620) (lf 1187975)) (node (lf 103915460010125) (lf 8486276978811053899804) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 8412697187890150195264) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 1103478676466827296) (lf 2007269) (lf 2007269))) (node (node (lf 5838675991) (lf 9329164346) (lf 6272640667264605274138) (lf 5838675991)) (node (lf 12148170901) (lf 1080949680932519964) (lf 12148170901) (lf 12148170901)) (node (lf 1126021967331868826) (lf 1035951066443415636) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211535) (lf 1103496269726875696) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 119855828156506) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 9150449850652492824628) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 1053967665586847844) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 5903633718300100444168) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 1008889888475185176) (lf 7969660049559096819724) (lf 581639)) (node (lf 1368103) (lf 864774699795087384) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1053962166686400570) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 1130514567077117972) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957257) (lf 98965106884660) (lf 7674593213570546450452) (lf 5435957257)) (node (lf 7449468967) (lf 981870486714007580) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568621101206) (lf 1035933475868033088) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2039929) (lf 1103475378200330276) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 1116998270033264704) (lf 7969930276531855818784) (lf 48930482233353)) (node (lf 3959775259) (lf 7379562415175108132908) (lf 3959775259) (lf 3959775259)) (node (lf 69825364418639) (lf 8265123247394833252438) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 138002265882694) (lf 3162395) (lf 3162395))) (node (node (lf 253979) (lf 125352782102539) (lf 253979) (lf 253979)) (node (lf 4899528773) (lf 98964502904884) (lf 4899528773) (lf 4899528773)) (node (lf 7449927751) (lf 1103464381204840456) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 7231817306008113594376) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3342697) (lf 7231871349203642138632) (lf 548883)) (node (lf 123705863938201) (lf 136348771008632) (lf 123705863938201) (lf 123705863938201)) (node (lf 119311039013001) (lf 8634112153373526245428) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584129097) (lf 1130517864806744072) (lf 7584129097) (lf 7584129097))) (node (node (lf 614411) (lf 85771235573788) (lf 747674508655378444) (lf 614411)) (node (lf 90068884478223274941366282) (lf 9150548914451132366872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206729) (lf 1117021358502264890) (lf 15101206729) (lf 15101206729)) (node (lf 132507057660081) (lf 137998776188950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 105562444922938) (lf 720658408449245206) (lf 12013707411)) (node (lf 106114751783085) (lf 8486403079600620503068) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 1008916276150272072) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884563640414) (lf 137999849930790) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805780617) (lf 125351037140999) (lf 972868784883286054) (lf 10805780617)) (node (lf 1581121) (lf 1008900882987483180) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 8634085152666482901082) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309867) (lf 1130534362850115672) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3424633) (lf 7453367386077380771848) (lf 1597587)) (node (lf 6644097059) (lf 8264916047727113371672) (lf 6644097059) (lf 6644097059)) (node (lf 14698504387) (lf 1035933474257109050) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023324234498250) (lf 1103475376589717516) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10537246853) (lf 1053928084040663068) (lf 675621312663830548) (lf 10537246853)) (node (lf 1351106279510458404) (lf 1026904286380720152) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 1008911876090396736) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 134700509741082) (lf 2056439) (lf 2056439))) (node (node (lf 86321931657363) (lf 126453166161978) (lf 7969903249436533407766) (lf 86321931657363)) (node (lf 434227) (lf 8412724189696705167388) (lf 434227) (lf 434227)) (node (lf 1117015867454570648) (lf 1026938369496236116) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3383707) (lf 1130514568553513002) (lf 3383707) (lf 3383707))) (node (node (lf 119857237680266) (lf 1035945568885194763) (lf 1071964470836248644) (lf 119857237680266)) (node (lf 13624713411) (lf 1035926877187293236) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 5534689829625983565832) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221568645) (lf 810731504870522904) (lf 8781623031379431981064) (lf 13221568645)) (node (lf 12148056227) (lf 83568521330712) (lf 12148056227) (lf 12148056227)) (node (lf 129756332376204) (lf 123151745450042) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856929895) (lf 1103469879568367636) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695883) (lf 1035922481624170540) (lf 6272613642368306118676) (lf 1695883)) (node (lf 8707709976289488486540) (lf 810733700471226396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 9150566950839874437184) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 134700912394272) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 105558753935371) (lf 882790194058133530) (lf 963853893275631750)) (node (lf 3422871575) (lf 8412526040109193527340) (lf 3422871575) (lf 3422871575)) (node (lf 745557) (lf 1035953265466703956) (lf 745557) (lf 745557)) (node (lf 3326223) (lf 1103503966308384816) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638221) (lf 1026943867054456843) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834058006599) (lf 8265042163909842763828) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 8855491124144743727206) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 6493929528659879837704) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 1026904287253135384) (lf 6051207673089068548108) (lf 1122313)) (node (lf 15503581351) (lf 8412616101106624823320) (lf 15503581351) (lf 15503581351)) (node (lf 16040730831) (lf 1026943867054456890) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 1130525562193559572) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 981883680853491723) (lf 792714902975676436) (lf 9731940489)) (node (lf 16040468655) (lf 1080949679992553500) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603593) (lf 1116998269160849472) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130777) (lf 1103489671851704356) (lf 16712130777) (lf 16712130777))) (node (node (lf 10330573015638421438472) (lf 109960223162440) (lf 6494019616045590200356) (lf 10330573015638421438472)) (node (lf 12953559213) (lf 864785694911365164) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195735) (lf 8412724221582542372950) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 138003205521478) (lf 3211553) (lf 3211553))) (node (node (lf 778271) (lf 1117019160485757030) (lf 778271) (lf 778271)) (node (lf 44535120453641) (lf 8265123228703135580212) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 1130491476527284232) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 8191047997842755108872) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 7969741112153366380552) (lf 1138821)) (node (lf 123705863905425) (lf 702645110390882328) (lf 123705863905425) (lf 123705863905425)) (node (lf 118760746287240) (lf 8855491096656953032756) (lf 118760746287240) (lf 118760746287240)) (node (lf 1621357445350457416) (lf 1103512759717183496) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1663115) (lf 900805696441352220) (lf 7453250294686092181516) (lf 1663115)) (node (lf 129204227498147) (lf 8855419023669752184856) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206673) (lf 136347898544186) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367919390896) (lf 1130517865746268182) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161207443) (lf 5637619723) (lf 6272631657866327261206) (lf 14161207443)) (node (lf 132504104607919) (lf 981870486714220572) (lf 132504104607919) (lf 132504104607919)) (node (lf 103972048137830297449857048) (lf 1026930674659786824) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17248952513) (lf 1130517866820010022) (lf 17248952513) (lf 17248952513))) (node (node (lf 7969714099905612644488) (lf 126453166162004) (lf 7453277332776530870314) (lf 7969714099905612644488)) (node (lf 12953559201) (lf 8855473077860397006892) (lf 12953559201) (lf 12953559201)) (node (lf 141302345490641) (lf 8855464095949909688410) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 5682227753418909384712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3187075) (lf 8781532959386884407304) (lf 872488965)) (node (lf 15235063971) (lf 774702707247513624) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 105561572507706) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444022773874507946) (lf 1103489670241091596) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 253969) (lf 1116978477548142603) (lf 8191029990041315360788) (lf 253969)) (node (lf 97318390292645) (lf 8855491081263790243864) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 1116998268757901376) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 1130522264061280282) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626117) (lf 128652189450298) (lf 6051252716781923729434) (lf 99516339626117)) (node (lf 12148170899) (lf 1008892086894460956) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 117656200593492) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 1130525563669954602) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1008926172627337306) (lf 972891874627551302) (lf 18143888236565)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 7181459523) (lf 8855491120846208843872) (lf 7181459523) (lf 7181459523)) (node (lf 3391803) (lf 6272559592575707807752) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 864774695634010123) (lf 6051198665889813790732) (lf 11074183301)) (node (lf 11611185285) (lf 1026904284635545624) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 136347495596090) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574799) (lf 1103473178103300116) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837190414745734) (lf 1116987274648551468) (lf 7969714097152671875092) (lf 927837190414745734)) (node (lf 3288719403) (lf 8486313007608072929308) (lf 3288719403) (lf 3288719403)) (node (lf 122610110882003) (lf 9150593972437638709312) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 1130517866417356832) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768341) (lf 1026926274868150283) (lf 972862187813519386) (lf 18143619768341)) (node (lf 16711688373) (lf 900814488306401324) (lf 16711688373) (lf 16711688373)) (node (lf 696349) (lf 125352782102612) (lf 696349) (lf 696349)) (node (lf 3211543) (lf 134703328313412) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413228684) (lf 1080987065200279648) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98530627489893313900199942) (lf 900818889976905780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 1117019159881777254) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260747) (lf 7674521149379438624776) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205138888510980100) (lf 1080947480969019403) (lf 5903651734897633214476) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 900803496814116888) (lf 11208532105) (lf 11208532105)) (node (lf 1071978771065200842) (lf 1117015860944044090) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8855513644349823500462) (lf 1130488178931875862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715081) (lf 1035926879670681652) (lf 936830091722801172) (lf 10805715081)) (node (lf 1071953480082866342) (lf 864776895999770652) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526963769431) (lf 1026930672914825288) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 1103496268921569316) (lf 2056411) (lf 2056411))) (node (node (lf 119307280507029) (lf 981894679258415176) (lf 792723699068698660) (lf 119307280507029)) (node (lf 12684992669) (lf 900814491930394668) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708973774) (lf 8486529212276024311894) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195173) (lf 138004682096710) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777233) (lf 126453166358630) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436416069) (lf 981883683269722164) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846502) (lf 1130494775062216712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 720650711867850760) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 6272631650169745866760) (lf 155653)) (node (lf 53330676293649) (lf 128652189614186) (lf 53330676293649) (lf 53330676293649)) (node (lf 5973352521) (lf 9150593965840568942644) (lf 5973352521) (lf 5973352521)) (node (lf 7584145509) (lf 1103489669972656136) (lf 7584145509) (lf 7584145509))) (node (node (lf 13490069641) (lf 1116976279800709144) (lf 7453178237092054122508) (lf 13490069641)) (node (lf 11879620745) (lf 1080947480969510936) (lf 11879620745) (lf 11879620745)) (node (lf 101553901350691461298454544) (lf 1117018059967332410) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211025) (lf 1103473178237517846) (lf 7584211025) (lf 7584211025))) (node (node (lf 7674638256168252833928) (lf 1116991672695062580) (lf 7969930269934786052116) (lf 7674638256168252833928)) (node (lf 62126769446929) (lf 8633941003393546321948) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287332425) (lf 8265105225299742343240) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 1130534359360454692) (lf 2105581) (lf 2105581))) (node (node (lf 119307280507017) (lf 1117002668079775816) (lf 972867685371658276) (lf 119307280507017)) (node (lf 532511) (lf 1116987273641623596) (lf 532511) (lf 532511)) (node (lf 1843297) (lf 9150621006130030886998) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 1130534361910591562) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3359091) (lf 7453250292487068925960) (lf 1204359)) (node (lf 1008911880453062800) (lf 9150287705672744402968) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979607107) (lf 1116991672091082804) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098538) (lf 1130485979237498892) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9887652990688889487364) (lf 963856091224653852) (lf 909804095509413900) (lf 9887652990688889487364)) (node (lf 1053936882281627786) (lf 8855446045267516456984) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353681) (lf 8412616123096857378880) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 1130491477735243802) (lf 811059) (lf 811059))) (node (node (lf 29138736029715) (lf 119856096297018) (lf 7969759134248457289750) (lf 29138736029715)) (node (lf 132504104607917) (lf 1116978477548601372) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441666201) (lf 8855491107652069310536) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195139) (lf 1130534359494672422) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 9060728916) (lf 882802288686039088) (lf 50031738707987)) (node (lf 141300197630113) (lf 1080958477025542188) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345441441) (lf 8855491117547673960538) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309873) (lf 6493884492663606050824) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 1071931485487415304) (lf 2483134469)) (node (lf 15235113123) (lf 8412526029114077249560) (lf 15235113123) (lf 15235113123)) (node (lf 13624713357) (lf 1026930672914726970) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 1130517865075179532) (lf 16175177957) (lf 16175177957))) (node (node (lf 647215) (lf 94561892663303) (lf 6272586620770541846548) (lf 647215)) (node (lf 103915460059277) (lf 6641602571436743295004) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972254741) (lf 8855401031261475225664) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 1103473178908606496) (lf 1728691) (lf 1728691))) (node (node (lf 810733704834072708) (lf 136348770959418) (lf 6272631660065350516762) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 8855473069064303984668) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 1117012562409111636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 138000521019440) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 1035947770391609434) (lf 1071978764487606342) (lf 88521223397525)) (node (lf 15369543875) (lf 8486367063997741006900) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 8855473108646722584676) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 7969660047360073564168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 83572212531224) (lf 666609715362562060) (lf 73735)) (node (lf 125906229502117) (lf 83571339903000) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989323) (lf 117656200593466) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 1103489670777962516) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957261) (lf 900818890580885556) (lf 7674584206371291693076) (lf 5435957261)) (node (lf 385067) (lf 864776894657544220) (lf 385067) (lf 385067)) (node (lf 999917878962176150) (lf 1026926276613275712) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16712130791) (lf 1130534359092019232) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346057) (lf 1080969473014235200) (lf 936836688792567840) (lf 48929945346057)) (node (lf 2039961) (lf 1053936877918699564) (lf 2039961) (lf 2039961)) (node (lf 53332690001951) (lf 1117024657037197396) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424537) (lf 1130522266879852612) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 1117018060974129252) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 1053941275965423668) (lf 1646665) (lf 1646665)) (node (lf 1099008066820014244) (lf 1130480481410842632) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 6125012661583527231496) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3178857) (lf 7969732104954111623176) (lf 286731)) (node (lf 87046201075363972919787536) (lf 131950724497520) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 119311039013061) (lf 8855464075059188760628) (lf 119311039013061) (lf 119311039013061)) (node (lf 7584145481) (lf 1103492968507588616) (lf 7584145481) (lf 7584145481))) (node (node (lf 106507) (lf 810733703893778460) (lf 738667309400621068) (lf 106507)) (node (lf 1400875) (lf 8412679151501408124952) (lf 1400875) (lf 1400875)) (node (lf 16174948559) (lf 1117019159478976570) (lf 16174948559) (lf 16174948559)) (node (lf 141303419363537) (lf 1130500273559961622) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812127763) (lf 105557411708935) (lf 6272586621870053474326) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 7896107269240841109532) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972287513) (lf 981894678385999944) (lf 48933972287513) (lf 48933972287513)) (node (lf 1941693) (lf 1103489671985922086) (lf 1941693) (lf 1941693))) (node (node (lf 10268876937) (lf 119856096297044) (lf 882796791127900198) (lf 10268876937)) (node (lf 8523309087) (lf 8265123224305089069100) (lf 8523309087) (lf 8523309087)) (node (lf 53332690018337) (lf 1117010363788755030) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 1130534362313244752) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3252619) (lf 7453277314084833198088) (lf 1335435)) (node (lf 2885984291) (lf 7379472332187444281368) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 981890277923356730) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 1130493675819008012) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10537279629) (lf 1026906486276390940) (lf 5903633724897170210836) (lf 10537279629)) (node (lf 26941055131661) (lf 8634103130781108699160) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 900825487046672448) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 1103478676064174106) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 125353654517818) (lf 936831191234428950) (lf 46732801155093)) (node (lf 16174686353) (lf 8265123215508996046876) (lf 16174686353) (lf 16174686353)) (node (lf 136903761928345) (lf 1117002667207360584) (lf 136903761928345) (lf 136903761928345)) (node (lf 3318163) (lf 1130511270018580522) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 1008923970718318603) (lf 936856480001867844) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 98961684119604) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564909216) (lf 8486529217773582450784) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424565) (lf 7969624018563054534664) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 702645114081869848) (lf 7969930263337716285448) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 810731504266543128) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906414733) (lf 109959619084346) (lf 15906414733) (lf 15906414733)) (node (lf 15906676909) (lf 1103464382010146836) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 94567328809004) (lf 7969687075554907602964) (lf 1433745)) (node (lf 6936768500368374268044) (lf 810733698726395932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775721031) (lf 8486484164185122619456) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 1130500274231050272) (lf 2007221) (lf 2007221))) (node (node (lf 84023517438318590189256710) (lf 900825487650652224) (lf 747682205236772890) (lf 84023517438318590189256710)) (node (lf 12685058197) (lf 1116978477951549468) (lf 12685058197) (lf 12685058197)) (node (lf 1126021967331803290) (lf 1080987063388209236) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244303) (lf 1130517867491098672) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 119856096591962) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543813) (lf 864790092957876276) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 9150666049822886068324) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 6051207670890045292552) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 1008889888743620632) (lf 8191020978444014092300) (lf 1122439)) (node (lf 3154436131) (lf 900803493995544600) (lf 3154436131) (lf 3154436131)) (node (lf 7449862223) (lf 1080983764853276730) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 1103496267847827476) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288604689) (lf 98961684070411) (lf 8191102047635353419796) (lf 3288604689)) (node (lf 909359) (lf 1008892084880883740) (lf 909359) (lf 909359)) (node (lf 1108007568553951382) (lf 8855491103254022799424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147481) (lf 1130496975964553252) (lf 8121147481) (lf 8121147481))) (node (node (lf 10330573015638421454868) (lf 105561572507655) (lf 8191291205416773091360) (lf 10330573015638421454868)) (node (lf 32439015923739) (lf 864785692092792876) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 8486484176279750525014) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 134704133701702) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 125353654730852) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 8043744285419708792884) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1130485978969063432) (lf 7449927719) (lf 7449927719)) (node (lf 3473749) (lf 693629114103578632) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3359083) (lf 747672309632122888) (lf 548899)) (node (lf 106113677893777) (lf 6346382606463792283672) (lf 106113677893777) (lf 106113677893777)) (node (lf 118761216090308) (lf 8855473082258443518004) (lf 118761216090308) (lf 118761216090308)) (node (lf 8121000009) (lf 1103500665089097736) (lf 8121000009) (lf 8121000009))) (node (node (lf 1155211) (lf 864776894657298439) (lf 7453232280287582666764) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 963853891597418520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174948553) (lf 128651317035066) (lf 16174948553) (lf 16174948553)) (node (lf 141303419117745) (lf 1103492969447112726) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 109960223064122) (lf 7674566193072293806102) (lf 14161191059)) (node (lf 132503030849709) (lf 8855337961075482624028) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769369) (lf 8486529204579442917448) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018097) (lf 1103492970520854566) (lf 17249018097) (lf 17249018097))) (node (node (lf 119307817394313) (lf 125351037141003) (lf 1071947978161831974) (lf 119307817394313)) (node (lf 4362477601) (lf 8486529189186280128556) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179345) (lf 8855446081551400173658) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 1130534363252768862) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3449251) (lf 7674728314962298044424) (lf 1597603)) (node (lf 11208532131) (lf 8412490000317058220056) (lf 11208532131) (lf 11208532131)) (node (lf 15772246211) (lf 1053947873035026490) (lf 15772246211) (lf 15772246211)) (node (lf 9224444023324234498218) (lf 1130496974353940492) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 11610988677) (lf 1080949681536499740) (lf 7453160227091591118868) (lf 11610988677)) (node (lf 1351106279510458380) (lf 8855473066865280729112) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 1026926274868314176) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 137999044624410) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626131) (lf 128649974464519) (lf 8191291199919214952470) (lf 99516339626131)) (node (lf 3959857203) (lf 8486511165991677591580) (lf 3959857203) (lf 3959857203)) (node (lf 1117012018962432152) (lf 1035945568885194836) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3178761) (lf 1130517867088445482) (lf 3178761) (lf 3178761))) (node (node (lf 981870491076804746) (lf 1080981567373705302) (lf 7674755369545411149892) (lf 981870491076804746)) (node (lf 14161584323) (lf 1053941275965210676) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 1026943868799320160) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 5682263782215928414216) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 810731505138958360) (lf 5534689831825006821388) (lf 10000375941)) (node (lf 15369281699) (lf 963853888912834584) (lf 15369281699) (lf 15369281699)) (node (lf 129755929673868) (lf 125351037141050) (lf 129755929673868) (lf 129755929673868)) (node (lf 69826572574827) (lf 1130491477332590612) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433735) (lf 1053936880133685292) (lf 720657308937617428) (lf 1433735)) (node (lf 8707709974640019669132) (lf 8043591149838238384156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 981890280339488832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 137999447277600) (lf 8121147479) (lf 8121147479))) (node (node (lf 117657945956486) (lf 105562445086784) (lf 7674728324857902694426) (lf 117657945956486)) (node (lf 319511) (lf 9150395803058917769260) (lf 319511) (lf 319511)) (node (lf 745501) (lf 1053967664244621396) (lf 745501) (lf 745501)) (node (lf 3195157) (lf 1130525564072607792) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 1026943869671735392) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 8486403092794760036404) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778806309) (lf 9150639029324633423974) (lf 6778806309) (lf 6778806309)) (node (lf 3162443) (lf 7231799291609604079624) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133852274697) (lf 1035911486239457304) (lf 6272568601973985820684) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 8486403077401597247512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 1035951066443415610) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 1103512760522489876) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 1026919677798285323) (lf 7674638249566820237332) (lf 10805715085)) (node (lf 11745452199) (lf 1116978477548388380) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882133) (lf 963880277192114248) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018073) (lf 134701180829732) (lf 17249018073) (lf 17249018073))) (node (node (lf 88520954929301) (lf 109960491597896) (lf 765702101304426532) (lf 88520954929301)) (node (lf 12953559197) (lf 900814489111822380) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 8855446079352376918102) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 134705073340486) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 1117019160754192486) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 8634058110177997701172) (lf 5973286983) (lf 5973286983)) (node (lf 131407143526567) (lf 1103472077786349576) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408215) (lf 6125039683181291503624) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 8191102041038283653128) (lf 1204357)) (node (lf 123708011454617) (lf 8264843990133075312664) (lf 123708011454617) (lf 123708011454617)) (node (lf 118761216090248) (lf 9150639001836842729524) (lf 118761216090248) (lf 118761216090248)) (node (lf 1621361844068073544) (lf 1130534357481406472) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 1155085) (lf 900805696709787676) (lf 7969759128750899150860) (lf 1155085)) (node (lf 129204361715875) (lf 9150566928849641881624) (lf 129204361715875) (lf 129204361715875)) (node (lf 16174948497) (lf 900825484228100160) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107209818288) (lf 1103500666028621846) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013756563) (lf 9328820282) (lf 6493992586751244533782) (lf 12013756563)) (node (lf 12953460909) (lf 1008892084881096732) (lf 12953460909) (lf 12953460909)) (node (lf 123709622509769) (lf 8634112164368642523208) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 1103500667102363686) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 131950724382804) (lf 7969786166841337839658) (lf 1269787)) (node (lf 106115557105825) (lf 9150620983040286703660) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025113761) (lf 1026940570264436826) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 5903588682303826657288) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 909801896486158344) (lf 1409359877)) (node (lf 11476983971) (lf 810731499703140376) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 109956800512058) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 134699570216972) (lf 16175177963) (lf 16175177963))) (node (node (lf 385041) (lf 1116978478823964700) (lf 8781325800401094754324) (lf 385041)) (node (lf 103915728511147) (lf 9150638986443679940632) (lf 103915728511147) (lf 103915728511147)) (node (lf 5704933445) (lf 105561572671552) (lf 5704933445) (lf 5704933445)) (node (lf 2056403) (lf 1130525562596212762) (lf 2056403) (lf 2056403))) (node (node (lf 6641530511650192507012) (lf 131948912001031) (lf 6272613645666841002010) (lf 6641530511650192507012)) (node (lf 98968060313746) (lf 8486529180390187106332) (lf 98968060313746) (lf 98968060313746)) (node (lf 6376087579) (lf 1008926169741606996) (lf 6376087579) (lf 6376087579)) (node (lf 3293449) (lf 1103512761998884906) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 1026940568519524363) (lf 999913472794427462) (lf 18143888236557)) (node (lf 55531042054213) (lf 864790090139303988) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459491) (lf 1053965466563592288) (lf 7181459491) (lf 7181459491)) (node (lf 3440955) (lf 7231790284410349322248) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 864774700667502616) (lf 6124985642184786214924) (lf 13221666949)) (node (lf 15369347237) (lf 1035911484024504344) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 8456405050) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 1130494775867523092) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 1116987273641295883) (lf 8191075026037589147668) (lf 1187857)) (node (lf 3288719399) (lf 8633886960198017777692) (lf 3288719399) (lf 3288719399)) (node (lf 135804653084887) (lf 1008911878103760960) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040503) (lf 1103500666699710496) (lf 1040503) (lf 1040503))) (node (node (lf 13745439023113) (lf 1026926277485690944) (lf 8191102054232423186464) (lf 13745439023113)) (node (lf 1482905) (lf 94563637608492) (lf 1482905) (lf 1482905)) (node (lf 1826911) (lf 1080990361923141716) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 138001863196740) (lf 3227927) (lf 3227927))) (node (node (lf 846763051944411276) (lf 1117015861950873696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 981883680853753908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260036) (lf 9150666053121420951658) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293515) (lf 7969669054559328321544) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205143286557491204) (lf 1080947482781679640) (lf 6051225687487578062860) (lf 9740205143286557491204)) (node (lf 1450151) (lf 963853888913047576) (lf 1450151) (lf 1450151)) (node (lf 1712209) (lf 123153758814266) (lf 1712209) (lf 1712209)) (node (lf 1080995317913600174) (lf 1103469879702585366) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14026940553) (lf 1053941277911760948) (lf 972858889278636052) (lf 14026940553)) (node (lf 1450033) (lf 8043645193033766928412) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 1035937872303784008) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105595) (lf 1130517866685792292) (lf 2105595) (lf 2105595))) (node (node (lf 88520954929289) (lf 1008916276754251848) (lf 7969786163542802956324) (lf 88520954929289)) (node (lf 864795044384964764) (lf 963864884029325356) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123160269373654) (lf 8855464093750886432854) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227941) (lf 1103496271471706186) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293661) (lf 1080992562758418538) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 8412724202890844700724) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857387704486) (lf 1103475376321282056) (lf 130857387704486) (lf 130857387704486)) (node (lf 3318163) (lf 7453205256490795139080) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 6493992579054663139336) (lf 286725)) (node (lf 87045020344130017658339344) (lf 1117024658043895920) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933703852041) (lf 1008905281033994292) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121016421) (lf 1130511267736879112) (lf 8121016421) (lf 8121016421))) (node (node (lf 13490135177) (lf 83571944439832) (lf 6272613637970259607564) (lf 13490135177)) (node (lf 1351817) (lf 1116976278525345816) (lf 1351817) (lf 1351817)) (node (lf 12396716473473078722576) (lf 125352782102586) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584210993) (lf 1130494776001740822) (lf 7584210993) (lf 7584210993))) (node (node (lf 1204243) (lf 1116991671687872523) (lf 8191327227616722354196) (lf 1204243)) (node (lf 11215908654132681342992) (lf 9150449837458353291292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 9150548940839411433544) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105533) (lf 1130496976098770982) (lf 2105533) (lf 2105533))) (node (node (lf 14563877015) (lf 109960223506504) (lf 999889283538534436) (lf 14563877015)) (node (lf 1040449) (lf 94566456393772) (lf 1040449) (lf 1040449)) (node (lf 6510338129) (lf 1035945570495938646) (lf 6510338129) (lf 6510338129)) (node (lf 3309863) (lf 1103500669920936016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3391859) (lf 8191120055436793167880) (lf 1335431)) (node (lf 1008911880453030032) (lf 702645113209454616) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12175256455500754599946) (lf 900825483422728250) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1630363545428901930) (lf 1130488178260787212) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9887652997286160605194) (lf 963856091493089308) (lf 972854491232124940) (lf 9887652997286160605194)) (node (lf 1053937981793255562) (lf 9150593950447406153752) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8855446076609906933904) (lf 8486403099391829803072) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 679987) (lf 1130493676758532122) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 123154362794042) (lf 882787995034877974) (lf 46732801122323)) (node (lf 132503030833297) (lf 85770363371548) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930377) (lf 1053952272424058952) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 1103478677137915946) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 8456405003) (lf 7674728336952530599984) (lf 85231410240267290920763402)) (node (lf 1153027620096835744) (lf 1116987274044571692) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 141302345375905) (lf 1053962168028708954) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326257) (lf 630578719320277000) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 7674755336560062316552) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 8486313005409049673752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906513093) (lf 1035937872303685690) (lf 15906513093) (lf 15906513093)) (node (lf 1974509) (lf 1103500665357533196) (lf 1974509) (lf 1974509))) (node (node (lf 81605370723245044590002182) (lf 94561892663307) (lf 6493947549655459119124) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 774704901707366428) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704818709) (lf 963875881829974080) (lf 5704818709) (lf 5704818709)) (node (lf 9224480056518695862450) (lf 1130494776672829472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810733705035423876) (lf 9060728890) (lf 6493992588950267789338) (lf 810733705035423876)) (node (lf 169328347742228) (lf 1035913684658733084) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 119855223881812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 1103492971191943216) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 1080983766665396314) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369576645) (lf 8633941016587685855284) (lf 15369576645) (lf 15369576645)) (node (lf 15772475619) (lf 9150621013826612281444) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 8191020976244990836744) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 963853892201398296) (lf 7453151215494289850380) (lf 188423)) (node (lf 125906229436549) (lf 8412580072309605793816) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 1008926169741606970) (lf 7449731147) (lf 7449731147)) (node (lf 110621361574202983892762670) (lf 134700107087892) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214731785) (lf 900818886352863243) (lf 6272640663966070390804) (lf 2214731785)) (node (lf 7449468971) (lf 900805692213379100) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 8855473088855513284672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 1103473179177041956) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619751945) (lf 1116998269764829248) (lf 972865486348402720) (lf 18143619751945)) (node (lf 136352328220824) (lf 1116987273641410604) (lf 136352328220824) (lf 136352328220824)) (node (lf 69825364451415) (lf 131949851967572) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490073) (lf 1130525565414785092) (lf 3490073) (lf 3490073))) (node (node (lf 6375612447) (lf 1117018059967332363) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 1080962874132299828) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1103463281693196296) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 6272586614173472079880) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3228009) (lf 8191093033839028895752) (lf 548875)) (node (lf 88521223381137) (lf 136348502573176) (lf 88521223381137) (lf 88521223381137)) (node (lf 114912455598217) (lf 9150611980239078457396) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121016393) (lf 1130514566271811592) (lf 8121016393) (lf 8121016393))) (node (node (lf 221195) (lf 810733704162213916) (lf 7969732107153134878732) (lf 221195)) (node (lf 58827831877675) (lf 8486466127796380549144) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573321) (lf 126452293746746) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363505) (lf 1103489670912180246) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 105562176487482) (lf 693636810684973078) (lf 10134659219)) (node (lf 11216124835161333661712) (lf 8043681221830785957916) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426865689) (lf 8486511190180933402696) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058959936815292) (lf 1130511269750145062) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 119307280490633) (lf 123154362794068) (lf 909818389160575014) (lf 119307280490633)) (node (lf 1040431) (lf 8855419034664868462636) (lf 1040431) (lf 1040431)) (node (lf 53332689952801) (lf 8412724223781565628506) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 1103503968992739416) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3375481) (lf 7969786148149640167432) (lf 1597579)) (node (lf 2886000675) (lf 774702704428941336) (lf 2886000675) (lf 2886000675)) (node (lf 14698537163) (lf 1008911876090232890) (lf 14698537163) (lf 14698537163)) (node (lf 131407411765419) (lf 1103473177566429196) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11611021453) (lf 1035913685262712860) (lf 6051207677487115059220) (lf 11611021453)) (node (lf 24741897609229) (lf 8855464059666025971736) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 963875879145603136) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 1130500273828397082) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 126452897726522) (lf 972859988790263830) (lf 46732801187861)) (node (lf 132504104607889) (lf 8855419025868775440412) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867454570696) (lf 981902372551442516) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3350935) (lf 134701583482922) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 1008923973604081750) (lf 972885277557702724) (lf 120407060603027)) (node (lf 5033746499) (lf 1008905279020417076) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 8634103170363527299168) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473717) (lf 8190984947447971807240) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000343173) (lf 774702701744422923) (lf 8191291192222633558024) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 864774695634288664) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129756332376260) (lf 117653516222522) (lf 129756332376260) (lf 129756332376260)) (node (lf 1941677) (lf 1130485979774369812) (lf 1941677) (lf 1941677))) (node (node (lf 1695889) (lf 963864887586111532) (lf 8781343814799604269076) (lf 1695889)) (node (lf 8707709976289488486564) (lf 7084360458003596869660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232775720983) (lf 8634058116775067467840) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 1103489671583268896) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 900825487919087680) (lf 6494019610548032061466) (lf 118207768879251)) (node (lf 12148056213) (lf 7379508371979579588652) (lf 12148056213) (lf 12148056213)) (node (lf 1126020317460381850) (lf 1117015860944044116) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260687) (lf 1103500667773452336) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 1026943867054456839) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026930679425286276) (lf 900818887158333492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772442787) (lf 1080989263351119972) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 6124994647185017716744) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 1026904286984699928) (lf 8781316788803793485836) (lf 1237127)) (node (lf 10847144907794593103878) (lf 7896107267041817853976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448523) (lf 1117012562409111610) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058063) (lf 1130517865612050452) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436088337) (lf 98965375320116) (lf 6494019607249497178132) (lf 5436088337)) (node (lf 11879702699) (lf 1026906483658801180) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1053947874377547840) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 1103478676735262756) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10330573011789929414664) (lf 105562176995392) (lf 6272640672762163413028) (lf 10330573011789929414664)) (node (lf 1414162721943142426) (lf 8265006130714777223212) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424664121374) (lf 9150566962934502342742) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 138002668585030) (lf 3277083) (lf 3277083))) (node (node (lf 253975) (lf 1053968765970890854) (lf 253975) (lf 253975)) (node (lf 48933703852103) (lf 8855401024664405458996) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 1130488177992351752) (lf 6912794663) (lf 6912794663)) (node (lf 3490133) (lf 7453178234893030866952) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 7453232278088559411208) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 702645108646051864) (lf 123705863938193) (lf 123705863938193)) (node (lf 972891882211803272) (lf 9150620987438333214772) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121098313) (lf 1130522262853320712) (lf 8121098313) (lf 8121098313))) (node (node (lf 1269899) (lf 864776894657298443) (lf 6494019602851450667020) (lf 1269899)) (node (lf 96218878664867) (lf 8265123213309972791320) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027399313) (lf 1117024657037197370) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731837136) (lf 1130514567211335702) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10403111059) (lf 109960491499578) (lf 7969714098252183502870) (lf 10403111059)) (node (lf 12953460911) (lf 9150485866255372320796) (lf 12953460911) (lf 12953460911)) (node (lf 66526426767385) (lf 8855464086054305038408) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018081) (lf 1130514568285077542) (lf 17249018081) (lf 17249018081))) (node (node (lf 14563942553) (lf 125353654517844) (lf 8191327237512327004198) (lf 14563942553)) (node (lf 175926222913568) (lf 9150611975841031946284) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490649) (lf 9150593986731289870426) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 5460866824533992112136) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7969876220142187741192) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 8855211858086892765208) (lf 11476967587) (lf 11476967587)) (node (lf 15772377291) (lf 1080969471201902650) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 1103478675124649996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611119757) (lf 1080949681804935196) (lf 7674521155976508391444) (lf 11611119757)) (node (lf 1351104630041640972) (lf 9150620972045170425880) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981902380672499858) (lf 1035933474257272896) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023635) (lf 1130514567479771162) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657349) (lf 128651921014842) (lf 8191327228716233981974) (lf 86321931657349)) (node (lf 483379) (lf 8855446047466539712540) (lf 483379) (lf 483379)) (node (lf 9150593986187843141784) (lf 1080981565829988436) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3211529) (lf 1103500667370799146) (lf 3211529) (lf 3211529))) (node (node (lf 119857170497674) (lf 1117010364392734806) (lf 8191291225207982391364) (lf 119857170497674)) (node (lf 15235326147) (lf 1080962874132086836) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 8855473106447699329120) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 5903624711100845686792) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 83566776221707) (lf 5682263784414951669772) (lf 11074117765)) (node (lf 125905692565667) (lf 981868287690752024) (lf 125905692565667) (lf 125905692565667)) (node (lf 129756332327052) (lf 126450682986554) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856929871) (lf 1103472078591655956) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695879) (lf 1080958476085461003) (lf 7453205263087864905748) (lf 1695879)) (node (lf 8707709976289488437388) (lf 8264952078723155656732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 8412724209487914467392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991351) (lf 1130514567882424352) (lf 991351) (lf 991351))) (node (node (lf 117657878806662) (lf 963875882433953856) (lf 909811792090808346) (lf 117657878806662)) (node (lf 1396180759026647062) (lf 810742499382820908) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 794709) (lf 1080989262411497556) (lf 794709) (lf 794709)) (node (lf 3227925) (lf 1103512762401538096) (lf 3227925) (lf 3227925))) (node (node (lf 720662262378037388) (lf 1035951068658057312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687883331) (lf 8633977045384704884788) (lf 56630687883331) (lf 56630687883331)) (node (lf 6778560549) (lf 9150666050922397696102) (lf 6778560549) (lf 6778560549)) (node (lf 3195211) (lf 675614715594063880) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 1053925885017407512) (lf 6493929530858903093260) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 8855337958876459368472) (lf 11879637157) (lf 11879637157)) (node (lf 16040714443) (lf 1053965465221333050) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913796814) (lf 1130534358286712852) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11879456909) (lf 1026919680415924276) (lf 882786895523250196) (lf 11879456909)) (node (lf 16040452267) (lf 85770363158556) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 981894675970031688) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284696) (lf 137999715713060) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84122774184073) (lf 963880280480464968) (lf 7453250307880231714852) (lf 84122774184073)) (node (lf 12685058221) (lf 8486403088396713525292) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 9150593984532266614870) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277089) (lf 138003608223814) (lf 3277089) (lf 3277089))) (node (node (lf 35736342732825) (lf 126452897923174) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964745) (lf 8855419039062914973748) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 1130493675550572552) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 6493974564656153624584) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 8781397851398063046664) (lf 1335429)) (node (lf 864779649611399312) (lf 8412417942723020161048) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 972891882211803272) (lf 1053941277307781172) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1925227) (lf 1103463281961631756) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 85770967351324) (lf 792710504929165324) (lf 24740957921293)) (node (lf 783720904639398026) (lf 981868290106933272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353737) (lf 7896107289032050409536) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731607728) (lf 1130525562327777302) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14161240211) (lf 117657073008698) (lf 747680006213517334) (lf 14161240211)) (node (lf 11879686289) (lf 1026906483659014172) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930391) (lf 8855473093253559795784) (lf 136904298930391) (lf 136904298930391)) (node (lf 1157561459784024256) (lf 1130522264866586662) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 50029725442067) (lf 136348502523988) (lf 882798990151155754) (lf 50029725442067)) (node (lf 12953460897) (lf 1035922480751755308) (lf 12953460897) (lf 12953460897)) (node (lf 141302345490593) (lf 8634112174264247173210) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211569) (lf 6051162634893771505672) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 936823494653034504) (lf 2483101701)) (node (lf 12013854883) (lf 7084360455804573614104) (lf 12013854883) (lf 12013854883)) (node (lf 14027415749) (lf 963880277192015930) (lf 14027415749) (lf 14027415749)) (node (lf 15906726117) (lf 137998105100300) (lf 15906726117) (lf 15906726117))) (node (node (lf 647185) (lf 85770362912779) (lf 5903651739295679725588) (lf 647185)) (node (lf 97318390292621) (lf 1053925884144992280) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933397) (lf 8043744292016778559552) (lf 5704933397) (lf 5704933397)) (node (lf 2056371) (lf 1130534358689366042) (lf 2056371) (lf 2056371))) (node (node (lf 702645114753925252) (lf 131948912001035) (lf 6493974574551758274586) (lf 702645114753925252)) (node (lf 1482805) (lf 8855464061865049227292) (lf 1482805) (lf 1482805)) (node (lf 6107521051) (lf 1026940568519524436) (lf 6107521051) (lf 6107521051)) (node (lf 3326217) (lf 1130534359763107882) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 1026940571136852058) (lf 1071971067906097222) (lf 15944730714125)) (node (lf 11953868501719538221060) (lf 8043645206227906461748) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023779) (lf 9150666047623862812768) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 666607516339306504) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 900803497418096664) (lf 6272559594774731063308) (lf 13221798021)) (node (lf 12148056197) (lf 1053925882802421784) (lf 12148056197) (lf 12148056197)) (node (lf 6376005711) (lf 981902372551442490) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 1130496974890811412) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1140957193) (lf 98959939239947) (lf 8781370836397368541204) (lf 1140957193)) (node (lf 401455) (lf 8855247889082935050268) (lf 401455) (lf 401455)) (node (lf 122610110881943) (lf 8486529200181396406336) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 1130522264463933472) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346069) (lf 1035933476472012864) (lf 882793492593016864) (lf 48929945346069)) (node (lf 2039989) (lf 981879282807029804) (lf 2039989) (lf 2039989)) (node (lf 53332690034775) (lf 1117019159478976596) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 1103496271069052996) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413179532) (lf 123154363039840) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 98531217821732469624815622) (lf 1008905279020630068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099008066820260004) (lf 1117021358905032810) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342667) (lf 8191029983444245594120) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205143287027277830) (lf 1116976278524854279) (lf 6272586616372495335436) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 1008889885857841176) (lf 11879637129) (lf 11879637129)) (node (lf 12396644407632502259728) (lf 1035953265466703930) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1080995317645164718) (lf 1130491477466808342) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879587985) (lf 1053941278180196404) (lf 999880487445512212) (lf 11879587985)) (node (lf 35737416605713) (lf 8265006121918684200988) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426882121) (lf 1080973869248577608) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056429) (lf 1103500666968145956) (lf 2056429) (lf 2056429))) (node (node (lf 10805780631) (lf 1035937874786959432) (lf 882795691616272420) (lf 10805780631)) (node (lf 532539) (lf 981879282807242796) (lf 532539) (lf 532539)) (node (lf 123160269373646) (lf 9150611998930776129622) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162407) (lf 1130517869235929162) (lf 3162407) (lf 3162407))) (node (node (lf 35736342700049) (lf 1117021358502264843) (lf 35736342700049) (lf 35736342700049)) (node (lf 5973286981) (lf 8486511179185817124916) (lf 5973286981) (lf 5973286981)) (node (lf 135255434215590) (lf 1130496974085505032) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342687) (lf 7674566185375712411656) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p36781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa921b4c2a90df20da419b838b06fe28145018cef1b963aac1528031047a3aa41aa836102a239ea6e5c6f9140a0aa49908359183e372c728c2a5006248ca6e5c6ad0d761bfc37c8dcb1dd90da61b482a90e021bf437c838b06fe33bc992828306b20d8475783a7183e2afc1568e27246e358e728812d1ac54c9635686bb0dfe1be47538359183e372e12585df1b950da61b486f907160dfc67793210df20d8455f8359183e491404b86ad0df61aec37f81b702224c8c2ef8dcb04964c147615323851a0e7c9388e2d1c720abc77853218492025c38086fb0dfa1be4141836306b20d841d38ddf183e2afc0d9834104321ecc6de87c51072477298fc6071b954c7614482871d5e0aac753531b812e1bec08881cb036948de07a92369cab05840ae8e5524e2388298cceab0c423ada8f2d1e51bdd4c5e350867ca62b1aec35986f9262717fc340531188e6036a987c3af002d4c362348f12a61703cc9605309822248ca983d307261238840dd8e26a613070c0de8e50a60f395475281bf1c514c1672c815b1d054bee0378150a4c3031c930878c9c5b4bec7168e34a6070e4c1865301a5ba00ec05152ff905a1e0a97ec0e901c6379297dc2b1055a3bb297cc7750e7320b439c52e580d24b9297bc6211e2d4bd62358f12a5e71bec26584d30b063c82978c0f1018d1ee642187b8a5df04042d18226a5db0ecc22b52eb811a0ac405252e981da03a46f952e78f1a4a4c1844e2d855638b20c4c04f03114b9601e8076a5c73c5c2f98f6aa5c34a5405252df907a1d0a920d24106114b767b784431c7d4b6e2f68ea8a5b31bec07680f11d8e478478d52d78cb2194c6d352d581f24b4e02b80b8a5a30244034822f254e0a4c3c092cf907a1e32966c069254d4b2e32a8da2a59307840de92c7818e028c962c74910761d02961c0e305620c22960c095009a02e2565cacb15b6092c59e52bf8df2323c32a8c88a57b01bc38092bb011205f40bb81d8a5771c0495cc04d009e0772391c03b0e5a01ec1378735002a1c8c3e483dca50f119c2358f6a8e5f1f4c063872f0ea51cb63bf87870e461cb439a87d1250d4ade3a680c6a56b4a0417086fb25063aac7988f351bfe11ac3448da11916068c394c0c70e921d3439187290e6a1f34943d28700f54ace06383dd0e9a4ac641687cca55f0b0c15152ad8f0e1ff43e852ab80d201ac78952a984de08a415352a7845e09ba952c471253201a437d84431e924a8e2c184cb1e8a4a862f983af07c54a7e1d784d307c54a7601882a6a53749c4766529988d63d12922c09724890c2e18584611c254a5e0508307252b1d0c949c83d0f3d4a4604d846f01b54a3e416875c99db1be46788ced0cba339a946c6ff0dfa1a62945c75d105a1d32185c2e12502384c06386890ea20c2c3d2c72d0f494a262f58660a50f00241ee52858c423a5a941c08f01223aaa940c0f101d2384a91bc095039e48da93fc83b0eb149f6033803f01ce058493dc077018e48f691e8734a4f31a1c1865277903e1dba93ac6f9047a0a9a939c4e302a5494e929877ea4e3071c92d526f90761dfa936c83d0ed949ae16b9269846e0a9a8f6c6fb088a110c7bd8f691f1a01ac22e83ab07ce49947ca84750afe160c2c284cb23d9499e41d87c8a4cb117403581ed018e1d243a687230e521f843e6847f0abe0f6a931c76d24c320f43a5525f8ede207c3ed525d818e48f43b8525b8df6496604b81b2a47348e40de80951c95495e0878150a4ab1d7c40f8784a4a720ec39a4755907a1d52928c4e302a9493e7c684431c95481604d9204a49b1cb43c3524b843216ba40bc83f102d49263c380c70e5a1d42922c6fb2489491e04b9245822e06da921c3072483031c91fc79d247b20ec3a4523b81e20c1c3ce87230e92031c22e8f7aa47306e40dd81bd1cee392c91bc055017148d62348f7aa4671bec918c097036d487e2f78f7a9083124c34b4241a43e1ee211fc23f04821b1a399c733108148be0568456a45b0cd4915c6ef068648a641887ab907e1eaa399c733105e1bba913c3790e1d135636f83d509a9489636487150ded488e36886ee8f6b210c3da52219082487e42187a8a43b0ccc1a14767810e1072398c7310ecd486e36486f68fe708642d847ad90861fca197c8350f590c6e197831b01b54866056821703b5485e0a584d6a42b1aec35791d6a4270bd415052118c8210dc22742c1846e0b0414f516ba422459c1f8916aa42310141fa9164a41f483c82683f12081483e20283f5207d0006003800105ba09bc184877f241b20ec3ce520b86e61c3a904c0cf0441062603680fb03120222903c81f0ebd08ee06980d7006d08e611c823b0d8d481623a843ca407065c29c520180da04040ca91ff882602228fec6970d420bcc23c80daa3f7116c24151f981f601b40ca8411011147de29d91e123c947d62ce91f388e2129a8f8c6f9192947be07f8330a3db0f6c23f91eb8f9247a641d87e089d713ac35b84e4a3cf169c387459b8b361c3a8f2ce0f0a8238628f1c6cd04c217928f0c59d08e215fa8efc06d01fa103c04451dd8dae145437751db86f61c3a8ecc6bd0d62475e1ba870ea3ab08f414f4807907e201a8e9c115023e07628e8c48f0942036a8e7c8431081473636a85030ddd472e8e58d4d09ea35d28e5c4fb0a0e34da8e4c6d70ddd471e11e82f504e9) (ReplayFast.packedGroup 6 0x11a42a0808f0df61bfc37c8ef9013611dc21e803507520ecc22b93af01ea499406d82f71e693be603286f91e663dfc04c8c8105ee03ac77c53ad88d2023c03286f9275a11f423993b11d924e8c073803b25920b6416f93a10cf94ec623986bb0d661be404c8c8105ee4c4a9d6c4690a82023c37d86ff0df24eb404d8477087a00d41d483b308ae02749d7926527460bdc1535265811e03ac1f99264a75f1be416c82df01b60a9c07b8f28a75b019437c8ed71e663dfc073809919020bdc77cc2a707e63c5c11b82e91df24e56063803f27294eae37c867d1e8a1a447b753a99f2a134c75153a78d7a1acc27686fb1d123cec79f84d30e2235c29d2ce4908863e229d1cf3b1c6a3cd42a084431e654e8679486911e694e7e751810d06d606b29cecf7b1daa4a1c23081bd25b948e6772923906d60aa40d6801105214e6e3a980c6a7333a7c2a08e9697434a0c37d939918e206b40868ba0a7334ccc1b58e891e761c442698570a72f031c9cac74910761cd403d53939d9206ec72f539187e6057403c538f82ba05329c6c06502c205329c5c36926323afa9c4ce411c9615049c3c62108594e1637d87110a822cc29a3c2e5268d4e0e02083ed00f54e0621e8f32a6ff20ec9bec7e109014dee0de8ae6a6f30b941b58013002a06b42128294a6ef134c3888c64a6eb0fe4394c0650e5133be2aa81a68cb714fc63546578df2195c32d8ceea50f4a1c7bd84631f094dce3a480c6a6e30e541b58b58a6df4a0c755936d845e49229b5c4691d694da60638395247f48fc186536787e612129b2c36b18cd4d8e19082a2a6c30bb41748f24a6bf1bec79987110a82368a924d24904dd4d762358ed4904f20fc41386a8a6b71bec9acc37f070e31c29abc6fb26ab33541c58c2ca69b01949a653538e721e829a8c06500fd4d3e26585850af94d3601f8076a697179c34053499e7e4c9478249ad8d661bf435e8091011a024c7648e351e663cc422184d309da16bc79a858f13594c6e01d803d1c624c6c72e534785da3cfa9a2c39506194d0e1fc83dca6830fe41ed533f8b1e121291ac46d24694cf623280c6a6770d5474653398ea20a443c9c7fd0f2549a637c8ef11e520264934533785e61a02999d3331d7d4c9611b9324a66b01bc26f8152a6670dac79f533185de3c1a997c7c10fa50afe04a86f9057e0a8a962d2c5018d4cb63a580c6a4c70dac0639263034d4ca61798696a64f0dac79447c3813232021cbc7c3072d4c9637c809905760a92991d2f9040d4c861c58dd8a63f1aec35985fea5a7019406f92d29cb300ec01e8e591c420b1c73152d3814201e4968c7390e8949761b58290a47b02441484937926e031a5dacbb507022f1a906c2ef054d320637c8c808f7720fc3dd41b38e02025c37d81b3246604440ef809d248a395472781671cfd47c63f387478f821d1a163c09501ee0b1c9694d63843a16c23e1c8330f85320611e82f5054d2e8674f87111d452afe1f98a05818e48f403c4a03a4ba082a49bc81f0e9d24d6348867c906720d441948d58ea2031a3f5c83f0fd51e2e19a834286d30da449a878b11aa1c0437d86bb0d661bf437f86f9126e280c5d083a706c60d640db927100620b4c16b82a704f2097417b85fb140a2afc60f833526412afe1c58a058df2324c640860719111e2e3c5893787264c8c502478b86d2280c49a8eaf05be1c0437f89371d564a0c96882cf1d520a1c1178def052603a43c5920d060d24de37e8701126a2e841d3836106b224dc06a86f905ea0bdc75491f10716307c55f83551cf605440878d6297431be45d051f19d7e3abc37d86fd0dfe1be48f887111d7a478475c869d24eb1a246484937926a0da493a89371d5149d646a927525a31c0437f932914052e869918c3494071be49938b64926f0da449a88d5264a0d8c1b0893691ab1c0437f86f90132025416988d4926f24dc49a8eaf05be0da438086ff0df20e2c1aa8ba11406377c73d815100620a9c75582cf25a2097498f4937926a3abc16f83690e021bfc37c8b65126e324c1aa8e7b02a200c41538eab059e4b4412e860719014c9637c9323264a47c252fca5f18694cae1aa8e7aa65309e4167493586d224d437c9323063a4c9e1c58ba0a6471be41bf8a5f871633ba49ac6f916ca0c8437c8c910d5a1aec35986ff04fa0a0c2ef8c810c0a17fc6444369926a0da48f886ad0d761bfc37c82830bbe32041c38c3506c60cac6498611192124d61b491f10df224d452f9323264b0e1c61a53238552372c79492451d1a1c0437e83a726460d5413c8f0a94bf0aa46e586f912761c0437d86fd140a30d41b1835906c20e9c6498bb514be0ccc0d99271043238b463b824923ba3bb69148340940b0e1c8f849359d5e0da437c893b23e20aa438086fb0dfa3bb406680d9126a3a9c15582b11d56389c15282f7003e3afc05c87111d7a15fc5028c91060230d410c83a6940b1bf437f84990d3924d61b48eaf1dda1be449d82a904f20a1c6f780e9140a3aa406c8eaf05be1be449c893523e23aac17d822f052a1e3c3c6882d107a1e0c3cf92a7070e179c98ec30d0d0619da776c2df0df20da449c893b126a47c415482a31d560aac98e8ea71bde09e40748ea9045e0a543c7878d105a20f43c1879f254e0e1c2f385ed061a3afc34186789ca30cd41a04dcb812e1be47284a05846e)) (q (ReplayFast.packedGroup 6 0x118402092dd25c24fea9d2c46b08ba3da4927938300824b440524af981361bec37c8475087a0ecc2bf819d0e021bf47988f2d08d611741f68f3f1e6a110c9e691e1092638d40ed82f31d920e9c0de8f29072a2be2787c6fb08ea160c265809b0df210f41d983a9005200d403293a519024ebc153936105de031c3a4874d107620b439a87cd27063c3c9fe8f129e1f01941ed83e307da17cc78753a58df611d42bf858501361be421e83b3075201947988f2d274a0fb43e487cd107620b43f0874d08fe031c79a82d9279a4d1a7b3c1a31ece4a1c9e382ed03d6068c0478065018e1d3441687cd27ee1f0c7998f310f860ebca0093a580ca1bec2c1857f09960f6c1fb83f3274950063e184711e6a17ac9e153f7a78e068c9ea93f727ff14fc7b553fd81321d2441d879d0e6a1be47a293fb05520a9401882371dee0d549a68e9302b205429fdc2ed0df60c1c18483950d124fe676a91e11edd4fde04c82ed011e07ac03280c70e9a20b43c187cd0e9220ec39a86f927ea3c5c971826f045200540038355054e0f8c03b8e9701aa132c9f053f5811e0194063874d105a1f3437d83af27de4fc406c85830afe132c1ed83f707e64fce78f85951e354fc604c874b107a1c943a4883b0ef21cd404780650df20a8c15382a9003e00c411482371dd200fc00b8077049a042c0ac833f028639729f7c3af01320194063874d105a1f3437d86f90be60f8c265858301b20a9c9f6c22924914fae032878ea7ab0bb404781eb00ca031c3a6882d0f9a3ccc7838f3100ca1bec1d785f307c64f0c2658f3508e2160a9e3c1a31ece3e149438f3f013232049b081eb011e019406387490e9a20ec41687350f9a3dec957c6fb075e4abc1fb83f31f263e349d0c4710b2a15fa957c09900ca1bec37c83db00f6132c01d803f0b06392c78280d9255d4d263a4883b0e6a3cfc04c8c811e4a1be49a482ef269a0a9c0ac802700620d540a88ea29ecf07ac04780650df61be423c857f0b0a3d9c3e182f90cfa3cc49f48683278e1f243e683f9107620b43f0874d090a031c16f93a09ecf3d9c9f293d527d34f9c7b58f3108b64ec47b753e788c6117479993b11efd4f9616f82e91e154f5623c81eb011e019437c80c70e9a20b43e68783278e3cc495482f726954f4e37e86ff0df20bdc33e93b30d414aa603286f91e263cc404c82f725514f1e37d84790b06132c2bf80650df23be41d783e307b6179c1fb83f30d020bdc9d2cf350b2a3ce277ccf3327623be27b3c47919231aec35986f90a7b0bcc98941a3834614f49e3872927a51e3e2f992488e531e3c04781eb06d61ca23c7c0df01d64e92394cf9505ce3d9c7bb846b00ca031c3a4883b0e821e3c7aa872919223e2422193d51c91324637e86ff0df211f4344869d193224be32e8c908f1f3d9c7ca8f7708d60b9c03280c70e9220ec39a874d105a1f34497874b107a1e343f082f127023e243c793e38bd64f123c7c2e7002a0a543c78655090124be7ca8f7708d6019435d86b31e42180c2f9892f07ba0f841aa800909963a7c03c93e182b205529e9c1a30a7a3e549e38f7708d6026c0478f3b19023c8417585f327a607ac9f053d38a7a3cec9e380e927a60bbc7aa53e19ece1ca47bb4f679eee0fb41f98f67087e3e229efc603191317cc64442bf85de0afa9eac2ad27a1198e9ea86890cc64f761f993db0ca612029edc3f300ca0f842af847ea703026c37d86f927014f661d993d781ee115a9c0c46f02064e0421e53d587e6158423f4b438df2195432c92bf03422d0a9c1c0651ef64e0c7b4478f8dfa1bfc34b878ea7a7026c37c80dd01d2037c07593a3054e009c06d846f1e9a0afc72253d1807602929e7c5f30e514f2e26581548ccb1d443fe88211f0a0b9c91a836b0e223dac7c2878f0d0617ac332478f8df2325435d86b31932194c2fc8c8e8347023c03286fb0df2068c29e93c7013611dc9d7843d1eee3cec1d483b31ece01041f693cb1f12110c72480df279a0b6417982f91eaa3c84156822f052201ec39c878ea79b026c23b86fb0df210f401493b5a76a19f29e5c08f00ca03ac22e93cb05b207ac9cb53cb88ba03ac37c867d0d021a0c2f3848123d64f129e4c0e908c64dd29e3c53d0a7e3e0a9e1c45b00ca0ebc9e153c580ca4f0e1f983dca72b019437c8c81054e3c8411b82e9272a3c029e0c0e901be38e29dfc0e908d217bc9ba53bd88e61be433e869127664ef49df80db00e24c529dfcf490e021bfc9df53b38df20264153802727654efe04a8e4105a60ab446453bd9e923ccc38086fd0dfe040407c8ed7074e4eee72082d327730ab49b853b581364eda9d9c7010dfe1be404c82a3054e036c11b93b2a4cb0f6c03c81a5899605640a941a38346069493293b501aa4c3a9dac6f906d64c3c79d802700460a9a9c0c02901b549962a086fb0df20dac9328027004600a406a80d7054e4e02987c08f0e021bfc37c836b1e76026464082f705464ebc1538f211f0608a411b82e91e0200fc9878f8908e64ed2987c06501d6116c063874b107a1c949878f76a76f127406d52658a820dac9328f31275e3daa9dac67d01b61a449d9c0f905ad4ebe04c86f905ee0a9c01a86fb08ee10f29d6c5e7249149961b585410342068c047806508d24eb4932847d020211cc9d88f332746026c06f803b01b6028c16c92c4a4cb) (q (ReplayFast.packedGroup 6 0x1f4e067839f044d1d1e23b81eb01b2034c1f9845d011e019437c9409018e0b941748ef91e0e0ebc15f82a307b638c415487d30e8e4f42a04c0650e961d3441e882d0eda1f349ff83daa80b11dc0f5845d08fa023c03286ff280a031c17282e91e0e0afc229540588ee035c1f9845d033e01943a5874d107a20b43b687cd27fe0f6c9e284cb28064e4c0ab54038bde3c842698e86a72707ac06c80d3011e1be40188107021e0a9c0d681a906d64e4a9ffc1eb033e023c00983af035a0dac77c528b818e4a2c0a653f9818e1d243a6883b105a1cd43e6807900120f6a989c6bb0d661be416c9312a7eb0be48f553f38df21f243e8883b0ffa1f843c3848504de1a0c2f38676a3d7117437c867d0d021a0c2f391eaa6db11ac37d8583099615fc032936d07520ebc9ef92e3278e0f829efc6fb0df24dee04d843ca6db11ac37d8583099615fc03283db07c60fdc2f993f2a3d70f848f58484a62f1d3441687cd0e9220ec3f083f300ca1bec1d793c307b617cc2658f0b0afa1a249b652b5a57e322a3f1c7e3011e01949fa8f49249f1a2492047e385c20bac785441780ca01cc7948f070be64ad20d1c03b075e028c3a28743105a20f43e687e31ecd067e0d186fb033e039c075841727f114f62388f6e882f068c0cf80e701be03ac9bd809501d247b47b4836b01ba01cc37d86bb0d6614f42bf93d719224c5c927860308863b6c78d84450b3217cc7b28417188d4f5e03882f101b514f60d184750a794dee37d8e4523c238a298bc6fb0d761acc37c8c910c060efc8f08ed71dca3b1c3108c88877f3dfc7c68621077d47b637d8ecd23c23d327b4c6fb1ec2478476482bf1c513d8672282bf1e693c3e79f82bf1c9514f60cf80eb034611c429f8f7e877f1aec35986f927be3c6a0cfc1a30e021bec37f8f0f051a0dac29e84750afe067c7b083bf26023d145a192dd27fe500c04e82ad1ef6197c1698b6896871bf437f86f908fa11847bd87c785f24c5a1dfc09b0df61be40d18475087a0ecc7ae857f07520a340ce87010dfe2d0c6488f45077e4b747b7809d055a47841698ed503b606f456343bf808201941fe807b0e6e20f43e38553077d2d0e37d819d0e021aec3598f7b0c06118496e8f6f013a478424c939d03b62bcc5a18af69ec3067c0d1853d08ea3c3c1b582e50dfa1bfc37c846b08ba3da45ad82f926024f3498b4b5b81361bec37c8475087a0ecc1d48033005215fc1b5828d0e021bf437f8c911ec2110c8f085950932124c16983a723da3d946248b5b0602309a7b2c3f707da3d928f6c701033a076c7a08e391d9a0fb49bd4f61811e019478d8f61045e01041f6807b0e6a20ec3908017021604347378e9b02f205427b4c09b0df61be40d18475087a0ecc2bf808f033a1c047b491ed249e3e341f691e109263b940ed937a833f1bec0d1853d08ea15fc2c285830996026c37c843d07660ea478782e503d6023c03280c70e921d3441d882d0e821f843e694051eba01040cf8f1326023d149eb92dd055a02929ebc3fd08fd4c0604d86fb0df210f41d980290dfe0bc49c093d701b5067e29e809b0df61be40d18475087a0ecc2bf83a90b06132c78782e5011e07ac03280c70e9220ec3f0874d105a1f34a028f5d00821d2c41e87250e8216141178355002e3a4c0cf84df2602501e7b9840708fd50160328f6707b60fdc1f68f650b2a3d8229ecf0f034614f49fd8f6b03463c3c29e93fb0df611642bf836b08b6108ca02928727ff0be49d582fd27fd501622c940319224a1aa01c7010df61bf437c8f6f1e8a478476a83a728030e5461a53ff8dfa1bfc37c867d27fb126435053fb8df611642bf858506d607ac032846308ba4a1c9e38f7f23c216549de8ed71f020bcc0b58f49072a01fc97c820c8a7b14f49ff53f780ca4eb2677c4791ef514f678782e5011e07ac03280c70e9a20b43e6874b107a0dac0d186fb0a7e14f42c1857f09964f1c67783daa78f0fdc1f98f810b2a3dfa677c76d011e004c677453d9e1e0b9429e853f034611c49e38f7ea7c71a2424053c787e6023c0f58065018e1d3441687cd0e9220ec39a93e3274b0194004807aa6db16142425341a5c64db229ecf0f06d6068c37e86ff0df214f49a093a51f0a11e417c867d277a1a829d2cf0f05ca023c0f58065018e1d3441687cd0e9620f43c6876d03461bec9bc93c701b20be42c1857f09960f6c1fb83f327494d0678782e5011e07ac03280c70e9a20b43c193411e2e4d9e2f792a6a6833c3c172808f03d60194063874d105a1f343a5883d0f1a1db43a4883b0fc2068c37d93791ece4b842c184cb268114f678782e5011e07ac03280c70e9220ec3f0836b03461bec37c853d05e24f1c7c284790cfa4ef42bf86831efe16149b353c79e1e0b9404781eb00ca031c3a6882d0f9a1d2c41e878d0eda1d2441d87e103464de47b393c68a7b068c35d86b30df24fdc7c284790a794fde78782e5011e07ac03280c70e9a20b43e6874b107a1e343b6874910761f840d186fb26f23d9c97093c70b0615fc17984cb1f1a0f6c2ca8f9387ee3e4a9e3c0650df61be497085830afe132c1ed83e307ee179c34093a59f1a16547c952e188e211e47c64f6780ca1bec1f983db269e11fa787c1eb0346023c37d86f91ece026c23a843d006a0ecc7878af9275e0a9c15282ef05524e947bd8f451eba) (ReplayFast.packedGroup 6 0x3c2c9348f5904564faaa0ac1eb08ee0364a09c47d0382023c03286fd0dfe1be49f280c70cca50462f3940f8d4219e2a06c2e5018e1d24332883b0bce1f8433c86830901502e77b8f76a6034c047bf540788b2117422d93011ed54fd637d8f3f1e6a1c4408189cd01b514f629e8f31279e3ddc9eac6fb06d61c4463853cf9ef64e762398f6ea72711e42398f888fa7031c3e9874aa70f18847b54729833e023c7ca8f3b0e524cc47c1538587e6019437d85830afe132c2c293f4a69302549a1c09b08a54cc61d793869f271bec6388c670ac6317a7b9c3af084d3d760d6800500f5396602e813e8b0f161c2b74935818e1d2c41e876d0f1a1f5c9a141c184fa0702332c74d105a1f343a5883d0eda4ffc9e241f98df20bcc49a41c183f2067c0e084590cca324472c8ef78df611642bf819f033a1c049438f6f088610fc8f085950926076c7ae939d1ee610045874e598df611642bf819f033a11ac9438f8d270210fc2ca849305de3d949998c408ccb116433292351f2a11aca02466588b232420e0c1c103f219940f5808f00ca32449b080c70e9a20b43e68e5926da1d2441d87710e6a1bec2bf85851ede47842ca8ed51ee605ac104934d037206f477b82c71c7d396637d8583099615fc0328f8d1ef616547c98e588ccb067c37d86bb0d661be406980d908e211e423a92e10a7a3c6c7bf86030be6367c6348da30c420e0432a93d5199a368419282a2838307e40cf86fb0cca32440e08f211e363c94388810318e2272c4e680db06d64cc20e0c1eb011e01943328c9126c2070406352399f123cec0818cee9ecf06f49c241c1a6c207e40cf86fb0d761acc37c8603280a07042f989c11b3e31a46d1836b0e22195479d93931b4107063a5883d0f1a1db40f5819f011e3e349a4810306d608bc0d581ad052248e408582a91cee070491b8e4a8ccb07e47b3936125ae067c37d86bb0d66180c3328f211e4a4e9638885eb1b4519960cf86fb0cca17cc634838b1b4519960f5808f00ca031c3a5883d0fae1e343b6819f1f2a3e349a4846f0cca4d0e9bc84269ecf07ac0fc808f00ca11dc2398f7f1e363dbc1d782e9018e1d3441687cd0bde4d0a3a3c7cb07af20f43eb41f983f2116422e846119223dea0fcc1f907ae32449b0874699df026417780da8e8f1bec2c184cb1922023c0f58065018e1d3441687cd08561d2441d87e10afe161478983551d26137ca03442b80ca0fcc72c43d783d607e4047806508f211d49b080c70e921d3441d882d0fc21f341eb8f131e2e0ebc7b343d7811e07ac03280c70e9620f43eb874910761d0423a80d901a6067c37c874707e633bc7b5842b084e188400483d68e8f023c0f58065018e1d2c41e87d70e9220ec39a86b308f21aec301847501ae067c3a38f6b274a109a3a3c08f03d60194063874d105a1f343a5883d0eda1d2441d8735033e1bec3a3836b035a31a40838013000a04342f983db00f206947514747811e07ac03280c7279e4d220fcc74703f2067c6489404a81303fc06d54058df61aec35986f91eee3dec30187111b4631c46d389cb0ca60dac6d48f3127270bbc9c9539580ca031c3a4883b0e6a01ec0039248a7271be404c82a326cb0c9c06d474783f2067c032874725ad4d8e3888570a5af0364069819f0df61aec35986f91eee3dec301871118e2369c6d1836b0ca63cc49b18da88e8f07ac22c80d901a6023c37c84771ed63c4c17480c70e921d2c41d883d0e821db43c687d7084e00249bc83d79e620afc1518e3f055202920fcc74719224d841f9845d033e023c0ce80650df61be40f580c70e961d343a7883d105a207c3b687cd0ff6396426581f901fe0f5c04d843d005200cc06d82ef174205fc0a943d78e9a20b43e6874b107a1f5c35986bb0c0611740cf808f07ae4f1496b842725c54c3e78382bf1c614b5e22e819f0d661aec30183d70e9620f43eb808f084e3e121ebc6fb075e0f5c7c18f851e3f1c446d141f980ca11741f98c910e9a20b43e68e590e9620f43eb876d0e9220ec3f0873503d61acc35d8603033e1bec37c8f1f03f2026c21e83a909024b5c9e241f988fa1bf42d783f308ba067c04781f9278a4b8c2f9842d1e423b1c329933e9e3f11f437e85af033e1bec7ca8ee52692163c9b241f9833e023c03286fb0012004c1d783d700f206a476b81f91b2139661ed83e107520ebc9ef92e31f091f4e41e87d7084d1d1e1f9845d05fa023c03281eb0e8e4d8406387490e961d3441d883d105a1cd43f0876d0f9a3c7c265930f1cb21f4c0ac817500f2002401e93c51cee17cc72e47d38fa6161423f4e5981ae067c0ce80650e024e4c0a9815902f201e40ec803f1cb14c3e04781eb00ca031c3a7881f0ff61d2c41e876d01b2034c0cf819d0df22e849d49395054e134c11493eb1d0d3c7e3a6882d0f9a1d2c41e876d0e9220ec3f0873503d6033c1f9845d033e023c03283db07c200240098079035a06a40ac836b037211fc9a4858503f217cc1108ec68e8f07ac06c80d701a6117404780650df250143a384cb261e031c17282e91e423c1c26984cd054e3a1c78f80310302054a987c747280a11dc0f580d901ae0fcc22e847d033e019403986fb0df21d243a5874d107620f441687350fc21db43e693ff278a179c33c8683090a500c2c287d302b2060403c841d000a31046868563261d)))) (q (q (ReplayFast.packedGroup 6 0x4dd4798466583d605ec047806516864d8406387490e961d3441d883d105a1cd43ce876d0f1a1e0c3328c6d033e105c9b081eb011e1bec37c836b18d606b40088291055a4b7449a8e59a5ee3c9249ac1eb011e067c1b581ad000a041c37d892118e201949538077126a05640a8939e98db1994789866503d6023c0328b4326c2031c3a4883b0f3a05ec0e0819f0df61bf437f86f91cb231b47bd89351b4e194c34c8da8926b1bec37c865d0cb224d46354e598cca3cc2636c099018e1d2441d879d0df24924114935b054a0aa41834665882e07ac047806516864d84063874b107a1e343b6874910761cd40bd81c1033e31b4332836b0d661aec301819f011e1bec37c8c6b18e224940d681ab18d2004408581b90cba0a4473b938305520ab402e8e4b1b4303e405c4665833e070420b8b4318da1acc35d860303d6023c0329361018e1d3441687cd0df619947928f071b424db49d28f209b43036423793f1075e3c5a332c19f168607ac047806526c2031c3a4883b0f3a05ec96586b30d76180c0cf86fb0df236842f986650fc536860cf81c1082e31b40478065018e1d2c41e87d70e9220ec39a9383087e3dcc7c24c6d8d661aec30186fb0dfa1bfc37c8f1b0d3a3e342f986651b412d0e0f58b4318da0b9472c808f00ca031c3a5883d0f1a1db420b939d02f6067c37d836b18e224940d681ab002206e414882a9055a0aac7748065018e1d2441d879d0df24fdc1c3931c9cb3105c0f5808f00ca31b417280c70e9220ec3ce8b43273a05ec0cf86f91e3608bc9fb92cb0ced31b620b81eb16864e740e093d31e612d0e5a18c6d05ca05ec0cf808f00ca1bec063874b107a1db43c68e5906d624940d681ab002206e414882a9055a0aac774ce3125aa3ba272cc74d105a1e0c032936698db0b9420b808f00ca3c6c11781eb0bde49225a1c17b033e023c0328b4308e64ec498981eb018e49a43a583ed107a3cb43b687d7087e4ffc2138ef8968705ec20b86f91e363cd4174809905ee0a8c0f582a9281905ee0e0817b1e8906962fd8da282f707040f5808f00ca05ec7ac82ed018e1d3441687cd0e9620f43eb84171e9a067c37d8b430f863ca40d2847b07ee1ca49d08f5096873d647a6934b08e24db20bdc1c103d6105c7a6847302f61f0c17c93ab1e520fe40d2417b838207ac047806527ca031c3a5883d0eda3d140e081eb082e3d340cf808f27623ca499381a5035a06ac1fb83ed020e042c08681b91ea23d047318e8d02f6396220bc1c10dfa1bfc23e841708b211745a186a108ba11847bd86f908b24c7c33b493587020c3220bcf5d25521f0c23e81c10dfa1bfc49a869d082e067c37d8f7b1e621a241b58c6ca5533d7423e81c10dfa1bfc49a869d082e067c954540d811e01940cf935b24854f8637d86890e2236a2954c6bb0d663dec30194129ebb070420b8f44926b105c23e81c1033e023c0328f5d25521f0c3e382df08ee07ac7b589351e614aa60f5847d03821bf437f86a1011e019420b8f5d05be031c3a5883d0eda4aa40cf86f90cee4f841b581ad00224fdc78953e1882e3d7495486f90cfa0bdc2049268a553067c04780650df203640f58f1305d2031c3a4874d107620b43ce87832552179c33c92cb8d064d6c18652a99e26019495392a89ebb07047a24665a596367a20bc1eb0cca4f843e19347011e0194063874b107a1db43a4883b0fc21cd40cf81c108fa1bf437f869d281a105c1f98f5d0df63cfc3448da9090a1c442c2857f1e754f860e08665082e067c047806526c24f840f580c6a7c31acc35d860308fa1bf437f869d07e61bec3a4874d107620b439a87cd0856132c2c1934b28264ea403793e0a8271a243f153e1899601949d493e100fd4d2e35986bb0c061bec7858f591eaa369638885f31b4519960e0847d082e1f1c0f586648f8f1bf437f86f90f8d19961f9808f00ca199417280c70e921d2c41d883d0e6a1db47ae41a5811e01940e082e5018e1d3441687cd0e9620f43b6874910761cd4146819f0df64c9c49081ad020e004c002810d07b601e40d28e8c8ccb07049f28da5082e0fcc04780650df2031c93493af05ee4d2c3325269811e0194063874b107a1db43a4883b0f3a1cd40cf86f91e0e4e5403d85e7000a19dc0d6868306fe0c326d2c1c11e524ebc17b9412882f07ac0cf81c1082e1f0c934934707e6023c03280c70e921d2c3a6883b107a20b439a876d0f9a36947aec36b033e023c0328f5ca81b1bec37c93271eb231ac63893178caa31b26d2c47d0dfa1bfc34e86fb0df23ca479f86891b523694388865d1e764f0c23a8f32a4d307ac93452af9eaa134c746526988ee03641f9808f00ca1be4a068477082e1f0c0e0819f011e01947948f3305be1f4e1d787d2882f07ac20b47e38df61be46d48da50cba368220bc1c1282a4d8420b828d011e019406386b30d76180c23e86fd0dfe1a741f992690fc63c84792847506d64c5c97192b4a4d30a349b0819f0fc64f5479247e3811e0194063874b107a1db43a4883b0e6a067c0ce939500f617cc0029333035911ee9ea8f58882f1bfc38081c10df20364069819d08fa0fcca0a841705460a9c11b82d70552023c03280c70e921d3441d882d0e6a1f843e69269282e11ec3f192af1f09505e1f9844509021a249c144178d661aec30186fd0dfe1a7420b8f3ea4d3) (ReplayFast.packedGroup 6 0xbcc33e847b1921248637f934888f70cb49eb4425884a07e403a86fb0d661af423c847b12423ae49c992451d3613b42698d710716317a23dc07508f2070422c80d303f23914179806508f6024417280c70e9220ec39a8ef6924309f44904c8189a64e3a490c07508ee320478b89211d6d320603a84790382116406982f30df61be46409245036e00c41538f611ed30b941748f069ec30ebc04983f303f23914032817b018e1d3441687cd28060f6a640c07508f2070422c81f91c8a3aa417485ef02f510960fc8e4505e601d438086fb1902109475c8af9812e496c0db802502222be406d442583f2391464080750e021bec2128f611d6a025c92d81b727ae044457c4f6183f239146408c90884b1be417981f91c8a320433e8683084a0b94048807500ca11741f98c91270a07047aec0c726fe1d22722c07501ce037c0758edb1c8a49c475c4c8180ea11e40e0847708b2034c21282e5012207e417980650df6031c3a4874d107620b439a875d1dee320475c9393248a06dc74d810702223c3e269938f1cdd3bde03a80650df63ad492281b71d2604447348da1807a367e0ae8076990301d403286fb033e3adc7c19245036e3a5c083811109a64e3c7354921a48a19961aa8e96884b07e417980750e021bec49086650f863cd47559407012e496c0db8111084a4f5c57cc0f701fe077a212c0751d56491474486fb012e06dc0888e5f02ba00f41b4806508ee11e429e8f3b08f610941f984d300f227061ed87d7a4ce1cd20fcc47303f11996648892105e601d4069847708f2199423d853d03820ba43eb492181be03ac7b047d781261164179807500ca031c3a6882d0f9a067c75c93930bde491494f8e9a88f701d437d86f91d6a11ec798466580ea1bec37c8ea908f63c1a29ec0750df61be475b8f3308f74a740db41c183de07cc74f92451d79067e04983f300ca1be40bd80c70bce1d2433c883b0d064df20bdc06501261cbc9e1407582f603ac07480e7033e01d40e0853d23da11ec7aa453d84fa1bec0cf81c106d601d463886f918d61aec359860318d2197490f8f248383067c0bd80e901d601d407386fb03824f048f68f591e5202547aa8c810e223c2c29e85ed1b4514f60bd80e9038201d49e080951e52320435d86b30bf507060cf817b01d2037c07580750382039c35d86b31e1e3da433280710f860bc479d938127ea14f42fc85eb26bd19960bd80df261e039c0758f6900ea3c3c0cf8665280a1bec35d86b30be6180c4e08da30e2248e2332c19f02f603a406f80eb00ea070435d86b30c064b5c2f983f90df61be46cf8da31a16195424887e283831bec35d86b30df23d347c68f6106d64f546358c711f12188432e8f7f18d211d4980860280eb05ec07481c108e607e47a281c108e607e40bd80e901ba4f0404a86fb033e03ac332836b1242036c17c8f0b08863d2405f80bb011e01941d78ee926760d840aa8a5702a2132c03a810707b606b420bd26d0f9507060bd80eb01be03a406e819f0df63d347228f6105e60dac04a892101b609f49ce86fb0d761acc78d85ef0bfe31a20bdc17b0382067c38086fb0dfa1be43eb8417246a24d457c836b18d631c432f8f9523c20e9c7728b5b872a30b220bc7d702f63bdc20b807105f21be422c867d033e1bec1b58925276d105e5ad8ef71b421f5c0e0819f0e021bec37e836b082e47841d38c2d072a3b5220bc41716b63dda20bc19f0382105c3eb8da11dee2d6c1b58f5d051a1c0437d86ff25ba110c15682d316bd3d760bd84651ed52d6e77b8da10fae05ec2348463082e07040cf836b1eba2d6c9fd4f5d851a1c0437d86ff1f06110c1698e491dfb0ab45af4ef78fae105c7b781c102f611643e3841708c611a47bf8b5b1f1136860bd8459082e07047a68da105f24eac9e684631e9136860e087d71b423d12774d35b26ad36860bd84170382118c2348f4916b63d523ebc17b082e07040cf87d7246a24d457c8c6d08d6502a636c7010df61bf47ca91e1074e3b945a1c39526ad2be60bd9235082e3e347c4846b1ded24d694c8f588faf05ec0e087291e6211a49f38af91e751ca622c93d28ccb3d3479482f7276505ee0bd84170382067c047806503d60b7c063874b107a1db43c689351686199416f81eb011e1bec37c836b18d624940d681ab18da004408581b905220aa415682ab25ba4e1c6d04665968624d420b81eb011e01940bd81c10cca1f0c16f80c70e9a20b43e6874b107a1f5c3c6876d033e1bec37c836b18d631c449281ad0356004c008810b03720a4415482ad055631b47748da127aa197439483e31df3132c2c14da19cee392c782805b1b413ba637d819f06d62494638808f019e11c4237872927121c4405c8e7700b63c12636c6fb18e21be463586fd0dfe1a7498b8f8c968719943e18b431e612e8638886990d0e36a25a1c6650f86105c79a89351e7e07ac047806502f6070416f80c70e9e207c3fd874b107a1f5c3b68071033e067438086fb0dfa4d6c9ab83a723c22e84394817f27964d8a49ac41703d6023c032817b0cca0b7c063874b107a1e343b6893505f201c420b81c1033e023c37d86f906d624940d681ab0022042c0dc829105520ab41558b4308e64f3434080db277a179c07c93c91c7d2d0e7378e451dfa1f1c02d80cf017124d617c87c30df23cd423986810bce)) (q (ReplayFast.packedGroup 6 0x36450245878d661aec301928700ea1bec37e86ff1d7e3abc75b8ea90be6161c0f281c11d4a478434e8eb9256a1a241c68dd88b0f17cc04980751d5e03a49ba419f813201d403286f901b20a9c114924904de070439683f3247101fe0bd80750df6067c03f858700e21f1c17c8eb5012e496c0db80db022239a22c3c07f033e19949228e4502f6067c03f8665012e491492d853d0df606dc01281111d260bdc08393e500ca3d842c184cb1d3e3c1c7438e5d1e2e02440ae814d0eb21d7c41d881f0e6a1d3c063817b00ea0da438086fb0dfa116c21185871dd247841d34f6182f6067c03f8665012e491492d853d0df606dc01281111d260bdc9f280651d3e3c1c98d8e871cba3c84048815d261a49ea74fc07f0cca49147b04e938dfa1bfc37c867d01b61a84734c7011d2501fe0cf817b0e021bec03f809724b606dc01281111cd21f1c17c80db1d27040407c81de9cd3067c03f92451c8a05ec29e931505ee109423f4e4580ea1bec35986bd03de07940e08e7f0b0615fc2cc84e88a7b039c074929b278110961d7846301264f9437d8097036e0444083924500ca031c3a4874b0e9a20ec41e882d0e6a1c943ae84250a7a2be67438e5d25e64e3a29ec6fb012e06dc0888107248a01941178017007a0d5472744258df6025c0db8111248a397c74484251e0d01fe0cf817b00ea1bec37c8eaf1d6e0b7c049807f0f8e0be434085e7279207940e091e11d4901fe1d7846302f601d475782df01d21bec754931505ee3aac117853d0b0601fc75d84df265501fe37d857f0b0a160c265807500ca0fdc1ed87c927e620ec75c873523c201fc0b58ea48a7b01d4754809305be07049df8ebc833f05ec03a80650df61be406980d908b211cc23c8e450382067c92281b7006204441538e6f0a7a3dac7498e69012600f40ae927a8a7b05ec06c86f901a61bec0cf81b700620a9c7378111248a01d423c81c108e62be42f3853c9cdf0b9416f8f288a7b14f479a8f7f1e9a02449e44af98dfa1bfc37c940e8f0f39140328e5f1d123cd401e93908b0f391478d8e9b1cde10960ae92e4833f01d423c81c108e6391422c80d91d5e3adc75c8eb505be067a0bdc4250df61bfc37c858702f61f0c1788af91ee649a423e809b087a4f649eb417b8b0e01d437d86f902f61e1c04d843d1d6a00cc0db478782f610942c3866515f20bbc92289f708fe10ae922807506d21884391417b884a4d842c3807500ca1bec37c817b0b06132c215809b087a00d401983a924663afc75492db08d60f8c3e887fd0f0e483403a8065254e3aaa215c5870df605ec2c184cb0afe10949b0807506d21acc35e842b248a2be427482ef0b2a148428e8599036627dc52883f3278e188479a4a5194f60e2c528442ba50e01d40328ebf1d523adc93485f3075e4c941f18ea70fa208ac3fe878704dd05ee35984250d76180c9b0858700ea019437d86f9038205ec04d843d00660ea41d992331d623afc75e92db07da11ac38883dd13f21f34416874d018e037c72284431c4d05ee35984250d76180c2c3807506d21af40bd842b248a2be427682ef0e4627dc31092e31f063a5c388921e93ef491477b442b8d661aec30180751d723afc7548ebd24d2040c38885f301320bbc4fb80da82f71094943807503824d842c3836900ca03ac0bd924515f20bbc3918e9f0122031c3a6882d0f9a10ac77b84d3250905ee075928700ea3afc7548eb70be605ea57cc7010df62be2934c0752715161e13e85869ee701d41b48eb91d7e4e0498c458780ea161c91c80d901a60da437d86f91ee64f3c75a81b700620a9c79886211ed64e047b7523981b2034c03a83690df61be423892e108ea3ae47bf81b70c4200c41538f349ee71acc21286bb0c06161c06c80750d7a3dcc9c08f8d1d723c6c7c485f3248a1c4474d84ed243f134c6c34f7380ea0704212936101b2034c37d86f91ee649140db8031140b0a9c5024f7388b20364069807506d21be475f8ea91d6e4c6404982bf054e389c11480df27d5161e13e85870cca3c4e9228f131ec30d547494a0580ea0da43918ef70c4211fa332c0751d6914f61f980eb08b20364069806502f614f474b8e6b012200f40ae8a048b0f10942c3827d08f7036437c80d30df606dc01882a7248a01d41b4847b08ea199472cc1ef1d463a5c6b6c6211d1119969a3807506d2199462f8e590be60d54751466581d611640bd847f8cca3c5a23dd2450d661aec30180d90df2034c37d81b700620a9c9a3925b03720fcc075845900ea0da403286bd038213b474f847b274e0244063874910761d043f0848108fe16142c78f93051e029c6b686531e3f3b949388e4a9adb1bec6d185631ad93a7e79083551d3d11ee9a380eb00ea0da4032847b18be024406387490e9a20ec41687e10f9a4f7477bcea306aa3c9262fcf3f0be63c1a23dd34701d60194391809108f51c8e78383551d11161e075845900ea0da40328ebf05da1c8c3e19283263211d40e08ebd018e1c443a4874d0e9e20ec416881f0fc21f343fd93dd0b0d1c8e03a8ebf05da0fcc075845906d21bec35d86b30c063aa42f98723263211d475e89211e3d1c8e03a8065057e1c8c713492180ea3afc75485f30d661aec30182ed01d6116403281c11d7a1c444fc847b818e1d243a6883b105a1f843e693da884b10940fc89210df2) (q (ReplayFast.packedGroup 6 0x270c1b5822f140a1d2c41e876d0f1a0a4415492c113ee06e40d581a7021a4e62502ca051e9a3b6c7c480ed2679281622d80c701e203bc76649f781e601b438086b30dfe1af496081d9257a113c0878177082249ca4e1c6fd0b5e1bec7948ec91e763cd44e0c3950a82163c66449b3a7ca07ac04780751bf6384c6ff8e0300d203c422d836b045e031c3a5883d0eda1e3414882a9055a0aac6f28df7012a015c4d9923701ea37a405c810b0372069a4d9c36b00ea1bec37e81b308f215fc2c185b106aa137c6f649ad81c24b2215fc0750e0238748f28e191be64f546ff82bf03b63d9c6f244838a824f5424149218a5216c20d9c6fd0b5e01d437d91e51c32384c6f9858f18cd068e0d18f3a82f706cc37c809905de0a9c01382bf0dfe05ec22987c982061e1e23880da82f705ec14486b30d76180c03a86fb1bf6387470591e51b4a38623bfc6ff08a51d7e96280a48eb315049cc875186aa3c82391c38715c914f603a8dfb06aa37b20d9c1b302f614f49c544839f2a1bf42414665862e036a331c31901b5120e2d784831f1914f6144847e877f0efc7b744838df60dac9ea8c670b1e3b9223fc0750d761acc37c8dfb1c1e38741b586210c063224705447b8bfe19e20bdc17b192110f67bf80ef1dad10ae03a8df301de384a0d9c075051237fa0d1cf3f0d761acc798860318be4d7a0bdc17b08f201d4774828923c9067e1488011045e06b478b85411e4105ee17986f906564c7c33c407f88f21f1a03ac17b00ea019437d807f033e01c43e18e6f034606cc05d80c303ca070423a85830afe4f7c72284cb07520ecc92284df1d5e3ad475f8ea51eca16741ed8eb90f9247a433141b38df21bec04d807500ca1acc37e86ff0d7a06cc7bd8f451d6a3cc40749245036e0244019843d08b211bc23a80c71ede1a747bb84ed0e921a249f087111076362c3f0855f090506ce37c86fb0136019435986bd085606cc92d81b70a7a00cc0838111087a1164237847509da11ec23f8665018e02440468e891e7638d493889ac8ccb01943a4874d107620b43f0875d0cc63a6c7878f888cc70fcc9f1447f80ca3cfc7518e771f1a024401e815d157d11ee0dc807506d23d5474692af1cc63ca47ac8f4d0e224ddc01e815d01220fcc14792d3171602dc71c41b380ea019437d8eaf1cf64a0c75f80e908d6031c3a4874d0ea220ec41687fd0fc21f3441081b327be0ea41d98eb107da0f6c26584d30b063af2215c07500ca491475792831d7e03a423580c70e921d343a8883b105a1ff439a87e10f9a20840d993df00660ea41d98eb100820fb493241b380ea3afc2358eaf01d21bf437f846f08ea3ae434e8ebd0cc64f820d1c0710df211dc17c93b50f8d067e37d807f00ea01940cf80bb0186070423a858327be391426583a90766491426f8eb11d6a3d9402089c100f5067e03a819f1e263ad20cfc17b00fe4f940d186f90df6026c0cf9245036e00cc21e847b08de3a6c1aa8f1a833f4f940d1807500ca3afc7578ea925b611ac074936f033e4f7c1d98eb107da4e54396800d04dd067e03a8ebf08d64b6c75486fb0d661aec301846f08ea067c75c89211385068e03a806508ee4ebc9ef8033076648cc7588eaf1d6a3aa4755804107da03a403d873510761dfc9b3407f80ea0da403f81b30f8649a49228e5903463dac03f81b30f8649a437d8097036e04440bd853d248a4d1c032809308564a1c063442b80ea0da43e1875900ca1d2441d8735085618846d08e5e88571d2441d873500ca368473b41b3834601d437d86ff0cca49140d981ef03ca070473f91e124e2114a0d9c1a30cca491423f807f26c205ec0d1866500ea0da40d9842b126a1194233842308b631b47c6442b9b96024c37d8097036e044429e924500ca031c3a4883b0e6a3bdc212842b26363a1c6cf8e5c8857024c03280c70e9220ec3ce8741055201d41b483090ca64924003822b06aa029474182c31c49109674683551e1506ce922842b1ded068e03f817b00ea0da421287c324d2491429e85871cb249a437d8097036e04449229347250e019439181a31e663a5c7358091007a0574063874910761cd403c83f3278e48e42bf41a38df6025c0db8107248a4d1c03a836900ca1acc35e80930eb2031c3a6882d0eba068c2c1857f099613a42cc81b30299068e9a380650126031c3a4883b0ee21cd403a8369248a1d6437d8097036e044492d81b908e248e43c381a30c42395478f8395040d1c8e93486fb012e06dc0888107248a4a1c03a836900ca1c8c04980c70e9a20b43ae87590ebe18849d4938f1ced1d7e0328e5f19023cea3accd6d1d451c8e0328f331d2e39ac7c1809102ba134c94545879e923ca43108f58884b01fc0bd807526c2161c92284250382391423d9238884b05ec03f93610b0e1bec04b81b700621acc922853d250e1af43ac84250b0615fc27485990a3a165429081b314a20fcc9e38f8d1e36024c9f7842a884b01fc9b0817b0b0e025c922853d0df606dc018810702221d6494380650ebe031c3a6882d0eba2be403f817b26c2161c922875f0a7a4a1c212933b1b960aa4391475f8d7a1acc27686bb0c06024c7c28e971f064b8c26989b28e471acc35d860300ca27dc92192410be60dfc95f44258b0e025c922853d0df606dc0188759250e0194212872313ee02449a047598df2) (ReplayFast.packedGroup 6 0xbdc15182a7004e08dc16b872901ea036c23986bb0d661bf437f86f90d4211ea394c19f05ee1be404c82a3055205ec9f281eb011e270478b8f491dae01a41ca80ed0e52490a4e0c17b033e1bfc38086f901320bdc15182a7046e0b5c114802705524f940f5808f00ea1ca44e0847901b603cc5638e0293831bf438083a727ca07ac04786fb157e2b1c07980db08e616bc9558a051e363b1c4e08f20940b023c0f593e5140a1d3441687830dfa1bfc37c941104dd2b1e03a8dfb1be64ba4034839524852afe03a86fb0dfa380c7668f5501e6150406d84730b5e3d342c78cc918ce0e046cc49c38e021bfc16980751bfe395470142ff9e42150472242918dfa1c040bd83a71e0e317c4e1419f82f64f940f5808f0df60bfc78b8f3300d208bc1b58abf0522067c23c91e11b15067e03a8e0f009a0dac78b80691e924f940f5808f1f06067c41e874b0ad22b1c7bf490d88e603ec0368089121a089a563c0751c1e480403686b30d7a064c1aa92511d2d15a6078845f018d067e03a8e0f01f6023c3b6878d033e0aa496092370372322473542919e663d2438086fb0dfe0b4c72082ad01c62d7c1488b690f1a20f43a580c70ad23e0c8f08452957f3ccc1b58f1700d201d4707806d1e924f940f587010df61bf41d38ed7072a03b43b780f3009a1dfc23c857f0b0616143c885b1121a309c0448159041a1dd43bb882d103e1e0c3d192a70c1a4d12486c6bb0d661be424f8c908f2301b455f477f8df630b461d80751c1e01b437e8f830ace15846158c2f157e16b23b7cf331e921c0437f93ba85ff05ec37d86bb0d661be43bf847305fe4784080890d098a23143b7806d009a064c5634759809a480403686fb23c21acc35e819324a21d623b7c6fb23c205ec9f280751bf614f48f2822f02fe3ba4037836b03d6023c03a86ad0d761bfc0a88031003a041c0d6876f103e1e4414882a9055637dc22483590bba09a2462c36b02f64f940f5808f0e021bec37f86f905a62b9463682ad01c62d7c4628b650a82108c79080c7045e4ce2572c0750df6479477e8de4898b0dac37d91e100ea1c0437f8e031eaa15040c98287059e3bc45af82af1c72013491b91df2402398c7a08f51098a3142486c1010df6478423993e503d601d435d86b30df237fc7948f071e7601b403484650a82064c486804d158f02242ff84950ced243603a8dff03261bec8f08f3b0202023c71a80e3018e1d243a5874f107620f440f87410eda1fec48682210b0a168c2b68f39099a3cc2486c0e3011e06e40d48287000a38b405042ff8efe11cc0bd93e503d6023c03a87010df61bf437c83a705fe37ec7838f0b1d8e01b407e836b072a03b44868c35185a108c2a080c71e421d242bf883b0b0a124c3b8820b041a06ec0de81591cba38c402a808885ff1bf4380817b074e1dfc23993e503d6023c37d86ff00d2317c2bf85830b0a16542658ac701f22b941b5822f1ce639dc7748e7b1dbe3a4c72c8e6905fe0e1c5b48287059d39a622484931cd23b42749c4631da93966117836b00d207ac04780c706aa1d2c3a68e7f107a20b43b6878d0f9a396476a4e7b80d211cc37c839501da30d42118499275a19da73bc59500ea37cc70b83950892124c7038c2707d2382a739c17b0efe317c9f286fd0e020e9c23986fb0afe161456380f900ea380c036804d06aa3a340c18e6f89260222734c3ff184d39669bc829107b60aa41f292bd25812b9637d84730afe16542c286fd0e020e9c9f28f291d923ce41ca80ed1dd22b9422484931e623cb41f48c2695cb07ac04781a104161ddc40f874f27d2031a563c06903d6023c38086ff0df20b4c0ed8e4906d608bc5638d6d15ca38a415680e316ca0a44211926095cb39541b5870103b61bfc1ca937115ca0ab4716930700a20d5422a8e2502ee477a72ac0751be64ee46f24ac786d601d47018ecd1c7206f456382af050e3bc2724c1eb011e1bec37c8f291c6a3b240de80e3072a24de1058b0515fa1ddc21189369b4b1d3c0634c5f80d21bf4380817b074e4f940f5808f0df226cc5ad8c5f06d6369472285411dc20e540768c350846031c3a5883d0eda1e340cf82ab050e3c02722c6fd0e020e9c7744da59eaa36862a08ee898bf027437e8701074e11f47948ec927462d0a5adc7010dfe0b4c0ed8b5b06d6317c6b685411dc24ee47244d6d8df630b45af8395055a38a262fc6fb1d9a38e47aa81bd0a822baa5adc6fb1e5238d47648f3b037a0e542a08afc936701d437d8dff1c0637cc8f2836b16b51dfe0bd89b318be1dfc6d08af99e0e0dac6b68f208eff317c783836b02f63c2c4d9806d0e021bec37e83a70efe3b1c079804d072a30b42a08af91e41317e0bd89b318be32046d0c4791b15367e22d92f09b171aec35986fd0dfe1be43508c918bfe19da640c06927ca07ac3bf8c8106d608bc6b68f8908b632426b6c77f009a1acc37e86ff0d7a150422791f909c616a47c94c9181f6023c7aa80f1018e1d2c41e876d0f1a0a4415492c1246e06e47398c898216069a640c04d01f601b49f281eb011e3ca479d8f3501e211940638749032620ec04487e107ca1a2c2404c6d8e021bfc16986fb1c7239242a08b5f050e38b262fc17b136601b49f287010df61bf41d3877f01e601344fb8af988f215fc2c185b1157f148428e808893ef03cc03481eb011e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc34e93e503d6023c03a865f0b0e37ec96c8f1b00da03ec0c98689043e089c95d858501120f9424287e70f821d4c6cf893d0702282a2c3c17b033e068437d81a323c21bf437f869d034a195c148865f0d761acc2fd86870bda161a32fc6bb0d6617ec3438cec8caf4f940f5808f1eb23c947c6806908b603c4063874910761f8407880751c3a11ee07d806d0326087c11392bb0b0a1a2c1dfc08907ca12120d2c6fd0dfe1bec8f0869d27ca07ac04786bb0d660e4c0d2846705220efc2fd86870d761ab414386ff0bbe0d8c23d8de10907373c3038dd888f71be41c5892f25690efe03a8dfb2502384c03480c70d1248fa148c6fd0dfe1bec8f0869d03ea1aec35991ed0bf61a1429f87e2845301d437c8dff1c260dac3109274834b0e4c37d91e100ea38747ac8f251f1a03ec143845b01e23c1414882291c960aa415592c11e7e08643c7857e8347067c0bd81a31f0a3e0c3888f851e923c5c35d86b30dfa1bfc1df41a38346067c0bd8483034a11ec79086bb0d661bf437f86990bf61a1c2f68ced0b0f4ad41c08dd888f71aec35986fd0dfe11ea262c0751bfe47949ea8e18890736847ca41a3833e05ec35d86b30dfa1bfc0d18f171e923e147c18711077f1a642fd86870bda37620d1c6fd02f606840cf86bb0d661bfc0d183bf09063c8423dc6990bf611ea241c3bf034a1aec35986fd0dfe1a642fd86870bda4c8495a447f8562038c921447b8df61be42a087110fc6369c3298da2877f06941c993e503d6023c03a8e1d1e4a3e540c9828700d248d41488e4b009a0d5475180751c3a01b404c86b30df21af40a8815500620a94154923b1f1a480427142919e0a038c1588228834b3d647aa85410e223d6478586fb0d761acc2f681a4834705ec0d0819f00ea0a441df81a31bf63c1c7908af9118a1d649ea41a382f6067c0d08291077e068423d819f02f61bec37c81a308fe0dac3108c810eb231aa23dc17b03420a440cf88c503450efe03a87010df61bfc70e8f3f26663e541438541059e3c14185c2ab16bd0a4603a8e031e163ca42628c8084533c94034924283431bf4380817b074e067c9f281eb011e01d437d82291c1e3c5c7a48f851dae01a41ca80ed052206847c1830b009a03cc1df857f0b061e442d888950eee207c3a787a3018e195c9a243bf88b224da185cf491dae03b404787010df61be472081db077e06f406c8b09160a15fc32f85851405068603a8e0f00da3b5c7c281eb011e1c0437d92350e22031c66a8c3b0e92068441d8b090ee24aec0ed820b040e03cc2c7858d02b23dfc8ff8f8085233d2476b839500ea383c0368f850dfa1c041d386ff0df20bec799876f06d6025402680f3186a30ec3bf80db0caa11c434e8c3684531bf4380817b074e067c9f281eb011e1bec148822908f6120c1858ec71dca1db449a857f0b06132c2c383050dfa01d46f980f3009a1e442d8806d1dca3b1c35686bb0d661bfc35e86031daa13a42f981830112477c143849f0bba3b4476189c18bae371249ac06926ba026437c80d908e20a8c76d82a901e2493a3b6cee51d8e1bec35d86b30c063b542f9853f1999161e034935d03d6023c3b6430ba7ca07ac04780750df61bf41ca80ed06163c946fd92f5009a03cc2c3857f0b061e442d888950eee207c3a792ab018d161e79286bb0d661bf437f84710d3a3c6c3018586861703b41ca81eb011e1bec37e8069126a119c063874910761dc4185804d01e624dc2bf8583112a1e442d8493780d2026437c80d905460aa4921430b83d6023c076806908ce031c3a6882d0f9a0e5403a86fb0616160c26592a11c150c2e04c80750df2036423882a305520c2a49ac06901da0e540f5808f00ea1bec37e8e1d009a03cc3c7857f0b061e442d888950eee207c3a780c708c63dea44ac58501e60134036820d02b239ba3c7c06901321be406c92e105460aa491d4483a7ca07ac04787010df6076c1df80d90afe160c2c284cb09063b1c772935d1c5201a4071876d818e1d3441687cd25423b52241c1eb011e0e54076876d1c6206f444a84828edb07ac0478069090606f47258467018e1d3471f882d075e17cc3e683e289071bec37c893688f705ec0cf847b0dfa1bec37f8ee51dc215045d0447b8dfa1c041d386fb0df20e5423d853f199e335432a928d19a111ee7ca8541168508a637e8701074e4f940f5808f00ea1bec7018f0b1d9a24d47ac8da11eaa11ec02680f3090615fc2c187910b6208a47a285f3254a4ab4394422981321be4114822b054a0b0c778472980d209ba241c0691d9a026437c80d908e20a9c7a68f45045203bc3c7447b80d207ac04786fb1c720384063874d105a1f341df80d925450efe04c87010dfe1be493582a285231bf4380817b074e067c9f281eb011e1aec35986ff05f611ec14882ff00da120c04a80f301b611c434e92ab0c061ca41b583bf1b3e1d2c41e876d0f1a2704008853f0359270614a86211dca0e543458c368e533cfc7648f35072a161e3448cec890705ec0cf86fd0e020e9c23d81db09060dac37f82d30a7e35b2241d3e50df63c1c7648e3500d20e540de8e490aa22bf217fc0750df238746ff8df30c420daca00429182f6067c37e8701074e0a442418c5f05fd120e5ad89b327ca27dc2418f2088f71bec37c8587264e196a0cfc17b0e021bfc37c819f0132) (ReplayFast.packedGroup 6 0xa9e04c82a6853f026414f42a181320a82151c0990545196e04c91d4854b0264152454b8df6152a31cc6f90c71153637d854c8a9f1bec2a745498df615220aac06f02a9055e0378156811301b404440b9812a02e20a9c06f02a5177636585dc8bcb1b2c2f245e18d9617822f1c6cb0bc518de37c86368c771be431d46338df218ca0d8c097036106d604b81b48caf108403f41b3813206ca2c3c6e5244915a602991f88a7b01c48e344c580ea386223fc0751c2d11ee03a8e12887b01d4707442b80ea382a212c0751bd9108e225870e877f192c387415180de05421d1d32300ed05460bf815082eb01bc0ba9256871b173401b4369856e1ebc185c8230f350c1638c86a08607124c20e42ff87461c3c325835904d10afe037817d02a10a4629186e70ded09be13781bd0376419a137d08b037e435a103c2df01da0e5418341f9a5261e320e2c5a3044506de2cc8220833f15fc2c084ad0a9d05ee3e087de818f20ec3b5407f82f601fc9228075018e383c74b828106aa3c5a063d245012e1c0435686fb0d7e1bfc04981f900da0a04143819f018e49c407d819324b606dc16b81b9038a00746e5835101123da410384251c5a09bc1c9821901261bec0f7829124861164232857f0ea10a4607183551c6109be35686b30dfa089c1b385270ded081e0cf8e871d1a3a0c7128e4f1c5a08ac071804301421d143a1882d107a1df43c1879f049e09bc3028308818f1bf438083a7012606741b48ee9084649140cf93e50522031c1aa8ec6818f1bec04b81b70222496c0dc81ef27ca49140cf842501da0e5406392430e920aa441d8dcb0ee2081c0ad93050556397a148d2451cfe3a3474181e501da0e5492182a90556372c74441f980ea380c14882df03f10a46049925b038a06e4938924500ea1bec7018ded25fa37946f482df00ce07bc021829101421d0c41e874b1b3e031c709846523c23862148c07505520ab46e58dfe83f3491403a8e0325d237b46f981ef072a4c246f4810902b601d49228ded00ce024c37d925b0372081c3ba8777105a207c3ae874f029a031c265845908ca160c70c417b84fa05ea0e0c0970f9106ce37c920c82f701fc144817a833f019c0348e8682f7491429e407f80ea05ec03f82811bdd01fe0bd828103820dac0d9819f02f61f0c0fc807f04f201d470187010df61bfc6fb82cf061508a6038815080ff01d48f291f700fd07e603a8e031c1e1bec37e86ff1c3a13148f0869d045107060bd87c300ea0a046ff41b384fa05ea0cfc6fd0e02067c1d3817b0f8601d437f86f90366383c7a48ed71e661dbc1ca836b009a03cc61d8c350efe07047c286550d3230da0e0c04d0f8601c438086ff0df20be423c87c70cfa070413d82ce838303f424a808901fa1c0437d86b30d7a4b040ec92bd0932063c0fc41b382f6067c37e8701074e0a043e180750df237fc7018df31366270c1b582ff072a0be423c87c70cfa382c24a8449184e0fac703419f82f601d40d9819f02f609fc0e041f989d215f20e0c7c300ea1bec37c8e1d1bfe18841b5865a833f05ec17886f9033e11e434085e70cfa1a0c0fc87c325061bec0f581c11e663dfc21e8f6b05ca01ac22e83f1018e1d243a6883b105a1f843e68485269e0f820e0c1eb02f60bc437c819f08f21a042f381f90f864a0c13f80751bfe10ac7098e0b05ca116c03583af07e24aca0cfc17b00ea067c0d9c27f1c1d067e0bd819f04fe0afa0d2d2610529067e0bd87c303f209fc03a8dff06d606ca0bdc6fb0dfa1bfc0bd819f1d6e3abc9f28093052206948f08eb908b603c40e08ebf0d3a1a2475f8ea900d201d46f786bb0d660a1c75385fb045617b46ec9249071a4ad20e0ceaf0df6478475c80f108b63aa403493e508f215fc2c185850b32132c75d8eb5075e0fbc8f583db05ee4fcc1178eaa834b0a440cf8ea900d23adc049817b27ca070475e81a51d7e1c441818ebf1d5e01d46f786ad0d761bf437f8193050e068c75386990bbe3ac434385d71b9d0c0e75f8eb701263abc03a8def0dfe3ae407885690d121d2441d8453089e1f8402691f923f6162c75d41a5877e11ec7548eaf08e63af49b581c100ea37bc9f286ad0d761bfc0c9828703463a9c2ef8eb10bae069418180e31c4e01344864303845601a437c92492482179c15585870d01069675784730e021bfc37c8683034a19f4182830305ee0b3c5b8447b9d523abc75e936b038201d46f7806927ca1ab435d86b30dfe1af41c98193050e068c7538eb10bc611fc713804d24023aec2eb8eb509c617fc2f784cd1af50efe75e936b03823aa403493e51d5e01d46f78eb901e215a43a4883b0fc20efc23d458785ee3aaa1dfc1c11d5e01a475e85690e9220ec3ce80f107261a2c1864291833e3aa40348eb7012605ec9f28eaf06d21be475281e5072a03b4148938b1d7e026423380c70e9220ec3ce9243268a0aa432993ed05490a46754829108c63ad2148c0ed03ca024c14886830d16069475c429181da07940349368834b01a437c84730cfa19dc17b85e726dd068e02991de83430bdc340419f811e05ec03a86fb03d64f940cf81a1034647840d28e0f1e2e3d247c28f7f00d211840788689018e1d2441d879d0fc20a440c980fb00da087c11392bb0b0a0efa148d3031e9106960bd819f0342068c37d91e1034a195c14884670dfa)) (q (ReplayFast.packedGroup 6 0xd548b74ef782460772778cef11dee215409788649def04ac09488ee9de32134447812d11453ba68559055037a42b2743d0b106d642aa4d1ce87117b22f42ad89a29d0f0dd404a802b0036025c1b083591d0d3b9604a8099012e41f48a282ad228d3aee3278373012a026475d4ee18c920b4a761c0950132025c83f913d038643126c5c4631b153aee18e82d2939b3aec761802b02ae3b5c4e649f98d9a27e276fc4a708a53b6e1c588c09d873b0c2aa855311453b5e04d80971dab12b42a749cd87162732761c02b1d864bea768c3750422076a766c6cd244d3b2604a80970426076a763c4930b613b0e04a809702fe05e40eb4ebd812a025c0ed4ebb80564bec1b08eb99d72244a492c56112493ae61c3894a8487090c12286c69d63118c1d783e30e8e10b2757c467075e17cc1f14ea7812611943c64ea585d207cc95b4ea381c603b47ce424d8456093215dc2ef05763a7e11b829e9a3f18543088d1e9a2f182c30786071a2d3a6e03784ea9d2f16dc2ec4e9380be2432731c6e71cc5333666683da96b72d6c749815d02d244e431091249d273a4c0b290b10c4242f2749d0f10c424422746d06b02ca4152744c10101ea41a20d3c1e9021a069a743c14303b9398e28f8e629cbb011472e4e83902a1d1273fc03b014539ee96880a09cef192c2ee4e738c8218d2737c067251539ae02f80369cd308b4157923c9cc71c5c90d41f985b60c1c0fc923c9cbf11ac2f583dc9cbb0ac405292950611396608b81569cab02dc0ef4147895a152a0a0c147003a050249bc6c90e2a24da727c2f70581392e31e870e9c9302dc16b46a58e2a1c3a1a2c3450d4a1762722c6450d4138fe90d86b50bbd38e63bd83409c6310dc61a4e198da2170421b85491c3218ca716c71b06561a62714c71d0b51389e07f91fd0b51389638c870e9c3b1c6424f85b09c3319442ae87129c2f0f1c20a49f986e21c3a498c9f91261384e21b854e8b57084c2d54e0f8f7a0cbc3c546278caa189a705c0af08a5381e2e0863293f30e2c4fc4e03886e15226ffc5c5006d37ee38687070d2d37de41886ee877f1b2c1df4df38e361c3a6f7c5c50b8600da18ac31526c937b610b80da856b0c0415a4de9866a0dba6f2c5b70c51003603487d12562493495b800d0e51372e04984670f19369e04a80f501b53686976937a9b3f07bc0f581f32221089608082249b170ebc1fc87d787ba1f5c03d478782021e1a6b6c1c3014133b602080e9080601ea667c5c70c6533363eb80789923045c15f4c898af212b42a44c81822e06c2636c64f08a931ae2e3867c98bf1a149444c3b872a07941d14c35895a15cc2a448958c7e2252616c1b124b2047c2a44293855608b41494ba188e216025b8c0b703b52d9601f807a96bf1a44421c67f108619f21c6c5cf07192d6e5ad815d02d244ca5add0b502ca440a5a1c70d08a52c16204807a874b02441729262834b0244172836b03490e761d2839d0e1d2be62388413094d2b962ce8226958f0e643874abf8ea21212505c17f043d1a3e323868f0e1d28163208638940717042ee49f780de036a41ec03b10791a4e34a86930e1d270e2da85d89367037c01d8076844b1674112493d86d607ac0d349378c8e1c3a49ac67f0cfa24be2e386388cd719ac06d47738412028c96f8772921b0edc1e748c58e5200541ee48958b8218e23abc7570e89210e2e385fe907f4be410448138e721d5c947881300f120f64048076907717bc8524835879e192c229482d8b220822415c03104d120a626f8154904b18e42e085cf04d108e611c826890471b34364836690431c943d448038bde200c966430589260c12168c643059d0b36168870d0599207e24a86a085270b6c97382929037190438748198bde0f823b8c3c70c9648542ee47278ee21c9a40ac73900ed204e09884f302990ede1db83b50d8d1ffe071804505621ffa408c34f101f016c0a148098e6e4b7c05148058e8a028a401d2ad07b91ffe04692968ebf02343af47fd80d249223fdc09327911cb6035872c8ff3078c93e47f7812249723f7c45f267d1f9e16f93448fc7024c99847df88da4d8a3eac465253d1f3604692d28f8f078c9c647c588ba4f123e0c08d27a11ece03a91e480f7019403d407780ca01da03ec06500f901e60328078834f023c0d340a5811a0292149c091052506a604781a8835b023c0d643df80d60f7a1eec06b07b9028604680a08853024c21443db80d60f6a1f1c06b07c50f8603583e08357023c0d5414d80ce0532213c093084d028e04680a2814f0234053429581220a52216c09308590a4636482908f3705fc1144765906a1d923cbc83f0f2d1c8641687208f1f20b4407477d905a1df23abc82d0ead1e3641d93728def20ec37b47839076206a3bfc83b0fa91dee3e287b28ed31f143b44777900a200a3b8c8050fed1dbe40287ee8edb208c40c476b90462022392c8430e491d7642188148eb31f0440947538f821ffa3a8c7c10fcd1d3e3fe88208e9b1ff4408474b903e1fea3a4c81f0ff11d0e40f87768dfb20f437e472b907a1dea354c82b0d511c9e41486a88e4b209435440178e56005a390c727002d1bf639280168def1c8400b43a381ce01941d146bf869e016c0c5813c8d5b026490942c181320b0232fc10123e9177e36585de86a31b341a846358df218d213ac07104e9) (q (ReplayFast.packedGroup 6 0x263c28989729f03035c37385809ecb0d6c0388f65232e01bc1aa91369ecb0d6c7b28f9506c60d947c0806f0196089c88c816b1f113e567b2835b1f0205941b28f8990d613c44314f8180de01b48288fdf09a2410a7b2c3631ec931ae2ff8c6b0c013d96037835b09d626e44abc38712ad3c2e06b806f0b0215fc3738371895a13a21adcf4502b20d6c7c08f891f0a035c2bf86fb0b02137403783711e16059c0ae911307f225cc096835f11c93c2e7a2835b01ae3e042c084dd0afe1bec7c481591f0a3e341b883631e1643541fc8f489e1705640378f651ed10dc60ac8f8d06e201bc0368fb300e20d547dc43719f2a0dc41ba8f0a9f2b05647c287070e1a1b24038806f00da3e547fa83551f953e560ac807100de01b401480191ea23da40ad812d02563f3c7eb85ef07d63f541e7872711f323e491388ae9f273f6c0ad8fc29f1b009400c834d02853e2606b857f0df61b2437a83630e1e035432380cb0c9e0cc4038806d06be3dbc1454f858196089c1ba82209f07035c0658647094d3e061ad8f4502b201b426286c901ae032c01280190dea3e0c7c2904f1f02129c09f81430c8e489a7c2c36302b2009400c8f891efe3e127c4c06f226244641fc8f689f0b05740b090dc9f0301bc0368fdf1f02400a7c1c15901963e121adcf4502b2035c06585230b020d6c7c18f8586c6089a7c0c15b1f8d0d6e06b858106b60564037802500323e147c081671efe42ea7c2c06f00da0d547ef4f8380de01b480191191f0305640658025003205740b08363044e43747bfc35f02850d6e0ac80cb00e201bc036802500324074890815d02c243b48ae814306b6089a7a2c3651e893dee4eb8f778aae26627b9c9ab0aae26227b7c019004e192c32782689cab0dec72a4f6b8f560d0a7b4c97d10be080c4a64f678aae21aa7b2c16102ce0fe48594f6182c2059c85b4f599356080c4ab4f558e4e0f3a787cf0b1e1d3d46431898f040625427a6c87510be0f544334f4992e6155c4be4f4590d6155c431472780e216fc2ff44d58dbe1c9c26a46318c5e18c42fc4f4185ba003279fc2dd0ff91cb639687289e77047408981d89e7308ac79ac2eb0e51013602680f301113cce33985c70bf13cc606780cd0d013cb608581bf035115162a292308e9f10a4330874f0fb91a7e2a081ac8d371a6c382869e9e5310bc6444f258a3a16a474d91d09e430dec0ed81df022248c278fc0ad08a53c6e3ae87a89e2f3c5c78d8a1f025a2c7a78dc129025e2a0278bca4515b204ac5f04f0f9096218c09788529e173c2c446812d113d3c2e095812911d53c0603781530056036a3f6c71d24150d161de834509921a8c35385d911c20d0a1a2c7ed0fe21dac3bd83449dfb12b42764e4f8b82225472786329def10dc22a4e398b7e17721e5c37b0c9e02dc16943c387860f2c01b492f81360264497480b9c72202a772c0950132193413282d48fd31fa4770c7ad09ad3b6e04d8095005e006c41ac83508a126ee06980d10136026435a86e50c7526364dd855713193b4604d80970a993aee2ab855b1151247604d8099112a0254017801b0c8224724d1c6450e1d233619586a0918718444564877812a025c768463b8c7218ec31e867e866f09842ef42ff86c6268c17f88771d760d64461836110a20cdc36b88cd1daf143c743c12d245527663238f0a923b11542298493079d23863b587ae90ef0bfc1b189a3012a026446488771282184418e892d11670974166487786e6025404c83251dc10e2604a809703b90bfe1b189a305fe0e2242ac375012a025c780479181a6026c04b8ed70b0215321c4c36106b20e24449855b12390e26470833310b2025404b83751d7a086449491dd10621eac77b834285ff0d8c4d18f05139a025404c809706c20d643c883751d7a0e7c10c887710aa0d841ac83751d7a0e7c10c887701a2026c04a8099005a0bfc1c488b3056241d41aa90909167448c1aa9188871309d414085e703d60e24459909b212e3e8c3fd90989167179c15880452042466c06f8d8b23310bfe1b0835906ea3af41cf821910ee034404d8099005a0bfc77e917722e607ac1c482750502179c80287fb22e90bfe154801b005a09a4365837505fe3af243bc36b051e0aa404d801b013200b47878ee504d2225447f887713b2394491491dc8f230d641b089cd0056006c09e87911db622cc1b58ef11e3522ce1cf802b003604f404a8099012e215478b8ef120be0ac474390e106aa09e48734855a0fe44348a783550562452c13c91448f2300ac1b0801b06b204f41b189a3139a215442688b306d62134447802b003604f406480991de2434c858878b02c2058c0a5877b1f7643c445388390f22477445448b38136026404b8f1f112a22cc147910d218a056c89e4f1f911e0aa400d802d012e09a4456824b218244ec0ad910a90ab00ac1b0801b06b204f415489cd0136025404c802d012e3b0c1478f211e363c7c838907b02b621dc42a889504d221cc125907c9e430d841ac802b003604f41b58ec29e3f0ab415781c3227e0a0c89d4f1b812a025c82b82ad055e431c14190c09e2f025404c9097037e43ba789c8310f563942787c095012e0abc15590809e17026c04a849908a53c1e1478ec381323b0c78381bd037e434a783cec3012a026482f81bb210d3c1604d807e9e0308640ed4efda236) (ReplayFast.packedGroup 6 0x45fa828c0e700de44a48c0904d83c63d4281dc0290032192c1e74f7780ea0f94014801920a2457c1f9916093a301d41f2802900323ddc81d83f313a24134828c191201b40341e7504da36e168c8b149d18b4a16844e8503b805200648d89169079e06442d2900d8c963b327bbc96700de009400c80e707f244c40c881e3028604fc1a781b9230e3d4641f934c92cf01d41f2806f0052009400c815912ce0f3c0a1813f0d96192c91385a50b42165c4e8816122620fcc89a49d1a2da0fcc8b4496780de259c1f991b1224e166484d496792ce46dc894859902c245824b3c5950b4644ac0b0916286e30dc4102835b13ba0f944b3852e86e30dc4102835b13ba01b44c7850b13a23d441f590369ea308141ad89dd131e142c03689d120a20dc4907806d087e4124038806d203643042f789d693a30fe41b849678c1e259a1b8c20506b6277411983e5131e142c7ac835b13ba0dc430789d6909720c43d5921c907b102420591ba846708cc0368fbf107a102487d44dda19243540eb84dd20c920f6102823300da3efc87f80d7081643f42ca835b13ba183c30a89d713a242442c0423387f208ca400c1bd107913760de884a846708cc26e8e6306b51376119806d00e23ee47e3820509ba20044ee85ef12cf18544eb909113a12006037806d12ce14840cd44dd87ea01b47e284dd00da40347e2423380da3f1c1f2880104660d6c7ca85371f8908ce036806f1f66259c7db8f5109ba3f12118c23304621c927a8c16309a2219a4b3c5990b3a3f141f78fc2900301b47e3806f1f6608144008fb7032e3f141f784d11f8616744d5480180da3f1c03781f5033642d426ec5951ea23f0a102c3e500da16144b3835b100208147e2852f00da3f140388fb91f8e3efc1f28029003213741f585ef1f7a0f3c3938f7680171f3c9589207256e002c0a6500d87ca14e21ccc39913e50816400858506b6259c1f2806d040a3d64820495f8406257a400c585217508161ad907f04091d9632880710bd617f443a82031c5a257a102c967040a1d941f2835b0a722002424c3eb206920ce1f5903a900301b4012881120191d964b3908100e201b40c8904d20a2406c1f585ef206e10fc82490c11eed08164b3908107ca0d6c036820520fe164c40088330eca05cc42490530bde220443a86150dde21bc3678726a0a706440c590009e17062c6f942058492259c1f280d7019601c403690dd094e0814348828a93c316fc2ef484980e201b47ac901a840b0f9486e8f8301ae032c25390ed0d2a0f94785835b1eb208121ccc60f0c2a2782102c06d040a1c3c1fa8e14840b01c42fe806f00da0e641a6832121e2144430790531fba406c424895f08d60bac0f1822b040a1ff2878c24900de27cc46d83d50bbe26dc36086b509d143b6038824921cf01b41454ecd804a00640a18ecd027d4376840835b00da437483f904ca18f372c39a4f4981261fe24b3c967218e3d2286ec3e521b9431e1f2835b08160fe47ac837181ae47042c086e906e13d264b3908107ca3c2c06b80cb07f2102c7a490dd1ee246ec8b384a71f06431a86ec35b1eb13d261f2835b1eb2039c201840b06b601bc89791af2376058422490a7007601dc39b92df014606e47a4888121af183c43a4f49804a00641ae81449be73d247c28df2a18f062c7c28df3044d259e1fc8966a18b1eac1a350c1875e118c06b85e70b0215fc265853b0e8e0f8a4b3d08107ca0d6c06b80cb0052006487d90ff094e3e0c205840321fa43dc21f844921f2419401d80df0c02440434890f312ce3ddc2c09091079d259e1f2860f0a72065c1b090d5072a259a300c09300de42cc03890e900c6194417585ed08ce17f47168f4912be43540fe81e3258d17f630086b50bf93d260658f48a17b065c7c250bb86b641fa85ac3e506b614ba855c00f07c507560ea80b88eaf070c3ab5083a10645040df9088a107070c0dd9082a13705848af509780de444c0ae90d4a1231ba4393508b8da21c4a843c4370c654206204907ca0ff1444282899ea0fb0fc4838c06d00e240540378f8986aa3f5a7bfc64f016e115a7b4c22b1e7d3d660c885389e93065c11347d381261f4a3a3c747084d3d1601292309e17035c03686fb0afe131246dc8db120a092c4f247e98fd23e740df8fe28fd3070c0dd8f9a8eaf028c3ab813086b70d8c785835b1e8a1fa42918f4901960564113802500321024838907b02b63dfc7a8c06d07e23efa3f4c7e91e8a052c7b947e9a0fa3e241b180cb1e8a05641138f0b09de0d6c23e806d20fe3da40b384191ea20eec7ac86e309521fa4264507f81ae01bc83f47d7802a001c3eb507f8b02446283ec0d700de01b483e85811fbd41f61b180cb1e8a0564113807100da052c7ac83551fe93e261ad80d70b023e2283dc06f00da0fc47eb507180da0fc47fd501d8c8a17727bdc5ef1ef53e2603683f10812410a785cf8906b64074785806d20a20fcc8e0501d86b611f47dd83651f12032c037806d004a006442f836306be089c7b49117200205740a190da9f130d6c23e83651f123eee036841c904320841a04f8180da414c2f990409ecb4d4c184435b9eca3e041ad83709f133e24435885f0a0a218a1b8c0d700de16041b8857e9f2b3e547dd89ab0a2625da7ddc4fd0a0225f27cac86b10be13e44334f899f121434284897c9f13)))) (q (q (ReplayFast.packedGroup 6 0x11fe021846581c2028a220c6470bbd0dc60e1877283ab0d94297407587ca035c065806d00ea0dc423f89b103aa11042538f831e9211947df806d08563c2c7fd819100e240542f086bd0d1a41142f686948d7b01b421589668d2b01c42fe869913ae21d438d895e8bc301b40c8842b0d2a3b32232cf4907ca3e0c06b80cb094e01c4037806d08d21af41f58fbd20263f540c88f0b03e2134c2f78ff908ca40a434885fd10661d944eb44658bde0b74076800d07c6003c00a8f3e888311fc4d8839980da1ecc220903083ab26c423f837100da07541cc90311ff6168c220c3fb207d0e6603683eb1ff2168c3d941d59d3626c423f837100ea01b47a48399206207547df44238b42108a0eac19100da10ac1fd903f0b4211047d3844b0e1e41340ea444180da0fec81f85a1032210ac0f380e1008e274406a806d00c6009c327864108820a8481e902308ca0b8c3af82ad055e40ac1419008873311fc4d8806d07320fac7de43999d3611fc1b880750aba0f9401280190322050c1a785ef06be14d426e85e107323d6603888498dd217fa3d9c3f110911af62ae80d700de01b401480250d7a1acc37d842527be48cc27684d30f6626a27a4c06d004a00643668de70322050a7a0c06f00da3bf61f58fd49d3726c423f807100da40541f590129363100c4d8483f82c220fc03b4ac78b463e0a4dac409235926c623f83f900e246340378355224d200630786170c2a21d443c886f0b1b191471c447f86e201d42ae83e50052009400c847f207606441e78143069e16342ef465780de01b40f381f11f9518063f584c88b1b064435d84dd0cae1bd429a447f8b1a01d423f83f90c011fc61d08ac68c0301b4234807100de018c7e18fb31f7210fc7e083af0bde1f543e583d7084e14ec2a08f451f6916361f8847f80da11fc2c690fb08123efa2c6c06d08560dc403a855d07ca00a40128019207606441e7865702861bd41a785350bbe137603786c10d6a13b223fc06d08560dc403a83e508fe168426e81910cad13762d190d500da3efc03790b302c2039c0f885850aba10fc2249065007613748648c2d03721dca26ec1610b1911fe1f2806d08560dc403a855d00de10fc3f890b321f207c4232806d08561fc47df844920ca023421f90f900de42cc2238205005200641e788010e1e11fc37983650a623e1477e90d51e8a058426e447f80da3efc06f803b011a01bc859807121d2035c06584a700c614e429781590996424423f90f30d2244042f6860113ad200603790b300e243a40368fbf01ae032c25380630dea1a5429c852f21e60564265847e8fe306447ac86f50cad169e3f8877b068d165e36a86ee8b1b039c4004371a0a20dc41fc837100e2163420591928b1b0dc40378355081644ba23fc0e905ba1e347378735000a01da1b8c5a706e201d42ae8e9b07ca11fc2cb8f9503160fd4037806d0b19165e038806f00da018c81790411fba406c23481f107d617bc81b843f089241247d687d501c63d0223fc07500da165c820806f1fba134c038901b1c2a11fc2ae85a71e923a6c1f585ef206e26c422385fd0e1e1a3438b907e8b2f01d42ae85a71e923a6c2cb844707ea0f942cb820500de01b42158fd70e1e133c38b871913693dde9ef807e9e931c1c7bb85ac8b4f01b47a4437180da0dc42d38f499f7e0fd47e245a786e20fe420590fc86e301d41b890510b4e1c1c2ae83e501ae032c1418f770b5a129c34883f900e201bc1f4843f081646148b3912f2326470c8dc846d05d63d222d3c7070aba3a6c1f280d7019601bc0368f770b5a129c34885a7208216367eb8ffb099e16344d545a780e217f42ae8e9b00de01b41fa8fdd20363e0426989b086e3414403a837107421c0c21e83e501ae03540658693094e0a0c19887170b4e0aa482983f920ff01d42ae8e9b00de01b41fa8fdd09a626d2829c55d1d3601bc036905320823f5c26789b5936a185c4db505380de0fa4224840b230a459c89790a701ce058401f934d25a202921f4c403081646ba1b8c3e506e208141f483f91ee210047ad4371887a15741f2870f06e216b47c19051a0a220f61fc883ca0a301b49074371887a1c3c06a80cb03160e7c11385a90d26193c198407586e20fe403a504d804a00641bb837b02793e3611787fc80eb01d4038806f1f1a410e89783552325403617192cc9f1b102c1b84f778316009400c834d03a204f27a8c6490e1d0756065801903a9165e03683f507fe40c21f4c06d1c2a38241f48e04898b38541fa8e0886e301d4036807100de41c41fa8fdd04670d5480d42058052006436583ce80eb0dc411983e500da00a400c8075040a16542d084c5208606441f5900d2071081603a83710466165c1024657a0763b3221ec0d700da00a49ef8657087927467c6870e8b2f0f9403683f107d640d423d904f2076165c4b3c1911d99081603a837104660f940368029003210ac81f90430322165c1fd900d206101d61b88233040a259c1f683fd00ea01bc4e885950b46168489891691eea06440b08f8d10c61c3c1de905093a301bc0128019237a44b40c88599028604fc8b2834f0372039c0b081e31ea2460a4b3c233032208cc1b8820513a216542cc85971eee259c82650518c9621ba826c0e700ea0f94037802500323e340a1813f0d9a0d3c0dc870f207641441f99127209a) (q (ReplayFast.packedGroup 6 0x8162a5937a805310f4102806d005200641e7903b08020f442df87271eb21bcc29a44018dea14e42d085a51ffd0f46038806d07a217bc80c836d1fe90f464cc812d025623e2126c24d06b50eb611983ad0de60f941368131005200641e788630e4e3d3428f8f66875b09b41f28029003222041e783ad0e4e435a1d6c26d11020f9411985350dd2435a1d1c26d04660f941d185850a720e8c2c2858906b50e8e03a815b04da08cc09883e50052006443583a30de6147c7aa8f4c874701d40ad826d07ca078c1198109026200a400c8881079e14d443184cb029a1d843a983ad074611a42a9856c875b1b3c369872710e90e8e136823300ea056c44084ef026201c4377882f239e221c38986510bfa17ac43a43718e661c4a136c13100ea08cc15e840107a20fc40cb815900e201b4031842306e240641368ffe86e3108c1f28205032e056403883ad07461a4424c85fd1ef601c4021810900da0dc21d6c043021201c403683ad06e33fd40f180e106e2155c3ab43ad808602741f2806d00c609b47fb8ffd1d460b7423183af075a07c40f490031fc616541ad852f099613543e5847e89ab009496f80a3096f06e40d843ad80c6010c04e808d021201b401283ad25be028c0dc81b10fd109b6021808d0212078c070826d08c9108e0cb81590212035c038806d00c6108c2248fa91f3a3e840498463075e078c25b8fa501da0b741f483ad0996134c1eb8faf084e165429d857a896f0ebc23183e500da01c42248fa1040a035401383a30d061a442f78fb105d61d3c30f8621054e3e8a23fc5ef07c5108e036807106aa40621e8c233080210fc15e819702b201d4084813100e201b40318445096e108c84090191ffe078c0e180e108fe09b63a292df251e0eb40a680c507a209b2211c2bd026201b421144b780da0234211c3f11f55100609882bd00e201b41f5835520250fa60f180ed1cdd0f4e2d0870e8763023c046809101aa01b4012802707623e6c7d1829f06f606c21d8c08f012601b40da84431fdd0eb63ad932d07a605321d1c3e5032e035c06584a7075a1684295864f07450eb606a80cb06c20cc21d1c43d01aa032c03680250fe21c3c198837b059206c43f488b90c2e22d21a9c3eb1ff10b9e25b86c684670af411983f5026108ce0368071046509b6021808d0212078c23280e10e8a1d04390826d0f190af61fc8130849b134c433420983e2134c0a6413182620b9c838413187ca08241029071026201b4215836d0579028615882dd0ffe02841c987450efa093419f836681430ac405042bd857a01c4204835523210af603782bc841304c4838806d08560f9410483e906a60db606b80cb032e2b1c2d18df3094d0d4e20189b485cf102c038806f20850b2e0e9870e84130f9410282c0826341c403a8131059600f484480df0412201484480df0246425c1a942098372082484142cb8812100c8b2844922bd0af6204912c82630af409841d583c60e8a098c2cb026241c403a806f225a078c084816701ce00f41f2905100ee20fc39a858524fe1f1c26581d50a610b2e0988075004a06e40dd82bd0362456215ec40920e1082601281b0836b00940e681b0826304c40f1907100ea01bc0b380e7007a100c893807708921cdc83c92df08c904c6838807502ce039c01e83e501ae032c0da8f83094e04c410482bd05960b9a1a9c03d10290b9e0b380e7007a01b421580630e1e1a4c346840300ee1cd439b92df08ca427c85490a305ba10fc6e590a48597048c1f2806f0d9608147488f5b1c7a077c08481c30eae0ef445542bd81ae032c1f284a71f06112422182bd0583100c7ad42bd82ce039c01e806d0856018c387868d08020bac20191ab218e01da104c3e520e201d4038820921261124201918c841301bc038911f02123c447c1816701ce00f4036842b038611943a2928f10261f1c8c984cb0a5e1bd43874131a0e2100c098907100ea059c073803d00e208248498e8308c90826098907100ea059c073803d00ee1cdc96f8465057a428c21f8208857b0354038806d004e0a7c16082bd051508260b380e7007a01bc03180770e6a1cdc93f926f25be119483c90a5213204243e3840b05c6178496683531d4e12ac1d884d48263035c06583e5036a129c7c1907100ea059c073803d01aa01c403780630032009c2248443075a01dc39a873724fe031c937875504120b2c05c8379039a0a7c13483e90bba0a0c27785b30806449c8c69153234a46ac8cf81090f8e0b740d3836d1d4e4b3409884a909a9082607380d500c6009c13283210d220a7c10482e70802372c20191aa8803100c8d942e785d60b8c8d1426580e2439a104c07100de447c8c7918b22e2465404982e708ce1fe20dad07100ea059c073803d036a20543ba41b58b0a41c403a816701ce009410481b9036a06c484141b5837606e40b3806d0856048c03780250892110c22583ad0d2a06d461a82651eb6449c2cd84232362066c8d784cf10cd0996221806d0856100413286b11ee216542a442658196006422584430172048c037806d0b36108c2a4819b0d8a3c3c4318351077a0994437469580da10ac7599153084610048ad43ad819606e400c80b90376059c073803d00e201bc0318025058a0b2c0d89157229245448a9914d221e0eb49a681090bc21cda232c1c308c91786048822f0df9) (ReplayFast.packedGroup 6 0x2e4a7c1c4770d3523ce32288f29b9715545ee4b1d8c8a372a466c71b11992c6e58d85510aaa2c7258dcd3d0ab22c6a7c0c69b0bfa09fc20e49ab935632c26a2cd450aa2353a7bdcd3f0aa235227b3c55b16012cb62ad8b2c9b27154c2ab8d92965b154c2ab8b2c9eb3017c1e74f558666209c6fb4f518aae154c6cb4bf38aa6155c5f94f4d8aa6155c6cc4f498aa62fea7a2c4ef08393d060958a4c9e6b1aac35785f8980b3afc6024f2d8e9a1f42785c4a90e493bf614186a09ddb0ccc37087249dcb0cb43504dff8bca177c1e68dfe91c323841a34ecd8ab2354275fd3290d413ade99b86a09d6b155c59d4eb38aae336a755c24b158f2b1c8e44ea986663bb43774ea58aae2bfa751c6ef1062201c3d58e97098e0d1a56bc55715ad3a6e24c85ae9d0712642d44e4f89321a5a71cc50b2391198e19686629c33125434b4e07843a16b26f9c24b1bd30ccc1a04dcb8e2a1a5a6c7c24913c135ce27a85071ae5363612583469adb16e432e86229a5f09f434c4d21864a1a8268fc3331a3d2fe61908bf887730ee42e84d1f84920d0268cd0cf21be06f48374d1788de11dc34e4d1586421a82666c6e90bf1317e1c38c1e986b1054029841c980b11dc3404bf984ba0b3a4bec02912f92b1e1998eec944f11bc2534a198dca180a3efc3730fbd205640a86ee93af4dec2378456930700a44c149d1805225324dac03100660a9c06c937a936300cc0108142935b00c491849ab8aa232ca24bc49701b5266636487170e1d263e2578036872f0e5c37749678e3216a24afc32105ad22ae4558c0491f31ba427148f387720ecc2ee48ed896200da45ac3c71c7122be08084a6915715445fc486f8b7e212a435c6d90cb21c4a425c6e50bf120fe1978346907b15842b18d2e906704bc0968a26903f13ec2888cf4902b4314418481389621b1a402c4ed09c6053c29c48019b56376c6968d8d07aa157c8e047f981e23d723fbc5531b1d1a9636486a48fdf1c642d747e98d561c3a3f3c32305ad09066f482411ca11f8e1c08c848fbf0c7416b47d78926149c2d447d5892e0f2422b47cd909647223e1c3c708311f063078dac8f6709742f2477f84ba177a3bec02912e51dd6043819a8ee708f417a82a68ecb141428384f11a0d14c61b285308ebf13ec53e475b863e0b5a3abc2f70cf91d563208e18874b07ac1d241a583d606923a7c0691d491d162358c5e88471b542114741808a4baa399c70d1c9d1a7e0f6869e8e5b181c68f47278c8e207a390c2e50fed1bce07787ee8dbf03b43f346bd88c61f8a356c1f30fbd1a5603587d48d2700ec3e6467981be1f022a2c08f01263adc75a80911d561f0c75493af1d7e1aec35985448cef18fc703465b86ee3b9232bc2f50cb517860c092088b4317cc2124589811e02446f4456d88f20bdc06d45458be6180c498453784960ada27ec8f30aa623b226ad3f90006003c666447f803a00cc1e7447d8b8218fc2ef446582ce00f461d444787560f7a103c2ab040d10a623b82f70c5e19ea212c7d70e59108e27a84a909b1100650d8a190a1628921e9c6df0daa1b6c6ed43d18c26183430b8dc6876329e43058a74874720f490743998c0a184c3088d2086db346468b8d1486a7047c2a242e38b9600da162c23d0d590af623a85470afd09b608b92fa846719042e684350c6506ee1bd87191ea106d611a8274836319dc06c86788263016405c40d589ee13f42818d4e80eb01d44c784fb131101d628384f51355010e2f98f34805304c4014804307f201bc03683f51fb9010e037806d0052109409883e500860fe46f58fcb06da09b2021c13107f201d4014806f00da03547cc81c303ea010c0d8813102460f9406b80cb03be42047ed8f83094e01b403780711f9e37ac212870f0d1a17f42f788ae81ab01b4014806f026209b4036806f08923bf2021c13107d606c485e806f00da00a4098807501aa01c4031802707f23f3c7e582331faa41f47ed8449087e3e647ec804308c60ebc23287410efe109c214853b0c3e3d147e489ad05c60a9c7e841b182620fe415e85950b4601bc0368029084a04c403a8deb1f963f7c32b82c507a606d41d881b11f3106d6234806f00da11240da8fd508863f241d58fd9021606ec2a0842724be06a20d8c06f00da00a421282bd1bd604c416283d30b4616547ef86571f96161403a8025008603840e183eb1faa0d4c154837b1ada06c43a08fc9018e10fc79685411fb10d4e036802900de01c47e781310bde11a46f5842501aa032c1a98fcd04563da43fe8fd305d61fc419886911fc10d4e036802900de01c47e7813108d2018c1418fd305ba36943a1839504150b162238f40857b01bc014806d057a09b683d8fda849b1d143be824e84670354037806d004e02440468fd11f320b1414f402982620fe4014826d046601d4098806d049a056c1d183990b460d4a1d6c6b10d5613b21ccc02907310e8e1d683e5074614da1d6c43d07ca01b436487b306da0d4a1d1c3e50a7210f41f2806d0d921bd41ad87b30aba11f47c184dd1eb20f42126c02904da08cc09883e50746093429c835b075a157426e43ad87ca01b43d98f591f0621d42ee860910dd09361268536874700a41368233026201b41d188810a3e1ecc433859509a60fac81c43a384da2004014d08107ca09b4119813100ea0e8c1d6815d0051))) (q (ReplayFast.packedGroup 6 0x20a85cc3190cda1a6a7d8c6450d960dd438d832b242a1c3c35085dd087e01fa64dca1312d725141c0896a97530e1c1c58ba8984b326c61245f78bee1b1a7a4c3750432077a6cbc505070e336a644cc8901b527464e88029070e261a041c083020917165638f4884af171412b85de9a0b19a433882a6901f077c0ed8111101d33ce02e8142900b3ec46828d968da7201467943d387a61b4a61ccf310d3904d61bc81df03b604d461c42b3851e0aca64fd11909ea142c64f4f1b8ae6051a789cf1b0c49334e334863490271ba44094c39812e00da5e5c13700c11b665e58cd318723c4c36c4cab870232aa4d6c9ad053d4286798869aa13b026c85c44dd8d821ad42e284ed139a1372479c8f326f63e0e2468f82a11f423c8ce90a1055e45f2847d08f05560ac484e508fa11e0ab48bc4b6f96da155c5b751419daa2e842a6513f98e2154c62e4ba9958e2ea289ec379026a06bc0ee4b579772306460f8b570b720a3c3145113835e444a89dc2ef05e618d289cc2ef053d44de02f85dca26b44dc1aa9196a22f076c98481dea1730ecc01b5053a0a6310c2858c52a0a7141c8294fc59fba436c7e2816121713f7689a8fdd02ce445a89ac15b02ba4002899c4a9104d2f7e5ef854e9adf30cc3078c26993735bc5d3480586fe326a26ec6b50d82201426e4f13a442394233bc5c10c8a19dc31c82371a9d30fe219844e89bb08ec26e8036900315f4400471386e2488c3898f13187d34461c38d10a25f2b1c5ed512d838e066a759ceb3197541e668185571a253d267a48beaa0a7144461e50138ac2155c628838119613d368298f4c9adf377c1478c9a9a9f18e4336829e9a7b177c36185c30b8a0d44674c135006d2fb619c833b006d29c65388a6d0a2a33e2538c50f0a0e29c2389cbed17a51b6638986d9191a0e0467443718da20dc2688c38b187134162b18d6e907b20f469e49cb9a22341483c8d4e8abf277c4e5855f137132fe389838b197d3ff691881dc99b744bc8969012900320046e14cab98f615446374ca398ba39445f54c25993609046124c41816e114a61fcc410ace30fa282cca3195632ec2828cda99473ff42858507194544be6968d690a0a370a896c50b0a0e344a895ccbd0aa63352894c50b187d449e1bf8a649a7b34c42b38d3c89ab01ac26a5125871630a2669ccd30ac2336a089c113022a1b1a890c0cf044d447e10780da997f32fc617477f8b82190c3bf41a5845e0692889c4b50a951b4e3698d869a0f0e2c5d44b758a062a1253cd11314f2143427b8d069487290c28b8bce945b2dd4285850f14592dd65ba8517145d29f6285851714f92df601590f894632df427a850f14612df65be8503145d446664e84ff195d444e69c8a870a02340253cca7909e62a4a5c4cb85171213dc51c5111a5f613a2887c3ed02dd443630386111829442e22681dca21316dc31151038c12375a880c287033543fe28e8414971f154c5c750fd8aa62fda763c51d1d8d43e600d8143071143de5d1824b18411e5e3cb82b6a1e7124c878c0870a52107a876c55d249543a637290e68917122c2d850e78e2e149c90d50df8926248286ec49b0916036a86bc5151501433e27d8d32a18f18545dd50c5888a0772860c6e90d8e0b8e2e482e2a087172c82144c18496130285ec4f51af12a5e2a98a969a83155c6a048cd8c8e1254466480b90163a5a410c24b066620827a8c3331ea142ee129825f006d42d632384569f3b36cc2ab8d589eab021c20d4d6b8aa635aa751c6d71ea9130675184c109863e72545c50f09ea2a2a859c28706a13f067e980da86870d0c7e084d69b2b36542a98d4c9e9b3d346a84b8d971a154c5c048218dc62082854c0b303bd429e6f98b8290570ccc096834280b7016c41550a58246428e1248350a1371b9c2919224a12f0eec2ec4b7f8aa2155c5bf4f5184963d4265fc561197d424e32a830123513f361258fcd056d34fe2ab8d3e9ff3155c7fc4bbf8aa22efa848c55717c9207e2ab881e9a7f154469f44978912125a844c6a121030a1420c507f83b2076c83ec055028541ee0678580a0f3144c68042678276099c1a8507180b20772829c55120a3155c6a3504d8d6e153a824d1cf2115410e13885fea08319144f0503b8c8a179281bc053051540be13185e49a23344468250298a0e142c2878a70a03714446a54f5186d20d026a2cf511a8940661e385dc9a2314242868d10a02735442888d029ffb32cc2888c9c9dbf155c2a98cc89a0b2a9c53c8505150d2f7e23a858097bb025404d80c901a63b7a42fcbdf17e6207e2a88bdc8ecb00a442f44f99a0a1d9440f84f89ff315446a14d059ffa34147fc4ffd9a62353c27f8cf89a0b13d42858d0497bf2fcc5ef4ff99a2213cc6bb44f99a7213e46804ff7953a154c543497d92fa155c3be4ff584c20d425f8c5ff0bf209cc33e4bed97da2fec2af8bf097db158c2b08bec89bb15fc26e4fe38c2e2f525ebcc1b0c2e2f5a7f0cbd30c2e300a75ec0c9044e3af27edc1d903ba03d411349d793ae11527eac65521153f4e10a83a6997f158c65f4fcf8c8a1a9245ac64b11693f3641f87989f831eac3fa4fbda5f613b27dcc83923913ed613f85fc9f63159c2b08d769f5b0ccc9154fab8ca217f413f869a95ff2bf42a88afe9f43171412a85de9f3b238474b4f9584e2172c1234f858496) (q (ReplayFast.packedGroup 6 0x3bde21f85b09d7b0dd40ed4307a6a60c1a75bc5ef08493aa61d7846307b908b601d807883f308b415581f89bf700d4019833d076d37de16d830c9b8f014c0d18089082216c26d6c37b0c862662101cb351442080c581482d81de20b26b7c11702a5353e027814299af03ec1134cd39b5a354c2838dc6997f17b479c87890eb2186a655c00d07ba2ea60078b91802a1ff25c4c6451c59199e2368666965b1c343504b1b825a3daa519c0e91eca01ea518c2f90369283e06d84a3010a10724eec05f04d11b6604386d8937326e45198507145d27465c28b910a1228e24dcc5150a1e2e024d4ca311711255e1c58c7292a3177421f8d4e887710ec2a4490986561c6c82086a10d32177c2f284730b821a0479882f905160d84029840f0111221e29485aa90f30dcc192871b074d0c5624a8647062a0f2c7bf80b706f60f2416b8237006d21d690284e290d7017c84e477799ae155c65a475781e24f8a36ac065272d165e07883090902164e3a887a68ac7026417a80da8547118c1d783da848b0a8c14f82450c6514b6317875684031b5c6558ea882e303a403d40d78daa48b203ac92713a2249c1998b2d070e01d41b0895080eb01d4277852d124e3dcc2b183710ca2165c41791cf00521bac06b858100de01b41b3817111de21d44358a0f10f105c62cb882f071e158c1b888370eee1cc43da86d502960d5c7ef91310bde11ac21281710402164a296c52d137226dc1b189568a5b249c29689051212158c1ad452d924e221c29681591351221e5d4835a8a5b221c49389dd00ea249c1ad852d1635221e4938881110e0d6a03acb2d01ae1604493807100de3dcc2b1835b00ea44d2655c249051525462ab8950921f0e2c487494786fe251a4d2c6eb06cd246649389a50aae0e2c48c4c258aae156444f4bf3825e48725d4c56313492cb649389a58aae26924efc65106e126a649389df01ae16044db8075133e009400c8881028614cc09691068abf249c2af85630ac226a258dc02912ed221e443856310cd25de4bb8563130d283e036832b00e20a2c00c80271c5a23cc322826893bf283c2b189b693bb155c4cf49d18aae23aa4bec557124d257e2e0863f2031249e4ef838b124d05c607580ef02e123ce324871b064a1a62477c0710bf901d62658075133e13c44ee483d84860a9a402c63d19a5200605b8c6c8fdf1c7492547e7965a2c6a3a0c0e30e811c4e3208ef684af193412b40a181be0282005c06700151b66292841c86470c8c18980da8d1b013c04446778bba3e841e145c58daa37da2bec10126211416094922a89f30bcca0444dd9d6e1a5a19bc5bf066d02ae05587e684cf195c30140838d961914041837904c2177c1ac835d0d761b0c71282671d7a25f469e40838c8a020c1bd80b704ba257a041cfb113a2020a18cc3811229020e041849913b23ec41b386450e321a84196821323fa1fba17dc09501361152041cfb106ce25f488c86451f42020c2ee86c10d761b0c2e182fb0d1a00dc11d80970136067c76842fb8c8a020c2ee85c30d861b047d086771f6244644eb8095015a00dc09984f909ba04840a78f4d0c8a17742e189d7012a17947d082a50afa1b5c911882f239e1414227848d01b60c64389827905f5141632288f30bc9137609986450bba170c4eb85e52232045c0e384dd0a5e440226ec5c30d6a1b0432285c5089e12342bf84dc810744643228fa1078a020c36086c30a0a1a3484e8037012e153a346c133222606bc090854f029e10bc2c045c5a40a13b227cc6b50d8213bc27c814f09d1141604185bf1f6214147a68cab1d651416282912b06fe44fa282c3871add020e3228fb10bbe020c04b80950136114c8a0868d0e0e092464d85c50246141436c88150da23d3236ccbf311dd171628280d30afe025404b8249139a17143689223105e473c36c84eb05061a64389c651070e32fa36cc19703ad1a3604b809b228202540158ffd0316076a282c50519b60e04829457d870e3aca1d1c3190ce21a6a041d1190c8a3e841e280370bbe19dc7d886cb07461c1c2be84b5035e153c222843f085e3afc041457d8e0e1a3429786d90afa13e4297813304920a0c13c86a10d321124246849d0ca2075c06d817f0ce244d4400883d100a1c4c307855320263642400c4f90a5e171440046d98266045c0e491008d1b1a3438382490db22ea42248efc975304cc0a7912d0962075c0cb84e88db312c43808707033a073408e84530d8e123424e86e901b60c646cb8699184a194436c468d887e4dec23b8dfa874744643228fa1078a00dc09983a3096a06bc862854e874744643228fa1078a00dc2ef8677054a1b2c5d4852f09f223cc099807f0e1e1a340ee81d9089205fc896857d04920a0c13c82870d3644d432883a30bfe1c4c89788008e271c4c402512d8d6e1ae4090468d8266045c1418279050e44b43464ba9a23219147d083c50bbe19dc7d886cb228a00dc1528ba89adf0e2c6b74ba980fe1c3c0998249050609e4143868d08921a6c3288ba9029e12c409981c7032e048435c84e8975301fc0a784b10266076479d819b033a1b1c27786e9184a1b665d483870db11a3622981df091a1a3417d911ea28b19dc479c28311e530962e28c24a23319141e6902e8cef3ec432285c10bba177c33b8445087e10c485c89d10107026c06d911f065a) (ReplayFast.packedGroup 6 0x4ac496792b71cd2038c8058283205904362f38095012e1a543e5926d082e1d1c7cd836b021a1a7a20bc6950f9e1d2c269846903de026404b8fe7021a150420b838b0ae11d1e2f38695256211a40f7806b01a60344045809705ca1d1c95b80e301ca3fa47f8827d16be17f24f4c09b012a1b94017801b13d21c5c874921b079e165422849e98136034c0178f77012e067a3a3c3af08c615043a3869492d7284c17f896a882f026404b8fe71fa2409c34a84170d3d261646c89fd051e25024a2cfa3200a0ac48104851930a214404b8fed0132408c1b58944919f124c22948518132408c04a836306ca0d7c4f4827d04f2233c81582cd20120aac42849e98bce025c7f680992046006c0169015045e40343c092cf13d2402413482a90e4127a604c9023045e025c7f680951f4e0abc39048cf80560d9497d8fd706be026481180c9012a09f413c902b059a4024155814b119e398c4f482271ff526164fa8f89130927a6015801b02b6050c7df498593d2182430289851412026c04a84950c8e114a81ed0450bda40524fac9f51f130344015802d04ea40541b292fb1f1128068a680992046026c81e90450c42280443789ee9bff192c6ff51618e0e1c3468a515f806a00cc19e46a58c921a92576d15f15da155c574515f8ab2156c62951579966156457d514f8ab2155c58f4e4986f63922575caeb0aaa154c5744aeb95d6156c6284cc99992319c2ac8aea999315542a88aec95ff2bfc2ac855519910c8e21785750a910c4e3278313064643742178452a29b026404d8894a2970ddc12c82ce8cf34b4433c4ab78d921b346108ab71ac9451638187090d41435e3038ab49f834434604860b18193c962a3857a9ddb03ac0748f4a9c930c8c7e04da786421c9a6afc32104923922680cd5f042e1d063818f2501b515e611584bb85ba1ca20a4c7411c8504062da8eec81e7452c079810102921b2466d838b20a51016381870922a21aac35891448203452c079810109de45443818709093216a475f85b1080a15dc6d3914c8943156c5894405a2a21c0c38485a91d7e16c435085772811052608086c902920fd4202840b1eda128424c89ca8943382427786ab0d62060c27441498d92130c68041018292130c36586c90201052636584c30292185430b8d5682931b2c67d861119fd04066ac8d650c263402079c4ef2296454436586c90d9a052425d8579115603cc1358101094109ae36586c9141d03ce13580f29e4b15dc7924d5fa2a21c0c8e885b0915713bc3658d5f0a1e435c71388ab1556451e3058aaea1af143c2838b390c0e2a826afc4ef0d96456c7138d1f0c0e435c6a44d1f9a96145454141018202303c3028c209977292c1258ab09673141c2878aa295c32c940968ae09157456c3088607197503ce079857982461c2c36683891de103ce35886ab09de138c25d915101e6021406d85770af2451c455915b22be2a96283850f154922ae36586c90d9a22ac0808a0f9ab235943028d5e82031b2c36484a1025a2b043028ab081e713bc25d915102461b2c36486cd22a6107406d8a0f23a204040798f171a3e453c5128b250a122ce268fc60722b6457c65dc50f1569146697d803104e912ee8a886af0d561ac42fc85ff09d2138c17c8479139a036c04284970839052635786ab22ae052413985fe8293455c36481490976130c6af44bb84d6130c8ad426b8e061c248b04149a296455c8b186c90d9a05242618be88293021c1b086e122ae45bc30285b50d920ccc13581491bf217b470d8d1f0f521c9425d8cbb06fe316a0a4c36102b20f9401e807d0e761d2428c84bb029109ae38186c90e120be41788699098635920a4c3330dc2455c8a5916f0b6a13bc35586b10e4a209c3d487b704d60d5c0a484e884d709ac2f785ed1ef2347e36486cd05e6347c898516f8d961b241b0916999c60dfc642516381a213bc8a886cb0c0e182c8b1850722d2389c6e7836122db0e1c67051698d96255c6da51638e061c248ad9161892a3afa8abd1572295457e36586c90c161844669515b8d96456c8aec60b0c22354a8adc6cb22b3355c3038d5ca2af13bc04391510d561ac4274841d139a125a8a9c6ab0d62138c238841ca2a31aac358806f09d1453e36486cd229e18146b2812f1841453e36486cd1abe04bc60b514d8e124d0a079c70b0712077c07980daa2971b248a584c31a71452e26186cb0e061c2469986110c2a34dc67a8d3b092a1a841958caf0702313a713c7030e12389a8a4c4f90d2d389e24f83051c4e3872546c50f1519451e35587030e121ac40678491228b47f42714ab7825a2b02250c6c90d9a2adc0968c1681e703e4079841c84371c0c250821b0b61133e26884cf1ee90dbe19a828f06dd44fe12e864d0bbd13e623c84f8a26b191434b51318516021c1b3512f88f211d4667512b81d21a2c6fb5107872a0b7c3ff51018e1a076a183c3072699436e3088b3ca1ab1bec387508b8ac2422a866cf77076601fa402c5c7100943162308756a187192c2f250198cd2333a809c09905ee15f27d8c70b03b136166c28ab709ee357a7b9c2dd19d717bc6554c3399d60e2c61945a188d616827b5c0df00f53d9617b82a69dfb3bf48324981930241720ded06b219a06f486d4efda1aa06f48644981a18606f4868497f930225fc3058984849b0114158824d0e81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21b4439487d812a025c01181d710fa21b445b4877812a025c0eb88b7130a3b0a437c08b133a18444cb4869821a21a2436c1f700463b0c011809702560dac85f46bf84c24102213c10d012a00ac00d8097067e109c35f874690d3025404b802303ae1d1e3a3855b0ab221764ec89908e8f228c2ab89d9115109be04d8095012e09bc3a39143038642123a3c09b012a025c13790ca884f0cfc086808b084e185c305885d0e8e0254015801b012e1afa3a3c8650ab615644ba899109261d1a432c89d116a22c242ec08b084e184419f810d012a00ac00d80970286265c0eb884d8ab622b22cfc8b512e9109e086833f012a00ac00d8097028626740d3c1d70ab622da086c59f021a2174086859f0116184430b81a7109a08820d3c1a7084e25ea0d3c64b034d214604589030c22185c30588f711d222d447d42218116271c30889be821b214406489d9044e0434110485181920bfc11389d90b3e022c43288508f271e4c045486581920bfc10f8379044e1b34069809b012a00bc32584531eee479a430c08b125a18444a0485190a2184442ec9c710b3154c4ce4851937e21362a989968fbb022c506861113d91f5e04588d90c2223422cfc0c90b3e0bfc10f459f813602540158ed10f2216742cf8b4321f1167e045879104323b442cf80970136153c35886fb06f21c3c09a87d712e20dfc4a547d78c960e1c3c9c95d0c22259209ac9d90f21008e0118095005e00ac00d802d027e04d40a14747813602541e384508e43191c70c4705855e0ab487141bd8c9e476a045c08b06be25aa04fc6b90d8617e2045c09f0116326c0de809f011621dc45e41bd813e022c17f8366821b0dd45be408b80560d9497d81bd05fe032400d810d027a087c778809b012a022c04b870520ae432c86490bf01be00ec17281e507f2118c36a410d80560d9404a801b012e04320dec365012a00ac00d8097037a043608686bf8286075a086c2ff019200ac1138e630e2e054c35f921b0dca26ec086801b0056050c39088690aa62192390c0d101a61a0404d809916b624ec1bf89628d7f032411392ef0a4e3b6a0dec2ff0192087c778801b005604f435f872106c606f44608387113106f604a802b012e06f40b292fb1dd11c864448363070e217235fc01b005604f404d8095012e1c8435f826f07f21d1c430852710ca155c436474786c60fe43a3894f0a4e25542ab89588e8f034404a802d03ee416406f803b1b16179c2f7827521a11c8600d802b027a224c01592fb06d61c1604c8ec321a642c40b0884c8ae3192c5ee81a7878e0bea070c6451211027e04f80e1034e0bfc2df913f01a2032419882832081069e04f80e10512453406980d10d0215c40d38a008d7f420c77e463b8c960c0220bc945082e3e7c1558fa4882f0ab4157900681c30bfc64d809f01c20bfc068802d0e0a1afc13a8961122618ec2f784168e0b027c07086bf0e0a15c6068809f229a034c340802d04ea15c481e4705870e27ea35fd14d01a60344437867d0c8a0c020d3c09f229a069c2b889ee8c77026404b902306d63fb22b8c5ef0ae10c062df86e50bfe09e44f0419f8c962782070c96b0d7e0dfc35f8f05229a034c068809b012a026404b893b01c21c1438387170e2a0b4c0cf8929129619f44a088c90a9a249484940e181c21afc464863b0c8a250418089cd0192025400d809906ca0a1c044829110b2247c0a5911d22460abc83b46bf85fe244c17f86be8de30a042ff46bf871625c231dc0c900360d9414380891c7e10442f240e1812a0264459409f813e25ac1b2835f01c200ac14483630c76353c00d80c90112025404b81d719ae0c1438683888c7702641448095050e0b341b1828101c2006c064808921360f94341821f1de2006c015813d25f618ec456888f11162134453824b0d2b052c857463b812a025c76189811dfa17bc806861d0eb21e22173d05b0bae418a086c09b012e4132070c09b012e038435b82e70a9e0432173c0e10192006c378836505fe0d7c04487d7012e26ec37281b1012a00ac66b8d4f03ae3bc4173893306fe2582173c2e713da181450642e785ce0e1c4b242e7812a025c0eb86050cb2346445640e181c2032400d81990112104c208809b012a1142070c0d10d923c14069809b005e00ac04c802d012e486c1af8281139a1c1438b80e11086067c31b854d09d60cf42e882e68aff1c6c4fc44178132025c808836b1fc9027e04f8851082e15c6068802d04ea026404b90111fca0bfc1b58eb8884f154c4ba41ab81a6034404d80990c75069e4e680d1005a09d406980990c3e1a040d381ab082f17bc4fd838b126506ae8088621203d069e068802d04ea026c7ec8355202d038606980d118d5027e428806b013602540458099012e25ac4e689e91b3e03847e48f991fa23f7c7ec854108d20ebc21382e50a820dac3ee87db02f61e4c93b939b0d3e06ac04f80110e410436069857f1cc6160a070c9cd03de179c035809b012a022c0158099012e04348258faf1fe6409c231836b05ca105c3e592b1259e49b495b8e69034e038480781b9037e400c35f8fc6882f026c82583af08c600bc00d83dd07ca0fac1e79038821b07bc37285e7013600bc00d8099012e11a4269810d1fde40941b582e5082e0f8c1f083ab07ca0f3c81944178136026481280951f5211a4035808b0f96) (ReplayFast.packedGroup 6 0x41546489056890b0ebc2f783dc87531f84035906101e200fc03d873524ce0ea482e82dd0f0641bc23c847720da419c75382a303e207b426590551cb2415a1d4c7e120c203c401f807b0e7e1d4439a92670752179c432906f08f211dc83690670546134c266905520d6060428c43a988b203c49e1906708ee41bc34483a90909223e07d8e891f2e1f8443ec03f0b1521be01f8d8a8b1703ac03d44f990de0f721edc17d20d615a483183ab20de1d143429061050a21ca0bec02301f601b41ed800f002a0ebc833887d0b1611dc0be85ef20ba0be406d417d81f61f84036845d07c2132c26884cd20aa41b40be8d6f1e0213e482b82f920c207ac82e80f11e7d0f6e1ed887da0de1d1444543db81f61f8422e858b07ba0f6c2f784cb09a2133482e905520da0be40be84791e01162e01180fb00da1f44926887d25621f943f0845d08f241b42c5888911170a24830488981e21a2c242487d81b60b6417b82f920be417411788778bde1ca23f0c3f307de0f9c7cb906b0ad2418a2b2c2ab06110ea61f9846b0f8a4f0c1f087e120ce15941d4906c90e717ac83182e707d6397c437cf2d0c351f662f583af0c421af475887d909a61334958905520d6397c1f583f920c63e5c0c281a290db01a49cd87fd02f60054216486981223e32430c5f308d64ac497f83dd002a010a41ac19920d51e0e07882eb07e616823abc43f20c519861aa9054875311743c182e10d121174330861f0eae0ea4902854710691f8600782e10d1203c422e806b1eb91d162f583f108ba1d143abc3dd25621d5a3a2c3f108ba1d143abc7e50ead1d1600a80090d120b84078886106120aa42f583f108ba1ce497f807b0e523e5c82e827b20b60aac82f82c50c3e1d143c1c7830fc21d5a430c3f108ba21843d34865a0c20b8407883f30b42417413c906107e61174078905b007e01ec39f88618ea21d5a42ec3f520d521660c181871f2e0fdc835485183ca41640a8884d822e20d60f590569067010c83247e393961f7653890290a2e144453f47d7943628742838a248f27143c28a8d488e8f1924190914a8da71f8c671459f8b3e196c33d86070da519ee619837f191d196e672837f190d167e688859b8ac2181c2b8c387071630c22b0c3871865157e2af8b5907162dca2afc38706fe2da2298d12714d513b668886d282cb05940b4816b2159136e26d82af055641da26dd073055a4472267c9b913a1120604a8a88884f109c2408ac9025a2b12240c12902562d42213ca2f142a04bc514435b8756397a1a2c45d0b220fbc24243199d223dc473384cf01e50bee17d85ed0bde3de217dcf230bd63c4211fd1f1090108861f884091c11069e5108b21025a2b6a017c6c90e2a1be431e802f0e1d02564198f4115c500be0d38363047e0c64017809504420e1c65a4221870e32dc3048c9c812b340c6b086091ab500be18c8715012a486c017859506ca0d7c277822105f50c6638a802f0c7a11f42e08fa104ba0a0c4a8869885f709bc2ab855b180e344c17d8b3b068a0dec7c242fb955204b4603426f8aae36d211fc6690b8e2862110c715012a486c017859506c60882112c38115d908861c3855703af0e2c61741a78e2a025431e8d2f005e1c5490d85950df219b433481a709b614c20d3c6c9047e09d20a2cc5d06fe32f209acc6506fe331a04ac02f09320252086c63d227619b434c40958dce2e82017c0230c7a1c54350802f065a47f2045c01f006a0f3a017c02f09321c5401489870c7a1be436486a10fe20c644a6402f805e0d6c2ae892700de00a44c389770ac213b42568978805f0d6c2ae86b70dce380c2af4023804600bc2a9855110b900be01780230aa621ba017c02f10b2008a017c0230116185c04d80950aa615c432588cf12e9008e01183590219008e011813503ad008e086808b012a00bc0118221138e4534325861713ae0f1c4bd40238116008c0a2870d0c9621bc2ad8557034e3b2446188b6834f167c0454145812e026c2a686fb0d9a022c375809508a60514387859b0e3d051604a809b08a6026404b854f0d8228142a6870706f2089432d85711d7621ba086c08b01a60344064809b012a00ac00d8099005a025c086826f028a44040d381db1d7a3b542a7870706f61b0431c81350662114c17d865b084e15c425382690fae1034847465b812e026c2a786c10d6e008c04586eb01a6034486f867d0bf225fc307861713e10436086826f84de069a213c42709ea141c4d74427931613ec4c8426f8116026c04a813504de109c22982fb09260f1c43785570b3f276c30889d4884f04d4011864b10c21e4410e879307021f72137c0970136153404a802f0036197c41a41a7834e075e4ec898c834f022c11089c70c2e182c4bd88b51389043604a809703ae1d1c04a809703ae022c086886f034e184442641a7812a025c0d3410d812a025c0eb810d116e156c4ce410da29a025404b81d70116034c068860b021a19ec45889ef133623ec761826f0c4204bc68c410d8116182c30b8095012e075c432855b0b3d008e011886d10d2022c4a086170c16245c45a89328047008c434842710a1008e011886d021a196c0458869229a21dc3058873066f192c19b4873812a025c0eb88b113de3c1c4694023821a008a436c86910c204340458095012e008c0eb886f05fe1e4c43e8611115a)) (q (ReplayFast.packedGroup 6 0x49dc03c81ed022e415c0f580c520ba041c019803107ae13340d2906707de0a9c902905f0a7622f20d2c079099a41940f6811720ae023c06081eb018a41740348119023600ac01280db07ae4e6c0bd81fb24ee041c01883af034a0a9c82f836b0a7e06b20d2c0691c42387c30f842d0a761384363862d034913862708582899b01e40f6811720ae023c06081eb018a41740348033023600ac01280db07ae4e6c0bd81fb24ee041c018906d099a419c2a0869f06d6417c153861f085a0ebc83244cda0ae08141f7c0690c3e18bc0d2c1a520bd0f5e832845d20d2127433f41fb80f207b408b905703d6031482e8069011e03046d2889300f2045c82b81eb011e0304062905d00d207b46d2802b004a116406d81fb20da1e8c3c2803120d23a243e4905920c20e54186868320ca118c833867f0bce4034464905e83f711a483241ed804a00ac06e80ef01b611cc8344079822e415c0f580c520ba03040838025005600c4837807901ba03bc06d906908e211bc832906d20ce17cc388854103da133483581fb103a1f6c33386bd05b3187c153905e83f703bc834847120da11bc8338541017e49dc3a581a90ade06e42c281fb0bc241620f6ceaf10061ab203cd06f022e415c0f580c520ba01a404780c1029a4adc9588079099641942f98b9107c501e60a69065018a41742f98069022e415c04780c103d64adc39c92b102aa05640c1885900f23e5a0a6c46b20c903168328e1f1c42046c08c803104ea146483785e7022e415c06080c505023e5c16c814d03da41b423a847120ce41a441a886485b311ac01880ef20d211bc238906720da0ebc2a083f907ba1f643e5905f07ae22a4216414d9c3e388428c82811f2e41bc23585e7011e4dd2062ce1f1c42046c08c803104ea146483780250056036c0628f9702fa03f483440c58056009406d80dd1c3e388408d8119006209d428c906f08d6179c08b9057011e03049ba802b004a036c0f090591d12502443240c18062388470f82d907de17dc83782750182415408c811b0a31030601582d9004a17d42fb906f00620fbc13a867301b6179c83280c50182041c2a182811f2e0fe40a6814b02c20f8482c932f04f21cfc447905a829b08240a6906d099613442c0906b0b32165413e81048a8700ac16c80250bea17dc837803107de09d433980db0bce419406280bd0ec2481c997873b10de0fc41ee861907c20ebc83684cb20ce160c2a185471c2521be8348e8901fa41647cb816110bb0fe49a84835a0ca09d413b85e71f6a416c4378f968bef17dc1f747e18c82333a2fbc2e107b517d616c8031054e0b9482f45198bea17da1f7c2e920b90d162f387c520c9004e23082ed256d002e82e822b20ca010c3c28789249a481c9978013001641b426684d30a31002e0ac800b20d220d4077905d20ca08ac02187890ea2014482c86850689004e23582eb0be60564034805120b20f8c1f0800f00262174836800b20d203bc1f788d50fc241aa42ec159041241540c2885c8ac70bcc988420d81220aac920400b91164194460906f0bd611ac036847101fa008c06d82d9041a41ac2ca805120b21f8417e80ed0ac60fac8318581087e132c26f906720aa0ebc00583e2918301b423880fd0046036c106906b0b2a0be482e858109be1982106c0fd08e24194028905900da008c1fa80db05124184076856305f20bdc82e905f03ca0e542f7900d0f0a4bfc3a187a1041a37dc2c28683094d158e832906f0bd6418403680fd0046036c16c88c10ac609ec139905f059a416c1558b769183419483785eb08d6014482c906101da41742fe8cab14ea078c0c1905481df03ac07788c080f301e400483dc91a317bc82e42bb8576417a467c5c70c5e17ea464c62f054d230e07680e9118341640288f9690e70b8493c4447888e418a401c74b0f9d186626983e0890b0a047cb43db84fa4182183cf97072a0b7c073827920b600fc18382a90556417c11e853d054241942f3862f1b16419a173d063075621ca0bec27f0e8a4182028c28120ca41742f7817d20d615a483183eb0756200c836846907ba1f44926900d20be0144143828920b61214830417d80a2417401180fb02fa41a423982e720be0bdc4fb866085cf417483285ef05ce418c1ff819306aa403482a8789265e111c265815480a30144173c1930ad241ac0d1906902fb05f48324051a0ba41bc83188c300a241ac1ff82871181014683788c320c641742f6819500a2416c17388c11e720f941fd878920d21d642d186190dd614e2028c051240241a41ed906491871a1c44548c1a0b60b9c65f448585ee026407d806d202641a424280da917b0dac0d648b786aa4172459d25300f522c60ac816125f641521d4c1f103da079c82a905720b232441d48f96915b05ac9a848a98c3e0a9a453c28720b5228e0098015029a4954394489d8eae419a008c7cf0fa2481c926814d00221ca244cc1e505be1e32449c45d20c90ede1db8e6a900701b471080fb032a15a42cc81b720c6335c1ba889320ca41a41d5845d07ce008c1ed847901b60b6417b82f920be200c82e4893882647cc49b85388fc3078c0f0905520ae061426f8d6e8f0741ac0c29334890b08ac16e845d01e211e423b906d20ce024c242905903ce17bc79f4519a0aa061483544858126117403587e1090a4ac495b81f103da) (q (ReplayFast.packedGroup 6 0x1bcc9a8858520b20564113839322560c3c82f82a9058903be16d8564818b21440f89054800b001483040c191624162002c043000a17bc8324051807e22ca002c00500e241740378660800b010c028906f0046002c7cb82eb000a036c062906508d60042002c2eb00163e5c22c800520ca00461fc8424800b002c7cb801100090146011800b1f2e0304179906901b603bc23b906520ce4f0c3e8924d1b1600fc82d827720ba403415d400b9116045c83480fd0046014482c806d20ca0464005906f08e6036c17c82f720ba417c80692ff0f42081c453400ba0ca045c8348687050e416c17381a3081e0a04005411981fa008c03685ef0bd6417483782f92621045e08b811b20aa0464832811f85ba11741f885ef11121f9495892ff1189046e16e88c300a241640f1906508ba0fc4675411980a24164003858f0b221e0c83640bf83ce416205ec2fd20de11e4836806b01de116411a823d20b6417c16d80bd0d16083205ec0d9075102ee13c905b0e7a1e9400380bd20aa1e6c05d81e520b102f613c905b0e7a1e940f780bb81ba033408c853d1126417c744820720b101f62f3843f088d0046073905902fe001c97d4005a0ca039c82c9055029a0014268819720d5001608f90550046230c83080ef20d201cc062906507f202fc05d80bd000a41b43e4807120ba17bc451801107b9001608f905500e6031483283f9017e001408d861900e22342002c3f90f9e4cbc903873f0412001403e414d823e415401180ef20d201cc062906507f2039c82c80dd029a2b9411392ef20da13ac269886723a229ba0a6c8c320c2039c1cf9058823f039c82c88c320c203bc83481591d1a0e7c97740c59f2e230c83080ef20d20bcc17882ef20de417482f85ed201a1e249979065018a0ebc1d5889c8237037407790690046230c830856320de036c832846f018a0ebc833411980ca14f40da905f20b60244172803f24f5041e32182d6818b0fe472f40c18206158a015c0c1004600ac17987c8818301c445b402ba0b241841aa905d1f2e03140a6400780560094003905520ca046482b80c108d611a4231845d20de41b48339069057a4374062c2f9116d03060039055116e0314836811b05ea417c17c906f0122030417890611186001c82a806703de4e6c0bd817d256e4a3c06c8107023e416477c87c7090905f608c905720ca14ec2a386bd20cd047e08d82f520be024406082f120c2230c003905500ce07bc9cd817b05f241bc06c80c520da046482b9065023e132c268906b0b3206942bd90670a761af208fc0511f2e046c17890611186001c82a81ef05ea417c04882f920de0334062906d0232415c83280c1020e39bc0ac8e8d036e21940d791e120d1046e08c9057023e04740188e211c3e06b408d817d1f2e419413e8864835b41bc28c827482fb05f483241a588ea3c9208dc0c520da046c08c905720ca001c82a80670182009401590690f0e11c482c80db03c603f47cb8161034a132c268906b0b2a15ec29d85470fa6419a0d2d065000e415406081071cde135404983ed1139046e012802b01ba03bc06d847120d1031608d905d000e41540f8906509a6030413e906111860a0413c81a51f2e416c01f807b0e7e031436a932f0bce42aa0d2c28107f23e5a006c5ef001a2ea41f14119800e415408c88b68237001c33041198062046408d88c320c20bc413a411b82320694003905503d2023c83280c1023641bc1408f970bd64dd208dc1190062046a0d2d065006211ac837811b85f209d208cc19d20ca001c82a80250056046417c811b08b2117406d90691d12040c07e905920c23e5c0a6c161060d046e003819d02320be40f685e7000e41540f4808f20ca030414093751f2d0466896809f0bf21b04090411785024172062c0c10a7a417c04886d480f333b4831404384fa4172003d06500f2001c83782f920ba0bdc82f822f018221dc03c800720de0be482e8069022e415c17b905f06d608bc17990611186213406c808f0182041c019878125fe4b3c93692b7052a06b4231861f0085001e062878100f2001c83082f120ba0bbc82f822f1065031608b905700f2001c83082ef20be0dac178905d045e213406c80c1020e00cc967926d052a06b430f8621008714ec9bd9066800f4194003905d00863e5c032811720ae01e417a905f11862134066808f0182041c23588d5074a1e940dc80c507260e545059058818b230c4394043822e415c03c800720ba0bd482f836b00a241641ca88c303f209ec82d40079186213408b9057011e0314836846d000e3e5c2f688c31ed2229a003c84d00d2045c82b808f01824adc95888d5249a41942f98043002a001c1f1927b099605640aa40c5829a01a4461884d022e415c04780c111aa1e940628f9700a2416434386de818b2134034811720ae023c06092b720ca21841fb906b10b220a203cc0c520ba01a408b9057011e0304083803103d601e40f681fb24ee046422c847908ee4e6c832906d20ce05ec2a0869f075e0dac16c842c823307ec93b807903da045c82b81eb018a4174047811b023203040188e211c3e06942f3906507de417c15383d70c3e18bc836906708d2150443643ef83d603040838033045e0dac434900d035a118c3c0853b20ce4b3c9bd861f05290f5e153862d0c5e1b1c2a784e0834b00ac01280db03f6) (ReplayFast.packedGroup 6 0x8f611e84db20e9089e07f8226857b13a408791108577052c1ab41b587162d9a035c06b03690a9667d850f14e50a8e30986111a590a5662e855718f90a4e62d855718f507560b081d484f70f1c861427580ba26c41e7423d813a136c88d82b1224504fe00f8031027d08d6066821e845f00c401a8dff079d08a602e890c834f069c114812b025e291a114ca8302522f8a106c059121908261bf838b1959081e0ed805503b1045608a898e83f7177450185c313ad07e63668bed1eee1b1a0f7c52509d107a631c844505a9001e00383d103d218543078dc483d30f440f48dcc83db190484341e98ba60f4488141b7806a0a7c15282f7046506d61ad846b0e5d06b62928f54834b191c712417d8df2392a0bdc6771f4237bc1e1902e82e31c6c3248d20829b19b4335413986ee2fb41a8411b8b9217e208cc3210c924ff208bc50b1a8d04162ad8b0e81ab0354095812d15bd0356591812917cd032e06a80cb0a1e145469840ef9672347a065c0d5019635da06ec49308ad032e06a85091a7102fe05f8aa7150e13c454940bf817e2a2c53f40bf8a0e1d7a05ecc130c16306a05dc3330a0901de03b80bb12ae1b941c588b50106310c30b8c78817701dc37480bd106202ec36786ef09ea02fa05ec077071601dc05f80bd0196154c63340cb8dd2318427a84a900fa31dc2db8ea306ba2eba05ec6e900ee02f405f8817019631845b084a90f2201dc3748a8b244620bc3d689270d9e1adc52c80b700fa052c0608c7709ae2ebc30a855d227a310c2a48421085e10cc88483150caa31e2065c6e91ad601dc3748a8b2446032c2b38c66819712a441787ad0d9e135c0a58a96818b2f7c2a540bd80ee02f405fc38b18a502f63d58df3017a01dc1c58bae817b02f403b84f5244620bc3d684a9102e1b3c35b80bf00fa0e2c63b835d14b2052c26b855d0a9210843889108817f154c1c58c66817b01dc37480bb8716318203ec6410dd21adc05d8e0280ef02f4603837900fa1ba46bc80770d9e1ae43778831105e20dc3f587ad0e623fd40918139155235440a584a9084605bc26483ed116a344a05ec07d0c961ba419986cf1af201dc03e86ef10621eac6c7834080fb1ba46bc80770b8a1ba46bc8db5017a301c7a680771d562e4c03e80be818716dc75140bba25e160203ec37b102e35446da80bb0c92357c03e40c186662c6c41891cc817b1ba46bc8077239236d47a686e91af201dc41880bd017f18446e040bd902e1fac1bc86e91af235442548db50d7202ec26490a500f902ee6da83bb077a344c32384952422113c7bf8dbd08422e4c6f2828f18f901f64038e971b7a191c21b901880ef13d46a84043886e281201cc64f188100ae326825d13c1005622f81f30f19004629883870716293a007c1c3220d00361ba83a680170bcc3488330800f0db439683991a5100160d8867f08ee18e2001c003000a417416f83da800b0ba4001c00320ca003482a800500161174235846920d23a24837802b20d9000e0069055116e0f6c0069055116e003482a81ef00163e5c032800501ba000c3c68735001e418c0088039007e416c11a8005019a032c0058f97000e09d42f3909d20ce1fec8324011801a41540f7800b1f2e019400280dd00061e3439a800724f622c482c80151d11003e0058f970082003a001c00d20aa000c82d835504f24172007c00501ba002c7cb8007002201dc74480c080070bf400582490516001402190591d12002c7cb809120be003c00180dd0a7a102403d873524ce0d12021c00b1f2e023c82b8003001a41540038161096e30ea00ac00b1f2e001406e8b04801b00540219065001a499c0028015020641a405e84cb00163e5c1f9845d1031003600a80430e6a001400a80ff20b2040c83480bd099603740058f9700fa41ac26f906520da11740f382e9001901f620388ac802b4194830807d20ba0b7405e84cb01761cd4933926f017e17bc394801507bd02fe05d873520c201f482e82dd017a132c0058f9707ee41ac2f784df017e41b205dc00b1f2e001406e800725f6056442c9350801b001406e800c80fb001c114906502b2001406e800b1f2e01f439a885c80fb02f40ac90610996001406e800b1f2e001c933879b10b209e408282a320b6419c9a6807d017502fe2349267000a03740058f9700ca0f841f183f3001e3a2405f878c817b001c0ab407989f6141c6574005800a4192008c04107fa162a002c007000a030c06280bd0996055a002c07920ba17bc0058f97000a0b744618010817b031403780ef08c602f483340ef800a01e482e82dd1186003205ec0bd20d2002c7cb929101de0fb43ab40ef800a01e482e82dd00163e5c46185a120de0bdc2f7905f201a1e24937932f0e6a0f7c0048170818b01e4330905c817b001403c905d05ba002c7cb88c307e6117475b4079800a0bf40058f97017a0be4837807920d221948324079817a0bd482f82f920de0014461800b1f2e1a1c13c905b052603bc31087a120ce1ce421f8078817b01c405e90692522419c83280bd20d201c4062906d08e2008c06d40c5817a41a4038800500163e5c01180db08e641bc2f582e1018a1fea05ec071000a008c06d811720ca1d1405e8274822f41942f3845900163e5c20480050d16230c3a2906f08f211dc339906d20ce4f0c3e892b1265e1e943f2873f1112)))) (q (q (ReplayFast.packedGroup 6 0x1c44094837500ea10f40ef844d0fe1018e388839f00e9009e03a8711073e1c44014812906ea077c222806306aa006436680750e220c7401386cb04d204a40dc839300e201b4037402980521c440948375037201d43cd8393087a01c4036802500320d641cf8283028610640ef844b08861fc4031835500df3b146fc8ee7007e0752031c07100de01b40318e951cfa39347488deb0126118c073803d02ce079493d82e91d09057e38e87f282531c441ac815f0f361d9403a87110252218c2ab892707420e7c763415f80ea1c4400c80250f3604f4094806f00da3c3c0b28201073e057a0b2cc25124e14743c241298d2a1e6c3be86d70252059442983331e1e48aa094c6950e221b5c03a839f003200943cd877d027a01bc036874b114a23c405d812902bd1d2e3a5888d0182227a3a5c50301761d2a34ac019004a1e6c3be813d00ea1c4418e806f110222e44db890502521d844c1827b11b61a523b0c28300e90806388806f00da0e7c7e24075805201d41008761133d01d60368071051600a43be820100ea1e34014849304011e362778249124e155c56388ea80eb01b4038828b0836124c03a91511ede009c1e3878d13b91e6e1b087108e97156c47542018efa0802132c71b1c89080613280290e22080436b874b105e1eb47dd836110a623ac4be87110e3a1b5c277851d11d623c4254855b0296223487684d68f1b1c4421e87ed12310806014820104c91e26124872e840301c40368fbb09de08023a5c06d1e8a1bba132c74b04ca27923a5c02900da1f0a132c0290efa01c403680270ba60994503874b11de106414589dd133e156c45c8039080e0f2a132c71100da009c20c826502e227723bec3590e2100a64c1871100521df41b083590eca239428786d7025a48b448a4785805225cc2ad889a8e4304b4916453b82c2056c6f3434382960ccc1a141658e421e14433415f82ca14ec0af47878aba0dc2388c711070e251c388478589ea218a3c1c26108f9057e037806d02ca3f2c0af8fb68ec3124c4be475f8e32126472247578666202a3a5c60513e51d1617e872f86f602dc32782d68e5b064472a47238952052c77047218a1e140c4c44711921e25ba382c1ed0d82380a02ec05d20e11bce1e38e768dab092413d46bd866a1eac7288827049216cc22046ad8e121c0c34c46978e121c0c34b46a58ee60b3a34fc09701b516a638185a88cef36442a98d4a8197192418240bf819602fa335c6fb0d8e199e25a866683df07bc25788ec8ccf12cc01b466183c620b232ec5c10cb3138417544a5894a1a72278d1cb1b7e36242788d648ca70b0c89846218c86173c14d86348c3314f431a45f789ea2dd22b6c4b50241152e04c856c81d30b7407480011465150e2a5854315ed17d606a8a23025e29222f9c705000517b66ed8de10c0a37422f0cb9d174618145cb45dd878230fa1adc36b06b5171638c84990d42114c07b85c4806711d4919803327bd17162298131089d168614d8246862b1c1c386832104ba11f418a86988b1f15545fb43158e0e1c3412e87b31c8a095c18a458b8cd21c822b1c3871899051e0a3837f0ac5160e568855517a115ee12e832120761a6412b847d1c8a0c5622483148ae3340c2ad8b188a77058c7d945318e0e2cb2240c5310a75025604a8481164e04a45f54567950e15962ad8a2489c319d4667414786e6051c1bd84e115fa156c65844e186f60dcc2aa84e08ac7051c1bd8aea8a97150c391454784a2096c01b454386fe0e2c584446f8a8611bc51e4543825204ac5d6453f87ca01ea29dcb310aa62c9a298c55b0aaa351a275cad50aa62b4a270c55315f5051e27084eb028e14841bb837306cd14b62968ae1025604a45f4452d950e28940978a4a828f13ac1bd81468a330dfc5dc450595d20e0457d44eb89d60dcc1bd822489d70dec26a44e5959a0e0456744e186f60dcc73184db89b62bb226fc55b15ad136e1bf84b6844b089425b44d589aa3ad459344d58ab63b32266cbff0ab22b6a25bd1570ab63a92242cdbf0a123592237c46f15d204b450b446f825e04a452941478ae612b40a38c8109c911ae6ad855b168111662b8865a83df1ba40f7444786ea3f4a216c0e926a102ae1ba80aa884b102443e436d8c9e0db208dc6e90235002e081800a88471be46d6426ba2b609aa116c0df0459103e01d8f6a843714a410d440788ee14b21e9c6eb07a50ff631f8a0287ef18f480c43ef86f234f21f1c0e31cb90f86380911687a71b441e942e585ca29e21efc64d17f102a605487d487bb0b7443b43db8c96124c1ebc3c7089d0f4638c8e82839b073422943c38d96268a1d7c2371ec90ea61bd86a4817b02f48488c00874b124c227439988f219f21b6c3c70f6502f61b68c1b017a307c1b18bb4817b30745eb80bd0c2222d4605436d86da0e5438c84990c8e1a841cf8c5f178d0e5638c8e9a86db126438c86470d2e0e5460e855d0ca20db42778371183d0db6323871911fa23fc1b643958c8e307c5f285530ab62fd456e86fb13320dd45da436d85b616c21b5c36b1bae19746ee436b8caa19646ea435b9bb637843298dde868b30b42a64341991210e406d43159eca0b32183c5c101060bc61e3901c85d718e431982e785ee19fa172c2e509fe29f2172c2e50a06143c67a42e594da13d453742dba2921a8216cc05d079d) (ReplayFast.packedGroup 6 0x3044494075854a01d40a38511098209644ab8d1b0c2e373c324878889831bac0f289570c2e130428882a500ea051c32482590f130c843a382d7009a1dcc145451186ba0a9628882a51136227444986018dae111e1998ed6854b144415286d10a2201d43758957088e079430b88a6888f18043688a8117c202ec58f8447070e22ca300c3210c0225741c389608c03008c47981710ce215f443c44478046111c479451180ea1bac288889b113a180428581e48c03180468d86171b9e0c842ad87891681180630a8d270b6e1b5c30084bf1d45144637585110dd6255c1b088a903ca185c8b648a9870e01d4190895706c232d44548961a44620c43d58bf316021e263c48ac680eb01d44ab884d86b21162290c6eb03ca185c260c38b190501d6426889b113a130403a8893025a1f32260c6ed0a16346c69384c116f501d644e80751a36185c6e785570a4236d203ac61500e90a964ab89550549255e375861503c9213637581e512ae18544aa884d08b125761c38bc292ab145c2858a80909b185430b86d1109a229e6068d5712aa2aba426c84d0716229a426c3330da2008c9158f17088e2132288c51103c9256637581e48a2313bc30a86170a1614446ab87d91a91255e37581e50c2a0d8422c495586663a1a290c5210fb12546645860f18910f162e183c4929f183c3058b7887630ec453b494d819e0cc24a3c0230cc6251a4a5cb7f17190f161e28e76928f1234722494581de182c48f449d8c9612724a0cbb718460e045e4493b9276182c7f1493b97b2183c60a419d833a0dba49bc4211ad924ce38e8770925b0f1c879456d826615b2494c50f1029249e24982870831249638e91d6923f2a946a685151509098e1318255006d2466840903a922f0de471249158a3a1072489c39d0b5d243e5d783811781242662784fb18a5241628384f507023182481cd5109f634ea03cc079198213d465948ff8c8a115a47ec0b9058e4282101c3f9200107de10181f703fa2a8a475c50b20351df64758d608bcb15744ef449d804617941e2877c891b127424680da91f70cac132486390c62f8208cc7190231219e4338a8d1a6523de50f855b150123c67b38cb491df23bc69a8503150523be28784f5151d23b6294876691d7156c5a348e989de1f62472ccdf0c1e32922e2c719116e191c24c8c050b891f0630a87c091b715446a048d99542141c54048d59b72155c6b048d38ab22c82468cbff0aae2f8a464c60f1b9109161228636888f1c6c33786710636111c06d48c5a19e3522461c6470b89230605680da841b113c1068452917b154c2ab8c668fb3008c3ec48b98a1e142c52047d98e321f6245bc7190c8e393a459cc9d0c2a32d2458c719106522b602f9036915732f42ab8cdc9153431c5e148a7975618545d840cb8642032a452c74b1c39228e04280da913f2f4c30a8bfc913b2f6c30a8c109137340c30a8d5a91272acc30a8a7a91171844445888f9a9a1564591488d8ab62b7a445c6111113155c2ad8b3691032d14353c55b1ab918063778815245620c42eb86a70c0121de43b8db690fb0bcc06d48778aae3572439c55b17cd21be5f3886d8aae300a435ccb90aae3362434cb3f0ab6355a433c50309ea2a02390c72115dd21966088d5b15661c8464348638ab62b62430caa10e4231ca2b6c1af0ad90b8e171866a8fab1f546a9485da29e2ccc2ad8d4890b3453c2ad8b328fab156c59e44af895e1f5234acbcf0aa62f42231c69508c5214e17e881890a332842a98c9c909b191c71648418cd238b241ac32b1067191c9fe41e590660e2c0f28833106a156c61e483587162b9a419c57103cb079483c838b03ca310c2ab8c3c83cb08240f2882d8656206240ec37b16e11c86287872090331c7410c800c900734b41c58c4a854710f461e41e583ca0e2c15147db8ae6381a1d0d24703b1041608283a08547346c1518d2a8ceb1f6c58546738ce619d406d42098ac60824613456386fe158a3fdc311063e036a3f8c0cf043d1d162a381d4872f2b1c36b82490e8a0e5a1a1c6e306851fb668785511a1507561bd81d483cb079462547eb827e0d423f2c3290cc91f6e58b84f516191f6632384990a970f4416d85b0803300642a5469f80321a7a335c0190cd5199e00c866683df00640f745478032151a1a0c01906810b6e00c82da8cc700643314139803204e2117c019045d045600c811485c7006417147d5803243020fcc01903f1053600c814c876f00641db47d3803221aa3a0c0190e810c4e00c83128fa3006472447cf80323402332c0190cc91f2e00c90128f93006471347c7803222aa2bec0190af905ee00c817a8f87006488f43ef80320fba3d1c01921391e6e00c8bec8f1b006486e44978032125a3c2c01921751df600c8dfe8ecb00646774761803250223a5c0191bd9070600c81c08637006418d40db8032036a388c01923a100de00c803688c7118c67c46958ab6155c58844638ab22c2a21ec55b15cd10ee8298c4a87432c2c2aa8cf6871b156c58a41058aa60412100c31d0e5d079662286111891075632780b705a9059605b81dc825315743f740759d562dea038d13b01ee0cc2037c0190cce10ec01b406d80320e32031c64b08ad00a60e78140804f006409d8ce8804b1c6442040198e220d8c00c87110f36009401383590285009e03180270052)) (q (ReplayFast.packedGroup 6 0x1bbc418855f08b2051409a843d0aae12a42db8c070666209a21dc075028e0af436b86ef1062205c24a83a30c8e008c21d86510cde157c22c843d0b6e188c21088c108a510f675580bc887701d40a382bd0dae1bbc41887ab0abe116421d843d0496394445e858c887b207c487443b892a1a6c01185fd1f6a09c420c83c1079200dc3338663035e10bc2a743ef892a1bac1efc6d906cd0f3625691131f790af6466807482770e8c452866f1f01046e1bc835d02360d4409d81150579046e362833b2221027e37490430bfa09e41bc80230236027c0138350871b0de401186e920860e341dd83c107923a5c3cd802721450e3624a8647089e10642108fab22110cde1bc802309de02fc20a841d0dd2014c1e090430f36009c859414780ea008c3238147116e0c1418ac66f0cc5051e26d8359028d07f6630850314b1067619c87ea828f01d445a8075119a051c0ce8beb070e2ef20cec075119a051c0ce8505164d067603a88cd028e15640ce8ac709de1f6425b83871aa106762ac81fd062a13bc0ce87d904962e0218ac3871ab63aac5c341fd96da092c65a414780ea23342ad81fd028e080e2728ae2828f051c56341fd892a1bac277850f03f9051e19986d70ab63eb437784bf1062209c2ea814683fb07f43ec86d90fad07f627784f50a0e1f6459441f789de107a0cec7d910b901d603a81f7033a1bac0038261040607dc0fe8075071907f603a81f7033a1bac003826103fa080e011864b21860f341f741fd8c2e07dc3078075168a185c30786a683ef07dc3e08075033a07f42e2846303ef067403a81fd03ee1bac0418359098107f61bb86490e8e0964190853d05ae0a2c1ae804c83ef183c30a819d00ea1bac32381fd0fce1bec2bf84b7062a478c1ae87e30a72088c0fb916b22ce068c101431590b2354a0fec0750b89067603a86eb033a07f418a81e50faa09742ad843d0e5e0c7419b860b19520e1c695433780ea16ca18ac1fd0f82067408c878884cb19242bd41fd833a01d430a86170c1e07f46e28d5d0d96193489f86bb10ee156c5a2892519ce0e1c6ec41fd833a04640ce807503fa099430786151aa60c84152c25d0e5d0996375808300ea1afa0fec19d0c92183c03a86eb054a0cdc56d8bff062a0c843d9825d07be0b5c29e8449051609941b3819903262f140fe916a866f01d430783b100ea183c2858336871b0e343ea43b191a6352a19bc6d71f5a04bc2ab8b34833b10ec19b819d00ea1bac47486750faa143c1d88361099a182c1bf8ca8887b2c4c3058b14833b0cdc21d8075033a24ec5d5837f0e3220d45dd419d866e10ec03a843d09421f5403a86d70cea06742d98fad097e182c75185b91a49067603a86d704320dd435e860b129e067469246bd9a3a06745bb44a1887a0cdc3e0443d866e01d421e87d500ea0e36250860b071919d64a8860b188d10f619b843b0e3210f461e837f106a327221ec3370dae1bac0f2843d1f5a1bbc41884bf0d7916ce62384cd86fe329a19bc43b00ea185c307833709de142c3ec8d5c866f0cdc307843b00ea24ec5d9871906fe20d45e243378c1e185c21d8075066e1b5c26689511736374c1bf8ce704320dd40ce44cd8dd609dc04184c18c1e185403a8c7f06fe239219bc60f0c2e01d444080750c1e18542668d53066e1302266c7cd0cea04bc19b8b3c88771bac266843b099a16cc5e7855717a516ce26687890dd6079403a87cd158e09243e0864b0bbe16cc75184bf0fab33f43058cfe8f831bac04181e48f13118c266c0750c1e23ac03a84cd0f12183c30b807510ee1bac04147898c1e18546a986bf8aae1f02266c60f00ea133403a82a50c1e185c43b8337098219d63e6812f15e20dfc58144c180ea32dc1f0c37f18ad0cde563824901c10a9630786150fa9067691686ef024620c40ec87bb0339051e0a38b4084ef1c6c41a407580ea0a942608d0280eb01d419b82a504ee185c1f0840199720e1c6b343e184ee0a9430b8be700ea067c1248ac70a2e0d8454242a587c201d413082a487c30f84104840104ee0f8430b89408bb70e1c61144018a16100403a45bf99b20dfc63c45218282000a200cac70492067a1f0c52100ea16fc200850b09de176c38e87f304321b2c3258e7708920f8449245db8dd610ee66d838b087514463f984491e911006290850b0a1e13bc37585110e3a156c33a84010fb60412290c2a504ee01d42df86cb0d7e14843c48e770bb6154c5e886fb124a155c7f0478984922b1a290c2490a411afe13b8617054a092403a86cb0d7e2b1c2a98bf70df6155c601864b12491afe13b861704922b1c44642a5833e01d213bc075005609dc27782a50fb21bac6cb427780ea41041308075208209dc12486d70dde20c43d5858c8ce32b1c5f5458d958e328c1c58bac84ef01d435f82768a43156c5638ad089bf156c75a427780ea1bac04182770e32137c288c50b08c5137e03a82770e321bac041904104922b1c26f42778dd601d404182a506fa41042c6864504ee19bc28842778d3209dc2fe4511a19a0f0a260c38b18790a9603a871b171219c4337894680eb1bac03a81e50c2a185c2908dce818712a4061407592ae11641ac8074828f0e1c580407592ae11644ab807506c2051c260832b0e361b5c2ab82a51066227a260c38b18a90a962ab883310c1051e6c0889b113a) (q (ReplayFast.packedGroup 6 0x182c4778ac702372f141c38c18818704e40d083a30a0e4562060c07500f20304061811b029e0af403c844f071a01d406080c3066e046c0a786d70dde07ec418882f03ea06843d581c70aae2f9c65c8d57072e429a1c6c0c1066e084403a80790186046c0a781fb057b068409c41fb80ea01e406080c3066e046c227814f0dae1bbc418882f03421eac0e3855717ce355c7d68df3024639545c141c79b7636c46a68c031aea16dc1998f0a829f0e8c2ab9158823701d40608337018601e4011811b09de472c1e3864b1cee05ec36086c30266053c3ba856d0242071c0fd411b889e01d4061807904f609241c68ac710d9030e0fb80c1866e01e421d80c1123e030c6ab811b17ce1f345638eab024609245c1872f06f602dc0ea8e55063a0bbc18f81dd22421a7a08dc3590801030e06080790aae37041c58c78818301e41c68337087601e4060811b07ae1ba42a980c3153505c6011851d0e3a0dd43f98171062e1c4208dc11b004601d403c83370182147421d8601057a124c37490ff186a154c82183c117ee10f401b411b804601d419b80c10a3a0d6421d849307de1ba448a9043050e046a1f7c07907de12443038dd90716322a248c3871b9d11de37480c38ae60f32060c43b00f20ebc22780c115762abc54880c314910306227807908ee030430085da88ef01d403c8337089e124c1d786d70fde157430086ef17de1c8c41740c181822f22227c35900f2111e223837f071633c2223cc99070e30da21dc44f00f210ec48f8075088e09ec1248477158e292223bc0790aae1804601444f80f210ec48f807508422f9c36a8ac6888f01e41ac85570b7d10f60d78f1a887710843758367066e24cc03a40c181823312210c07504c209ea1f7cce10c0e339a1efcd7d0c0e360a1ebd0d7155d0cde03c8337071b31641c58d66866f01e42ad8af307162d2a0fbc0750a52124c3b3406380c60cdc0fb860b15b60db62ad8be2866f01d445a806303ee184443141f780c601e40f7c87315bd06b61c6860b21b5018e0d6833700ea07bc1eb860b0c220f7c6a983c704f60db40318249261607dc56343df8ab62cf436b83c704f643c412481a7125228821ebc1ad066e01e403a86d707be2c8c6ae860710d20f1c1b690f100c60f5c98581f687bf01e40d686d7066e01d42ad838d078e09ec87882490bea24a451141ef83de22d403a43158e3a358a0f7c1ef0c220c5478b87cd03de184418a8f17035a0cdc03a802309de1bb44338415122a1ba41e08053010a410c01b84b111f215742bb80db04e617f4328921d10ca41243d44315835a0cdc476807483df06b419b807900ea1b5c18a81ef0ab615541eb8d4309de0ebc256857311f10f5e2ad80bb15090c5636c83b107be0f5c18a43df8dae1bbc41883d716462d2459f8b2b066616dc89943d78ab610021d8c71d043a437a1d7c5f71a6e143c54843a39b62181c6db438d968a181c59f433780ea124c0d6c07900ea0cdc0ce88b503590cde0ce860b064f0ec42ab855b16690c5659184f5165505c628e848f0e3a05c447c859d074d0af68868c0c83431ba40d041ef9646111c51141ad8c2221720d0c023035a410c1e083c9006e053c0f7419d9112223a0b8c6b70d822fc20a3cab3070e299a09cd1cb0c22051a03cc07900ea04e40b8849500720c841e5869b1f0606820b8c075027201e424a80b706f60c8418a869a827f181c112413980f2192403a813909460c9c298869b015e0b5c1d782d28273067406c80790c9201d4248832101960db47c1869b089e114c33783c1079204e40b884ef0ece03ba09cc0230e8e096409c835d027e0a9a0b8c075092201e4190869b0cde45841b680cb0c9205c43758337059e092415e43378a7a194a0cec07900ea0db403c832100ea0cdc24a869b1b4e1c1c1c6874704b206747b2438d80ea23344d2833780f201d4043835d119a032c19086491b4e1254383833704920e3420e84ef057b166c15e438d80ea125401183a301b50cde352828a862b0c8432482d705a6094468242bd89be19c2112c5610cf502a60548c54828f35cc46240a986fe32d203cc075028e02a43228079092a09ec1e383d704921084130822509de1052112c6d70dde20c440b8ac716ad02a60a3864500f201d4054849f0e32009426e847707b502a60a380a900ea12541e38225082a0bc42e186b5092a19141eb83c70dd613bc29989191f061a6c9bd86510f0e0f32112c0870831051e03c814701520894416865b0c0e19ea112c079028e01d4466865b0c0e23520a3c079057a166a077c0ef0c0e027a09dcd5b0a1e2aca054c0790b8a01e403a813b01521df4303914f1b6904ee15e82248153125413d83c711fe015c47e409f8f26236203cc075116a051c03a8023013e13bc03c849f027501e604f814700ea1bac03c849506ba0cda03cc075013e1bac24a88cd00f20f7c4818557217901e637583df00f224141bf8908813f01d404f8719004622dc18a8726813f051c03a86eb07de027c7a68647092a0d741d180a90a6610ec37585331f0102a601186e91e52410c06d922f015a02a41e0913d006d027e03a814707de0d7415e86eb08b2027c299838d087719bc24a83a30046228c20e438d892a3e0204fd2231062205c403807506ba1ba404f865106e215741c683cd070e364c89243ef857a01d41f7843b0dae) (ReplayFast.packedGroup 6 0xde606c865c86ef06e4237435f871a13d4894435d81622f2a06bcd831916035c60a4351a1fa2f9a1a6c47308f238a21a4c43703da0bac23c834485ab19e44d9424d8456093204fc2d5013e143c67f43418e324352012c63d004907a614d81e88673191418241fd867207f219dc7110b610ce628a84fb14a90a761fe8016851b1a1c15942678a620a2a130c7f509b10326064808884bf3d847c942599ab214246d94115806e045408784e684a711f400b422f8be643820ebc47905d5071e2ad8cb6836f10042ad8553165d04fe2ab8c72820f30bc2ab8c288167236c33b40779ff23652013c35906be009c130847d0955009e1ac802700ee0d7c27680170c7a1be411784cc80ef0d641af84ab06b2009c03b82590642041c09f80b7016504fe283838703ad01de1ac835f00ee13b2093c4371e3e0d0203bc35908b212c409f8359004e20141fb8657119e01dc2ab80c081533cc40e34081870e3782013c35906be12ac3c1802680c33ca421b82ea804f0d7c01383590b3d01663b98126804f0d641af84ab082e009c25883790712016412c83510d8a1ae479982590b8e1cbc0ea80b7015209f44678c6c80b312c41af835d0d9a01641298349004e0de41c4825f089e018429984ef0492171c37c8359036e13043c285a503be474c04e80ad0d8e19cc3678e73051a157c27686ef0f2e20c2030c6cd00b212c41bc828706b2105c1af84c106061c7a02cc4170962009c2e3837906a20cec19c81b70712016401b808100c1091e2e382671ce5009e258834d06960d3c2e3841706be0d643668641098224bc38f8493074a009c1388247053a10f41bb84af8c8202b490c8453086e26b21bbc023095d0a7e1bf8cc8820f0ddc083405986760ce4361837907120a7c21b8058887b171c13885a0882f0d7c1ac81e5087a13b211ec23d02ba105a21ec6170c2a10f2258c359099901661bc84b100b23ff219bc14d066d14c602981a31dca022204cc5cf01310cc689d833089c31e8c22944ab802e13b220dc5c709c23a7c31c423b944e115204cc06d0476026420d4435810a19ca1d2c3c10c8210d41d243af875e184443341b7836e12aa283cc7d06fe3372067c0cd019e19fa11dc1b100da18b431580d1047514161798330826b04d41c583871855140e6918d2d0c0e346a012c669004913ae8ac8d64853f1904502829f0c65120e24185ec89cb124c320845689bf181456044db8c220f5a266c5430ab6030225fc4c1002d10ee25f843a89831be440d44bf8c2e185455744b781b22532258c79b036e1b0c255879a8907120c30586111b9112be33985fc8477173420d823b0cfd12ae21a8a04890b121456044a5892e1072251cb8f1705128616682d70c8620f223bcb970c262e8a227c6f90b8e204c2578036887b320c1c58dce88772b043098ab088431e8c502417d8e3605f2002c0050c690a7e17b829e883718d431b809b00d910066a1855516450fbe275855b1b950f6e21981af006d0f3639783cb1efe00e411b87d3222626d21d1cedf13550e5e7bd8d3f0fed0e3661e84ff189d0d5e2c78ade866f198c34e42658e32099216ac09f14ed0af67bf87a3007103562fa80d5150909be26c910f099108be366891683f71bec40d41c78e321292016c02d038d07e624c90b483671c0437f82d703660b52050c03b014107de1fc8eb681771b5c05d41c7803e08ba0d4c0ed1131068628e87ce82e323bc6c2414f80461f1a0a2c14509ea143c52a414594a6140c62741398c9e02bc3ad412985ae0b5418882a6824f3d942fe41258932191c4ec854a816715642a1406181660182060c145070e4492054c3c1079207e204fc50b0a2e2a1203cc0791a1213d4681407989fe142c69d407584de356a031cc510aa2314a024c6f10831005e09c80c10c16184403c80750dd6005c024809f19a5012609c80c10c2202a4024813901821844054860b1aa6053c03c8063002e01d40b888668153005c0a7806302720304305861100f201d427a80a9066e0d840d08cc3070e3602054c86703f611dc0e34017829e018c0dc8139018218440948125002e01261b080a8802f1b5c2a9855717fa273c4e98daf158e1f343778049097e049c4188ea30f7616f42dd80170dee49dc3bc824f18e60dbc0f581a8824b04a40a7806302721b5c060860b0c2201e40fd86ef105e473c0fb899517c2352454089931aaa0ccc56387cd1a7e012409282bd1a661ba41e6855d1faa356a0fbc55717fa1804550412983ee04a219bc1390182182c308836119be0e1c6e44129829e018c09c86d70182182c308807900ea1bbc41781fb025226545f08a81132635541998ac70f9a012409282bd1a6605c60b880a8857b1ed40a5835704560ba439487810dfa16ec255872482530304308813900c601d415e8aad09262acc32a838706e204a453342bd8182018c09c861100ea180405e8493182219541c3837102522f0a0fdcfc11aa61804555409f857a027a0e3c5530a1e2a620a7c0c10272053a0bdc3871565053e308884c827301d445a807502f6021c060860b027210840a783c709de106a0bdc42100ea01e4060860b027225140a7c27b04922b1c468413980ea22d403a892d00ea10840318023078e0f6c3258e7702f61b0435a85c30272147421e88748273108403186cb0c9601d41e38e770d76249413d82490182))))) (q (q (q (ReplayFast.packedGroup 6 0x376a1a8c6cb06a1111e2ae84a9068510f678b800b0a59106e4978672800b06c417c853d0009048636086c302410c0e2938302848b181452442138426303a11ec23d045f091411743c58dd6080c1b34263802e0d6a099c63f07fa00ac1e282630266077c222841a886b34ac1c58c4888630a3c789878a8193171c425401b803603221fbc1df03b604446a74237846e009c13443498c820d221edc3c701050de644a83791d3d0f2612589c2877f1c741df43b194720a3c53143afa1b23ffc0ae9114874b11cc33f43378c7e0cda152c31d05490e8665d8a38871b11e430141f983f2001a1b6c031003a09a21afc43f22810d5e23982ea81af035c7bf43518df218fc49243458c8a3e8488c83c5006d0cde2e0800484e310cc1384327855e466216cc5c103d90b265a08c11025e356a138c4b3187e2e842a441278c82049a122c0030be60ac487741d38b8e074a10ac3cb016e1cbc400823703ba096c1ed40999b86155c6b440618c82018404c820e80c3190403080999c2606bc04c42139842181460b40cf819e1412107ce0303da010c83d801883af190470184370185074e33985fa83372e4c2ab8b86826f0a6c037406d84262482005c00b0ba601b424a895680db01b400580af002e0c841e580390c5e1a6a036c00b00da125416440ad842e02b2036c2030dd6009c036836680e30f3c16c90a880db002c00b8641015e01c41078023217201b2056c6410e0e074c229809b08620cda036c7c3086201b2038c5d312ae1d9c10186eb0016005c2e980710e0e162c2cf40718016005c85c80af010e06440ef80ad0046190420c844500db0534122400b815e01c400580170ba601b41a2891d004e3dfc01c8431064e035e05b837b1caa08cc0ed406d8016080c00b891d015e01c405b837b042a084c09b8e55026601b406b8493033638c4790419b993e0dfc1af407180160b2424982c90016005c48e8071042a13bc2e983af0336184437585d309b6143c275419b8b8e333421a841c80e3174c00583450ba6255c05780170016085427782130b621c1c76485ab026e075c01386410ba6021c0cd8071064a43c4222827080e30854277800b0406005c05782130b621c1c09b83a51d9216ac0eb8087033600dc03690f100e209c691881da80e319040388445051609c4061419b82660e840cd4215804e002c10180170dd624741b380af042a02dc1bd800b002e174c10981371caa076c088806d01ae0d16249895681af0dec3208f7f01ae0af2193c74b0ff60a641e5421584061bac013821506cd0c96134823710490b262e98956842b174c4ab800b015e084c01380170926437c4438707123a04dc0eb86110dae1bbc41887ab094637cc1a841d78c8210dc2ba8453015a036c32c86c100da06bc70940c383ae18ca005c5d30c2a2564308800b0186247a005c6eb0406009c1b385d30dd602bc10180170df218544ac808702b2002c05b82a903720854164832480171844193891f00150c9e2e9861512b21844061800b8ba61bac10180170c82009c30a8959099a171c193843703da010c20d8657071a01c40058452864f184403b43258e3e06f210ac1970e59080e013811a80df444c037411b815e085408d80af042a20b405782150e3a08641b086150c22174c4ac86d709263b1c3f783af0aba080c5f38bef0dde12a441787ad0879080e10a80af0c2a174c4ac84930fde15741b08375002e190438e82191d8e0ebc3088203242a133423783710ca2206413e85fa842b0d8400b8023015e174c19280b70c821f7c1ba8215101d0c961b08325002e185430388cd09621f745bb8eab17a90c961b08611123e0d84308886f0c223aac3e68b83025a28da030c64100c108ce0888cf2842b085432780b7063a1f7c1e5829901b610c44008039091215f41198f588627007c09442c99c2a1a4c723429f8c8e1c6c90a42038d661fa209bc137215107ee320843703da19cc17541e9821e41fa0e3cb610aae2d720cec0b710aa0c4c40c411b816e193c10c837506c2203c3ef40d784a207a206ac71b06e607ea057c027015e03543088446815f18542e9895901aa005c05786690b8e00940f6829f15fd02be06a86150ba6256400b811b01ae181c0ce80af038e0dfc634855118e9071e3ec84ef0a521f341c38094815f181c19380af0791067630381c6823703542a140d781aa1844101801701ae0d5c00b80d7023606741bf8387177106765df8bc0823718542e989590c0e005c012811a81af181c3088941086e0fdc1b640af93b2126438c8641086e07ec22980af0592053434e40d5804e184430a801701ae174c0ce895911160dcc15486410df20e4c2c2871d0762124c387814101aa39b418e8e6101e20c3c2c98486833b1c6c192872712b1035e06b8611033a233430a8462836f37a45a740d78c2a174c4ac83b101ae120400b86110ba60f247188c23075e11ba06bc6150ba625641d886070c22035c46681b681af005c1e48e31086e03541d780d7068a17943f041fb8c9e10dc0fd86af03da19b40a6848d1c150f2621b88c2816b02d41e4871289eb18f41958304899b181c3088fc11d562e6a258c63d108111be7558ba4889f22e4521443d97de485c52444178dd6140c30a88c886f318fc1bc44018e3a244a1c6c027226108e6013823880d70fac03543898e3a1442037ced100dd) (ReplayFast.packedGroup 6 0x398c01b40a98192292405480c9149200dc0668a4101a2184c52240d181a200da030c061069103460668a410c76291c064860d1491033687484930a4e291c0668e17148903360648244815302a452540c9819a00da05cc669019102b601780368153185c30586111482291c45a8a4481073fec0ad8fd6806b44dc2ef402f81520e5424c802f0c8a1c6401a8b1d1d7e11e41808680806b126438c80ad01060f6c01a827a815b02b48208499005e191438c80d10226099488c80b881a302b4054871909320e5401786452082114c23a84dc815b02a41ca849913b200bc32280ad08a611d4458831b095502b624c86450e320b1c35040a98e32191405685a30d420a0c05440ad8c8a1c641e8859d13b20b6a054c02f0c8a1b2c38c9041015238fc220852b0b46166435d86a1080202b43f884dc815b02a422086bb0e32191471f8fcf1cc6168c2958155163a410401781d10392048405683448153034424c80a9032e259a068c499208200bc322871901a202b416d40d189321c6489a40a9815240ec06880ff07b6087a068c32b015302a401786450d961c641cd834109320f0c35d807f0bc6111468b8da0815b034406986808153410419c802f0c8a020c054821e805f1c6424c8e45064200bc32286f90d960e7438c84990982009c056837c805f170417886cb0e3213041ca875f004e0c84195802f060e0df2089c0f71871043624c8036820f1c6401b40e58a5a1482070c2f30d1e074c33e40df809a0fda06acbe721fa00dc4a080d50c961bec365892503dd03560058c0c80ab015408881cb0279033652688b1070e0cac51f40c58b0a00da01ac6452111008601a802104d1030e7e08212816711cc20a40b18dbe06a43ce407588ba0f9c03a40ab892600da051c22d01be2022038c10f009e05dc0384099831e1a3203ec07d228e2ac203ec60709bd01de48f848480eb039411f80a280e3009c0a1406f858608da01bc03700de0e2c1bf88aa80df00dc08383870529018621b864103da075c06182eb0d62153423981cd0981017623e8039886e0de201bc4a3007200dc030879100e100de0378039094600dc1548061002e10dc02e8379093901be030820300ea0e2c03740718c8e1c6c8ec8017053e1c6c086820f091a049a030c36305260e2c04c4039804e00e41b18d4500e202cc0cf806080e30d8c6a280390c0e0e5c070860b00ed018e30f8016807300e41b18d448073009c01c806182360e5a01cc6eb0492009c42f84a306ea008c00b830707fa01dc1e38ac70c2e182c3f187ed042204ca01bc0630c9e128c01b837500c201c421b80390f220354058847300fa1c0c35786590fa101f621b803906ea1e44058847301aa02dc389805d0df6193c062804305d60a6c03e80ab076e0d6419e40ab8c9e035405581fa818b1b0c35a85cf0c5a0edc0ea40b1816e1c4c02e84370df6193c0f686210c6e1b0436186af0d6a0a6470981c1076e1282030c0370946018c15280611a8a080c1cb4071806e128c03182a500c201c403a8203013101c6030803700e2080c1c5829280e300dc2518063054a018400b8f9c80df04fc62a4063838e0e2c0cd406186c600de01b84cd00c23acc14983810131018625180170c8601841d18129016e10dc3bb84530c221854435849503c90186251812900160e1c03a4037806e133202ec1af096a384a01bc06307521e4401b806109460dec37d86c90252193c05b805d00de177401c842f0ff61cbc1288547079a17440d7858103ba1b9c089406f89461e4424484970ff60f2c397829700de0d7c1e081af0a8d01be397825b0cce04a41bd86fb0d92200410a84330772151c0d781130dce031202ec4a3016e193c3c8806106f61b2402e806f1742444c038823b04e2151c09c4071816e193c094837b0df610fc2a486b70d8a3a4c189890c80df04a41bd8f7f007211fc1d9842f0a8e075439781390ec9017625181290f22018437d86c9095a3ca437387fb07961cbc121883d04b603342538f7f08fe0af201bc6e500c200dc3b985ff0b96016201bc79100c2009c2518037222601748af874480bb128c030803722261e4437286c900ba01bc12d82e280df0754251403780de00dc02ec2511f2900de3c886e50d9201742e48071035e00dc2a380b1059a0c441cc80b584fa17f2038c6c10a9e095c1e5405d86f61bec363866b06a602c412d805d2572081c166835d044d01be372802706f61bec36486c300de0cf40d7811302c901be372904280c3128c364877f0f22018437285c71e6601bc0218643004e0dec37d8299053602d4335825b00e102d619e811d1e76044c3e18fda80e30dec00e80b1067a0b5c363876106a6076a037c0610b8e1e44251806f016a0c7c0fd40618946018403880b500df096c128806e816b190c1bd82d705a202c409b40718f22128c18f80710d8210dc38281fb08e600e2038c54908721fea030c64309460dec05b84370e2600e406184710d82018405a88af0b9a01c2031cf4d07460e0403143a98d92128c38a84b309aa0ea437d84db00c722f403144db89460ea437d8f4d07020e8a26ac94b0c8e4352266cb6f070e066a259c4b309460dec1bf8b6e8967128c1bd81c6894713541c58aec890337a4124825288df1aec89f4257885e1fea0e0c03903821522094c77f016e0dec326825d04ae04a2231cc8d0716)) (q (ReplayFast.packedGroup 6 0x327c1a682e704aa067a0dbc1050d2a0d4490e84c3018104ce2e088030c7e00d401386d70dde0a741298fa1006e06dc099884700f204141a8885080f3453471886670eaa01e20dbc4ef0df22eec22783bf062a10fc399412990061b5c2e081290dde44fc5b585c1227e0d845164129804e20c43d58129049209740db4129900618fc21a89e10252182c5bb4129825215c41c582a2801b003417f87e48163361c1c58c62805700ac05841bf80561fe2035c02b00d500560158014802700ac00941af80560fa20d4c02b0e9d06760158f5c822700ac9cd40ef80561ff2012c0251b560d8c0778cd4804b044c68680251b3a066e1e3829c804b00dc0898d0d002e18443038da9004a368a08bc77f002d044e0898dab06ca045a089c02717f6044c30b80170c1e18546d4863d1b4636746c78ac6822f045c6d58027153e2fec3008d46822f2a7c08b8d71004e2fec6a3812d0952044c19986e3029620ac58d87b10ec61fd43b7826e822f398c8288d988227044c54f85170a2614046d58d991cc635c2089c11706ca36aa077c37f18e1038e071846d08be46fa071d1bd08c24712066c2ad056245d2049c093055e0ac479340939dd60ab477740918e061c2c1d3882280b720441a7805a811f061c136407780fa01dc07780750c0a118a046c8671afd012e01b802b011a023c53480e3157a009c054887f0ace080451c80931562012c0484093811e29a42b383750e3a1b2c32590d51fed024601380a9011e29a4071808d0ace080451c8abd07420d1c09b87af0616214c159408d811e29a40488027150e15941b98219011902460478a69012209dc5604091804e02a451c809101c62af455885b70492024c1a387af0616033414684308127009c0488a391562038c55e80a910fe00ac025c04b026d0246124811301261ebc3d4830b0f7203340138091004e02a40718abd011e29a451c83b105660dbc15b82fd037e206451240938492009c04980a88227092401380a9107e023c534811306e611bc1df4113819a28e43cc80e3157a09240478a6905660bf440c856681c7159c0478a6906ea19040718885150e00dc2a9871d153a476490a84370646010c32c819d0226036a071c037011e09dc53440939ca204da048c1290a59023e56183810199023605b880e80bb1c3422691010466077a015c05d12920dfc015405d870e00ae046809300ba080c4f58093005602340478027039a211402e8203137a005c31e84b11262183c0718e2d09ea194484589d2805700ac02e8093011a080c4f1408d80560244013890100ba094c124825d011a235a048c09300ba23ec5c48091002e0a74258843f089224c451881a88123094c02e402b80ba024c101808f002e00ac4de86f9033502360468091038100ae049868300ba080c30b860b1262009c0d78017011a024423e82490056071c0ea88ca838f017430588b51261023e02e809304060744013808f035f23d402e86eb0236185c14e83c711cd023e0e8805d0126080c02e808f0122071c49880170c16278c49f81af08f9071e0e981c700ba023c04680910056067c1248241118e07560998799056d074e047809113d625240d7819e83a3024c0e88b8911f6017400b8253053a12c45188449126210dc0d441d180ba024c10181d101c6005c307863d108224c20e8c8cd012507363dd84fd03a216240e641d18f76246c2c484fc839b154c49141c7871624aa0cdc5530aaa19044ca86cb1142249401b40618e3a0182049c093067e01740e3895b02661ef40cd41c7801601720e0c3691bd1066e4718589122101760e0805d117e066c0e0c05d0382071c44b855b12a5071e02e83811122156c48d41af8492090202ec05d038225a44a183811421017602e80368127009c471405d8d921c5c02e8423037a024c04680910df6151405b8e35038e390202ec1c1004e0d940e8805d11c6237c1c0890a80bb024c046809103a604b42a981af1246231c48881cd129200bc49f82b50f2a1d7402e86271271074e046809110b6213c42b85890f7e0c2c29b82b510e200bc43d41d192a60dfc48d41cd811a02440968fcd035e24aa0e3c9b5246507061b181c11176156c4d041c1838200dc4d08553033a27220e0c8dd038227fc0138907038e1ea41b08883105626820e3c08f0f720dbc4a141c191ba00dc046809106a2279c0138f51120d06be70785888353024c046883b2129066e2ad89a6831f39b473086891ce905de12f83ae82cb02dc0a0415b85ba0f8a0a2c15b0c2205120adc15b029635ea0adc60b028b052c1ef414380fa009c061812d09d64574507407d80fa2ad4555861108c504fe38a86491a2904f60658036826f03341b18a65070e293a066ca63026e0334530861114b6094c0138249015205145634139804e0d9a066ca63002e033452d86070c2a29745288025006d033609b802f14c6094c12481fd158e033209bca63002e00dc5298e310aa6295a099c32f0901046608c8a3b06c60e1c515412787260042090c8e10791028e01d80a2823b0ed41e7411b81aa3082089c49b095d03fe23f842080eb1e4c12c4047808e01d2071cc451a36038c1c08ca481c70d8c0f2404b849616dc19a828f1ca2090440587af00960c2c3b685370566189431480e3037e0bb423381eb258d034e51c8b55025a2e12068c5a70991033601380a88193) (q (ReplayFast.packedGroup 6 0xf120d5c78f0eb21e8439f830d085a0e4c0ac8138830309e477d416b806a04461fc84091ed901860078e1100c200d4081c3f11c1101860078e110d1603c42f386cb07ca018470a81030222186c6e7878f0f420e1c16f830c8223080c01b85291045040e1f2800f1c221a2c01086cb0e161b2438486cd0c3a3734406926704f237d40da90f705ae38242228ea91c1901860078f44805b1abc3848017000a1862007c06102060604016800f00461292016c6af0d560be42fc802c8207003c0308035022205640d5816b0892040c0d684c483570ffc2018e1482d738142058f6282231b243658823006a10ec00786ab0d9a1ac406d8473022211fc13a911103560b940aa843d1fba0e2445740db8d961b2479a8006801f036c01a811100c2008406d816b006a112404881590322008408181ab035a38046fa800f1be106b601083f905aa3d0c1588ef48357399c1fc8de681b7008c03080210e161c240c081ab08e60be40d680db05ad06de2eb8ec0836b37d42eb8e04835b06040d581ad05f211cc20686ab0e1206d4162863108aa008c06dc0f901b506d60c081ab05f211cc0308709126a06d42218092836b1b2c0da81b7173218445d241b78d96157c101838b16c506d636481b5174d024e01080931c6e38ac1558e32835b0be41d241ab8302018401086af0d561c2c38485f9035614f416741ab80c2060435586af0bf21c2430c80210d961b2400b82c50bc206861ad81a0805b1b2436580210d5e1c2c38482f5059e18d400b85e1005a06867ab8f0305563cf20c0c061015505ae36485a302d6060429c419f8d92168c901416b8d92197c2d183ad0a5d059e36485390a6a16541d64133831600a2055c0210515018635786ab0d921c24030843f04f217fc055846305f611cc17582790d921aac35785ff0156118c0d882fa8157018413c86ab0d5e17fc21f80170d5e1c241ab863280c302ac03041298bde118a07fce670bde396a03cc6cd0d961b2406181430dae2052030c111006900b635786c90e1214f431a835a804309f401686af0d5617fc01082891c11008601080790d961b240038691005a00d41f882891c21008613e8f35004201e401a86cb0d92001c17d832108c618545ca402d80f200d40168079004200d403086c90812102c1fc8f711eda14d4224815905aa38f2016c0730221008603c80350d961b34154802d00420a147ac8110805b00b407f828900f200d40818449022304441608e0882230fac1fc8e04820738f41fc8de281ff0a2407f8079006a38441fc8f6c81ff01e401a8289044103de1f88034819f0fec01a402d819e0274154802d00f200d403086cb0d5e1aac36480f71eb6100c1ff8e091ee209fc29785ff03f100b603c803507f2027403c80350d961c241f583f101fe3d7c708847f005a014c27040ff80f200d41fa83eb013a018436586af0d561c2c36486cd020603dc7028ef31ec609fc29780990b4617fc7868e6503be3b3c2f781c3159503de03c802d2271033e04e8079006a1b2c35786ab0d921c24067847f01ee0fe4016811104fe014c2ff80ff0f46001c00b845308c61a4417d41119bfa0abc6fa40cf80f200d406783eb01ef3bd41578f2e819f3bcc1578f2a80f3008c03086cb0d921b340678129051204cc07b8141087a394c6f3816102aa01e207bc0cf02520a2409980610d921c2436681671be203dc6b78deb02c614ec70a8111039606ac29940f7851209f40b38df9025237c4067813300c21abc355870b0e061b247d881db033e03dc6f581631c2a14cc0b585af034217ec1c6887c834338242f7814b016105ae6fc86cb0d5e1aac364849f034238220b3c0cf025204cc13e806102ce3b140b5819f06aa39f20d0c5ff0bde0514231416b8e16394c0ec815d1ade39f20b3c0cf025204cc030870b02c2059c0b581d91ade39320b5c0cf025204cc0b5816101ce0a0c1f280610d921c24366819f1d3a3a042998b650b0a1cec3a181a10222072c0d5ccf301b9068607381b90d9239e40f0820b072604e20cfc70b0d9a35bc0f441338d92012c13e86cb0d5e1aac384801710460cac194807d083617ea094c0cf0d920e7c09c40cf810e033c01b848f0a521072067c3610d5e1c2401b821b0a521f2406787fb0662005a067c3610d9213b2030c0610d5e1aac13e85fe80f31b2c36486cd087a3932030c06105fa1b2c36487090d9a008c03c8463019e001c0618129063a050c2f0819f068e1ebc3b5830b0572027409983c90776037401b413380c201e4099419f80c21b3436586c9018601e4067831d0bc2092c099c6cb0d92321436486cb0716120a067c03700f2018401186cb0d92001c241851d033e033c099419f863e0c443a041338d9a1b2c36480c3000e1abc38485e1026644ec1b582831e06092c36941338e0647bc19d41298a4a021c8a987e480f3008c00b86af0e1244ec03086cb0d92001c13580370342156c0d640618d920184195813880c30cac0308691116e00da030c32d00461b24030846300f204142928404820b182401a40798d961b248b440618d2e1abc00b81ab029900d61048363100600d400b4039809a1a340ef403583ca02b42b18803004e04a41548133106220bc3d591cf006e00d4104863f0b820d4401c89e100c2041201cc24900722b1c2c1403589de170431f8035036e38c40f6804300f2) (ReplayFast.packedGroup 6 0x185c0ad402d805a00040158183031a1dd2016c001033200ae010809080530634738401580021b340c68140802700dc00080210e161c0c38486cd0b5e16b407e8413033202641438281009a00e46e382d7072a11542038093084e39847328e571cb6000c2eb824c800b021c000c001021a0012007c4f301e5002636480bf093e0b92002c00100424512000c0370056002400a817f031600b401a8005001e1b2c38186cd00da004c00080af070e0b22009ce5b06aa3932000c0130052003c01680010012056400a818b032e161434580211dda4d4439d87491cda3e1c261851a8057003c016803500120d8406086cb0e061b2401b855b00da2c1c0058b00802b003c0168035001200dc3818920801300a400780010026002400a868b0d961b243668ed9087a06e42324015801200a400780130d961b3400a868b1cda050406b805a801300040168013000a003c36486cd00763c640048e6d028200f40dc81cf1df60284721400980121b2c36481428013003c002803b000200b435786c90bce2124004803d1cda00ac29980bf1f0d00f60108eed0d961b340a0805b0372073c15480471c8500ee014868b002500ae36586c90d9a04e410c843c805300a4010870b0e060e9c4118013001e00140168001005200ac16e86c900423bb40ac93510e7a1e9418680810042003c0008eed00260014016802900560b740ac93510e7a1e9418680350d960e1c6e78607035500ae0108eed1e323b14028803d008200ec0158e5b1e1a38bc0ac8191088a4d4478e8f150e7e164422d8abe80a301ec39e87a50dbd00ae36586cd007a00ec01f8e5b1c5e3b9c0a08055103a016a014c021001e0004776802d00260014015839306c2015c154805105be0c343d08739081e01ec01e802880a31b2c36682dd061a1e8439c8b65081e01ec01e80511cae0db41aa81511c99015e0108eed061e1e8439c840f00f600f401480e901fe0146366814102ea073c1aa8e2280531b3471780291cb500ae0108005051600ac411800f000a3c6401080011dda00b436481590316065c9a88e5b1e3a1cfc0798751099613c42c28486808f00ec73d840e80571b2c364800f002600b401a800100563734366811b05ba09246f4813903561ebc0cb85e90ed6425c20f402b8d9606b42488ce08003015c0078e11000a37e403480130002381402880611bce1b340a081b91c1211740238de3039e00ac6f8406180a2004c0028df905ba01a40078e1101e200b4030845f03e60672032c5fb0285018636480570d96050c0288057156e018427780050d961abc35586cd0bf619441b883c51b9d0186000802d006a003c20f4057805a003c0028df9000200d420f818706aa37aa028c013001e1a2c7084001801e3844009868b0e1600843848051005a003c708801301e200546f1805f00ae00146fc82dd06121e7c96f87a70ea201841698597014a431422d80011c3638342f3842880c32e0c2ad80a680af1b2c15482ad046e37f2028c051001e38442228e0d08b6004c0028df905ba00b4345859680a3111400a805f0d961c2436682a9064a005412483bb001e384400986cb0d921b343458017023637743ab8dcc805b00b400781031c2100b60078110802b00140554013801e00847a58e010812003c0108f4b1c023bb4016873b0e86001478480510026048c00a81b900ae0a2c364804b0d9a02a436586af049201f41e288490dae219c40a4057804206440bc818b1e9e3a2c3308eca802b004c00786cd02821c0c0c8818b0b6200da009c00f00423d2c70080051e123bb402886cb0d921b34730801300ae10f40108e6100ca005202bc0211c6e06e4051401586c20302009c0211cc2003c7a58e01000a3c247768051005a1cec3a486c90026005402b8065164a156401a8021006e146c0304065806a008401b84c300c314a47a74057801e00d43818056802b003c01a8703002a015e0368036802b0084700800f1e963bb4016873524de001478486cb015e0a2c02b80150c1640340378f26802b1b2c36486cd0236355c0978b3e8027008473086cb0d921b3421e8021005a1cd439c806500260d547454013804239840098d6f011e132c0798f4e802706e40108e61018e3ab47d8810b01ea0ba40f58015127a004c7a98f2700323d5a028c02d0e6e4b7c39a8065004205640288e6102d205747a78e8b05d200544148f5280a3056401086cd028206e40288e7f1c6d01460ac86cd0282008483e81cf021e3b2c0b08e8a805b008436586cd005a2d94207807b26a23bbc71b803d02b239840b2805a805b00841f98f428013001400780211c223c647a58efb1dda01442bc4005801209e4030802d00090186004853d04f20084004870b0e120b3c36586c9005a1782002c53d00421abc3648709000a18d40d0400984f2018401080091c02003c7a58409006a179c77784250e7a1d340da406180420024700800f1e96102401a80eb0bce1c2c38486851eae3d0c20c82791dde109401f87371b164b7c7a384451c6e0b5c03080930149018631782c48013179c03080090d16003c7b683f9006a10640108eed030200fc5b28d8b0e6e3df496f84450291002603085e7001e05ac1f28279036a008477685e7101a1d64933873f00f62d9400481810f8a3bd20d5c3e500423bb436481ab036b187430d81ad8e061b34057803700da)))) (q (q (ReplayFast.packedGroup 6 0x185c606401f86b2080c01a80170962183c604401980020062004d35926aa0d8c00440138c1a00d2004c0250052007c0098009002e00b41838387199500c6013802b80c602f2014c013002e00ac0148d9b005b002c009402b802600a400f861126b2332a014c01f00264d6466880238c2e00864af8034803f00dc000800900260dd400ec71d097d00661ba817c802b184c01a401398de0e2c012400f877a00d2004c02507162baa003c0af11e20e1c057846a800b009c60840018d621b243558001001200142778013010e3cd400380130002002479a8087000a1b240b8828105f5001e26584e901e601c473a8e67029e008a002c00900421c0c3848699000a002400086cb0d5e1aac3648007001e021c0388e7105020192007c001050e00240008f350822104c0c280210d961b240a1828100e20bec0c78e5713823992003c00901b5001600480010d961abc35586c9000a003c00382810bf5003e00480210d59001600480210e061c2434c80051d3a00847a780091f22000436586ab0d921ac43438f7109d23cd42f58463010e05141eb4005801e002400080210d961c0c36487090d323cd400a801307ca104400280370b0a14742cc807d003e00a43438019003a3b3a014c0210d961b247458f43028a008e2f584628033007c00080191d223a64140811f1d09006636486cb00fa051400c84630bd63d6a00fc009000200847ab8f8b1d423b8c7bc80f108ba078c1408f731e4500760008ed91da611741d585eb050e06dc27c401980ce1a1c17080ed03c601ac7b68461037d005607e859515f1003e000800f003200542098166802b1aac3588e9d09ce3e3c0048f911ee23cd400a40198012008400081590332064c0c680191f223d3c74e8f8f1dba0424170846d035e134c18c40138012008438487030d32036a007c013003a007c1d6800e803f002401083e51e863de47488f751eda038c34382e100ce07c40df401d9ee2004e00483ad1e6a004c7c88e9d1f1e005626985eb0161004e1d680010d92004c0cc853280270eb400787030b5e002479a83ad00021b2414082fb08c60f4c37788370e62011a007c0010e061b2429a852f032a16ba004c001050e003c000800900421c0c38484130d4210440cc80150d961abc35586c90092050a004c01300020024140801e8013000435786ab0de2007400a800f0002021c07984cb0d961b240048142803b0054007800100421b2c35786ab0e061b2438486a1003a17fc0438142803b0a0400040158026000400a8281003a007e78e86af0d561b247b885ff0251007600a80190002003c20984110e12007436681410056073c22b401d80020a0400780130d5e1aac3648e710826104402480ff08c50066000819900510056277800f0002008438586c90e121b3400a801f05ae00740a083f7010a008c05f89a901261f2c00c85a88047003c000870b0d9a02146a7803102822df44d8804f0e12008416b84ef0d561b2408a80190126208c40c84ce803b1c24010870b003e0b5c00a800f0026000436586af0d92007426789a905020c1442485e0803f1b240098015009613bc007800100421b2c35787090502007c0598023005a395c73085d71ab201d427b8305011a3734424868b03620bac2218e6c805b1b34099802a804700043668e65026601c476781631d1d007e000828109de004c01086cb0d5e1aac38186c90e121b340d186a10bfe01dc23185b1026603fa00ac005001f000401a8015033206340078e7107ea399a007c01506c2030400a80010502060c0cc8035001e3a741aa8f1c803b008472b8e610562000a00ac01f006a004c00080210d961c2c38186c90e121b34143804d01be0b5c296801501ca395c73082b1050200741338476803f004c00080210e161b2438486cd01f6064c14381890112013400f805305ae0074069809305ee0a843178454803b1c24010870b05ae1b2c3648e571cc2399400185d705622e5a009c001002607d40c9802d003a000403986cb0d9a0f1401c8d5b1566304409681730ed23ee200ec01d007a488c41b87310002004c143819301f61b2c36487090d9a008c00b83c5104600ec0238051026639c40a6841b02850146010870b0e120b5c0284047800215a402340518726008436586cd1e9e391c16f82b10ffe28d405d8b52808f00040c981f500e6008436586af0d561c0c364870908261a84024814302e601f201dc00103260a1c01086af0d561c0c3848eff0ad2104c350804900f1007601e800100260a1c0c980fb006a0624044804d003a014c14082bf0c2e183c01d80471dfe3bcc0cf83fb1df5011e01080471d160d54784404785be011c1f18e2e808f08ac25d92ff0f424b0c71d84c7000500f601680010026064c01cc4ef0d961aac36686b1078a138c433402d8002004c0c980fb0ca2008436587030d921c242ae802d06e200dc00b859d0d42106c0a78006805b000400981930d961b3401683c5027500b6010870b0e120004009828701f6006416781930d961b340168f4f1dfe3cdc15583c5173100b60098599006d004e01680390026157432886cb006a00f41b88617002e185420b86691b9d00f627f80f2807300040168035007206640c68e710a1600ee3658617002e18543078d570cd2354a01cc0350002008438586cd009a0a1c06f80151cc2000c72b82811cb6) (q (ReplayFast.packedGroup 6 0x2fc0034001818e00dc2d180011efe00dc0048001018e168c04280a30066065c036800b00b201341448287005e005c07b91a12302469c15580a4802f00640524009818e065c0428037014616642d180010012085c00b4009812e026c00d8008802f171c04286730bf1000601b8217018e168c04280a30066005c76d8021000219cc1234021811600ec05b805f036500060638017000201ac0184001810a00dc01980a3018e065c01382750b46166400080950042077422980d904e61c0401e85ff0d820812000c085006e028c019847f0116031c2b4923300020b1415082ef009d00060e48085006e00cc051847f2466012406385a31db615a410b8197011a055402a827d00ca00042fe4055804e022c4ee8275002208f40524021810a00dc01980a30116031c2d18edb0e96009c23f819704ea0cf404a807f0e020154010855300850256386910a80ff027c0ee806b888a01fa01cc197009a002a019c64b018100c607a80390261002e01880328013002c0044025804a0252028c0510a3201aa063c085011202a6043803680db02148214033806640d403691ac808f09d41a58046805f010c00780a8800f001c01740b9800e297a015c0b90055030e00381c481830c0401540bf827e00aa05ec119005502ee0038146816b001c09a40b3800e1fc2057c291005502ae00382348153001c22c40a7800e0892008c00700210296003855e8147439c01540a1a1d200aa04fc999005502762c3802a813348940154093800e0df2048c5270055023e295802a811b147c0154089a43600aa043c71700550216372802a80b7001c02d4083800e088a040c00714cd01f60038a6a80f7001c5e24079800e2f22038c007178501ae0038bcc80d3001c66f4057800e28aa022c00712d9005e37a802a801b00ac7318056800700ac064803700560d94006828121d6000c29390e9220a43ec2f780b109a2055485b400380560a04875828721ca08ac03490f505ba0d940268003002e0f7487d4017808a0ac43c092ff0e561e84127801525850036015800d00560c0c00b400d8a4e0032034c28900d200ac1b28155216e09f41aa90ea80d300ac00685230839019600384b680c30d94015405d804e014600383871a0d012e731802a8073113401c4043800e0302019c06900d640fa018c06f019e03dc818400b806200cc021806900163fc2021d1b50a824552019c06f019e0182018c03100de033c81c4031a09e01a48db402f802203042a1855f025608ba003c007006d00ae01b8007005500b625486db0e49008e13d83c7124e00da00fc0370096154c00e40179f860194882400d9f8601b487d400ba08e15048274007800e20640054007862e0d8c006878d005a001c1b1800d0fca11e405a400d90aa005a005c363002d001e1b18007001a00c438e800b002609ec1e380dd0ee20b1a006c64b000d002e195831d0046009c08d8031062e00347d0801f22720cdc00582630b7210c2003c363063a0cac17e8027000e00c400680710086030c241824b1b1a01743d783bb09260c2c3b682b9013a13942288937001500b63f78016804b0e2c012400d804e00341b18361005d00960168136801b048c7a4871d043200342d78025088601fa012c1231e921c7410c800d0b5e112c028400d824608641ba81d90e3a009c1b083a7001a0d8c144807908e215dc29a8033004a1062019c03300fd01e67a4815f04321c7424580f910aa199203bc07722ca01b47ff407781ee01bc7fd407580de03dc0414073885603dc23d407180620414003403587da00d2037c409006901b61fc803480d70fac01a4069880600d2033c50d00690196205803480c7140401a405387aa00d2004c54d001100862178008803b1bec004401980a6006484c82ab213d00660668326802f005c00e855b0716006200bc0210ab6005a00ec02107160072029d175211a0ab48bd4007800e0192021c0070bc100c60038462805f001c296402b800e13b2011c007174500860038d68803f001c64b401d800e316a00cc00715e9005e0038b4c8017018c003c00b022e001a005c037002e001c1298249003237a43bd8839001638e4010400b8016001c0178d670046005a005c007005e0064060801704a609246f4877b10720a7491184ef06f21c74005801f043a3bda005c19b000f002c0038c550716356a003c00b08b2001c01b871d00a6005a003c01d06c2001a00ec019001611ac2ad88f70da21c8200cc027001600644318117002e170400c802707de0b644af804305ee3a7c00e4019804e00ac013801901aa008c01b800b000a009c4ae80310e3a014a00cc00b006e00bc0028027002e00644ae4049809200da029c37500a501966e8838b1909018e649838b1bbd013e456828b023a013a030cfeb0a8240ca02fc05f08fe193c270405d8496048202dccc7071630aa02bd0e90161000600080e080ab0004106405380021302028c0011249013e0008238809700040dd404980020692023c001045100f60008dfa807700040de403980020b2a016c37715d204b456640298dc60aea00fc01f006a00a430b809e80530074124801f004e1bac01a8617158e046a00ec2530039007e056801d8016116401a8359003e0d84000820312aa472441887ab00520dd400e803680533c5c90e40258002249410c805c803f0d6400f8203006a) (ReplayFast.packedGroup 5 0x50400140078002027401b8499009622c404782890282001c039847f0092055c00480bd0552024a005c021000a00ac00b805100c20044021833310561dec005805b09521b8c35485b70171008600680a6802f005c0308080802f001401b8043001a01a40428017013a01440968001011a0e54223805a802f13bc04c400d801a04140028021001a014400b8043000a008c2da833300c2009403e8037005a032c3d48df300ad009601185b5070e12a40308821027a28ea011c107015e01840128a94802f001408380af00a2010c01180b4801b0014083801300c2014400b80af001a02ec0148023008500a66c08025870e016a011c12d0dc20ccc254814b16361d8c3db87f502de05b401484d709b2039c1ec81a90e7214fc01f804101a1003605d800d070e356c27b8d80802f004c011801700ce00dc031804b1a65008e00980610175005e02180510026008c00b800b1b01005e0288023070e005a011c6e1066612a40a5805316360982010c4ef020e049401b4019800a041c0488124802b012c003807308fe011c0a98008802702b4002c061000a049c002807d071604da002c02700a200140968042801b010c27b805a800b00640138015002600340028605006e028460c838700f500560098027001a0054002c005070e01c2009c027004600340098519001a0172009c00d0032004c019807a803300340138c2300f20e045db400d866600340218019008a002c02d814b0dc612a427b8b1b0ec61edc3fa816d02de00a426b84d903ce039c174846902261d4c2a985570add006602180190f5220aa00cc6dd001a010c19987b50f5a006401b804b00b600b40a5802909522c6c26b8391071e08c426c87630ad617c40b6816f01ce03ba00cc00d008613dc00b400d870e48743d48019004213dc03380370972012c051800d02021ad43798d8080330064010c37f070e317200dd21d0f621cc40a5816d03fe0ccc3d487b507060e1401486e30f5a1dec11886a90686136423485f101dd006690e87b10ede00dc0258019099212a405a4019806e48741dd84bd0032024400d8387006e012c1bf8c6480371ec439887a90f5a052c37184d9006a05ba00cc037010e48743d887310f521eb43da8333070e022404286b50d9e00640a58343005213640b6816f070611a40ff81f6803300dc02580b11cee04046c04009803200240bb401980ee01d412f401780b6002e0258036800f10640054001818e065c04280270002020c06180a30282001c2b480250007000c004c0f700de3efa003c085018e065c00080830146030c059806d004e0504055803900160a0414482870bfa17fc42185c7054e))) (q (ReplayFast.packedGroup 2 0x10c0078051001600dc047804b001228ec5c5812d0952006a004c3330496202c1bf8c94800f001c005800d07c1001e005838700c2000c028800d1b922ae4007882b00ce04b43d787b10aa61dac3b7801d09921a8c00385d904962e7a003c0a90075000e0028037000e02a424c800d024a22c40478289034e) (q (ReplayFast.packedGroup 1 0xe013800c8003009c00980370006001c002809d00020214005808f093222c4144801502f5000e00280430006007c0058387000e001404e84ef0056) (ReplayFast.packedGroup 0 0x9c000801300150006000800500060e1c0628001003236e2002c0a1006d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36781 : (runProg 6 (evenMask 217) (s36781,get4 s36781 0) p36781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h31 h46 h52 h64 h79 h84 h92 h93 h99 h102 h106 h116 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z6789,(R u1 Z3 1)⟩,⟨Z776,Z4716,Z776,Z776⟩,⟨Z1833,Z5399,Z1833,Z1833⟩,⟨(R (R Z2664 u99 99) u116 116),Z5986,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u84 Z183 84),Z4042,Z6921,(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4862 u106 106),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z2053 u38 38),(R Z5573 u93 93),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2877 u127 127),Z6178,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4303,(R Z7157 u99 99),(R u71 Z369 71)⟩,⟨Z1197,Z4985,Z1197,Z1197⟩,⟨Z2251,(R Z5670 u106 106),Z2251,Z2251⟩,⟨(R u126 Z3199 126),Z6392,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z579,Z4504,Z7541,Z579⟩,⟨(R u31 Z1557 31),(R Z5270 u106 106),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5806 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3500,Z6660,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3824,Z6818,(R u65 Z23 65)⟩,⟨(R Z806 u79 79),Z4746,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1871,Z5415,Z1871,Z1871⟩,⟨Z2735,Z6032,Z2735,Z2735⟩⟩,⟨⟨Z268,(R Z4083 u106 106),Z6988,Z268⟩,⟨Z1072,Z4883,Z1072,Z1072⟩,⟨Z2074,Z5590,Z2074,Z2074⟩,⟨(R Z2930 u116 116),Z6230,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z436,(R Z4390 u93 93),Z7224,Z436⟩,⟨(R u84 Z1221 84),(R Z5016 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2275,Z5700,Z2275,Z2275⟩,⟨Z3317,Z6440,Z3317,Z3317⟩⟩,⟨⟨Z609,(R Z4583 u106 106),Z7662,Z609⟩,⟨(R u92 Z1650 92),(R Z5309 u127 127),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2497,Z5829,Z2497,Z2497⟩,⟨Z3547,Z6718,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R Z6865 u99 99),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4787,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1953 102),(R Z5524 u93 93),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6080,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4120 u127 127),Z7054,(R u7 Z314 7)⟩,⟨Z1107,Z4901,Z1107,Z1107⟩,⟨(R u46 Z2147 46),Z5618,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2961 121),Z6294,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4412 u93 93),(R Z7300 u99 99),(R Z489 u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5046 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z5763 u106 106),Z2310,Z2310⟩,⟨Z3372,Z6504,Z3372,Z3372⟩⟩,⟨⟨(R u46 Z661 46),Z4630,(R Z7827 u99 99),(R u46 Z661 46)⟩,⟨(R u102 Z1739 102),Z5345,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2538 121),(R Z5851 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z6742,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z4004,Z6890,Z87⟩,⟨(R u84 Z905 84),(R Z4823 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1987 7),(R Z5552 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,Z6126,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),(R Z4260 u93 93),Z7083,(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z4950,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2234,Z5640,Z2234,Z2234⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6340,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z551,Z4452,Z7463,Z551⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5228 u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2404,(R (R Z5782 u106 106) u127 127),Z2404,Z2404⟩,⟨Z3430,Z6612,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),Z4674,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R Z5376 u106 106),Z1790,Z1790⟩,⟨(R Z2610 u116 116),(R Z5872 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3689,Z6763,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z6799 u99 99),(R u1 Z7 1)⟩,⟨Z780,Z4724,Z780,Z780⟩,⟨(R u52 Z1837 52),Z5403,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2669 52),(R Z6002 u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z189,(R Z4048 u127 127),(R Z6939 u99 99),Z189⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z4867 u106 106) u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u102 Z2057 102),(R Z5577 u93 93),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2888,Z6188,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R Z4310 u127 127),Z7169,(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R Z4990 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2255,(R Z5679 u127 127),Z2255,Z2255⟩,⟨(R u126 Z3204 126),Z6406,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z583,(R Z4554 u106 106),Z7567,Z583⟩,⟨(R u31 (R u27 Z1564 27) 31),Z5283,(R u31 (R u27 Z1564 27) 31),(R u31 (R u27 Z1564 27) 31)⟩,⟨(R u46 Z2458 46),Z5814,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3506,Z6680,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,Z6831,(R u65 Z27 65)⟩,⟨Z811,Z4768,Z811,Z811⟩,⟨(R Z1894 u38 38),(R (R Z5511 u93 93) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6044,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z286 102),Z4096,(R Z7021 u99 99),(R u102 Z286 102)⟩,⟨Z1076,(R Z4888 u127 127),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z5595,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6244,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z452,(R Z4396 u93 93),Z7267,Z452⟩,⟨(R u84 Z1225 84),Z5022,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2286,Z5705,Z2286,Z2286⟩,⟨Z3322,Z6452,Z3322,Z3322⟩⟩,⟨⟨Z621,Z4590,Z7731,Z621⟩,⟨Z1659,(R Z5327 u93 93),Z1659,Z1659⟩,⟨(R Z2501 u110 110),(R Z5836 u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3563,Z6725,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,Z6870,(R u1 Z43 1)⟩,⟨Z864,Z4796,Z864,Z864⟩,⟨(R u102 Z1963 102),(R Z5529 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z2813 126),Z6092,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4200 u93 93),(R Z7061 u99 99),(R u71 Z318 71)⟩,⟨Z1116,(R Z4927 u106 106),Z1116,Z1116⟩,⟨(R Z2160 u58 58),Z5625,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6304,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4419 u93 93) u127 127),(R Z7313 u99 99),Z493⟩,⟨(R u92 Z1316 92),Z5051,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2342 u110 110),(R Z5768 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3382,Z6512,Z3382,Z3382⟩⟩,⟨⟨Z681,Z4643,Z681,Z681⟩,⟨(R u102 Z1751 102),Z5349,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2547 121),(R Z5856 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z6748,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4020,Z6896,(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,Z4836,Z915,Z915⟩,⟨(R u7 Z1995 7),(R Z5561 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2852,(R Z6144 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z340 7),Z4268,(R Z7100 u99 99),(R u7 Z340 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z4969 u93 93) u106 106),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2239 u99 99),Z5645,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z3058 121),Z6352,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z561,Z4463,(R Z7471 u99 99),Z561⟩,⟨(R u31 Z1458 31),(R (R Z5234 u93 93) u127 127),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2415,(R (R Z5788 u106 106) u127 127),Z2415,Z2415⟩,⟨Z3439,Z6628,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),Z4688,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R Z5380 u106 106),Z1820,Z1820⟩,⟨(R u52 Z2617 52),Z5960,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3707,Z6768,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,Z6806,(R u1 Z15 1)⟩,⟨Z796,(R Z4731 u127 127),Z796,Z796⟩,⟨Z1859,(R Z5407 u127 127),Z1859,Z1859⟩,⟨(R u52 Z2677 52),Z6010,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4067 u93 93),Z6959,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z4873,Z1044,Z1044⟩,⟨Z2062,(R Z5581 u93 93),Z2062,Z2062⟩,⟨Z2914,(R Z6206 u99 99),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u93 93),Z7185,(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),Z4995,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2259,Z5691,Z2259,Z2259⟩,⟨(R u31 Z3231 31),(R Z6422 u99 99),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨(R u92 Z588 92),(R Z4564 u106 106),(R Z7613 u99 99),(R u92 Z588 92)⟩,⟨(R u31 (R u27 Z1572 27) 31),Z5296,(R u31 (R u27 Z1572 27) 31),(R u31 (R u27 Z1572 27) 31)⟩,⟨Z2472,Z5818,Z2472,Z2472⟩,⟨Z3522,Z6698,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z6856 u99 99),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),Z4775,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1900 102),(R Z5515 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,Z6052,Z2764,Z2764⟩⟩,⟨⟨Z290,Z4104,Z7041,Z290⟩,⟨Z1088,Z4892,Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R Z5609 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),Z6264,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,(R Z4403 u93 93),(R Z7275 u99 99),Z462⟩,⟨Z1232,(R Z5035 u127 127),Z1232,Z1232⟩,⟨(R Z2290 u106 106),(R Z5754 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3337,(R Z6468 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4602,(R Z7800 u99 99),(R (R Z646 u79 79) u93 93)⟩,⟨(R u1 Z1678 1),(R Z5334 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2506 u110 110),Z5840,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3569,Z6730,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3984,Z6878,(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R Z4814 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5543 u93 93) u106 106),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2825,Z6108,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4232,Z7069,(R u71 Z325 71)⟩,⟨Z1125,Z4940,Z1125,Z1125⟩,⟨Z2198,Z5629,Z2198,Z2198⟩,⟨(R u57 Z3019 57),Z6320,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4430 u106 106),(R Z7336 u99 99),(R (R Z540 u79 79) u91 91)⟩,⟨Z1339,(R Z5198 u106 106),Z1339,Z1339⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5773 u106 106) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3388,Z6520,Z3388,Z3388⟩⟩,⟨⟨Z690,Z4650,Z690,Z690⟩,⟨Z1767,Z5355,Z1767,Z1767⟩,⟨Z2556,(R Z5862 u127 127),Z2556,Z2556⟩,⟨Z3649,Z6752,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4027,Z6901,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z4842,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2012 71),(R (R Z5565 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2858,Z6154,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z344 7),Z4278,Z7114,(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z4974 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R Z5651 u127 127),Z2243,Z2243⟩,⟨(R u92 Z3104 92),Z6360,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4468 u127 127),(R Z7494 u99 99),(R Z571 u28 28)⟩,⟨(R u126 Z1539 126),Z5241,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2427,(R Z5795 u127 127),Z2427,Z2427⟩,⟨Z3469,(R Z6638 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),Z4700,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1824 52),(R Z5389 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2629,Z5970,Z2629,Z2629⟩,⟨Z3715,Z6774,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,Z6813,(R u65 Z19 65)⟩,⟨Z800,Z4739,Z800,Z800⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5411 u127 127),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6020,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4072,(R Z6975 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,Z4877,Z1053,Z1053⟩,⟨(R u102 Z2070 102),(R (R Z5585 u93 93) u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2926 u116 116),Z6214,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4382 u93 93) u106 106),Z7199,(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),(R Z5001 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2266,Z5696,Z2266,Z2266⟩,⟨(R u126 Z3304 126),Z6430,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u92 Z592 92),(R Z4570 u106 106),(R Z7636 u99 99),(R u92 Z592 92)⟩,⟨(R u92 Z1643 92),(R Z5302 u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2487,(R Z5822 u127 127),Z2487,Z2487⟩,⟨Z3530,Z6714,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z6860,Z35⟩,⟨(R u65 Z845 65),Z4782,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1911,(R Z5519 u93 93),Z1911,Z1911⟩,⟨Z2770,Z6060,Z2770,Z2770⟩⟩,⟨⟨Z294,Z4114,Z7049,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4897 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2137 46),(R Z5614 u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2957 121),Z6276,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z478,(R Z4407 u93 93),Z7289,Z478⟩,⟨(R u121 Z1270 121),Z5040,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2294 u106 106),(R Z5759 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3353,Z6480,Z3353,Z3353⟩⟩,⟨⟨Z652,(R Z4618 u127 127),(R Z7819 u99 99),Z652⟩,⟨(R u65 Z1704 65),(R (R Z5339 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z5846 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z6735,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u93 93),Z6886,(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R Z4819 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1977,(R (R Z5548 u93 93) u106 106),Z1977,Z1977⟩,⟨Z2830,Z6116,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z332 71),Z4244,Z7077,(R u71 Z332 71)⟩,⟨Z1129,Z4946,Z1129,Z1129⟩,⟨Z2213,Z5635,Z2213,Z2213⟩,⟨(R u57 Z3029 57),Z6330,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z546,Z4444,(R Z7378 u99 99),Z546⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5222 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5777 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3422,Z6532,Z3422,Z3422⟩⟩,⟨⟨(R Z701 u110 110),Z4660,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1782,Z5360,Z1782,Z1782⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5867 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,Z6758,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z163,Z4038,(R Z6910 u99 99),Z163⟩,⟨(R u92 (R u84 Z998 84) 92),Z4847,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2023 71),(R Z5569 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2873 u127 127),Z6170,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4294,(R Z7152 u99 99),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z4979,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R Z5665 u106 106),Z2247,Z2247⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6380,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u92 Z575 92),Z4482,Z7508,(R u92 Z575 92)⟩,⟨(R u126 Z1545 126),Z5255,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2438,(R Z5801 u127 127),Z2438,Z2438⟩,⟨Z3488,(R Z6650 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z771,(R Z4707 u127 127),Z771,Z771⟩,⟨(R u52 Z1828 52),Z5395,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2660 u99 99) u116 116),Z5978,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3729,Z6785,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z6790,(R u1 Z4 1)⟩,⟨Z777,(R Z4718 u127 127),Z777,Z777⟩,⟨(R u52 Z1834 52),Z5400,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2665 u99 99),Z5988,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u84 Z184 84),Z4043,(R Z6925 u99 99),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4863 u106 106),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z2054 u38 38),(R Z5574 u93 93),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2878,Z6180,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),Z4304,Z7159,(R u71 Z370 71)⟩,⟨Z1198,Z4986,Z1198,Z1198⟩,⟨Z2252,(R (R Z5671 u106 106) u127 127),Z2252,Z2252⟩,⟨(R u126 Z3200 126),Z6398,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u92 Z580 92),Z4506,(R Z7547 u99 99),(R u92 Z580 92)⟩,⟨(R u31 (R u27 Z1558 27) 31),(R Z5274 u106 106),(R u31 (R u27 Z1558 27) 31),(R u31 (R u27 Z1558 27) 31)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5808,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3501,Z6664,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R Z6822 u99 99),(R u65 Z24 65)⟩,⟨(R Z807 u79 79),Z4748,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1885,(R Z5416 u127 127),Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),Z6034,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4084 u106 106),(R Z7009 u99 99),(R Z269 u38 38)⟩,⟨(R Z1073 u93 93),Z4884,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2075,Z5591,Z2075,Z2075⟩,⟨(R u57 Z2945 57),Z6232,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R Z4391 u93 93),Z7227,Z440⟩,⟨Z1222,(R Z5018 u106 106),Z1222,Z1222⟩,⟨Z2276,(R Z5701 u127 127),Z2276,Z2276⟩,⟨Z3318,Z6446,Z3318,Z3318⟩⟩,⟨⟨Z615,(R Z4584 u106 106),(R Z7672 u99 99),Z615⟩,⟨(R u92 Z1651 92),Z5310,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2498,(R Z5831 u127 127),Z2498,Z2498⟩,⟨Z3548,Z6719,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z6866 u99 99),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z4789 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1954 102),(R Z5525 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2807 126),Z6082,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4192,Z7055,(R u7 Z315 7)⟩,⟨Z1108,(R Z4903 u127 127),Z1108,Z1108⟩,⟨(R u46 Z2149 46),Z5619,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2962 121),Z6296,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4415 u93 93),Z7301,(R Z490 u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5047,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2332,(R Z5765 u106 106),Z2332,Z2332⟩,⟨Z3373,(R Z6506 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z663,Z4631,(R Z7829 u99 99),Z663⟩,⟨Z1741,Z5346,Z1741,Z1741⟩,⟨(R u121 Z2541 121),(R Z5852 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z6743,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,(R Z4010 u106 106),Z6893,Z88⟩,⟨(R u84 Z906 84),(R Z4824 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1990 7),(R Z5554 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2849,Z6128,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z337 7),Z4263,Z7084,(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z4951 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2236 u99 99),Z5641,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6346,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z553,Z4456,Z7465,Z553⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5229 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2407,(R (R Z5785 u106 106) u127 127),Z2407,Z2407⟩,⟨Z3433,Z6614,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),Z4683,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5377 u106 106),Z1791,Z1791⟩,⟨Z2611,Z5954,Z2611,Z2611⟩,⟨Z3690,Z6764,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,Z6800,(R u1 Z12 1)⟩,⟨Z782,(R Z4725 u127 127),Z782,Z782⟩,⟨(R u52 Z1838 52),Z5404,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2671 52),(R Z6004 u99 99),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z194,Z4056,Z6940,Z194⟩,⟨(R (R u84 Z1019 84) u116 116),Z4869,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z2058 102),(R Z5578 u93 93),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u52 Z2897 52),Z6190,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4311 u127 127),Z7174,(R u1 Z392 1)⟩,⟨Z1206,(R Z4992 u106 106),Z1206,Z1206⟩,⟨Z2256,Z5682,Z2256,Z2256⟩,⟨(R u126 Z3206 126),Z6408,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4556 u106 106),(R Z7571 u99 99),(R u92 Z584 92)⟩,⟨(R u31 (R u27 Z1566 27) 31),(R Z5284 u127 127),(R u31 (R u27 Z1566 27) 31),(R u31 (R u27 Z1566 27) 31)⟩,⟨Z2459,(R Z5815 u127 127),Z2459,Z2459⟩,⟨Z3517,Z6686,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R Z6832 u99 99),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z4771,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1895 u38 38),(R Z5512 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2746,Z6046,Z2746,Z2746⟩⟩,⟨⟨Z287,Z4098,Z7037,Z287⟩,⟨Z1077,Z4889,Z1077,Z1077⟩,⟨(R u57 Z2097 57),Z5596,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2949 121),Z6248,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z453,(R Z4399 u93 93),Z7269,Z453⟩,⟨(R u84 Z1226 84),Z5026,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2287,(R Z5706 u127 127),Z2287,Z2287⟩,⟨Z3323,Z6462,Z3323,Z3323⟩⟩,⟨⟨Z623,Z4594,(R Z7797 u99 99),Z623⟩,⟨(R u1 Z1663 1),(R Z5328 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u110 110),(R Z5837 u127 127),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3564,Z6726,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,Z6871,(R u1 Z44 1)⟩,⟨Z882,Z4797,Z882,Z882⟩,⟨(R u102 Z1966 102),(R Z5530 u93 93),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6100,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4207,Z7062,(R u71 Z319 71)⟩,⟨Z1119,Z4932,Z1119,Z1119⟩,⟨Z2189,Z5626,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6306,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4420 u93 93) u127 127),Z7320,(R u27 Z503 27)⟩,⟨(R u92 Z1317 92),(R Z5055 u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2344 u110 110),(R Z5769 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3384,Z6514,Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z4646 u127 127),Z683,Z683⟩,⟨Z1754,Z5350,Z1754,Z1754⟩,⟨(R u121 Z2548 121),(R Z5859 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z6749,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,Z6897,(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z4837 u127 127),Z917,Z917⟩,⟨(R u7 Z1996 7),(R Z5562 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,Z6148,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z341 7),(R Z4274 u106 106),Z7102,(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z4971 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2240 u99 99),(R Z5646 u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3071,Z6354,Z3071,Z3071⟩⟩,⟨⟨Z564,Z4464,Z7479,Z564⟩,⟨(R u31 Z1461 31),Z5235,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2418,Z5789,Z2418,Z2418⟩,⟨Z3441,(R Z6632 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4691 u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u52 Z1821 52),(R (R Z5381 u106 106) u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2619 52),Z5962,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3708,Z6771,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,Z6810,(R u1 Z16 1)⟩,⟨Z797,(R Z4732 u127 127),Z797,Z797⟩,⟨Z1862,Z5408,Z1862,Z1862⟩,⟨(R u52 Z2678 52),Z6012,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4068 u93 93),(R Z6964 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z4874,Z1046,Z1046⟩,⟨(R u102 Z2067 102),(R Z5582 u93 93),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2920,(R Z6208 u99 99),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z421 65),(R Z4372 u93 93),(R Z7195 u99 99),(R u65 Z421 65)⟩,⟨Z1210,Z4997,Z1210,Z1210⟩,⟨Z2260,(R Z5692 u127 127),Z2260,Z2260⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6424 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u92 Z589 92),(R Z4565 u106 106),(R Z7614 u99 99),(R u92 Z589 92)⟩,⟨Z1606,(R Z5297 u127 127),Z1606,Z1606⟩,⟨(R Z2479 u64 64),Z5819,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3524,Z6700,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,Z6857,(R u65 Z32 65)⟩,⟨(R u1 Z827 1),Z4777,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1902 102),(R Z5516 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2766,Z6054,Z2766,Z2766⟩⟩,⟨⟨(R u102 Z291 102),Z4108,(R Z7046 u99 99),(R u102 Z291 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4893 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z5610 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),(R Z6266 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z467,(R Z4404 u93 93),Z7279,Z467⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5036,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2291 u106 106),(R Z5755 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3341,Z6472,Z3341,Z3341⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4603,(R Z7802 u99 99),(R (R Z649 u79 79) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5335 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3570,Z6731,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,Z6880,(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R (R Z4816 u93 93) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5544 u93 93) u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2826,Z6110,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z326 71),Z4236,Z7070,(R u71 Z326 71)⟩,⟨Z1126,(R Z4942 u106 106),Z1126,Z1126⟩,⟨Z2207,Z5630,Z2207,Z2207⟩,⟨(R u57 Z3020 57),(R Z6322 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4431 u106 106),(R Z7370 u99 99),(R Z541 u79 79)⟩,⟨(R u27 Z1355 27),Z5202,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5774 u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3390,Z6522,Z3390,Z3390⟩⟩,⟨⟨Z692,Z4651,Z692,Z692⟩,⟨Z1770,Z5356,Z1770,Z1770⟩,⟨Z2560,Z5863,Z2560,Z2560⟩,⟨Z3651,Z6753,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4028,Z6903,Z141⟩,⟨(R u84 Z950 84),Z4843,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2013 71),(R Z5566 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,Z6160,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),Z4283,(R Z7121 u99 99),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z4976 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2244,(R Z5652 u127 127),Z2244,Z2244⟩,⟨(R u92 Z3107 92),Z6370,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4474 u106 106),Z7501,(R Z572 u28 28)⟩,⟨(R u126 Z1541 126),(R Z5246 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2428,Z5796,Z2428,Z2428⟩,⟨Z3470,(R Z6640 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4702,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1825,Z5390,Z1825,Z1825⟩,⟨Z2632,Z5972,Z2632,Z2632⟩,⟨Z3716,Z6776,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,Z6814,(R u65 Z20 65)⟩,⟨Z802,(R Z4741 u106 106),Z802,Z802⟩,⟨(R (R Z1868 u99 99) u116 116),Z5412,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6026,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4074,Z6976,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,Z4880,Z1056,Z1056⟩,⟨(R u102 Z2071 102),(R (R Z5586 u93 93) u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2927 u116 116),Z6216,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4383 u93 93) u106 106),Z7203,(R u65 Z428 65)⟩,⟨Z1217,(R Z5013 u106 106),Z1217,Z1217⟩,⟨Z2268,(R Z5697 u127 127),Z2268,Z2268⟩,⟨(R u126 Z3305 126),Z6432,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z594,(R Z4572 u106 106),Z7637,Z594⟩,⟨(R u92 Z1644 92),Z5304,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2488,Z5825,Z2488,Z2488⟩,⟨Z3531,Z6715,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z6862,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z4783 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,(R (R Z5520 u93 93) u127 127),Z1914,Z1914⟩,⟨Z2771,Z6070,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z304 7),Z4115,Z7050,(R u7 Z304 7)⟩,⟨Z1103,Z4898,Z1103,Z1103⟩,⟨Z2140,(R Z5615 u106 106),Z2140,Z2140⟩,⟨(R u121 Z2958 121),Z6280,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z483,(R Z4408 u93 93),Z7293,Z483⟩,⟨(R u121 Z1271 121),(R Z5041 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R (R Z5760 u106 106) u127 127),Z2295,Z2295⟩,⟨Z3355,Z6484,Z3355,Z3355⟩⟩,⟨⟨Z653,Z4624,(R Z7823 u99 99),Z653⟩,⟨Z1712,Z5340,Z1712,Z1712⟩,⟨(R u57 Z2524 57),Z5847,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3591,Z6736,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3999,Z6887,(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R Z4820 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1981 7),(R (R Z5549 u93 93) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2833,Z6118,Z2833,Z2833⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4246,Z7078,(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1132 7),Z4947,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2216,Z5636,Z2216,Z2216⟩,⟨(R u57 Z3030 57),Z6332,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z547,Z4447,(R Z7379 u99 99),Z547⟩,⟨(R u92 Z1433 92),(R Z5223 u93 93),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5778 u106 106) u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3424,(R Z6602 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z702 u110 110),Z4664,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1787,(R Z5362 u127 127),Z1787,Z1787⟩,⟨Z2605,(R Z5868 u127 127),Z2605,Z2605⟩,⟨Z3666,Z6759,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4039,Z6917,(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R Z4848 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2024 u99 99),(R Z5570 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2874,Z6172,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z365 71),Z4296,(R Z7153 u99 99),(R u71 Z365 71)⟩,⟨(R Z1177 u95 95),(R Z4981 u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2248,(R Z5666 u106 106),Z2248,Z2248⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6382,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z576,Z4484,(R Z7515 u99 99),Z576⟩,⟨(R u126 Z1546 126),(R Z5257 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u79 79),Z5802,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3489,(R Z6652 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z773,(R Z4708 u127 127),Z773,Z773⟩,⟨(R u52 Z1830 52),(R Z5396 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2661 u116 116),Z5980,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3754,(R Z6786 u99 99),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z6794,(R u1 Z5 1)⟩,⟨Z778,(R Z4720 u127 127),Z778,Z778⟩,⟨(R u52 Z1835 52),Z5401,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2667 52),Z5998,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u84 Z186 84),Z4044,Z6926,(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),(R Z4865 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2055,(R Z5575 u93 93),Z2055,Z2055⟩,⟨(R u52 Z2884 52),Z6182,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z386,Z4306,Z7163,Z386⟩,⟨Z1202,Z4987,Z1202,Z1202⟩,⟨Z2253,Z5673,Z2253,Z2253⟩,⟨(R u126 Z3201 126),Z6400,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z581,Z4508,(R Z7548 u99 99),Z581⟩,⟨(R u31 (R u27 Z1559 27) 31),(R Z5275 u106 106),(R u31 (R u27 Z1559 27) 31),(R u31 (R u27 Z1559 27) 31)⟩,⟨Z2454,Z5809,Z2454,Z2454⟩,⟨Z3503,Z6672,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,Z6823,(R u65 Z25 65)⟩,⟨(R Z808 u79 79),Z4749,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1888,(R Z5417 u127 127),Z1888,Z1888⟩,⟨(R (R Z2741 u54 54) u61 61),Z6036,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z270 u38 38),Z4086,(R Z7016 u99 99),(R Z270 u38 38)⟩,⟨(R Z1074 u93 93),Z4886,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2076,Z5592,Z2076,Z2076⟩,⟨(R u57 Z2946 57),Z6236,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z443,(R Z4392 u93 93),Z7234,Z443⟩,⟨Z1223,(R Z5019 u106 106),Z1223,Z1223⟩,⟨Z2277,Z5702,Z2277,Z2277⟩,⟨Z3319,Z6448,Z3319,Z3319⟩⟩,⟨⟨Z618,(R (R Z4586 u106 106) u127 127),(R Z7705 u99 99),Z618⟩,⟨Z1652,(R Z5311 u127 127),Z1652,Z1652⟩,⟨Z2499,Z5832,Z2499,Z2499⟩,⟨Z3550,Z6720,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z6868 u99 99),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z4793,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1957 102),(R Z5526 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2809 126),Z6084,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4197 u93 93),Z7056,(R u7 Z316 7)⟩,⟨Z1110,Z4921,Z1110,Z1110⟩,⟨Z2151,Z5622,Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z6298,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4416 u93 93),Z7308,(R Z491 u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5048,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,(R Z5766 u106 106),Z2334,Z2334⟩,⟨Z3375,(R Z6508 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z679,Z4632,(R Z7831 u99 99),Z679⟩,⟨(R u102 Z1744 102),Z5347,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2542 121),Z5854,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z6744,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4012 u106 106),(R Z6894 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,(R (R Z4825 u93 93) u127 127),Z908,Z908⟩,⟨(R u7 Z1992 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,Z6138,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z338 7),Z4266,Z7090,(R u7 Z338 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z4966 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2237 u99 99),(R Z5642 u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z3046 121),Z6348,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z555,Z4460,(R Z7469 u99 99),Z555⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5231 u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2408,(R Z5786 u106 106),Z2408,Z2408⟩,⟨Z3434,Z6616,Z3434,Z3434⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4686,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1818,(R Z5378 u106 106),Z1818,Z1818⟩,⟨(R Z2612 u116 116),Z5956,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3691,Z6766,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,Z6802,(R u1 Z13 1)⟩,⟨Z783,(R Z4728 u127 127),Z783,Z783⟩,⟨Z1855,Z5405,Z1855,Z1855⟩,⟨(R u52 Z2672 52),Z6006,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4058,(R Z6952 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z4870,Z1023,Z1023⟩,⟨(R u102 Z2059 102),(R Z5579 u93 93),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2912,Z6192,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z398 1),(R Z4369 u93 93),Z7176,(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z4993,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2257,(R Z5686 u127 127),Z2257,Z2257⟩,⟨(R u126 Z3208 126),Z6418,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4560 u106 106),(R Z7605 u99 99),(R u92 Z586 92)⟩,⟨(R u31 Z1569 31),Z5285,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2461,(R Z5816 u127 127),Z2461,Z2461⟩,⟨Z3519,Z6688,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z6833,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z4772,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,(R Z5513 u93 93),Z1897,Z1897⟩,⟨Z2758,Z6048,Z2758,Z2758⟩⟩,⟨⟨(R u102 Z288 102),Z4100,Z7038,(R u102 Z288 102)⟩,⟨Z1079,Z4890,Z1079,Z1079⟩,⟨(R u121 Z2121 121),(R Z5597 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2950 121),Z6250,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z456,(R Z4400 u93 93),(R Z7273 u99 99),Z456⟩,⟨(R u84 Z1227 84),Z5029,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2288,(R Z5707 u127 127),Z2288,Z2288⟩,⟨Z3326,Z6464,Z3326,Z3326⟩⟩,⟨⟨Z625,Z4595,(R Z7798 u99 99),Z625⟩,⟨(R u1 Z1666 1),(R (R Z5330 u93 93) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u110 110),Z5838,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3566,Z6727,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,Z6874,(R u65 Z62 65)⟩,⟨(R Z885 u20 20),(R Z4798 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1969 102),(R (R Z5531 u93 93) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2816 126),Z6102,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4216 u106 106),Z7064,(R u71 Z321 71)⟩,⟨Z1123,(R Z4938 u93 93),Z1123,Z1123⟩,⟨Z2194,Z5627,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6308,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z515,Z4422,(R Z7325 u99 99),Z515⟩,⟨(R u92 Z1326 92),(R Z5056 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2345 u110 110),(R Z5771 u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3385,Z6516,Z3385,Z3385⟩⟩,⟨⟨Z686,(R Z4648 u127 127),Z686,Z686⟩,⟨(R u102 Z1757 102),(R Z5351 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2550 121),Z5860,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z6750,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4024,Z6898,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z928 27),(R Z4839 u106 106),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u7 Z1997 7),(R Z5563 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,Z6150,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z342 7),(R Z4275 u106 106),Z7104,(R u7 Z342 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z4972 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2241 u99 99),Z5647,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u52 Z3079 52),Z6356,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4465 u127 127),Z7480,(R Z569 u28 28)⟩,⟨Z1464,(R Z5237 u106 106),Z1464,Z1464⟩,⟨Z2423,Z5791,Z2423,Z2423⟩,⟨Z3443,(R Z6634 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R Z4692 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,Z5382,Z1822,Z1822⟩,⟨(R u52 Z2620 52),Z5964,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3712,(R Z6772 u99 99),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R Z6811 u99 99),(R u1 Z17 1)⟩,⟨Z798,Z4734,Z798,Z798⟩,⟨(R (R Z1865 u99 99) u116 116),Z5409,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u52 Z2680 52),Z6014,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4069,Z6965,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R Z4875 u127 127),Z1049,Z1049⟩,⟨(R u102 Z2068 102),(R (R Z5583 u93 93) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2924,Z6210,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z422 65),(R Z4374 u93 93),Z7197,(R u65 Z422 65)⟩,⟨Z1212,Z4999,Z1212,Z1212⟩,⟨Z2261,Z5693,Z2261,Z2261⟩,⟨(R u126 Z3301 126),Z6426,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z590,(R Z4567 u106 106),(R Z7617 u99 99),Z590⟩,⟨(R u31 Z1614 31),Z5298,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2485,Z5820,Z2485,Z2485⟩,⟨Z3527,Z6708,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z6858,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z4778,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1903 102),(R Z5517 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2767,Z6056,Z2767,Z2767⟩⟩,⟨⟨(R u102 Z292 102),Z4110,Z7047,(R u102 Z292 102)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4895,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5611 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R Z6268 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z472,(R Z4405 u93 93),Z7284,Z472⟩,⟨(R u57 Z1242 57),Z5037,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2292 u106 106),(R Z5756 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3351,Z6476,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u93 93),Z4610,Z7803,(R Z650 u93 93)⟩,⟨(R u65 Z1694 65),(R Z5336 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z5842 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z6732,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3988,Z6884,(R u65 Z66 65)⟩,⟨(R u84 Z894 84),(R Z4817 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5545 u93 93) u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2827,Z6112,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z328 71),Z4240,(R Z7075 u99 99),(R u71 Z328 71)⟩,⟨Z1127,Z4944,Z1127,Z1127⟩,⟨Z2210,(R Z5631 u127 127),Z2210,Z2210⟩,⟨(R u57 Z3021 57),(R Z6324 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4432 u106 106),Z7372,(R (R Z544 u79 79) u91 91)⟩,⟨(R u31 (R u27 Z1358 27) 31),Z5206,(R u31 (R u27 Z1358 27) 31),(R u31 (R u27 Z1358 27) 31)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5775 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3413,Z6524,Z3413,Z3413⟩⟩,⟨⟨Z695,Z4652,Z695,Z695⟩,⟨Z1773,Z5358,Z1773,Z1773⟩,⟨(R u52 Z2564 52),Z5864,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3661,Z6756,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z159,Z4030,Z6905,Z159⟩,⟨(R Z969 u91 91),Z4844,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2018 71),(R Z5567 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,Z6166,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),Z4291,Z7123,(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z4977 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2245,(R Z5663 u106 106),Z2245,Z2245⟩,⟨(R u92 Z3116 92),(R Z6374 u99 99),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z573,(R Z4476 u106 106),(R Z7505 u99 99),Z573⟩,⟨(R u126 Z1542 126),(R Z5248 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z5799,Z2429,Z2429⟩,⟨Z3471,(R Z6642 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R u52 Z1826 52),Z5393,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2652,Z5974,Z2652,Z2652⟩,⟨Z3718,Z6780,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,Z6815,(R u65 Z21 65)⟩,⟨Z803,Z4744,Z803,Z803⟩,⟨(R (R Z1869 u99 99) u116 116),Z5413,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6028,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z247,Z4076,Z6978,Z247⟩,⟨Z1062,Z4881,Z1062,Z1062⟩,⟨(R u102 Z2072 102),(R Z5588 u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2928,Z6218,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4384 u93 93) u106 106),Z7204,(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),(R Z5014 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2273,Z5698,Z2273,Z2273⟩,⟨(R u126 Z3306 126),Z6434,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R Z4580 u106 106),Z7639,Z599⟩,⟨Z1646,Z5305,Z1646,Z1646⟩,⟨Z2489,(R Z5827 u127 127),Z2489,Z2489⟩,⟨Z3545,Z6716,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z6863 u99 99),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4785 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,(R (R Z5522 u93 93) u106 106),Z1923,Z1923⟩,⟨(R u126 Z2800 126),(R Z6074 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4116,Z7052,(R u7 Z305 7)⟩,⟨Z1104,Z4899,Z1104,Z1104⟩,⟨(R u46 Z2141 46),(R (R Z5616 u106 106) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2959 121),Z6284,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z487,(R Z4409 u93 93),Z7295,Z487⟩,⟨(R (R Z1282 u91 91) u93 93),Z5042,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u46 Z2299 46),(R Z5761 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3357,Z6490,Z3357,Z3357⟩⟩,⟨⟨Z654,Z4627,(R Z7824 u99 99),Z654⟩,⟨Z1726,(R Z5342 u106 106),Z1726,Z1726⟩,⟨(R u57 Z2525 57),(R Z5849 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3593,Z6740,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,Z6888,(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z4821 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1984 7),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,Z6120,Z2836,Z2836⟩⟩,⟨⟨Z334,Z4247,Z7079,Z334⟩,⟨(R u7 Z1135 7),Z4948,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2221,(R Z5637 u127 127),Z2221,Z2221⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6334,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z548,Z4448,Z7420,Z548⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5225 u93 93) u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2401,(R Z5780 u106 106),Z2401,Z2401⟩,⟨Z3425,(R Z6604 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z703 u110 110),Z4666,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1788,(R Z5374 u106 106),Z1788,Z1788⟩,⟨(R Z2607 u116 116),Z5869,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3668,Z6760,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4040,Z6918,(R Z165 u20 20)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4859 u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2030,(R (R Z5571 u93 93) u127 127),Z2030,Z2030⟩,⟨(R Z2875 u127 127),Z6174,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4298,(R Z7154 u99 99),(R u71 Z367 71)⟩,⟨Z1182,Z4983,Z1182,Z1182⟩,⟨Z2249,(R Z5667 u106 106),Z2249,Z2249⟩,⟨(R u126 Z3195 126),Z6384,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z577,Z4486,Z7518,Z577⟩,⟨(R Z1547 u93 93),(R Z5268 u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5804,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3491,Z6654,Z3491,Z3491⟩⟩,⟨⟨Z774,Z4712,Z774,Z774⟩,⟨Z1831,Z5397,Z1831,Z1831⟩,⟨(R (R Z2662 u99 99) u116 116),Z5982,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3756,Z6787,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z6795,(R u1 Z6 1)⟩,⟨Z779,Z4722,Z779,Z779⟩,⟨Z1836,(R Z5402 u127 127),Z1836,Z1836⟩,⟨(R u52 Z2668 52),Z6000,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4046 u127 127),Z6934,(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4866 u106 106),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z2056 u38 38),(R (R Z5576 u93 93) u127 127),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u52 Z2885 52),Z6184,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z387,Z4307,Z7167,Z387⟩,⟨(R Z1203 u20 20),Z4989,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2254,Z5678,Z2254,Z2254⟩,⟨(R u126 Z3203 126),Z6404,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u92 Z582 92),(R Z4510 u127 127),(R Z7549 u99 99),(R u92 Z582 92)⟩,⟨(R u31 (R u27 Z1560 27) 31),(R (R Z5276 u106 106) u127 127),(R u31 (R u27 Z1560 27) 31),(R u31 (R u27 Z1560 27) 31)⟩,⟨(R u46 Z2456 46),(R Z5810 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3505,Z6674,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,Z6826,(R u65 Z26 65)⟩,⟨(R Z809 u79 79),(R Z4750 u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1893 u38 38),(R Z5509 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6040,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z271 u38 38),Z4088,(R Z7018 u99 99),(R Z271 u38 38)⟩,⟨(R Z1075 u93 93),Z4887,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2081,Z5593,Z2081,Z2081⟩,⟨(R u57 Z2947 57),Z6240,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z450,(R Z4394 u93 93),(R Z7265 u99 99),Z450⟩,⟨Z1224,(R (R Z5020 u106 106) u127 127),Z1224,Z1224⟩,⟨Z2285,(R Z5704 u127 127),Z2285,Z2285⟩,⟨Z3321,Z6450,Z3321,Z3321⟩⟩,⟨⟨Z620,(R (R Z4587 u106 106) u127 127),Z7707,Z620⟩,⟨(R Z1656 u95 95),(R Z5312 u127 127),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2500,(R Z5834 u127 127),Z2500,Z2500⟩,⟨Z3551,(R Z6724 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,Z6869,(R u1 Z42 1)⟩,⟨Z859,Z4794,Z859,Z859⟩,⟨(R u102 Z1962 102),(R Z5527 u93 93),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6086,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4199 u93 93),Z7057,(R u7 Z317 7)⟩,⟨Z1114,(R Z4923 u93 93),Z1114,Z1114⟩,⟨(R u46 Z2154 46),(R Z5624 u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2964 121),Z6300,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4418 u93 93) u127 127),Z7309,(R Z492 u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5050 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R (R Z5767 u106 106) u127 127),Z2336,Z2336⟩,⟨Z3380,Z6510,Z3380,Z3380⟩⟩,⟨⟨Z680,Z4640,Z680,Z680⟩,⟨(R u102 Z1750 102),Z5348,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2544 121),Z5855,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,Z6745,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4014,Z6895,(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z4832,Z910,Z910⟩,⟨(R u7 Z1993 7),(R Z5559 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2851,(R Z6142 u99 99),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z339 7),Z4267,Z7095,(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z4967 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,Z5644,Z2238,Z2238⟩,⟨(R u121 Z3047 121),Z6350,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z557,Z4462,(R Z7470 u99 99),Z557⟩,⟨(R u92 (R Z1443 u91 91) 92),(R Z5233 u93 93),(R u92 (R Z1443 u91 91) 92),(R u92 (R Z1443 u91 91) 92)⟩,⟨Z2413,(R (R Z5787 u106 106) u127 127),Z2413,Z2413⟩,⟨Z3437,Z6620,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z714 7),Z4687,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,(R Z5379 u106 106),Z1819,Z1819⟩,⟨Z2613,Z5958,Z2613,Z2613⟩,⟨Z3696,Z6767,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3795,Z6803,(R u1 Z14 1)⟩,⟨Z795,(R Z4730 u127 127),Z795,Z795⟩,⟨Z1857,Z5406,Z1857,Z1857⟩,⟨(R u52 Z2674 52),Z6008,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4060,Z6955,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z4871,Z1032,Z1032⟩,⟨Z2061,(R (R Z5580 u93 93) u127 127),Z2061,Z2061⟩,⟨Z2913,Z6202,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z415 65),(R Z4370 u93 93),(R Z7181 u99 99),(R u65 Z415 65)⟩,⟨(R Z1208 u20 20),Z4994,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2258,Z5688,Z2258,Z2258⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6420,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z587,(R Z4562 u106 106),(R Z7612 u99 99),Z587⟩,⟨(R u31 (R u27 Z1571 27) 31),Z5289,(R u31 (R u27 Z1571 27) 31),(R u31 (R u27 Z1571 27) 31)⟩,⟨Z2463,Z5817,Z2463,Z2463⟩,⟨Z3521,Z6690,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z6835,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4774 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1899 102),(R Z5514 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2761,Z6050,Z2761,Z2761⟩⟩,⟨⟨(R u102 Z289 102),Z4102,Z7039,(R u102 Z289 102)⟩,⟨Z1082,Z4891,Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z5608 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2951 121),Z6252,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,(R Z4402 u93 93),(R Z7274 u99 99),Z459⟩,⟨Z1228,Z5033,Z1228,Z1228⟩,⟨(R Z2289 u106 106),(R Z5753 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3328,(R Z6466 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z632,Z4596,(R Z7799 u99 99),Z632⟩,⟨(R u1 Z1672 1),(R Z5333 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u110 110),Z5839,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3568,Z6728,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3983,Z6875,(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R Z4813 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5542 u93 93) u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6104,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4220,Z7067,(R u71 Z322 71)⟩,⟨Z1124,Z4939,Z1124,Z1124⟩,⟨Z2196,Z5628,Z2196,Z2196⟩,⟨Z3018,Z6318,Z3018,Z3018⟩⟩,⟨⟨Z523,Z4424,Z7332,Z523⟩,⟨(R u92 Z1328 92),Z5196,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2346 u110 110),(R Z5772 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3386,Z6518,Z3386,Z3386⟩⟩,⟨⟨Z689,Z4649,Z689,Z689⟩,⟨(R Z1762 u106 106),(R Z5353 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2551 121),(R Z5861 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,Z6751,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4026,Z6900,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z4840,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5564 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2857,Z6152,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z343 7),(R Z4276 u106 106),Z7107,(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R Z4973 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z5649 u127 127),Z2242,Z2242⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6358,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4466 u127 127),Z7489,(R Z570 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5240,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2425,Z5794,Z2425,Z2425⟩,⟨Z3446,(R Z6636 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4696,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1823,Z5387,Z1823,Z1823⟩,⟨(R u52 Z2623 52),Z5968,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3713,Z6773,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,Z6812,(R u1 Z18 1)⟩,⟨Z799,(R Z4737 u93 93),Z799,Z799⟩,⟨(R Z1866 u99 99),Z5410,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u52 Z2683 52),Z6016,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4071,Z6971,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1050,Z4876,Z1050,Z1050⟩,⟨(R u102 Z2069 102),(R Z5584 u93 93),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R Z2925 u116 116),Z6212,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4376 u93 93),Z7198,(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),Z5000,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2262,Z5695,Z2262,Z2262⟩,⟨(R u126 Z3302 126),Z6428,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u92 Z591 92),(R Z4568 u106 106),Z7627,(R u92 Z591 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2486,Z5821,Z2486,Z2486⟩,⟨Z3528,Z6713,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,Z6859,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z4781,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1905 102),(R Z5518 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2769,Z6058,Z2769,Z2769⟩⟩,⟨⟨(R u102 Z293 102),Z4112,Z7048,(R u102 Z293 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4896,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2131 u106 106),(R Z5612 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2956 121),Z6272,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z477,(R Z4406 u93 93),Z7287,Z477⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5039,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2293,(R Z5758 u106 106),Z2293,Z2293⟩,⟨Z3352,Z6478,Z3352,Z3352⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4614,Z7809,(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5337 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z5844,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z6733,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3995 u93 93),Z6885,(R u65 Z67 65)⟩,⟨Z897,(R Z4818 u93 93),Z897,Z897⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5546 u93 93) u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2828,Z6114,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z329 71),Z4243,Z7076,(R u71 Z329 71)⟩,⟨Z1128,Z4945,Z1128,Z1128⟩,⟨Z2212,Z5632,Z2212,Z2212⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6328,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4434,(R Z7377 u99 99),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5207 u127 127),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5776 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3415,Z6530,Z3415,Z3415⟩⟩,⟨⟨(R Z700 u110 110),Z4654,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1779,Z5359,Z1779,Z1779⟩,⟨(R u52 Z2576 52),Z5866,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3663,(R Z6757 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4036,Z6906,(R Z162 u20 20)⟩,⟨(R u84 Z997 84),Z4846,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2019 71),(R Z5568 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2872 u127 127),Z6168,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4292,(R Z7145 u99 99),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R (R Z4978 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,(R Z5664 u106 106),Z2246,Z2246⟩,⟨(R Z3118 u116 116),(R Z6376 u99 99),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z574,Z4478,Z7506,Z574⟩,⟨(R u126 Z1544 126),Z5253,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2432,Z5800,Z2432,Z2432⟩,⟨Z3472,(R Z6644 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z770,(R Z4706 u127 127),Z770,Z770⟩,⟨Z1827,Z5394,Z1827,Z1827⟩,⟨Z2657,Z5976,Z2657,Z2657⟩,⟨Z3722,Z6782,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z6817,(R u65 Z22 65)⟩,⟨(R Z805 u79 79),Z4745,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R Z1870 u116 116),(R Z5414 u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2719,Z6030,Z2719,Z2719⟩⟩,⟨⟨Z261,(R Z4082 u106 106),(R Z6985 u99 99),Z261⟩,⟨(R Z1070 u93 93),(R Z4882 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2073,Z5589,Z2073,Z2073⟩,⟨(R Z2929 u116 116),Z6224,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4388 u93 93),(R Z7220 u99 99),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R Z5015 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2274,Z5699,Z2274,Z2274⟩,⟨(R Z3315 u127 127),Z6436,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z606,(R Z4582 u106 106),(R Z7660 u99 99),Z606⟩,⟨(R u92 Z1649 92),(R Z5306 u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2490,Z5828,Z2490,Z2490⟩,⟨Z3546,Z6717,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z6864 u99 99),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z4786,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1951 102),(R Z5523 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2803 126),(R Z6076 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4119 u127 127),Z7053,(R u7 Z306 7)⟩,⟨Z1105,(R Z4900 u127 127),Z1105,Z1105⟩,⟨(R u46 Z2143 46),Z5617,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2960 121),Z6292,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4411 u93 93),Z7296,(R Z488 u106 106)⟩,⟨Z1288,Z5044,Z1288,Z1288⟩,⟨(R u46 Z2304 46),(R Z5762 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3359,Z6492,Z3359,Z3359⟩⟩,⟨⟨Z657,Z4628,(R Z7826 u99 99),Z657⟩,⟨(R Z1734 u38 38),Z5344,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2535 121),Z5850,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z6741 u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,Z6889,(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z4822 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1986 7),(R Z5551 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z6124,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z335 7),(R Z4259 u93 93),Z7081,(R u7 Z335 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4949,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2222,Z5638,Z2222,Z2222⟩,⟨(R u57 Z3032 57),Z6336,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z550,Z4450,(R Z7461 u99 99),Z550⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5227 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2402,(R Z5781 u106 106),Z2402,Z2402⟩,⟨Z3427,Z6610,Z3427,Z3427⟩⟩,⟨⟨(R Z704 u110 110),(R Z4670 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1789,(R Z5375 u106 106),Z1789,Z1789⟩,⟨(R Z2608 u116 116),(R Z5871 u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3670,Z6761,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4041,Z6920,(R Z166 u20 20)⟩,⟨(R u84 Z1002 84),(R Z4861 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2052 u38 38),(R Z5572 u93 93),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2876 u127 127),Z6176,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4300,(R Z7155 u99 99),(R u71 Z368 71)⟩,⟨Z1196,Z4984,Z1196,Z1196⟩,⟨Z2250,(R Z5669 u106 106),Z2250,Z2250⟩,⟨(R u126 Z3197 126),Z6386,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u92 Z578 92),Z4496,(R Z7539 u99 99),(R u92 Z578 92)⟩,⟨(R u31 (R u27 Z1554 27) 31),(R Z5269 u106 106),(R u31 (R u27 Z1554 27) 31),(R u31 (R u27 Z1554 27) 31)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5805,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3498,Z6656,Z3498,Z3498⟩⟩,⟨⟨Z775,Z4715,Z775,Z775⟩,⟨(R u52 Z1832 52),Z5398,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2663 u99 99) u116 116),Z5984,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3757,Z6788,Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36781 ok36781)
