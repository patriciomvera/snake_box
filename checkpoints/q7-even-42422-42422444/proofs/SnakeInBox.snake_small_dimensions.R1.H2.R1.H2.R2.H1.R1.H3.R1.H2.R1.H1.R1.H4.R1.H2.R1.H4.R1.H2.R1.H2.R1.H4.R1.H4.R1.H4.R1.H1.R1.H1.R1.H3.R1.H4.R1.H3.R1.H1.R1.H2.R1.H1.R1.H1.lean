import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31527 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260747) (lf 90117) (lf 90117)) (node (lf 846764701413179532) (lf 810733700605444124) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 34638576050203) (lf 101164197281800) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892579) (lf 855785095008075808) (lf 1892579) (lf 1892579))) (node (node (lf 9740205143287027277830) (lf 774702708119928856) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8338730055520019054755) (lf 900818886352912436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 7453232280287582666764) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857051963562) (lf 1071957877524906022) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14026940557) (lf 1026920779659116598) (lf 14026940557) (lf 14026940557)) (node (lf 1044936280432214152) (lf 704576) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5302214727) (lf 765693306419363860) (lf 5302214727) (lf 5302214727)) (node (lf 140754200477928) (lf 891820490707484740) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1253401) (lf 15033171979) (lf 1253401) (lf 1253401)) (node (lf 11879686289) (lf 6124985639985762959368) (lf 11879686289) (lf 11879686289)) (node (lf 48934106505241) (lf 1044942875756363798) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277089) (lf 1044957173300052048) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 10671579287) (lf 1116978477548437532) (lf 10671579287) (lf 10671579287)) (node (lf 105015575691422) (lf 7674737322161552801800) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 1044943975939096608) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 10201653272) (lf 1663115) (lf 1663115)) (node (lf 12148121765) (lf 8486484157588052852788) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 936849886958714892) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317723713584) (lf 127554489614374) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10134659219) (lf 1105978) (lf 10134659219) (lf 10134659219)) (node (lf 1351106279510458380) (lf 123158724870216) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1712209) (lf 8781532965983954173972) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 122058139484248) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 16107233392) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482805) (lf 7231799291609604079624) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 7305631313796454940698) (lf 122610245001371) (lf 122610245001371)) (lf 3375405))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293649) (lf 125354795368476) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 6493920523659648335884) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 7010555471708161441828) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 900814492534374444) (lf 385055) (lf 385055)) (node (lf 11745419427) (lf 109963377180726) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035269) (lf 999876089399148556) (lf 128107132035269) (lf 128107132035269)) (node (lf 1153054011328954544) (lf 8781541985277836836906) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10268876947) (lf 109960223178824) (lf 10268876947) (lf 10268876947)) (node (lf 846773498580074636) (lf 16643981398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948497) (lf 693636811892932630) (lf 16174948497) (lf 16174948497)) (node (lf 3244301) (lf 936853182003937342) (lf 3244301) (lf 3244301))) (node (node (lf 87421711769747) (lf 9150359763266782461976) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163456660) (lf 7305631303900850290696) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1008928926708908190) (lf 855785094605422618) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 1008894837821472912) (lf 1008900880974135340) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369543875) (lf 7674539165976971395084) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899593) (lf 999889283538681892) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695919) (lf 98965106901044) (lf 1695919) (lf 1695919)) (node (lf 15637733513) (lf 524346) (lf 15637733513) (lf 15637733513)) (node (lf 1794251) (lf 6493974571253223391252) (lf 1794251) (lf 1794251)) (node (lf 7986798679) (lf 1044943977012838448) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830433718291) (lf 704523) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (node (lf 14094467220) (lf 765694405930991638) (lf 14094467220) (lf 14094467220)) (node (lf 3227927) (lf 1044946177512521798) (lf 3227927) (lf 3227927))) (node (node (lf 1946329101) (lf 10201251864) (lf 1946329101) (lf 1946329101)) (node (lf 7010591510958326464662) (lf 1044926382142177288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025113761) (lf 8191291202118238208026) (lf 123710025113761) (lf 123710025113761)) (lf 3227973)))) (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 4228128799) (lf 8855247889082935050268) (lf 4228128799) (lf 4228128799)) (node (lf 1414162721943142426) (lf 7231979435594699227144) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859747) (lf 101165807894560) (lf 1859747) (lf 1859747))) (node (node (lf 10268844169) (lf 83567178874891) (lf 10268844169) (lf 10268844169)) (node (lf 29140078338053) (lf 981883680853590068) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 7010528436916257636364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503521126143398363182) (lf 7305793449980110340134) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879587985) (lf 12214951990) (lf 11879587985) (lf 11879587985)) (node (lf 10994466657705893576714) (lf 15033172032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 792714904183635988) (lf 7449731143) (lf 7449731143)) (node (lf 140754200363192) (lf 909835988728627270) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 18143619768329) (lf 1080989262411497483) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 7231790284410349322248) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 8191246163922941165590) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 130857453863000) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 14966579351) (lf 109961632350236) (lf 14966579351) (lf 14966579351)) (node (lf 105015575691422) (lf 909801897425715208) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012121219142) (lf 999887084515426336) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9887652990688889487364) (lf 819740903148535836) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15369412773) (lf 125356405981236) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 7305766414088694906892) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192074417) (lf 7010555475006696325162) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403111059) (lf 9060401216) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292621) (lf 126457259802696) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 8191246162823429537812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3482023) (lf 130857454469230) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349897) (lf 16643981323) (lf 101715631349897) (lf 101715631349897)) (node (lf 169328347742228) (lf 675614716802023432) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489179290) (lf 7305658335394219212826) (lf 122060489179290) (lf 122060489179290)) (lf 3522861))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 87046201075363972919787536) (lf 8043591158634331406380) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 7453151215494289850380) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 891813892295540772) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 15503581351) (lf 8855419040162426601526) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747652) (lf 1071984264059142156) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 679987) (lf 101166881636400) (lf 679987) (lf 679987))) (node (node (lf 99516339658901) (lf 1026930675263766600) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906933904) (lf 7010483406417541988374) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162383) (lf 1044957172092092478) (lf 3162383) (lf 3162383))) (node (node (lf 711654513434574986) (lf 98966247473176) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 65424633159703) (lf 1044923083607244808) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610177917086) (lf 101165405241370) (lf 122610177917086) (lf 122610177917086)) (lf 3440955))) (node (node (node (lf 581639) (lf 94567060045835) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 8486484153190006341676) (lf 2885984291) (lf 2885984291)) (node (lf 15369576645) (lf 8781343810401557757964) (lf 15369576645) (lf 15369576645)) (node (lf 16712081641) (lf 1044928583178731558) (lf 16712081641) (lf 16712081641))) (node (node (lf 2214731789) (lf 1008905281637974068) (lf 2214731789) (lf 2214731789)) (node (lf 12416491657) (lf 704570) (lf 12416491657) (lf 12416491657)) (node (lf 13624713357) (lf 720657310145576980) (lf 13624713357) (lf 13624713357)) (node (lf 16712130743) (lf 999895880608448560) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447049751) (lf 1035947770391609434) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 5682227753418909384712) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 855785094336987158) (lf 52232775721031) (lf 52232775721031)) (node (lf 3408153) (lf 1044949476047454278) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638235) (lf 123155503644696) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361651826838) (lf 7010555456314998652936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709957996704) (lf 7305649331493499338784) (lf 123709957996704) (lf 123709957996704)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 6375596059) (lf 900805692213379100) (lf 6375596059) (lf 6375596059)) (node (lf 103915929829532) (lf 8191210127429340741640) (lf 103915929829532) (lf 103915929829532)) (node (lf 195719848542244) (lf 7674701306558673305632) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1138699) (lf 1008889888475185176) (lf 1138699) (lf 1138699)) (node (lf 10773132750418740527108) (lf 900818887292551220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035937878814244998) (lf 7010555458514021908492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194319) (lf 891803991590617126) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 9060401210) (lf 1204243) (lf 1204243)) (node (lf 11745452195) (lf 16643981376) (lf 11745452195) (lf 11745452195)) (node (lf 14966989007) (lf 936849887495585812) (lf 14966989007) (lf 14966989007)) (node (lf 17249018081) (lf 127556637884486) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233365) (lf 15301640199) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959873587) (lf 8191020976244990836744) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495359512) (lf 8191291199919214952470) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 35736342749213) (lf 10469687324) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028256) (lf 1044949471886704648) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643271) (lf 828753601907441700) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11611021453) (lf 981870490002604060) (lf 11611021453) (lf 11611021453)) (node (lf 8412526040113556504708) (lf 136351522422836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460469257547055112) (lf 7453376395475658784780) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 141303419314385) (lf 936849888971980842) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161240211) (lf 125353654517824) (lf 14161240211) (lf 14161240211)) (node (lf 103915728511141) (lf 1117012562409111638) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448521) (lf 8781559987581718446100) (lf 14027448521) (lf 14027448521)) (node (lf 3178761) (lf 1044942878440718398) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 702645110525100056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 99517816152213) (lf 7231817306008113594376) (lf 99517816152213) (lf 99517816152213)) (node (lf 794653) (lf 7305676349792728727578) (lf 794653) (lf 794653)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 8855256905078282829868) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 7453160222693544607756) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 127555698196516) (lf 15638257893) (lf 15638257893))) (node (node (lf 1302667) (lf 11543085067) (lf 1302667) (lf 1302667)) (node (lf 12416508069) (lf 123157516910646) (lf 12416508069) (lf 12416508069)) (node (lf 1044949476249747592) (lf 7305586274501646270484) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023603) (lf 855780692129726512) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 1117002668079775816) (lf 12147957909) (lf 12147957909)) (node (lf 7449468971) (lf 8855464099248444571744) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 1044923084546768918) (lf 1794259) (lf 1794259)) (node (lf 3293455) (lf 1044943978355015748) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 1116976278525181976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091751) (lf 7305649318299359805448) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018337) (lf 855768597501820954) (lf 53332690018337) (lf 53332690018337)) (lf 3375425))) (node (node (node (lf 1630343) (lf 123154362793995) (lf 1630343) (lf 1630343)) (node (lf 11476967587) (lf 125355869110316) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 720652912099065868) (lf 15369543813) (lf 15369543813)) (node (lf 16040878283) (lf 855785095410728998) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288473609) (lf 1116991672695062580) (lf 3288473609) (lf 3288473609)) (node (lf 15637881009) (lf 1035953265466703930) (lf 15637881009) (lf 15637881009)) (node (lf 13960298636) (lf 6494001592850987663380) (lf 13960298636) (lf 13960298636)) (node (lf 206716307161176) (lf 882809992917844030) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517546408279848181766) (lf 14630469643) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62126769446957) (lf 7010393326728413020168) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 999900282413105174) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 1044957172628963398) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 136349643374616) (lf 88521223348365) (lf 88521223348365)) (node (lf 136901614297269) (lf 792708307113869320) (lf 136901614297269) (lf 136901614297269)) (node (lf 1859683) (lf 7305658338692754096160) (lf 1859683) (lf 1859683)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 1138821) (lf 1138821)) (node (lf 10805829787) (lf 1035913683047759900) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 882780299661443080) (lf 35738356244511) (lf 35738356244511)) (node (lf 127558718603460) (lf 7305793446681575456800) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 614411) (lf 1035911486239457304) (lf 614411) (lf 614411)) (node (lf 12148056227) (lf 109963242962996) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 1044931879968833548) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317645164718) (lf 909818390100131878) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 126452897726522) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131661) (lf 13422477384) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1044939577087213588) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 114361558040656) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929301) (lf 15436144742) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 6051207670890045292552) (lf 12148170899) (lf 12148170899)) (node (lf 6107586587) (lf 1071939182068957206) (lf 6107586587) (lf 6107586587)) (lf 3195179))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777241) (lf 8412724189696705167388) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570601027) (lf 1044957168468213768) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288199) (lf 7010528450110397169700) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611119757) (lf 10469212171) (lf 11611119757) (lf 11611119757)) (node (lf 10847144907794593103878) (lf 900819985864589366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 909804096448970764) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153054011731804368) (lf 7305766430581369323562) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 29139004465171) (lf 136347495432203) (lf 29139004465171) (lf 29139004465171)) (node (lf 846773498580123812) (lf 15301640278) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16174948553) (lf 5903651740395191353366) (lf 16174948553) (lf 16174948553)) (node (lf 3293449) (lf 1044943977952362558) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 85772107743256) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571364) (lf 6493974564656153624584) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105784551419033653416149022) (lf 7305703371390492999706) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 725166411895472272) (lf 11543248940) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1459205866317692932) (lf 6272586616372495335436) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136904835915977) (lf 7674737337554715590692) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433735) (lf 98965106720820) (lf 1433735) (lf 1433735)) (node (lf 11879637129) (lf 131953610063926) (lf 11879637129) (lf 11879637129)) (node (lf 14698537163) (lf 8781325800401094754324) (lf 14698537163) (lf 14698537163)) (node (lf 135255098540210) (lf 7453376415266868084784) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12147925125) (lf 126452897726550) (lf 12147925125) (lf 12147925125)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 828753600967917590) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 127556502880324) (lf 3227925) (lf 3227925))) (node (node (lf 2214830107) (lf 9150485864056349065240) (lf 2214830107) (lf 2214830107)) (node (lf 105015642841239) (lf 7010510420318724866056) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510223393) (lf 7674737332057157451802) (lf 6510223393) (lf 6510223393)) (lf 3522881))) (node (node (node (lf 9739988966106397196292) (lf 702645113813434392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013854883) (lf 8043600170231632674868) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 738667310608580620) (lf 56629748359235) (lf 56629748359235)) (node (lf 15973761226) (lf 936849888703545382) (lf 15973761226) (lf 15973761226))) (node (node (lf 5436219409) (lf 12080021515) (lf 5436219409) (lf 5436219409)) (node (lf 1044936280432230564) (lf 16643981370) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436465227) (lf 7453232284685629177876) (lf 5436465227) (lf 5436465227)) (node (lf 141303956300009) (lf 104465953390654) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 711652314142883974) (lf 1080987063388209159) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11216124835161333678096) (lf 630578720528236552) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287348809) (lf 8191210135125922136086) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440925) (lf 127556905533514) (lf 3440925) (lf 3440925))) (node (node (lf 720662262378037388) (lf 94568469331996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416622745) (lf 882806691161735176) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 8191120068630932701216) (lf 15504023779) (lf 15504023779)) (lf 3490121))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 1302559) (lf 8043591149838238384156) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629418) (lf 999900281473581064) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007363) (lf 882806692772347936) (lf 15504007363) (lf 15504007363))) (node (node (lf 9731907717) (lf 819738704125280280) (lf 9731907717) (lf 9731907717)) (node (lf 1351717) (lf 981883680853540916) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 8191102043237306908684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 7305766428382346068006) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 1116992772206690358) (lf 10805715081) (lf 10805715081)) (node (lf 1400875) (lf 1035947767908483136) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 7231916391796985692180) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315186360) (lf 936856486981271620) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143619768341) (lf 15033524320) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686381) (lf 6493920521460625080328) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882073) (lf 7453376400973216923670) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326241) (lf 8781650092559614853200) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 12819095707) (lf 10469507100) (lf 12819095707) (lf 12819095707)) (node (lf 12819284142) (lf 891787498916200456) (lf 12819284142) (lf 12819284142)) (node (lf 56631493189671) (lf 909815091565248544) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 10200743947) (lf 1155085) (lf 1155085)) (node (lf 11611185285) (lf 119858847760436) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 101164465717260) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317723467824) (lf 1071947978161979430) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403094675) (lf 475147) (lf 10403094675) (lf 10403094675)) (node (lf 1351104630041640972) (lf 8855464086054305038408) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434569) (lf 7453376399873705295892) (lf 62127843434569) (lf 62127843434569)) (node (lf 3318163) (lf 15570763864) (lf 3318163) (lf 3318163))) (node (node (lf 88520954912905) (lf 16107044875) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347856932) (lf 7305586267904576503816) (lf 169328347856932) (lf 169328347856932)) (node (lf 120410684874907) (lf 7674566195271317061658) (lf 120410684874907) (lf 120410684874907)) (lf 3391789))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 87045020344130017658339344) (lf 126454307012636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624713411) (lf 7010429357724455305228) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 7305703376888051138596) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647199) (lf 94567060389932) (lf 647199) (lf 647199)) (node (lf 12282290339) (lf 1008906378532274230) (lf 12282290339) (lf 12282290339)) (node (lf 114912455598217) (lf 127552744783884) (lf 114912455598217) (lf 114912455598217)) (node (lf 974947) (lf 855785096081817648) (lf 974947) (lf 974947))) (node (node (lf 99516339626131) (lf 1008916274136809479) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 8412724223781565628506) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 8191048005539336503318) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260685) (lf 8191291221909447508030) (lf 3260685) (lf 3260685))) (node (node (lf 120407194837147) (lf 94568200896536) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 7453205256490795139080) (lf 1499191) (lf 1499191)) (node (lf 123160269373598) (lf 891813891624452122) (lf 123160269373598) (lf 123160269373598)) (lf 3522871))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 1008894837687255184) (lf 1116987273641639980) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1646789) (lf 693631314334793740) (lf 1646789) (lf 1646789)) (node (lf 16712016101) (lf 127554355396644) (lf 16712016101) (lf 16712016101))) (node (node (lf 7600842271574581133446) (lf 98961818288139) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416589989) (lf 981894675969933370) (lf 12416589989) (lf 12416589989)) (node (lf 14698504387) (lf 7010483405318030360596) (lf 14698504387) (lf 14698504387)) (node (lf 7986798647) (lf 909823887658270768) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 1138774) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 136355548954736) (lf 12819226795) (lf 12819226795)) (node (lf 14094467220) (lf 7305703369191469744150) (lf 14094467220) (lf 14094467220)) (node (lf 3277079) (lf 8781560015069509140550) (lf 3277079) (lf 3277079))) (node (node (lf 10477894764999764770828) (lf 119856968712216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361651925158) (lf 7305676339897124077576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490593) (lf 999883785980543002) (lf 141302345490593) (lf 141302345490593)) (lf 3260741)))) (node (node (node (node (lf 155659) (lf 3293521) (lf 155659) (lf 155659)) (node (lf 6375612447) (lf 98966515908636) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 7305766411889671651336) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 999900283084193824) (lf 1876069) (lf 1876069))) (node (node (lf 13490069641) (lf 900803497418096664) (lf 13490069641) (lf 13490069641)) (node (lf 55528894341157) (lf 1008905279020466228) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 8191120057635816423436) (lf 127007083520195) (lf 127007083520195)) (node (lf 13503521126143398363182) (lf 882796792335859750) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027071633) (lf 9328656442) (lf 14027071633) (lf 14027071633)) (node (lf 10994520702000933650442) (lf 15301640256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 8781442893991406600212) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 936857586492899398) (lf 2105533) (lf 2105533))) (node (node (lf 48930482233367) (lf 1080989264223535204) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691421747) (lf 7305577260705321746440) (lf 3691421747) (lf 3691421747)) (node (lf 66526426767385) (lf 1044943975268007958) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 1071984269562069086) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 14966841503) (lf 981870486714236956) (lf 14966841503) (lf 14966841503)) (node (lf 105015575691422) (lf 1044946173351772168) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012121219110) (lf 127554086961184) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9731940485) (lf 85765799510023) (lf 9731940485) (lf 9731940485)) (node (lf 15369281669) (lf 8855473082258443518004) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 7453340366678639755276) (lf 48933703852041) (lf 48933703852041)) (node (lf 141303419363537) (lf 1044931881982099498) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013723795) (lf 123151745286155) (lf 12013723795) (lf 12013723795)) (node (lf 103915460059301) (lf 131954818023496) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716465226540187664) (lf 1044943975133790228) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3514795) (lf 7305793463174249873470) (lf 3514795) (lf 3514795))) (node (node (lf 6789122479188201341064) (lf 16644137080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447603) (lf 8191029983444245594120) (lf 103916265447603) (lf 103916265447603)) (node (lf 120410617757850) (lf 747682206444732442) (lf 120410617757850) (lf 120410617757850)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631641) (lf 8264952087519248678956) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161600707) (lf 666609716570521612) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266164902) (lf 936849888569327652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 1302673) (lf 1302673)) (node (lf 15503646887) (lf 119858981978166) (lf 15503646887) (lf 15503646887)) (node (lf 936859236700815496) (lf 5903633724897170210836) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1666396739890462770) (lf 999900284157935664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537345173) (lf 1035937874518523976) (lf 10537345173) (lf 10537345173)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7305631311597431685142) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 1071984267414585406) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 8855256894083166552088) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437512784544503578662) (lf 6272631650169745866760) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 999900282681540634) (lf 1843297) (lf 1843297)) (lf 3473723))) (node (node (node (lf 1122439) (lf 9060220939) (lf 1122439) (lf 1122439)) (node (lf 2886000675) (lf 119858310889516) (lf 2886000675) (lf 2886000675)) (node (lf 13490495621) (lf 7010483400919983849484) (lf 13490495621) (lf 13490495621)) (node (lf 16175145161) (lf 828759099599880230) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288473613) (lf 1008905281906409524) (lf 3288473613) (lf 3288473613)) (node (lf 15637880997) (lf 1008926169741606970) (lf 15637880997) (lf 15637880997)) (node (lf 14027366541) (lf 1044923084412551188) (lf 14027366541) (lf 14027366541)) (node (lf 16577781943) (lf 127555160703024) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 1117012563415990362) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 6051162634893771505672) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 891813891356016662) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490073) (lf 999907975236354118) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 125354526933016) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653868811560468630) (lf 7231916385199915925512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668512) (lf 738678305724858400) (lf 140752589668512) (lf 140752589668512)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3277145) (lf 548899) (lf 548899)) (node (lf 4228112407) (lf 85767678803996) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 1044939576281907208) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 855771896036704288) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 106507) (lf 1008889888743620632) (lf 106507) (lf 106507)) (node (lf 10773348923200854310916) (lf 8043681235024925491252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177416278150) (lf 7305703363693911605260) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194287) (lf 8191246172719034187814) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 5771837451) (lf 1543675923) (lf 1543675923)) (node (lf 783720904639398026) (lf 981894675970048072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040730831) (lf 101165002588180) (lf 16040730831) (lf 16040730831)) (node (lf 17248952545) (lf 1071965575314260038) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945329673) (lf 15301927012) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959840803) (lf 1044916486537379848) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 1044949472826228758) (lf 1794139) (lf 1794139)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 35736342749209) (lf 8412697168098940895260) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926222913568) (lf 999873890375893000) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726957799) (lf 7305658340891777351716) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293049477) (lf 1008892087766876188) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368103) (lf 900819985864540214) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 891789697939456012) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 141303419314353) (lf 101166478983210) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7748434236364146507923) (lf 126452897726528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390243469) (lf 14630469718) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 936830092259754004) (lf 15101206735) (lf 15101206735)) (node (lf 3211529) (lf 7674737351848366751806) (lf 3211529) (lf 3211529))) (node (node (lf 828750302635278472) (lf 8264843990133075312664) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916265447573) (lf 7305604282303086018568) (lf 103916265447573) (lf 103916265447573)) (node (lf 191321466421276) (lf 7674611231267590848538) (lf 191321466421276) (lf 191321466421276)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 123705863938201) (lf 100067101294636) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530236715075) (lf 675616915825278988) (lf 55530236715075) (lf 55530236715075)) (node (lf 136905372803303) (lf 7305766427282834440228) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433739) (lf 11543863340) (lf 1433739) (lf 1433739)) (node (lf 11208532105) (lf 8855464076158700388406) (lf 11208532105) (lf 11208532105)) (node (lf 1044949476249731208) (lf 7453160227091591118868) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1859795) (lf 1044939578966261808) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626117) (lf 13422878792) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 7305649325995941199894) (lf 1728707) (lf 1728707)) (node (lf 3326223) (lf 936856480538820676) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 10201071640) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 738665111585325064) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332689952801) (lf 8191210137324945391642) (lf 53332689952801) (lf 53332689952801)) (lf 3408193))) (node (node (node (lf 1122313) (lf 126452897726475) (lf 1122313) (lf 1122313)) (node (lf 12013838499) (lf 126455380754476) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 828752500785184780) (lf 15369543813) (lf 15369543813)) (node (lf 16040878251) (lf 882806693175001126) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957257) (lf 1116991671687872523) (lf 5435957257) (lf 5435957257)) (node (lf 15637815433) (lf 15301640250) (lf 15637815433) (lf 15637815433)) (node (lf 13557596300) (lf 828753600833699860) (lf 13557596300) (lf 13557596300)) (node (lf 25233924214) (lf 891817192172601406) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279781031942) (lf 14630871130) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446929) (lf 7231754255613330292744) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 127555698081814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277083) (lf 8781650087062056714310) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638229) (lf 6641602571436743295004) (lf 103914654638229) (lf 103914654638229)) (node (lf 12416639129) (lf 8191147077034557440008) (lf 12416639129) (lf 12416639129)) (node (lf 6913040483) (lf 7674593220167616217120) (lf 6913040483) (lf 6913040483)) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 10805829783) (lf 1080949679992553500) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211743) (lf 8191237149027105013768) (lf 35738356211743) (lf 35738356211743)) (node (lf 127558718603428) (lf 882793493800976416) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1155211) (lf 1080947482513244184) (lf 1155211) (lf 1155211)) (node (lf 15369281699) (lf 1008905279020646452) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 855785093665898508) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 1044946175365038118) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 131950724382778) (lf 3422740499) (lf 3422740499)) (node (lf 24741897609229) (lf 8265123239698251857992) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 7305793440084505690132) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 999913478834339920) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 15435874315) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388643) (lf 6493929528659879837704) (lf 12282388643) (lf 12282388643)) (node (lf 6107521051) (lf 1071984264730230806) (lf 6107521051) (lf 6107521051)) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293661) (lf 8486511165991677591580) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 5534689831825006821388) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 7305676355290286866468) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6346382602072256233604) (lf 810742499986800684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10847144912192639614982) (lf 1008906378532094006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 8191264172823892541452) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153054011731804336) (lf 8191210146121038413866) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 29139004497941) (lf 1105984) (lf 29139004497941) (lf 29139004497941)) (node (lf 792728653582860428) (lf 15435874390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399313) (lf 828747003898052630) (lf 14027399313) (lf 14027399313)) (node (lf 3326217) (lf 909831584239665214) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 7379472332187444281368) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846777897163571348) (lf 828750301493461000) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12913153249393488019486) (lf 792718202718519322) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 900814489246040108) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11953940559313576148996) (lf 7010456379322219577356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016103) (lf 891802892078989348) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695879) (lf 98960341893131) (lf 1695879) (lf 1695879)) (node (lf 15637815463) (lf 136351656640566) (lf 15637815463) (lf 15637815463)) (node (lf 1695947) (lf 6493947549655459119124) (lf 1695947) (lf 1695947)) (node (lf 8121147495) (lf 7674737344151785357360) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 131950455947350) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 131956697071716) (lf 11879702695) (lf 11879702695)) (node (lf 14161584277) (lf 7305658333195195957270) (lf 14161584277) (lf 14161584277)) (node (lf 3277077) (lf 1071964470836396100) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 109961363914776) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642742935) (lf 7231871349203642138632) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287299617) (lf 891797394520850458) (lf 53332287299617) (lf 53332287299617)) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 702645114081869848) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235080355) (lf 8264961099116549947444) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 1044925282898968588) (lf 47834058006599) (lf 47834058006599)) (node (lf 15973761194) (lf 101166210547750) (lf 15973761194) (lf 15973761194))) (node (node (lf 9731940489) (lf 12080734260) (lf 9731940489) (lf 9731940489)) (node (lf 1044931881714614408) (lf 1026930672914726976) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465223) (lf 747678907909849108) (lf 5436465223) (lf 5436465223)) (node (lf 141303956299961) (lf 999903583229689918) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 819738705199775878) (lf 1117015861950873696) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11879702701) (lf 5534689829625983565832) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769431) (lf 1044939577221431318) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178785) (lf 999913472794493008) (lf 3178785) (lf 3178785))) (node (node (lf 846764701413228692) (lf 6715425576528734748700) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711622837) (lf 891813890416492552) (lf 16711622837) (lf 16711622837)) (node (lf 1876195) (lf 7305703374689027883040) (lf 1876195) (lf 1876195)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 2214846491) (lf 8264952078723155656732) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629402) (lf 127555697967112) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 891813892027105312) (lf 15504007331) (lf 15504007331))) (node (node (lf 10268778629) (lf 83566776221707) (lf 10268778629) (lf 10268778629)) (node (lf 29140078338083) (lf 1008905279020417076) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 1044926382410612748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856897103) (lf 855775194571587622) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456905) (lf 12214919222) (lf 11879456905) (lf 11879456905)) (node (lf 32438613270563) (lf 14630469696) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 7305703368091958116372) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477880) (lf 107764488273988) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13745439023113) (lf 1035953267681312868) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686353) (lf 828743704423596040) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 7674737329858134196246) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178789) (lf 127558247759960) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 14966579355) (lf 900805693153017884) (lf 14966579355) (lf 14966579355)) (node (lf 12819284126) (lf 8191246156226359771144) (lf 12819284126) (lf 12819284126)) (node (lf 61029808136231) (lf 936836689329520672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 810733703893778460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369347237) (lf 8486511179185817124916) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 999900281742016524) (lf 48933703852101) (lf 48933703852101)) (node (lf 141303419363561) (lf 1044957170481479718) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 1138746) (lf 12013707411) (lf 12013707411)) (node (lf 1351106279510409228) (lf 9150611991234194735176) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192777) (lf 7674737328758622568468) (lf 62128917192777) (lf 62128917192777)) (node (lf 3350935) (lf 130854232637528) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 16643981319) (lf 101715631349909) (lf 101715631349909)) (node (lf 169328347856916) (lf 7453160220494521352200) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489244874) (lf 7305649328194964455450) (lf 122060489244874) (lf 122060489244874)) (lf 3440941))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 87046200935750735069642768) (lf 131951865233436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 7231790286609372577804) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 792723700276658212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044590002182) (lf 1008900883591462956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503515811) (lf 1080963973643943990) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 1044957168736649228) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 891813893100847152) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 1008916276754251848) (lf 10537312403) (lf 10537312403)) (node (lf 3288719403) (lf 9150593986731289870426) (lf 3288719403) (lf 3288719403)) (node (lf 132505178546321) (lf 6493974572352735019030) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293453) (lf 999903577189843006) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 810731501582188568) (lf 120407060603027) (lf 120407060603027)) (node (lf 30239992635415) (lf 7674566185375712411656) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008928926708908190) (lf 909828290133966874) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359035))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 11543429164) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 8191048000041778364428) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 828755801064947750) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187857) (lf 981883683873701940) (lf 1187857) (lf 1187857)) (node (lf 11879620745) (lf 1026930672914726970) (lf 11879620745) (lf 11879620745)) (node (lf 14027415749) (lf 7305631310497920057364) (lf 14027415749) (lf 14027415749)) (node (lf 7986667575) (lf 936845485422542896) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 1008926172627337306) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 5460866824533992112136) (lf 16040452267) (lf 16040452267)) (node (lf 1605780) (lf 792716003695263766) (lf 1605780) (lf 1605780)) (node (lf 3293463) (lf 936857580050448454) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397525) (lf 8486511163792654336024) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651925142) (lf 765686709349597192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345375905) (lf 127553684307994) (lf 141302345375905) (lf 141302345375905)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 12685058205) (lf 7674701293364533772296) (lf 12685058205) (lf 12685058205)) (node (lf 55531981545509) (lf 127555698163744) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13490135177) (lf 83571944112152) (lf 13490135177) (lf 13490135177)) (node (lf 55528357404677) (lf 1035926877187342388) (lf 55528357404677) (lf 55528357404677)) (node (lf 927851487757353094) (lf 1044928581433901068) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1648378493358686254) (lf 7453376409769309945894) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14027202705) (lf 109960223064122) (lf 14027202705) (lf 14027202705)) (node (lf 11745468587) (lf 15435874368) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 855785094202769428) (lf 14027448523) (lf 14027448523)) (node (lf 2097340) (lf 108863999901766) (lf 2097340) (lf 2097340))) (node (node (lf 48929945346057) (lf 1117018060974129252) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959857203) (lf 7674512142180183867400) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 909809594007109654) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843104918) (lf 1008892084881113116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356162593) (lf 936823495189987336) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 1044957170078826528) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 900805696441352220) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413499013) (lf 126455917625396) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095364) (lf 855760900920426508) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 141303419363505) (lf 891813892698193962) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161207443) (lf 125353386082368) (lf 14161207443) (lf 14161207443)) (node (lf 95119232770189) (lf 136352864600136) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 8781541973183208931348) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3547567) (lf 7674728344649111994430) (lf 3547567) (lf 3547567))) (node (node (lf 720660063086346376) (lf 6715317487938654404632) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101716973740181) (lf 1044917586049024008) (lf 101716973740181) (lf 101716973740181)) (node (lf 794715) (lf 828755800259641370) (lf 794715) (lf 794715)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954589) (lf 98967589650476) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 8781316788803793485836) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 101166076330020) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 11543085063) (lf 1433745) (lf 1433745)) (node (lf 127005875298467) (lf 8855446061760190873654) (lf 127005875298467) (lf 127005875298467)) (node (lf 8560226109437932765320) (lf 6124994653782087483412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023651) (lf 127555698294832) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190661) (lf 1080973870792310856) (lf 99516071190661) (lf 99516071190661)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 720658409657204758) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303))) (node (node (lf 981871590655615114) (lf 100065759117336) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11437512784544503578646) (lf 7010501413119470108680) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338081) (lf 127555698114586) (lf 6510338081) (lf 6510338081)) (lf 3211583))) (node (node (node (lf 1237127) (lf 109960223064075) (lf 1237127) (lf 1237127)) (node (lf 3422871587) (lf 8486511174787770613804) (lf 3422871587) (lf 3422871587)) (node (lf 1876165) (lf 7305631306099873546252) (lf 1876165) (lf 1876165)) (node (lf 16712016073) (lf 7305703377987562766374) (lf 16712016073) (lf 16712016073))) (node (node (lf 5435957261) (lf 1080962875676033076) (lf 5435957261) (lf 5435957261)) (node (lf 15637717129) (lf 14630469690) (lf 15637717129) (lf 15637717129)) (node (lf 13960298692) (lf 8781370836397368541204) (lf 13960298692) (lf 13960298692)) (node (lf 136356019617974) (lf 1071953475720118320) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 84023517438318590189256710) (lf 14630469639) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 6272523563778688778248) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 936849887629803542) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 127556637098054) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 126454038577176) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416639157) (lf 7305703361494888349704) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564843680) (lf 1044925284241145888) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375596055) (lf 981870486714007580) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 7305793433487435923464) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848296484) (lf 8191210140623480274976) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 221195) (lf 1026904286984699928) (lf 221195) (lf 221195)) (node (lf 10773348927598900822020) (lf 8265042163909842763828) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035941177349128326) (lf 792710506137124876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 1044943976341749798) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 9328836666) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 1008916274136924232) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 7305766418486741418004) (lf 13893198023) (lf 13893198023)) (node (lf 141303889133792) (lf 936859785516154954) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 48930482233353) (lf 1080990363466727526) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282405043) (lf 5682272789415183171592) (lf 12282405043) (lf 12282405043)) (node (lf 6376087627) (lf 999881586957287446) (lf 6376087627) (lf 6376087627)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 9150566931048665137180) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 127552476348424) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 747687704002871332) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10537246853) (lf 1035913685531148316) (lf 10537246853) (lf 10537246853)) (node (lf 30239724199971) (lf 1008906378532044854) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455614661) (lf 8191246158425383026700) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789224625) (lf 999900283755282474) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 131950455947328) (lf 1220629) (lf 1220629)) (node (lf 103915728511117) (lf 1117015860944044118) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948559) (lf 999880487445659668) (lf 16174948559) (lf 16174948559)) (node (lf 3227913) (lf 891817185730150462) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635262088) (lf 8412417942723020161048) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101716973625493) (lf 693629115311538184) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 765696604954247194) (lf 1826911) (lf 1826911)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938193) (lf 981879282807029804) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530236715013) (lf 5903651734897633214476) (lf 55530236715013) (lf 55530236715013)) (node (lf 132506789404873) (lf 855774095059959844) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1695883) (lf 819754091852234763) (lf 1695883) (lf 1695883)) (node (lf 15637733541) (lf 125356540198966) (lf 15637733541) (lf 15637733541)) (node (lf 1486230763019452426) (lf 675621313871790100) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859763) (lf 7305793455477668479024) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 119855827861590) (lf 10537312389) (lf 10537312389)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 738672808166719510) (lf 1728659) (lf 1728659)) (node (lf 3178773) (lf 1044949475913236548) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236565) (lf 900803494129762328) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802102669479) (lf 1044925282630533128) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288977) (lf 7305793443383040573466) (lf 6510288977) (lf 6510288977)) (lf 3440961))) (node (node (node (lf 40133852209157) (lf 136348502523915) (lf 40133852209157) (lf 40133852209157)) (node (lf 15235063971) (lf 131952938975276) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 7010501415318493364236) (lf 1630279) (lf 1630279)) (node (lf 16040681643) (lf 891813892429758502) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288604689) (lf 12080021511) (lf 3288604689) (lf 3288604689)) (node (lf 15637880969) (lf 15435874362) (lf 15637880969) (lf 15637880969)) (node (lf 13960249484) (lf 7231871355800711905300) (lf 13960249484) (lf 13960249484)) (node (lf 206716307161176) (lf 909831590682116158) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615582834835) (lf 1026943869403299936) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215908654132681342992) (lf 7305541231908302716936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 7305766419586253045782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293467) (lf 1071984267951456326) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638221) (lf 8043555121041219354652) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622839) (lf 1044931879700398088) (lf 16711622839) (lf 16711622839)) (node (lf 6778806339) (lf 747685504979615776) (lf 6778806339) (lf 6778806339)) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 12819112095) (lf 10469457948) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148527) (lf 1044942874816839688) (lf 34638576148527) (lf 34638576148527)) (node (lf 125909249589412) (lf 7674737335355692335136) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1269899) (lf 1080947480969019403) (lf 1269899) (lf 1269899)) (node (lf 99517413499043) (lf 12080300084) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 891813890684928012) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 936839987864404006) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570224147) (lf 136348502523962) (lf 5570224147) (lf 5570224147)) (node (lf 26941055082509) (lf 119860189937736) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7453367392674450538516) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 127557308973136) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 1117024658043895920) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388627) (lf 828744803935240200) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 6125039693076896153626) (lf 52232909840411) (lf 52232909840411)) (lf 3260715))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 35736342700049) (lf 9150593952646429409308) (lf 35736342700049) (lf 35736342700049)) (node (lf 5570617411) (lf 5903624713299868942348) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526567) (lf 1044928583044513828) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 810742494416699403) (lf 253969) (lf 253969)) (node (lf 10847144912193109417990) (lf 12214337590) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614601) (lf 936825694213242892) (lf 114912455614601) (lf 114912455614601)) (node (lf 1085498367650955440) (lf 1044939578563608618) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10182728842672787832836) (lf 524299) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846773498580123788) (lf 1117024657037197398) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16175079633) (lf 7010456384819777716246) (lf 16175079633) (lf 16175079633)) (node (lf 3178765) (lf 8191264200311683235902) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 774702704563159064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 828761849185206420) (lf 7010483398720960593928) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123710025195679) (lf 8191147086930162090010) (lf 123710025195679) (lf 123710025195679)) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 1008894837821505688) (lf 8412616112101741101100) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 13490495683) (lf 7305604284502109274124) (lf 13490495683) (lf 13490495683)) (node (lf 15638257865) (lf 1044943976207532068) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433759) (lf 900818890580885556) (lf 1433759) (lf 1433759)) (node (lf 12416508041) (lf 109955995140154) (lf 12416508041) (lf 12416508041)) (node (lf 14698504387) (lf 7010456383720266088468) (lf 14698504387) (lf 14698504387)) (node (lf 8121147479) (lf 891809489148756016) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 136348502523990) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 136354743648356) (lf 12819243183) (lf 12819243183)) (node (lf 1720516) (lf 747680007421476886) (lf 1720516) (lf 1720516)) (node (lf 3162391) (lf 909835982286176326) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 1008889885857857560) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802505322647) (lf 7305658325498614562824) (lf 135802505322647) (lf 135802505322647)) (node (lf 12986944728738332016672) (lf 1044943975536443418) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3178821))) (node (node (node (lf 9740205138888510980100) (lf 774702707851493400) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12013887651) (lf 8855256909476329340980) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 828753600296828940) (lf 56630151028807) (lf 56630151028807)) (node (lf 15973564586) (lf 999900283486847014) (lf 15973564586) (lf 15973564586))) (node (node (lf 10805715085) (lf 900819990092513334) (lf 10805715085) (lf 10805715085)) (node (lf 1044936279761125512) (lf 13422362688) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6376005711) (lf 8781397857995132813332) (lf 6376005711) (lf 6376005711)) (node (lf 136905775456441) (lf 127556101013566) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 819742003801809030) (lf 15033171975) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 132503030849709) (lf 5903624711100845686792) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348761) (lf 7305793441184017317910) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211553) (lf 127557308186704) (lf 3211553) (lf 3211553))) (node (node (lf 846764701413228684) (lf 810733698726395932) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622809) (lf 909828288926007304) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 792721501253402656) (lf 15369789635) (lf 15369789635)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 2214846487) (lf 8486313007608072929308) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814563866) (lf 1071957875511640072) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859779) (lf 936849888300892192) (lf 1859779) (lf 1859779))) (node (node (lf 13490004101) (lf 83572212318232) (lf 13490004101) (lf 13490004101)) (node (lf 55528894275619) (lf 12080070708) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 828755799320117260) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856897071) (lf 1044939578295173158) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940553) (lf 12214255627) (lf 14026940553) (lf 14026940553)) (node (lf 90067113590792198824411146) (lf 1117015860944044096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 7453277320681902964756) (lf 6375989319) (lf 6375989319)) (node (lf 136905708339384) (lf 999906881764573252) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 48929945346069) (lf 1080989263955099748) (lf 48929945346069) (lf 48929945346069)) (node (lf 1080961229026328720) (lf 7010429355525432049672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287234073) (lf 891795195497594902) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195173) (lf 1071978764487606360) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 12819095703) (lf 8265042150715703230492) (lf 12819095703) (lf 12819095703)) (node (lf 12819218590) (lf 1044943974328483848) (lf 12819218590) (lf 12819218590)) (node (lf 65427854647335) (lf 1044949473497317408) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9887580933094851559428) (lf 810733704162213916) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148056197) (lf 123157382692916) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 127555697999884) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192074449) (lf 828759099868315690) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 109960223064128) (lf 14161191059) (lf 14161191059)) (node (lf 103915728511147) (lf 125357748158536) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843385361) (lf 891794095985967124) (lf 62127843385361) (lf 62127843385361)) (node (lf 3449251) (lf 127558248497246) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 16644104312) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387137825643986964) (lf 7674521149379438624776) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244826) (lf 828753601236353050) (lf 122060489244826) (lf 122060489244826)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 87046201075363972919820304) (lf 136349911810076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 7305577262904345001996) (lf 15235326147) (lf 15235326147)) (node (lf 8781695141208057757862) (lf 1044931881579446308) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187979) (lf 1026915282369413164) (lf 1187979) (lf 1187979)) (node (lf 12282355879) (lf 12214517814) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035209) (lf 8781650055176219508748) (lf 128107132035209) (lf 128107132035209)) (node (lf 811059) (lf 936849889374634032) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 1008916274136809483) (lf 12147925139) (lf 12147925139)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 828750302432985110) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326221) (lf 127556100227134) (lf 3326221) (lf 3326221))) (node (node (lf 120407194820755) (lf 8264952076524132401176) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 720650713075810312) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269275294) (lf 936849887898239002) (lf 123160269275294) (lf 123160269275294)) (lf 3391803))) (node (node (node (lf 319495) (lf 83571943604235) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 13490495621) (lf 1044919785340747788) (lf 13490495621) (lf 13490495621)) (node (lf 136905372803273) (lf 7305676356389798494246) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140957193) (lf 981883684142137396) (lf 1140957193) (lf 1140957193)) (node (lf 15637815461) (lf 13422362682) (lf 15637815461) (lf 15637815461)) (node (lf 14027415693) (lf 7453205263087864905748) (lf 14027415693) (lf 14027415693)) (node (lf 16712130791) (lf 1044949474571059248) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 1035947770123173978) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 5534653800828964536328) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721043) (lf 1044931880639922198) (lf 52232775721043) (lf 52232775721043)) (node (lf 3326231) (lf 8191291226307494019142) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397517) (lf 9150593950447406153752) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076626847213796245654) (lf 828759097586614280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589668560) (lf 8781650062872800903194) (lf 140752589668560) (lf 140752589668560)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 4228112411) (lf 85766202408988) (lf 4228112411) (lf 4228112411)) (node (lf 12684992669) (lf 855758701897170952) (lf 12684992669) (lf 12684992669)) (node (lf 195719848542276) (lf 7305766425083811184672) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7379382255801213173892) (lf 981868290979348504) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528894275589) (lf 12080119860) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 828759097855049740) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 7674737338654227218470) (lf 16175194343) (lf 16175194343))) (node (node (lf 7674638256168252833928) (lf 109955995090955) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11611234467) (lf 16107044928) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 891813891221798932) (lf 14027448519) (lf 14027448519)) (node (lf 17249018097) (lf 999907981276201030) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619751945) (lf 1117018059967332363) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 666607517547266056) (lf 3557187603) (lf 3557187603)) (node (lf 12691900407449987498008) (lf 936831191771381782) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 1318945) (lf 1116978477548617756) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 8191291192222633558024) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777123) (lf 1071984265401319456) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10537279629) (lf 85770967367708) (lf 10537279629) (lf 10537279629)) (node (lf 125905692565637) (lf 131953475846196) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101424440460528091144) (lf 1044939576550342668) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507191877809) (lf 909828291207708714) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013756563) (lf 125351036977163) (lf 12013756563) (lf 12013756563)) (node (lf 103915460059277) (lf 1008926169741606998) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901350691461298454544) (lf 909808494495481876) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3383707) (lf 882809986475393086) (lf 3383707) (lf 3383707))) (node (node (lf 828750302635278484) (lf 7379400274593406222360) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103915996995733) (lf 828747002958528520) (lf 103915996995733) (lf 103915996995733)) (node (lf 745501) (lf 7010528444612839030810) (lf 745501) (lf 745501)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954585) (lf 8264961094718503436332) (lf 123705863954585) (lf 123705863954585)) (node (lf 8338874188302428700867) (lf 7305586270103599759372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835916005) (lf 999900283352629284) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695889) (lf 11543830572) (lf 1695889) (lf 1695889)) (node (lf 8486322024707295297670) (lf 9150593966940080570422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 7010438369321756573716) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023635) (lf 7305766433879904206896) (lf 2023635) (lf 2023635))) (node (node (lf 10268876933) (lf 1117002667811340360) (lf 10268876933) (lf 10268876933)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 8191075027137100775446) (lf 5839151171) (lf 5839151171)) (node (lf 3260687) (lf 891820484265033796) (lf 3260687) (lf 3260687))) (node (node (lf 981870491076804746) (lf 10201022488) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 101717107957927) (lf 7231862342004387381256) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690018385) (lf 7453340374375221149722) (lf 53332690018385) (lf 53332690018385)) (lf 3350935))) (node (node (node (lf 1368199) (lf 9060401163) (lf 1368199) (lf 1368199)) (node (lf 11208532131) (lf 123156845821996) (lf 11208532131) (lf 11208532131)) (node (lf 1613957) (lf 7453205258689818394636) (lf 1613957) (lf 1613957)) (node (lf 9150666052579048063176) (lf 792724799788285990) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214731785) (lf 1080962874132037643) (lf 2214731785) (lf 2214731785)) (node (lf 12416589961) (lf 15033172026) (lf 12416589961) (lf 12416589961)) (node (lf 114362766885004) (lf 7305649324896429572116) (lf 114362766885004) (lf 114362766885004)) (node (lf 2039929) (lf 1044957171152568368) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546404981246148614) (lf 14630838362) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62126769446959) (lf 828739306377019400) (lf 62126769446959) (lf 62126769446959)) (node (lf 47834326425623) (lf 101165136805910) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 1071965570348023878) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 131951596797976) (lf 103914386186381) (lf 103914386186381)) (node (lf 101717107974297) (lf 7674638242969750470664) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589553824) (lf 828753601639006240) (lf 140752589553824) (lf 140752589553824)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 6375858207) (lf 1008892084880883740) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244527) (lf 7674728314962298044424) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474179749) (lf 1044939577892519968) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 352267) (lf 1026904284635267083) (lf 352267) (lf 352267)) (node (lf 11611185315) (lf 8412616116499787612212) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 8191147079233580695564) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 8781541983078813581350) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 123154362794042) (lf 5570207763) (lf 5570207763)) (node (lf 26941055131685) (lf 1117002666804428872) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 855765298966937620) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 111063023157322) (lf 3162371) (lf 3162371))) (node (node (lf 10330573015638421454868) (lf 1117019160485757030) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12148170915) (lf 5903633718300100444168) (lf 12148170915) (lf 12148170915)) (node (lf 6376087579) (lf 127553415872534) (lf 6376087579) (lf 6376087579)) (lf 3162411))) (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 35736342732825) (lf 119857237147676) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 1071931485487562760) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 828755800930730020) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11610988677) (lf 1116978478555529244) (lf 11610988677) (lf 11610988677)) (node (lf 10846928735012479320070) (lf 12214288438) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128106595147973) (lf 1044943974596919308) (lf 128106595147973) (lf 128106595147973)) (node (lf 141303419117745) (lf 127555698245674) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 29138736029715) (lf 136348502523968) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915460010125) (lf 15033172054) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 127553281654804) (lf 15101206729) (lf 15101206729)) (node (lf 3260681) (lf 8191246185913173721150) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 8486204919017992585240) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 1044919785072312328) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690034775) (lf 8191120065332397817882) (lf 53332690034775) (lf 53332690034775)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 123705863905425) (lf 11543199788) (lf 123705863905425) (lf 123705863905425)) (node (lf 1459221259681833026) (lf 6125012663782550487052) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16175145191) (lf 1044939578160955428) (lf 16175145191) (lf 16175145191))) (node (node (lf 1302663) (lf 98959939239947) (lf 1302663) (lf 1302663)) (node (lf 12416589991) (lf 126456051843126) (lf 12416589991) (lf 12416589991)) (node (lf 12175256455500754599946) (lf 1044917586854330388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 882802289893998640) (lf 1728691) (lf 1728691))) (node (node (lf 12147990677) (lf 123154362794070) (lf 12147990677) (lf 12147990677)) (node (lf 7449600047) (lf 131956428636256) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1044925283570057238) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 999906875724726340) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 8265042148516679974936) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802102669463) (lf 828753600028393480) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288929) (lf 7453376403172240179226) (lf 6510288929) (lf 6510288929)) (lf 3473729))) (node (node (node (lf 40133852274697) (lf 1105931) (lf 40133852274697) (lf 40133852274697)) (node (lf 11476983971) (lf 136350985551916) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 7305649320498383061004) (lf 47833655337027) (lf 47833655337027)) (node (lf 15235375275) (lf 909828290939273254) (lf 15235375275) (lf 15235375275))) (node (node (lf 5436088337) (lf 12080701492) (lf 5436088337) (lf 5436088337)) (node (lf 828759099600830600) (lf 16107044922) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 7305658332095684329492) (lf 1695823) (lf 1695823)) (node (lf 25233924184) (lf 936853188446388286) (lf 25233924184) (lf 25233924184))) (node (node (lf 6715326495144419672198) (lf 1035951068658057312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11216124826914795126800) (lf 7453115184498247565320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511405016791359471638) (lf 855766398478565398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3391773) (lf 999910174259609674) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 8264916049926136627228) (lf 103914386137229) (lf 103914386137229)) (node (lf 136901614297241) (lf 855785093397463048) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778806307) (lf 765699903489130528) (lf 6778806307) (lf 6778806307)) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 14966595743) (lf 1035913683047809052) (lf 14966595743) (lf 14966595743)) (node (lf 11732412989545260630046) (lf 7453376393276635529224) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 127558718357668) (lf 891800693055733792) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1400971) (lf 1116976279532273688) (lf 1400971) (lf 1400971)) (node (lf 125905692565667) (lf 8265123228703135580212) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 909828289194442764) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317723713616) (lf 999890383050309670) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5570256915) (lf 136347495383051) (lf 5570256915) (lf 5570256915)) (node (lf 1351106279510458404) (lf 9150593976835685220424) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 882786896731209748) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 1071971072872398928) (lf 3260675) (lf 3260675))) (node (node (lf 88520954929289) (lf 1117024657037197323) (lf 88520954929289) (lf 88520954929289)) (node (lf 819754100241744018) (lf 7010438362724686807048) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610245066907) (lf 7010483408616565243930) (lf 122610245066907) (lf 122610245066907)) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293657) (lf 123155772080156) (lf 53330676293657) (lf 53330676293657)) (node (lf 6644359235) (lf 6124985642184786214924) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941383) (lf 828759099465662500) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 819749699241558060) (lf 647185) (lf 647185)) (node (lf 88859811120685952352403462) (lf 8412616117599299239990) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 8191291194421656813580) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153054011731607728) (lf 1044943976610185258) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10182836931262867980292) (lf 1138752) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 846771849111306380) (lf 16107044950) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206673) (lf 7305604289999667413014) (lf 15101206673) (lf 15101206673)) (node (lf 3195149) (lf 1044946176975650878) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 8264916047727113371672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846776247694688404) (lf 7231844327605877866504) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123160269373646) (lf 1044931880908357658) (lf 123160269373646) (lf 123160269373646)) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1008894837821505680) (lf 109962706092076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1614019) (lf 7453178237092054122508) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 936838888352776228) (lf 16175145189) (lf 16175145189))) (node (node (lf 1695903) (lf 900818886352863243) (lf 1695903) (lf 1695903)) (node (lf 15637880999) (lf 119852807749690) (lf 15637880999) (lf 15637880999)) (node (lf 1663171) (lf 7305604288900155785236) (lf 1663171) (lf 1663171)) (node (lf 8121147447) (lf 8191246178216592326704) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673875) (lf 1106006) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (node (lf 1720468) (lf 1044926383081701398) (lf 1720468) (lf 1720468)) (node (lf 3211543) (lf 8191264204709729747014) (lf 3211543) (lf 3211543))) (node (node (lf 2214830101) (lf 1116976278525362200) (lf 2214830101) (lf 2214830101)) (node (lf 135801968320663) (lf 747672310840082440) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345490641) (lf 936833390794637338) (lf 141302345490641) (lf 141302345490641)) (lf 3195205))) (node (node (node (lf 9740205143286557491204) (lf 774702701744422923) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15235113123) (lf 100067638165556) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 7305658327697637818380) (lf 56630687899719) (lf 56630687899719)) (node (lf 15168258218) (lf 127555698212902) (lf 15168258218) (lf 15168258218))) (node (node (lf 11879456909) (lf 981884783385329718) (lf 11879456909) (lf 11879456909)) (node (lf 1044936280432230536) (lf 136347495612480) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7449747535) (lf 7231889370199221420052) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185273) (lf 1071961177267748926) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 819742003734659206) (lf 15033491552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16174686383) (lf 6051198663690790535176) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882121) (lf 882787996242837526) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 1071971067906162768) (lf 3244321) (lf 3244321))) (node (node (lf 846763051944411276) (lf 7379508363183486566428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1116994424628740248) (lf 936849886690279432) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15369789603) (lf 1044931881311010848) (lf 15369789603) (lf 15369789603)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p31527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6485c50f3812603ac18e80410149401e15b8793802a401c3c950f18226060c0b550e9813a089487450ef8436038a876c4eb0ab93eb60288faca1d70c7407590368573019c15c474f9fb6158a062c74f018941de07490768ee3019c3b850e9821a14440715061a0c202a2873c37f01c51d6e41c875aa18310b4121475d8eba217c3aa813c8e9303148608748a1cb414c398472580c6026439290c8908f211c3ed87d90865438e1f983e2a1c3026c05084f0a1bf0d3481d50dd8fd21ff643087fca1b7172c2945065818a41940b643db87b610aa86cc8050a51435e037835b01c543562538528a1a71a7429550d1878e1d92867c0370151433639a879aa19313e4031843b2191432e03190c989421212863d0610149410682080c48ea71d4c06250c5818a1d2442f873100f9430e031818902d942be2e990aea183217c402852aa17f1cd440450bd8e92031285dd03d05711f9e3f3885f0fba1162425c86310961b2a85cc0a5213f427c3c950b580c642d285bc0ef0103018c04050b5807601e2859c18901de0d1c3b2506f885a0de2825c5d30a5d1d96031876510361e4c15b800f000a412a3b2c0630e721d9483747718232083404b8401078e06ec85387610ee1413e00a80c5209e1c6a3cfc81b0f3d1f8642787e0a16309c419e47f18f9e1fc2830d06101891d2e3a580c4a0a31004062905103753ede0628fb70a5142be062852f1f6f3edc3a450ada13a10ca855d089048542a639a8740a14f04640b5430788020c1a852c35d084d428e04b83068f8f218c3e3479d90721e72850c79f213f206c3a2509d90aa1f52391c7231019401e40d87208f8b401c3e2485590ae21523a8c75101893f8e1c683a48f2f1e5c7f18374a13710bc3e8c7d10f894266288851709e1425e80e83a2a12b14f435f5093871a0e8a848c223085540c607e9030a11f0e3420287c510ca2144379508d8a26038a3f7c0fb0fdd421e1c690868f330c24062904f0f31422e42f87968f1f213c3c750898efe1cd64278734a0fb019c83e417380ca03148328172a10f0e8c7fe8404a10b21943e2508381260c74054508181be10aa83fd01d0de541a63cc906906ed3f6e0268fdaa0fb00e403c501fa03e1bca39fc8610e7d40d681a8376a0871b2c8218826a0e3025c033826b20e20c243c6907b90c21e6283cc06720e141de10281d7018a029c830c74910be1cf23f7c09b009602ea3c5c04b009a07fa392c7f10e47031439287528e331e2c3c987190e461cc43f790608e9b1d340625061a0c201f283ac0c5090a1d343f5c84f0fd541ce3c9881b0fdd41c613582b8a0df01e4001816aa0db02941ba906b8e7e41a643087aca0cf028428680e2a0c7418c0624761909e1d82832c761109e1d32831c74f1fae05aa3d8c7230f614186003848488c3118430c5031813607c4818505f90be1d7282ec065007603bc0c4905b80f240ce06290330e61416641c8772a08f411c3c55057841a05aa82ac85f0f151dbe430876ea0a7217c3f350518ede413e430874a90031dcc41c8800a09b1dec1225041a0821d420e6c09d03991d8e3b188390f21412e0b5807920931d74823c85f0e6141164308756a08721944245041856e40fe3918792a07b1e4c06287230ea1074604e81d0a07709ac15b41d18252074281cc6650c3140de1ba9035818a1eac819c85f0e9140c602980baa05f032c066842a90870fd438147298e52210a816c46d0c3140ae04e81d0a053146c2e447c38a36179a212c5370d71108e21280dd08451cb639687c29ffb3ff43e2427984f209ec36c50278cb21c02812c0af09e93fde7fb87c4a0470e34810c6f5203f0e9480ec8530f6b218c3da480f8aa2404a393c8550e4e1f54217472f901e1cbc42886f4a037103438650198dc211fc2b95017872a0eea80ac5510abd40061159001084d404e231855ca02304d41d2500f826a157a329c70f0ca540363368706a0173f4c01a47d18e5e1f42804c23f0861401e39787d10861401621883cd20071f443dfc8650f7d400607085c69fff052c2af47b78f6e10c439387d49ffb21943d94ffb87160e927fcc08d09a11dae0b383cc8e571cac3b54ff790ca2142329c6530e013fd633387009fe7219440747798ef23fc642b87b68aeb1b942be81670ae93fbe1b18312847b0dcc11e84329fdb1c443804feb88b200543ee885f0e2d3fa627084ec9fcf09c419583129fcb1c443844fe390be1eaa7f0c0cb019e17127efc51b045217027eec49f184d1236038848c9fb701ac08181a3011d3f663f68fd790721d8a318c48f0c6218e436c4fd581aa036c01a4fd384e609d436c4fd180e214542464fcf876a056a7e6c0710e021b9c24a4fcb8a3e038a7e4c21f0b813f1e37387069f8b13e42964fc38206086c0cf825a84c7032406b825e84bb098c065825c9f8317847dfc5110a913ef606e825e9f7704241c34fb98a521f9c7dbc85f10093ed61af86989f67179438645c38bbe1c322dfc5c301be16fa7d8c21f0bc23ebe28885c49f5b01ac08384c3011d3eae28784bd09193ea6207870c9f4f09dc1894fa58de618447d1c8531053218c4144fa18dae1b3c110822307c93e7e36e85830de93e763888f9b87ee1c127ccc13103953e5e36f86f49f2b154c2aa80349f270dc43514f91872210542014f8f84ee0d84167431f86e20c7a7c6c47f0959) (ReplayFast.packedGroup 6 0x158a8eac6a70cf1474e389870ca3a31c4c2a185eea39f0e541de51cd89c216aa8e5c2530bd14726236861ca38f048c0e451c58f923fc47f151c389c216928e0c08d09a546fe1b18426a37b1f7c40351b5a36a0e928ddc4510c1d46e60aa8562a36f17fc2fe8034a36b1b1437a51b38aa216928d8d09d086146be12a824d01c546b60848258a357055c1df432186e20c828d4c46d0ab9469e2fd861aa34b0e34204509186c642428d1c0990a0a208a8d0c09b01fa038a6a1cd43041a46826a1cd431a7a08546e94d438426083c10b8d42a117042c84551a18422083c6bc519f890a439403e519d83ba02928cdc6010cf1466601e849d090a465e872807a98df2f0c76e84a91da92f0e24e84a31dad2dde5bb8bc301ce31ba5bbc0ef01d22dda8cac221025207228c9c59f1f31451605291450489464609781c8a31f3f9412f518d885a0824855518b84260f1c0b550cb81e20d3413590caa313048c10c81e50391461e2209138a30b07240e681310b49460e39f80a8a0d30c5c1349068a08302540338353041e41028c0c21d04c145fe11585c6a20302e40fe463f8c12440231dc63b0c7e1b628bec5930b9145ee2a885aa889b113422586d8a0a3025c1a79050a2f310341dc50a7878e429c3b182b6a1bf0f1c08990df0ec605aa8bbc3f3084145d6287848ea2e70874213517188c6023a8b7c267216a411c15b516d872a0ee28b5c51b092945a625b848ea2cf13f4411516580da089c07151638bc209828b0d06100f505de1148176a2bf075c05346ad86be0e1c356870ca2bb17ec30c515b8e7a029a877c06d21dd456601b91368d6f1adc386515781ce00dc03c508b8bc2097a185c401069e1db48459157001e0c2a8abc401041e06ea3cdc22b1f950a4e13483090f360a4a8aac69922a7180433f51518bb614a28a7c4350905453634880e2a29704840bf5105844e01b488251498c42123a8a3c0a7228b1cfc3be51438a3e443a7e5c36b1f9545062fd867ea27f1804324513da17e14a289dc4ab0bb60204844d089048944e628d848ca17b03d40ee803f217944de8308078a26b0e3420150bd863242f2899c1db027944c6287848ca25f176c12243e9a25a03f41f4512d8d621c32895c5ab0b9144a606680cb084d449e39890faa24b0cdc386475582da417c3aa51239f5a1592826c8232099448601782b0a23f19fc2fd8609056144762208494a2370f0c21050cb863200dc86551198e6a01f288bc51d222b1104247507381e212ac83951138c2e0bfa888c7210f65443e1b58698a21b10d4242510b8a1e125287cc53721f144260908176a20f049c80950f18a721b02834c34520d20c22875c36b084d015602a80fd066e43560fa80baa19f1cd404050cd8e6a01e2865c309219a01e2861c0390eae01e285ec0a521420c2285dc75902791e5e04b831704d21e5a223c447088a1b62859c2111045423e03c904920ad41ce34e84ff0a5541c61b58428a0df1c3c384479b8f121e6a836c347209703ac020831d20954186399873f014d0fa67d9854887c30f8436883e8a0bb41cc2424797868a1e5a825c09320d940ee049903a9fbb024c875486581264182431c0672175218636f908e8c6301c431847258a021c9238cc0690e31217e103905c860f025c183485781e64352427c4fd209521361a4906e9093081c8784845840e430a41ec207216520ee27d90ca9073024c8674837869a41c241ac4ab1fb901f6031807c80f3018c03c407f80c601fa03dc06300f506ee04a81ba856f019c15b40a9812602a2184c097061106f604a81bc837f02540df448580d21212052c0930149135604c84d4890701a4241448980d21222243c069090d0aee03382ba857f019c15f42bd80ce0af20b6c06502d905be032816e82e301940b8416b80ca05aa053c093014d0c2e04b830a89af026426b47f590ae1fd23e0c8570f8120ae42b882a8f47218c3d1477790c61dda38ec84f0e391e2642787888eb3213c3ac482390be42f238bc85f0e2d1fee42f88368fb7217c3fd47d98fb61f623dec7db0f791ea63ed87a89043208c41047f990461fe2419c84510691fde42287f6905b2114416472190ca1c8240ec86510651f3e3e7883c90371f3c40e48158f9e2052406c7cf10191f963e787e4902f206c41d45b3907216ca409c83910251e0641c87808e37218438d47df90c21f7a3c3c8610f0d1b2e42686ca8e43212436545b3902e16ca00ac72100291c7e38f80148e3b1c7400a471b8e36005238bc717002942ae07780632155437e03390dea0af046403290569fdf027c7f74ff58e1e3fd27f3c09f1fcd3eae0388faa9f83042c7e042cf80de0b3a189c09f06253e9e04f8fa6891f01c4247417780da05da0bec06d02f905fe036817e811f01ac04740bb813602ea0bdc06d02f505e603681789f3302747cc41cb813a072a0e4c09d0391073e04e81ce892301c4248449380e2124a329c6e70ca53f462248fd09f1f01bc7c7510586d642323cbc797061141f607a8115031e075401c907ca207065412250aba15601e2880c607006943fe078907da0fa1d5e39988610eae04f287ec7b90f4f21143d350fb81e241f287cc7130d8143de1a480f5085a0dd2853c20f00ce0f1c853449580e2125287ac21f0b911e7618e82908ee71e743b950b98a7213b23b6c85f0ed940ee1a380eb2076)) (q (ReplayFast.packedGroup 6 0x8c6788ccd19f230fc0788cfd0a0200dc4018315081e21940e4825f041a081c6ce480381b20094189867c860f01b4030830719b2342c6768d31189a03c41a38189040e0264280803720b50c1e036806b00c214241838b7719ce334c6838c490312081c049803700f21cd440143078a0210ec1aa8625060d4b86960849701b60324038806f25be4b8473d8f0d1e3212742a4924f1e0a1a6c79284e50a120d543128f1725c710ec18352e180e2036c06b84a30b8e3c3a96fcf2309463c4296ecd6f0312382296dc49d1e054b660fb80ba9b4344b435b82fe99df0bac6774c6da5b236840ed8c6ca5b307740ea8c5ca5af40542e052c1a58212ac06d80d70b8e4aa296ac18919a94b4e038806d1a96061467252d189c219e2967c4291e694b0644192c1259b16142bc895ca5834b04035807118454b2e2d085c4a59302e427a52c78aa21702962c26725114b0e0358c34a583128424f80db01ae01ac95fc5c718654af621d84d6a577083491b52b981ae008c81552b781b2035c21452b585e21afa959c3b302960ffa478c8c911e20a2c4c652b18f6a0e8a957c5f30c1d493692686f6a33f0a2c30a50bba176029a009d2ab17f500160098005233d4ab6334895a82bf058c0af904ea55712842538f00a55301c40358c3309423daa953c07100da12846c392a38312387a8ccc43523314a86038806f00d6127c2558bdca53b47748f7529b80e201ac61b862518453dfe06b807100da363c7b283c70c4a3d048388f7e91074a6c4414d4f80de01b40358bdf1aba06246fa49459a9e25144ab8587128125162be85811289353e448888b0af22232493c0db0192194c32c8548910701bc4938e9f00da36544af929f253a036406b80c925420984714818907ea220c1e384291e89249e4af929d25460ff494f806d00e2362425180d7019209846a7892700e201ac33692a588c6133a951c95f0ada4a7c0c6929d25420fd403880d700de3a4c06c8883078e10a479b52a187fa4a7294fc07100da01ac6198bab0ada309294ec06b2536300c94d929c9b2301b403880db019215247bd8d911ece128c2b68940a53b01b40388f211e1e35c4251856d128219b4793529b81b64a6606b85c6a52f30040c58b9ca52b06247054f8b81ae03241304ea59d4a3dc43128f8aa527036406b806f00da109c1f051f3881e47ca493c945111608fc493529180e201b40358d6b17f60624702528f8bf21922927c0db0192493a946c7370fda1284241800700f54a2e33a86770c854a261a388628e331c6415c5003a00610c2943c6d30dae0a02942c4350936120a941c26725030d5415c51198a524464404527f809603ec0474027803e009c016803324fb3e542b050a18a3a123a1edc6950c02190a1b3c36707b5200e1a580eb0e991dd62cf902a860f13543448817100506ee2008319060e06ec001800f21410c1e3ba90590f3e1d0c1838005014949ee2ce81bea1430d14850527980ca08543a852778192031c221805b006949d60cc817888e711cc02c861ca4e707b48e352718e2614f42f7526f80da05e401480e2a4db214c935c8290c1d442e267910b09a549a637483f50e0940761f791f6874f49a441686110d861b1c379901d074d49a63dc8859074e499e36286f2a4cb15442f085a723124052931c21d241d47a62fd914123d219e2930c4e109e547668ec83a4a4bf136c278525d8732051c1df525b881e02e419e51538142027c8a95259905621028eed1dd1061495e15083c0a4ab11a42675253863a321a928c43b209d493e3538548a49b214c3da8fe2a4971844924c82d0f7145ee1c5813b0749390604d809d03fd324618d8317192131d663a83191c81338e050809b0a7a13c23b5c6e50ed53376050809d22f518be31786d898d706e46e0493f881631aa484c909082a24fa635c2a1067d310e6218cdc8e5b1b7c3964c439886338c0ed8c6a99bb33746cf472d879a1bd4396885ca48f15242785245a2aa19f2921cdd11c26075c6565205806e481403d52418a6e17ba802c6df07221054802523f813602740fe523d81a200a40bf4cdd99ba077462d4c4383aa075c621523b84fa09fc36c523980ce099c38b5169888245a291bc11920c948d604c8503104548ce1338290a463088c0e4522f821248b610e80e2a457042410f80e2a453147424951f184e20c4a240ce051d8a3bcc10e91f0857f046410680650e961d340b9871b0f1e120415f5227809e023a912cf891d4218947b652238c2a3e8c37952218e52216290fd1b11f2d465e8cb8482a43b06140c98d6499fb0d1c1a58cfca437167426b50a186324282851c4ab094e35fa850c0a52142428a90cc743014d485e1068119037542ee85d8740a42b42a4052521381ce00dc84581d3014d4846023813ca41f027c1b180e28eaf12a43ab807aa41b04bc815520b8dae157a904c71b0e65481e03c92058e661cfc41c506580ca4192901c05d0069480630186eb0db147fe21b84351db147f61a28269062e0c22835d06b06ed0de634e8378a3f70884094817ea3f3146c24951e58a2a47928fbc395081a0eea8facff10fa947ce05c8200a3e30d7421551ef8be618428f6c2a1077147ae2a8855ca3d30d947f351e78a3e1a628f2c449091d478e367855ca3c302e41a051df8e1e1c328eec7bd0745476e2318564a3b31b1c30751d78aa2) (ReplayFast.packedGroup 6 0x126c60e4b6b80de01b40358ba917be2f1c5bc8bb517ca2dac6074b6d80e201bc036806b17462f745e08b7517662f8c6058b6b83ae1dc245fc0d900d6009418a831317962dac18b8b6c917722ec1fe83f3119222fc677c6df20fe3fea66cc34d246d33360af897717e6139460d85c297970c6418e8bca9893256c49483711185306e06b927301b6156c8954bf380e201ac6198c03184a4a7c24f849b185e30e460d82eb188a1c2c38982f11252256c5f984eb06e20d044614c4581ae03242f581a504b22e460f9870c96ef0ecc38649779722047424b80db01ae2ddc2508c4512ee1fd42e386571b21311623f895696ef036c06b806b16ee4afa5c8cb9101b6035c0388b771ed64b1c2ae4b91823a21c40af80d700e201b40358b910a422e345bb8f6d18463c346c382eb01e623c41788edd068e30ec70f92a7040e20f442f90d1078613fc79a90711edd2e4608e815f110625ec5c880db0192125c2a4845100e22ddc78684ad1eda1fcc3fb912d0f6a21641d986f111d21b141d24b77823a220c5bb897a987f214c3da8ffa972325ec0388b771ec92e36038806f1d224a8474748f19cb612ac72c443d9ed212ac7b6415f82be01c40358b8b087a192e69284ab1a4d10f6035807102be2e2c694806d19a2192c2f08d27035a06342548d1b202a4ae4275807119be33940fc843d188d192e08e815f0c96148424b80db0192220c4bd85490cae25dc4788b778afe255a478c88312f61b6c378885910a21fdc7f984ad08a2158c2a5901912ad189e25184a11a65057e0af84a31a6a122606d80d7087f40542e4443d83ae21e20afc06b1722125c0af843d128a2e3a21ec06b00da2dec3138b7d0f5a2e3a0b9c62506aa1d343f58489002210fc21e817307920f14439c6f10e4221423d6c18b0ada2232313c5e10c472e3c24f8b8c82bf01ac5c8806d16f604740af8b7d171e127c2b68b8d0bc2255a0afc06b00da08bc0d6411d80d6172c3d6815f023a2e3a005c7ed0fd63f5c3a6800b02d904760af85cb0f5a01c4035811d1845057e2e58883259904764418c3f02be04743d6806b17a60bac61a415f80d61eb4600411d8f5a220c08e8c3f00d630045e38f8b034a2f1a08ec2830f5a125c06d80c900de01ac08e854902be188c35782fa8c47220c03780710c8e01b40358c450b0a489461b8ba917be21cc499850906aa081c133824110c5057e06d80c9092e1eb408e85492582220c0358023002e2ddc896815f08a211b4313815b076630042c286228c4f055c207862711e12dde3d692c11106052c0af84510c46189e2c286f709661fe442d4623916e08ec49b415f81b6035c035855d0aa21704619849b18350476960888300d64b34616411b868e01843a5875125121c6c81f86270c46046c08e82b70e42057c42886f1113d207e23e82b88f5b207c3d692e12582125c5bb849d0946312437b885310b6217441487b510421f642ee85ad0b620bac441806f00da3364666924f0d6a339c6778e351aaa0ea4896883d07660f0c95988a499df03bc117806f00da018401d8cef1d163a8c6ae8d4f09ca0d2c10380791d32468c3984cef99da35fc6cc84e50a1218946c692830876135c3fe878c99db099c1a3803b01de062441e8079078a1cc439983a520aa1e1c14a92af0571339e037806d1cde3b5c7768d651c8a139428483551dc6338604c885e999b03bc037806d1b1e3a7472f8189040e00ec133807921561cc482a8ccd085e336e1a990d099b303bc06d80c900de01b42a48d8f1d3a397c0c4803b04ce01e43989055199a334e1788ee4999b01bc74e806d1b1e0d1c41e8c4d85720f0c7bf4c4996ee128c40f92e12582125c44180db019201bc62485491d3a0bac72f803b04ce0bc477280f1068e312c44f807922de0fcc3988f7f20aa0ae2625c06d1b1e035c0648181031209847124c4996ee207c4418657188b265c23f895c98833d4c9278f5a96ef1eb44418b77187f16142c3889f029630f62d888b696ef4b843d6881f2582125c06d80c900e23d942a4924f0d6a3dbc76e8b771c3e30ee0d28f8a96ef01c40378e9101e20d540368d8701b2035c0c4820712d720f4868887587864b3a40fc7ad25821fd444180db01ae01c40118f691ee2207c2c285870952227c7a8855b029613942e281c90b55207e0388f6c8feb128c06d92991f091eb63d687f5094634da401c7b507511fd63d6864b80e234aa323c64b0d9a191a3d6d2e12582125c44180db019201c43d68d250a92493c69692cd100601c469286b51a0a03c45bb8875103e1fd425684510ac616b42a8896a90eb21d4037807119ee0d540368cd10bba217c2d6850512d613846914b77807601bc0388cf706aa01b46688d2500c21bdc42d88210bba062410385b1216a1cc439991a30e7e348c05384e7188d200e0388cee8f5b4b0424b849d094634cc183c0db01921524927830700de33d4690862506aa142434d87ad25c634723d6c06f19ea1ad468180f11a420d5434d80d9004a139c8968c4501261eb41898cff063241e484f8838860f1ad434d84e509d644b44018d2f01b2009404c85010f5a0c4c1838f8b0302342462590cb1a011eb606b80c900c2008c18a840f0392097c3d68ce11882342c66d803706aa41da3d6c06d00c203c41a3903506ee1eb439f8839187a081c61d480381ae0324037806d00c2))) (q (q (ReplayFast.packedGroup 6 0x1274037806d10d2058c70d8d7f1d162f0c0778189040e20f41a390d107864adc797416382be25dc43587f3094621d4434806f00da058c7158ea11b2e3bac0778189040e20f41a390d107864adc7a3416382be25dc43587f3094621d4434806f00da058c6a68d6f1aca357407783b305d60d1c6aa803b103e06ee0368b6d18a601bc6ae834701b2035c030802524e60c4c6a08d61040a075c81d81bb078610846bb481f80da128c0378d5d04ce03bc06b80610046005c207927302b635040c08095040a42d43989055103e208a0b1c15f12ee21ac3f984a310d2047406b81631d9237f417580ef0312081c72290b50e6e1e0412292731b76075c2758c9482c7057c4bb886b0fe6128c434811d00de03c40b18e7b1bea353c17582071c6a00ec03c87370f0209242168e8501b2035c0379273084236ac1e1908e90d317845e58f2082c721ac3f984a309ca21a4275831510ee058c04c8cb890d321ac3f989770a7a128c0af8b6d10d211b447688d919460c7472648ed802e00941db82b091b321ac3f9849d02be0ecc624847f11da0dc446c8933125a196c14583a717c523b6476898717d70a2c1d48bcfa4921852434c86910ef0d1c25184e502c6328c6388cb905d6140442f8c7882c70d1c07884a300da018401b80a90e821cd43c7807925ba06241758deb04ce22fc0b182b690eb030c38647f382be25dc43580c300e21fcc43a84ab179e3c2a43ac071179e3c323f9c07117d63db4435806d00e22fac6c3897702be21dc2f08e1f031203bc786811d0fe63d3c01e807900da01c46c385e11c3e081c0c480ef00de3a4406c80d70e6e1e0412482f11dba20f421688748fe701b40388beb1b0e25dc0af886b10ee178470f806f1d223c34290845105d612b472d87f310521ed41788ced1db92fae4bb815f10d621dc2f0806d00d62fac0d9929111412fae435897702be21dc2f080c300e22fac7108bef17e64adc79c4bf380da01c46c58207031203bc0378cdb1d292fbe03680711b16081c0c480ef00de3a5406c80c90046005c1e1883d1dc20fcc5f7870d0766056c207838697df01c40368d8b00de3a543578f7506aa1d925f5c86b095225dc0af88770bc201c45f58e1917de0bc46374bef80e201b46be806f1d1220f41e183c7256e3caa5f5c97702be21ac43b80c309ca1c3460d815e97c726741b8893697b703c4038806f1c6631fc01d831d240d24d601b908e90ef030c0388c451e1d030e03880c3126a21dc5e885df1dbe0bc47b84bd180e210f41788edb09563b7249ac4a1094622ec2ef8f7d19a63c6245dcf211f0a0bc477440c380de01b403080f10186128424e84a3117624d47908f571ef636547c282eb0bca398471484eb0076081c45f8cc0926b036406b806d0bc6177c7128d8f107a0f0c1e384291e8122ee74f85df1d39030e038806f10ee030c74985df171921de7868f0f0956177c78540c381860d1c45d80f100e221dc7b58e5b0bbe0bac21e4877831a12ac43b821321a121de06c80d700e224d421483f31141030e1a388bb01e2036406b8071018621dc5f1818d095645bc1e183c7085224d243bc34710ee217a45dc07100da361c6c484ab0bbe3612061c34701e2030c45d8bdb17a224ea5edc0d901ae01c45ed8be3031a43448b7911b12692f8e7b585e31c3d2f6e038806d1a96178c6c44bd1868e03c406c80d700e201b4216893508520f0c41e916f032a361a49acf330bbe3cda45dc7130a462682435c97702be01c4036806b17e622ec5df8bdb18462e346108ba3184e0bac5e88267179e1c4c2f182f117822fb40c580f711422f8c216886b0a4624d25f1c06b00e2036406b8bdda2ee302a5edcbbf00d62fcc5ed8c2d186a13ec1758bd3179e01bc0358bdf04ce30d40368ba901b2035c03085e305e22f1c5f8820701ee0d1c4358c0f08520f0c15b878f10ee1d32435c347040e01841e3842d056e21ac81e4bdb977e01ac5f9806d093e2e9c6188bcf0bc60bc45e28bef0316228406c80d700d624ec21683f3085230325e7c5ef0e1a2f2e0d28023002e0ecc0f9815a977f01c40358bfb1802127c5ff48bb82be25dc5f9807100da01ac2f088bb17f62e746008bb1977606cc3d64b73863a40d25b5cbcb184d22ee4bb815f17e6178406c80d700e201bc036806b00c2008c00b8ccd16d622ec6118ba917be2f1c5e98c19040e012461a82f117e20d1c07a85c3076622fc5bc84e703ee2db4614815b062a026428083f3206e10842168c0e917f0d1c133831d117d2db6064801725b122fe43280a908fa1d043c782b8917704740af897717e633345b585e10bbe01c4036806b16da2e8c5e08bd1182a062c024870d00d601c461382f117da03d40378bdd068e01b45d1820717a2099c1d98b731176074c0fb8b75117e451245dc06b00e2309c1788bed0192008c00b815b01762dd418e88ba96e70ecc037807100d62f740368ba301b2035c0118017081e49cc0ad8bb307e6429c2108c0a96db178406c80d700de01b40358023002e126c5ed8ba1177e2f3c60e826703160bc45f583470b860ecc5b6840f24e6056c5d883f3214e10846044b6d819201ac00b88cf063a4b645b94b6b85d60ed42f08017004a170c5b5840f22ba0ac25b5c2eb076a036406b806b0046005c012815b0aba06041f986d323261864158832b066e10845b68b6b1797) (ReplayFast.packedGroup 6 0x365c32580f105d63ecc6aa8d4d007613ac10588bf18a50f26061886b060d0f16037806d10d63572183c0c300e201bc03683071d220f146ad43078186057c0b98055037616d4038806d00c20c1c6c38cd11ac612a432580f1068e35f46c582eb1f66354c6a584e5007606541058d8300f248d439843078186057c03883071dba0f162b5895e860f030c0af817300aa06ec2da8071060e06340c48d271c3e192c7d94307868e05cc07880c3042a01543b290d107860f241e283070ad622341fe83f912ba407c470430780e24adc79a41bb892e036c06c80d7019201c4037806d0a92179431381bb1a4e3b746c38e9101e20d1c89682151796387c0c4896a8377125c313924f0bca036c064854901b201b4012849d225a0c1c5e588d901e2249c476818100ea21dc5b68313125206ec6a649298ae206244618c71063237da493c50700de01b46ae8ea31bea15c4175834b10de217c71a48ed81e21274036806110ca35346bf820b05d613ac6aa8c53007622fa432c50700c208542b8886f10c9236624e8dfd05d6339a432c0f1068e208c8328731000601e2313c5e500de01b403580610046005c31387f31a6e3bac7508d9709ca13ac0788347042a3de46619235006e0bec39e8731014e0ed403c81d30302056a313c5e5092e036c06485490d3601c4037806d00c2008c00b8d271dba361c748886901e208541a384e509d63d7465980990a0648d401b90350e7a1cc4053831d00f2074c72d81811f9d179624b8071094625142f289570c46174469581a51c4117962bc857f07fa25ea02ac1730186125c06d80c900e201b496f80550a92493c2f284a31ad615ac31145e580e201bc0368f0d1ade39ec79285710c4a195c4ac405582e601c496f815f018616d4037806d00d601842f28d131e1a35bc73d8ec90a0e12745f782150ae20d1c0788f050e1621bc2f5882305ee1cf430b805511da328c18a88388bcb01c406180d901ae01bc03684a31d8a35ac73a80f1042a06341a3876521a20f0c2108ef282e7057c061807100de01b4035862702e62f9c5fd8bd7173a3004283856909360d1c10a8c0517f2188c29e895b09d62dbc5d880d701923ecc0f9825910de01840c0892906e20dcc432800320c905ce313815f0186125c2f28173128a069446c85690c46306a46cc07100da01ac6244173892e01c4036806b17e2308c5d48507042a15c461a886f00d601bc5ef806d175201c461180db01921524030912d249e2f2c61b929b178e256407a892702e625722f2c0c300e201b403585e518462ea4435c57112bd1796061862702be1794496807100d6309a2f2c5b50c9601c4036806b11b22fb45d1856b0e1a036406b807100d61bfc2f2895d12522f042c5842d17ba2232325c70b179617aa313c15f018601c4037806d00d601845c18b8b170a2dec5c08b8f0a0e08542b8834709362e4c5c489290c4614f44ad84eb06e60dc45b2886505d601045bf4623892e036c064854912ae1a6c2c292ad12b9057e035815f0c462e141788b928c47057c31184a31a6e0bc4689462380e2343c1788d2a890301c424086270c951206038806b0c462e2a0afc0c310d612040af8bbe978b17445e244818e160db42da849701b6036406b80c900e201bc0368bf3188a4b7c35a85490bd608bc0f98fbb04b20c9c1988335030246246378d6b1cea39247568c9d1b8600ec133834d01ce423c85383c3090131be037806d0a0e128c6b78e7b19463acc6e482150ae2024c0738cd8988b1c2c2da849701b60324038806f00da0b8c5e585eb05e215243578647188a128c7508d971f1215c43128958988b01c443484e500e201bc0368f751cba3a546c58e211ec2142c1aa8ce097e71c2c2da849701b60324038806d00d62fcc5e585eb05e215243578c45184631265d18bc10ad617444ab4c4580de01c4323806d00d6306c5d48bdf253615c44ac4c1b80d615a44ab85d117912fce38585b5092e036c064807100da01ac5fd8b9d0ae2301435a85490bd607cc4579265231224444aa81b9175d21ae061849701b60324038806d00d621ac5df8bf317f62e7460086b70a923ecc5d84bf3977e125c06d80c900e201b403592df0d6a15245f78f0d1ad615ac0c6888d1f6606ca5f7cbbf00da01ac2518d6f0ae23ecc0d992dd11192efe0388bbf12ef25dc2518bd189423c624bbcf0d126712ac785486b90d6057a43ac06b023a4b0c24f8c3090d71c3424b80db01b2032403686b705e2152417183870bca0c5443a89330fe6128c2758e2b1b2e398c4358cc2926701ac61a892d818623662b4895e90eb01c40358c2700e221a4275807100da388472e8d8b196e21ae0778189007642d485480a890d33d442548f6c8fe712742518f58823b128c08e41638ae2255a0afc36d00e201ac178815f106a058c5e88c2082c7128c618415fa5862f4408ec4a11ef9030e08e815f12ee21ac3f984a10946058c0618f7d05e23c62061c4a301860364064807100da01ac386886910ea4b7c0d986b5070e21de01180170816103c0ad487581b2035c064806f00da0b8c1788e631c563a846cb803b01de062410380790e621cdc82a8781048a21d41c386af1f1218949414875866a49cc66181d71bc9207e78282f11eb1058e43587f3094612840af8977018621d40b18f19179617ba0b1c15f12ee21ac3f988750946)) (q (ReplayFast.packedGroup 6 0xdd65bf818501e2035c038806f00c20dd421e8cb709ca3a547b0834721f61cc4399873f24262e047b8437596fe044c0c280f1007201c406c80d700f21cc4399905f0e7e0bac5ed834723162db4654837518ed2db603880250152420c18a831916da3fbc71d4b81842a48d25bfc0f1007201c40368d870956064c6c280791b161ccc39f84eb189e02a418e82eb1aa52dd618e8267068e2dd43a087890f1e48cc15b83a107860ffa5bac31d01492db6038806d1aa6394c089918a96cb249c02a497586e210ca4a2cf51094e3da23b8c2f100e2125c06c80d7019201bc0368023087a25143b8825f04b2422c29e81811f760c9c1f981c90842350c74a8d8b1d7e437c79c4771881e1dc24a2c0db01923ecc35b85488ee3074c038843d01b2035c064806f00da00941c386b70a7a07a47c5818107e60c4c2108e951b163afc6ee87711e7124b621e84eb10d1192e0fa870c848701c41218e050c9637ec03882f11c411d961098cda8c970154244824300e238140368d4b022604d4969806f1be243ec398905f2316383c1a380f11c4201bc0388df125a6192c1758de88c97036406b8375a23645ba121c48900e201b412183750eca192c1038d850956361a325c48900aa063c01c807100de01b43258e8f1b0a3b6c08990fe8c97122402a818f01de00e44a2864a8ecb0dd424480ef00aa00e4038806d125a25144ba87651ad525d6496894509120dd402a80ef00721d944ba49458b9625124bac07100da0bc46c5492d86ea090c244805500da01c46c28113031e03bc86143758486015406b80710046074c0ea892d03923762118c23106e924b601181d301ae015424484a7039224b24adc07100460d1c1a992311d9d24b60ea818f01de01c4037806d00c231b46d48dc31a7e37546ee820709d2375c178809909f236e442fd0fb068e40ca3b2c2070ec91cbe36e85738e5e15ca3aac20701de1d92121c0d901ae01c40368243040e08242138d74866f080443c42438912015424b80db0192256c2a48243066e1d54038912d0d6e063c01c8cb71dc2244485490fa8eab036c06484970a92139c038870d225a1adc3558f7506aa063c077807100c23d8477091a3224d0cde06d80c9092e1524038806f225a3a52121c49701b603244ad85490912015412183370d6a1a6c0c780ef0072036406b807100da018403c87310e661ce482f873f0f6224446278c93109221341e1842119510cde121848900aa063c077803900e201e4399873f122232da121c0db0192125c4ad8549091201540c780ef007201c406c806d002e009427584e70eaa01e439887330e6e1ce482287810f62090c42f83370176103418982b10cbe24b46be8113027924b601c807100de01b40308e951b163d8475f81131259217e077807101b20184012897507061abc35a831310be2d947ba91a31ec12d961aa834d1d8125d634d80ef007201c4037806b00c20bec353897516ca3a3474b834b23452d9607780d90192005c012834706ee0c5405d81ef06262d924bac0711db202644ba4b65831e03bc038842d068e0ddc5b2907d1b492d961a380d901ae01c418b916f22363ae242fc07100de01b46ad8e8d1cce38cc74b809906a2141442f497580e201bc0368e6d1ac63b54721811323fe48e24adc48900aa063c077803912b643343bf495b8b96122402a818f01de035c0388023048a074c4ad81c918d925ae2b5888c92b713ac493c1350ac91d5606481d3002e02ec0ea818f01de00e406b807100de01b40308023065e0cdc0e48dd71b4a36c46ea8da91a7e10dc85a8113124e1cca244c07100d601542448755184525162e992c0925b10dc493491183ba2442493c09704d61c6a488c0e9014d1d56035807100da2e8c0c3813501ae008c80a875516ea24445d981cb03ce24a2488c135202a249c457895503722442493c06b00e201b45d18187022608340b6875f208a1dbc3aa8b75026a074c09e81bd008e30542748c1f0b3a30944938929835a2232493c0db01ae07d438685e30b811d56035807100da2e8c08992b9176608343aa892689130154035807100da2e8c611856b09123092493c03f226523b606b802303d20722244c13509112386367855e91b31b4c2b148778cbe25d2438c5790afe220c4bd486f878e20f23b2c1890c97422403c46278bf218622f2c8590ded1206399831d23050f262078258878b1c8c29641bb84ce0ada0b9c5b712bd057e2d4859d12a9046e251849b17f1030e36e86f480ab030c037806d00d6057c02a8bbf0902046c0dd850710ea05cc5f88c2d17522f7c07c83470ae221bc175927917a640fc13382b7060f0f0c1e392b7181d05ce0dd88750b6a125c035849f0ad205cc4a28957034a2f120ddc07100d616d40368c2118462e8c61385cf0ad6255c0b9c5e70bd21bfc0d2895d0b16223208dcbbf0b6a01c4036811b02e612ac6c2818d0ad622341fe81a512ba17a42c2895682e701c421e8b8d0b6a01b47b28edd1b0e03cc27e8347042a0bac478803b02e630ec70f85d310e2217a0b9c0d7019201c403085e9034a09640e981f11966024c18e90c682372efc2da806f00da141c08e84a309423a746c78ee505d608542b880f110ca397c437818100ea099c62592890bce11e437f811a80ab057c06185b500da01840b9805503760c1c24e84a3078a0f2466a8d651afe) (ReplayFast.packedGroup 6 0x84480a92b91a810afe036806b026a035c0648ba9093e126c5d38ba1175a139427582f1174a2d9c5cd82bf060e2eac2b483e912ba1c442f5870d05d62e6418e88c307fa0f221f4c06d00d62ea406b80230b1640544468955035a167412981cb17290c1e036806b175204d42f085c3035a2e5c175819103ba2e6443c831d081e21f215fc6230ad221c215ec78d056d0ad60ef824483b7164c2e041ab8b42072a0b1c09301323202012c243004a1284251816310ea015408d8cd300de3a740c280f121f60d1c398905505d6397c8b782671899058e02a8025030a04d4036806b02c606b44468055004a0614121806b026a01b40b181ad10ce1274251806f00c211ec0d58e8b103e386c5e180ef040e217a0d5c24308f611fc02a8025030a01ac09a806d02c606b443384a3023601bc03084eb035631c47158df501ce0bc46fe90fb068e1cc482a882302d20af20d5c135030a06ac80a92b8835701ac09a806d035a07e443c81dd03aa318a0b1c1ab02c6178402a8025030a090c24e84a300de3a2c7ab881f10ca2f0a0d5c05502c617842e58243004a061408984e509d606ac10a85070ae223c43b3881b0b7506ae12180550072128c08d806f1f0a3a7c6608f771176024c21d90fb0e6248e41758e6082c7015401281850486046c0d581630ae2076c4464163848606ac0b18025094601540c284a1023604d4036806b1106227c0d6822f0bba20943ec822f126e10c448e841507e6240a0b1c97b02c6220a0d5c497048600942518055030a04d406d80d7019201b403582bf0a9206ac44881ad056a1ac4896825f2036103c37b88e9118a245c429838d0f6a0e8c1458876856b090c0d581630fea00920d5c2bf048600942518055030a06ac3f984eb1986039c2d891588357036c0648497057e152434d8055004a061412184a1093a128c03786b503562f0c7458c4121f60d1c28486250e621fec34541ab8486009425186f710b6208406d82bf00aa0614250813501ae01bc03084eb202a17040d584770ae211ec74f8cc1056a177215fc243004a12842518055026a036c06b81ab0ae24b5c7bd41ab80aa00940c28243094200e42518113026a01b40358957111a1bdc0d6885b045e20842ee88f10b621d72012c055004a061c121856d023604d40d5888d057e094c45790150b5e255215fc9570b0a076e1fe895c8357061c2b6813500da01ac494402580aa044c121806b004a06ac5e3820703b613ec23d8501185a05b4614875f09ca1cfc60c80471222139c5bc41db804a01ac02a813500da06ac0d68bc700de2f7c08d830710ce081c035811300c20afc83180f503b50afe037806b17be0d1c0edcbf105e230d20d5c0250236090c02a806b035621d4616849909f630640ed83e9057e10fc089806b00c2418c049809916f213a4614443f80d606ac6168055026a036c06b8215087e4aa21f4c06b00de0c1c5ef41db80de01ac5ef834703b50afe03580f903b70bc45f841ab80d6090c06b80c900aa00940d5825f01b6076c5bc81d3257e015401f811304861d7447841db80d6125c06d81f507d230d20d5c11301ae01ac01185cb0bc230cc10a85070ae223c4446876704a6206c45785b90b26072c5da81db0b3a2de42738c28804b015409a856500d601540c18bc70302035c064802504c1057e36786d707d50096121806b00aa06040c18bc702be30b406b80c904b20094121806b0e1a178c4358c32804b074c27d806f00d62f7c08980d901ae018401281f503d2103c5bc8bb50626024c01f80ed041a2f941a6826b20a20afc88d8c0e82bf01ac06b80c909ca30a47c585e11f6630cc2b8825903d2057c5da411b80aa01ac08d81ab030a061c60041ab848601b40358b9d094635ba08dcbbf00d6122412181ab023630020d5c05500d601b42448b9d00de2f5c121849701b6032403084eb16de13945fe8501087606ac2a482b5177621243af87ad041a2ebc4768da090931ff426a47ad891201ac02a806d173a090c089816d0ada300215ac03f0126044c103891101d21d0439e87610e3a208c15a816a835706ac244824300aa04d4036806b0bc230040d88c030ad222320d5c06b00da12245ce824300aa04d40d58bbb0f5a3002244c48901ce090c24e84a3177e328c2758f048913015401c848900f11dc6280843b09a912265df84890ee2090c251806d1ade090c251806b0486015409a806d03623e2c2f08f210ae222323b8c73120be1ccc02a80390486128c09a806f00da01ac03081ab10ce24b47048d6f1cf61394424820702263c5c280843b0ee124b60358055026a01b40d588670e62417c3998243094200e403780611c0e35b473c8849040e044c0b6847708f61dc63b8871a91e308542b8816c8ee30ad44114489848612742518f0486eb427437b424389120154036807106ea35ac0c2824300d604d44bb8f0d03623e2c2f0896b1e1d0dd6121848900aa01c4036877116ca0dd490e8edd09563b6c770807109d6324c073803911e21ccc03c48f181ce01c40368d6300de39b401c80230e7e029c17581d303b6390c6dc895b22de48c41e38ece86eb125c5b2824300aa122401c807101e22dfc0c2811306ea24b42758b8d068e43ec39887330e72415482287b105d623c413382b90c42035c064801708da04f40e980bb062a0ddc34d825907fa19ba496c0711259)))) (q (q (q (ReplayFast.packedGroup 6 0x18146a94df18b0627a26f5c80d0f0517962f286109bd30dc47c985d9086537662a9855e9baf117c2b14dd585320a9c01a448b8dd60b2c301848b0c9136ee3d187d28bcb20b42f24db981f21a741a5903490e71b7c4394545870a151435e4db1816a08026c6c28b1b1936ae2f9884a9b530ff43834da58dae404a6d0c45119d9367622f855c9b3319b438047a98f5220c2524c5ad1491211e42386a28ed31ed43b44d9188c633b25e2c531178936361c5929c9b13113424a4d85819e171a6c1c7290fad35fe096817a8aeb15342db85749afb0fd43834d6187ee1c1a6adc3710d41355642c88330c55354e16286489a8308fc2194d3f80a20bea698c3710e4d34be1c586df0795136628884d909d934b628b85c69a53026c05080c701aa491a445c025111534962df8f209a473df471585d31f09348636f86db15ad34762ff829b0c392a462bd8a90938f2a8c2db8a9c938b27144e38583153527162c4857b138927562c4857b0b0a275268dc0c701a2098491f4b159a36160c2c58b149a37275c2bf89dc9a17342c7a185db1c29342e2e885cf1c2134267098f410ba63d125f1cbe31191341e2928f929a0b04042a44cff86e210ba561c6dd0dbe2b0a364c54b0d9233fa681c6490c8a340628e848c99ff40442b1462788da189a67ec65b0e0533e632d8fc6899b1fbc2664cf59f4a214c36392b0874f0a2c1d3813519ea33de228856499eb0a2c911919f0d8b1b148ee4cf180a602ea676c14b0ac9339e274856499c31bac30286d8968b014c07f80ba946b28d45a285af147928d62d685b114692a865508aa499b702d454fc46f09e9281666d8a050b5e2a7a66dc5ad0b62280a2e6c5cd086133667ca855c99ab3e8c378461b8bfe0a6c30d4cd3a4960ea2668c135202933363878c448e4f1c9c3794c6f86da31ba439c38b10e5330e3338708997311fc2bf8cb90de9207640e8850997321644198628992b1b8c5d04c938be61b6c7d24c9187161b8c3904c81870a1b0263fc53d176931e637583e698ef037412c4c75851630ee61d8f9690871c3c4214c718a7a17b2637c22f0865314e29e86b8989f0e1487346558a72195435c48438dd219a44214c4d8db61bca625c28b18930e2c1d14c458cd21ae2620c36d067130fe36e8b0098770e2c84b4c378a1a1522614c6e70c99200e40186f4983f051401a488d814200d40ad888c983711bc8dc4bf38246056a45fc0eb117d2fbe20a921e97db00944a94be7804a253a5f2c36317bb088c2134bdb836e46925e5c02f20552f1629d80e297871c443864bbfa15a1bd25dac7130bcd2ece1c183409763092c0714bab821607f25d3c53d0e262e325d2cffd22692e861c591111ff52e66110812903952e5608585488c9f425c37b46278c9e189a5c6c3830d7d0dd61ba84329007200c4294aa18b5a2a825c5d1f508651d2607c8748971342743794b85906a06ca5c1c0dd04c12e068d28ffd21252dfe32c864496eb194430d4b6f8a762db623384f488e330fc7cb42af88e20abc30e4b678432038a46ec02511b91de63bc83a8915b00944564b658cba191a30fc65f0c3d25ee1c0834092ef1b7c53f496b81e644624b3c0e92289256e079913a92af03cc9464955992231d21bcc0f906f125160779102926f084c86f492d868a42f2392c0f30e4910f6290843c8ec7026c3b148698082420a3f9c7f310d124a6108927a923b03b4053491786ba48ba488c03f2339213e07b884e909b03d442646b189f21ac22ddc2250b7523b611281aa879303fc1e448e9807e2442462c21b24e90d9e11383669187087c845483981ce20e2098c225026122ee0a4901c915f08948c9436186c23e9a448c6570cd6123a446c4430ac50016312800490fb19ac2664879812a025c8d248778a3e0d94071432385160c8a43ac3fd0e1121c6367870090d703f486a48678d46488437b486581e2001242fc6d707cd20d60be914b03691c6618b90f6800b001438c48258dc21b745b047758dd6124221ec4a11289047608e8c31106a30d208ec11d087901e601b8078826304c43ba476380d603ec7e541718ec605c240fc26706a60ada3fdc30f067d1fd62a885a68fcf08948e347ad8c0a00d23aec44122611ac621b84d68d1718d4850407981ce485403c46238262168c81545bb8a2e4b2a244c60709be19e221fc22708510fa613782ce87930ca419bc05701750c1e252804309f610d418387e725090c1e252804301da15f415fc459237a14a2121c051098a023a08dc6db0be649b437940558c4a4a02012c06f00da125c02a82430236009415f84a3007212742508d5d1afe363c6cb84eb05e2314c6b280e7060e493c6cc862505d63554841909f25050c1e036806f004a090c02a811b057e128c6ae806b0942363c24e8d7f1b2e0bc46b284eb18a6039c01c8135060e36542f081ad1a9a0bac0ee818f231a35546bb8b7507ea4ada183c06d057e128c24e8d7f00d612846c784eb18a604d42da8307035a35342f581dd031e1c2c19b4307857e128c03684a11b1e12746bf85b500de35746cb82f11aca13ac62980e709ca363401c80d701923ecc1758d55063a0c1c12c81d3081e07a45ba88c31a8216a432d847f0b3a259a183c06d00de0afc2518d5d1b2e12746bf84a11b1e0bc46b2834709d6314c073813509ca3634280809900c2060487d87311046) (ReplayFast.packedGroup 6 0x434e27f90d2a5a71e3439f8868a59f0fb48b652cd8a7a13b2965c68f23354b1e2ae8ed98d9e3b62002c50900094b0e073807ca583082407b8752a57f143c249509b9f22105484d4cdf8bce042c2f54c4799be311a672d13f0d31337e67281d719bd255e28484350936255a8b7d16f0d454a5e01d807a9acb4a5c0ca81891add2e6e5cd8195031235925cdcb9b03162fc295dc02f02b5358e6b28b9b0946358a95cc03701494ade08c816ca5673a640ad52b1823206f2956c697062219ea954d23b06254a9e3c1880d0a514a86114855f0aaa05e294fc593039534f61048d3ca53715b42c644b5896a1d7294cc43b0a02121294ac03700f54a46096817ea51b0e4420241c9844a0722942c22902f94a0604b809518b140de04b8345062e40da93dce75078e3bca3f2c7e50e8d49e637483f5201949d62078bc2947719b493f4a1f947626dc11f8a1ea4db040c10d8260a25f1c442f74d0b81ee44ba684cd0b1a1133a60948ce8a4b3040c130525382fa05ec065801b011d493e28a84490929492e9258b0913a608e4511524ba49628fc11b89e8a49708fc11d89b8a2a3127c8a8419d833a33d6090817a8d8b089c0be46c399ea1b0c3624cf599ea1bca295c4f90a55491e02e82b0a473150c5da51f782ae47da40cc5b9037a1dbc40c52378d3e4964307523585961bac919c6010c892dd62fd8b74a45f197c8d342898512424a910c4e50ab948762ce8da6a42b18947884865868e2192869c0f921a5484e0f581caa18b018c8625209842a15ac80e52078a0e4a128ffc5010876120a8fac4b5230d09fe189827f0cf146f62e8820b12891d5e01c8756a2ef10d424d84589a9719948d34b658bf619ea4b7d1bd0fa5220e73d83c71df1105e20b842e84c701c40378b6482e705cc4bf901512dd05ce09a88f712be098c01289531a9645dc4d38883101e05ca8bbc95f0dba408c4904d4b92fe01c4036857b0afa269c4508883034a15ac2b485d11a95098e4af897f00da01ac8bb857d1142052c13181b2a2ef257c06d80d70b8e47d48bb493581ce24d28bbc07100da45da8fac07100da3c342b88d6ea3db35c494a8c02a3bb1424133895692df16b44b751bd8f8e464a8cec28b23dd465e3679012a3270e3420248a98b6222a28c6c4510a42132a8c1c49d1ea945de7878d710ada3c828b7d2210de511962fd84650c3145660c2818317911c861c68720a28b1ed41c686c90e4144ee904807c87970e4420a83caa267236430e479384ce1e4c40f437986960de2831c0b909e5122e32e848a8ec708ac3b1486981d621a2488c0e91221231609088c49f3b1ba47ce48bf80d222fa82ec06520c5002e032800a92af189482e8054908b129c01e807a800706244ab84a11fae21140088003232d44ae04a92baa24f013c8054b8b97163f8a88dc04d011d446620591eca2231a0c34f510388161c3287fd1b10de540861c6813b204143ee1af922aa1cf19ec1b0864ca1bf3b247268ca320da39ea86ac65f08da4572868c09b014213ca866c7f31869432e1f282d107d5431e79085711e19430e281859d257905d60ba83e6a17b0dfc34986bca1731bac1658d0288c317f423050ad85ae0faa855c6d50d9a0f92854c2c30501429e32086d8a13f08ac213509d8dd6192284bc5510aaa40aa847ce410296346a845c0cd1705422610c902a9f9f3f3c58850838a6a497a83ec09d2056035c01a4cd3904a334a754c14b04a617ac0fc81310abd050e206820103fa050c75450798d26409c35f50778aa216ac0f68562a0e311fc5a05051862e10ba81ac68f0cf53aa604e80349d4f0d8481a4e39843a44a41304e378e160802644cea724a638da5e5cbcb062525564aa8ea919120c7471c44438142110a730ce6119820c74774503d8a22171a81dc41514fd40d67e88646a04f0d641af867aa0370d641894ce9844205e248ec0431239110e2218034971f406c67492d5171d4076089816ca03740445d4818f1a9940460c18185178d403e1f383e3044e05e23dbc7b70745383e0658e0e829305240d84d2d9a5a16aa7fec51b091d3fbe0e081fb043604ca7e7caf9082a2b6a7e5c17907c120f66b78c011d9239ec41e8e089d833b0468b4fa78dd63dbc36c4b15807201ea4eac9d516293e961f38fa3825a1b627c5c67f0d260c4a7bfc14300690e661cb839900693dbe1cd8f6e9eef08a40d94f7594de29ac2db8a649edf0e7401a4f5b86d20b3a4adc19512b53b8e1aa80f322dd3b8692e83bf072e00d20b9c97f02e625ba76fcf95006a05142af4edb817213c276cc6d707c53b067608d769daf3be4764842d1c113b5620a89ce9d8306146074ebf93c63ae62db89e09d471bb436c4ea1838616aa74cc125024e1b6274bc0cf01be098274ac39d07c53a4e10f85c6976309445d84ab5871a0e2c55a4cd38db62cea52dc28b19a526ee4dd8a5b0b1626f24ddc57f0b0626ea747c54b201d2f3e5e783a29d1b19ac2644e89804a2302737ce0d1d9a10b477e4e6d8d3a0f12733c71124d1398e04782f69cbb11042484e598a861342722c5370995390e69086f09c77059c6b74e359baa0ee2719c451023536663888d989c4b19a438047a98f520c92708c6e71c21386e29985ee9c231c448134e0f819e17226fdc53f0a66038a362c6c50c2137de36987ad8aa6340a301c6030f5937d623190b89aa7)) (q (ReplayFast.packedGroup 6 0x15729e8c415251a075490f4e3b8b0638ea9e7c36905fd4f362a98c8d1bad31c63898c70a7174e2c7b253cb8cb23f1a8a2c6db023611446268853228a21429e4c28b25394c7698e8bf6a6cb144c9b253c78cfe19e49e2c3650d314b9697286c0a78707cc12e4799812e1e629e0c10904c14efe1fa86e90cc61c1a8b6cdef1ab206245eb43f187e245b29dec6cf16ee1c129ddc1b925194ee61c8884a8fcb010c22c87e5014d4bf614588290f6a4bf430853b7a70e1b4c8e653b5965a2c842bd8b18a767425c0fc50df8c7e19fa1cfced721bd09e616586410c7a09e41cf400389f6000a9d8c20704891b2e2f986e10d952f3e1c68bcea75f154427092d90ac5028e051831919111136226848c98ef033463b53ad8a0e17442b4848325f74bec2c640bf8fd21ccc24180bf00f54eae20a8afc8eaf04543ab521b8a06486a91fc099247d416e031834720b54ea606380d104bd23ae1fc81510abe1b5c2a9855511d5072e09181caa74f048c10c81ca8ed304ec0cb87691ff5405e1f89016a74b210c56853a3a496097470453a18cfe13a419f539f99aa18529cec03306260d94244539b8c124e1a43ac70f10e91ea63d4861097670a8c5d9514d882a42e611b92e89d6f154c85c46938d2645321f7c46f0ac505361ca83ef029a0ef2417c40f03f51fe641787f90961373602c804f0361100677e8eb7080237329ccc53d0d814e5e36e8b329c7b102c15092ce916722cc19d4c8d8062007c0ad4c7b9c7a326463d831719194e5629b84f4a72735b4688818517fd3bbe7c0869d1ddd4e462db8b3e93bb16b44ee538f88c613d29c6c6cf0dae0f929c5cc19094e308a9c4c6010bf619ba91bc5f3246d4ce60868fbe9acb359499c50fda1fa0e8a5b2c68316c946ae20691aa8ee71dcc0de45178d9e47348e181c30a2e171a9c3c4e10cfd30f661e897ea70b13b42799383820202ea9c0c0b508de13ca5bac2a516e948b627e82171045484e1b5922ca097048c909400d81ea0032755c1dd2095391e08983c70f2538f671e8eab0636391a71ec31d063238f29bfc35f0d5e0e1a8b3c0f722cd4df634c85190cfd42d626d919aa09305ac82490b4a6f711042465379901214a2995c03d094e4d3a980c4a1269d01f6980803b00f900361a5874c801713ec103818b093e15b4005800d2655002e0c5849f040e15b4005510d89f6126488653778bf618729b1c20926c54d262209348a6c710b4124508d821a4232853d36302d90ade1e382b68c7b18f485353758e76203442b50af841642ba9b9c03d12d54dc625d9130a6df13fc1ab874ca2a313ec8a8508d86be42329b6c0ef032a01ea005c00b09054dae38985ee804f110401353698ece20542c65367803e023a8a7c499229d4d963578548a6c7412404053618c0219d432244878ae2121a9afc0f321894d76113817ea6b70424877504789f210dc26a47498d3a1d227d1c12b1f4501f6823807ca15f13f485753598d3a0dda9abc2090692208a9aac097069e1d329a9c44d1f55480e2239202a6a308a40bc400f801e0ada9a7c0f300f94d3607c8355094200129a5c317106d464e8e291928c6703e427f869d0a5918be319862ea69312dc34553478abe3ffc8e34f53870a1b04083830098334d1c60c84a11ea54d1e24c849d18594d1652085af16914d0e58285af14454d061c18338903b313440e933495eb2c3457a841515ad4cfe56a8b0b082a2bca99eca5914a6105452b4ed5939a3b544e9533b87d20c0299cce09177606346a353379f2e2b5299ac5f30c59332e0c68193032a332a999c4110e194cc6089905ca63f025c98f520581ce4812997c52b1092201a991d323067d4cb607984ab0a5e42fc03d52338d1e48ca995d06500164ca60088482a64f093c2f54965820e446a49fcae9158e105458048eb9baa0ef2473c4a109323072459c67509e122c61f791ce82873e5c7fb8f90805b026c04f893e8043008404d802d003200ac66e896511ce050c45885ad1165239e47385ad19c623aa459cce3116525962d885af19c62592991c01900564c8a992c40d02ae3902991c38305614c863858d1aa63f0d3c82e531d9c0206246b452518a9a32426bec6e91af948fe280925098db103c91f4c4798da311a98dc0a1013613ba98cc0d301a2109a98bc0a1262b027c33f531383ae0912988d1e522ea13c2987c03300620e7a899c46d22652bae0188557039316ac0e485a4942f285c57585b11429285e2d785ad142d4c3651b85b1168d4c2e22f84dd09e5450604f80a122814c262ff829f23910ce620582a106710e3e1c7813907494c1e26d84eca60b040c913530385660bda0b7c11302dd09b6133826d07454c0613382baa5ff1b7c83f8c48a5fb1b1c1d152fba0a6204203fc07f21cb43948ff50f18cd60e0c87852f9a5a6207a821d0430c1d4bde13392f5868e0ae2979d0530fb94bc616782f6a5df084c80e484581e62112976c2250bd54bae11585eaa5d31b7c87f52e7835a0bd40d752e5a1f61ae28bbc04722ed3afe75f89e8a5c71bac1f552e18c0219ea96fce7f1ae60f1c77e4c41882a3e44217830318813e961f183e7044e3e940bc52dd8aa2157c96cc5ab0fce169212dc10304b543ee28f90faa5af125c4ea45178a3e145c8cd4ba380c601940348ba2848f174c123504b885a0d2482552d580b6157281ac6012069) (ReplayFast.packedGroup 6 0x1d963b2853700e201ac23184ca8ecb1d944bf806d00d606b40a588a88ecb05240d2897f0b5a405447f4149a00a22840a480d7019201b403588e70366052c12f41498292257a209c5af11c905260a488e702a223da0a4c1490dba01ac0368bed0366094c11788e7026a01c4037841307c2230c4808765218d2406038806d1ad635bc2b48d7091871b74038806b1186132c2288469203e1bcc363838b10a649ac4804765927608bc87f806f200a01c4035856d0ad62fec73a8f0f11863c2c0798764a1ff01c403691b5284a35a2209c93b082643fa0a4c149134d4a4e07780f1177d40160a489a700da01ac6b280d901ae01bc0369293078610a48028883910635ba802c0d901ae4a4c1e1842900d608bc49d806f200a06345fb83c717ad4a4e9498904a8671c4c8815005a00a2482a18c157081a50b62b186d70775351e2b68e7a82934a4c5f6866d1276036406b80c900de01b403584291fca25fc48281491142098411f916d263a0f1c6a34149a85a035c064806d00d605248c7542f80e201bc373913ea85b3f940b9522580e201bc9124d558be63552a15c53712fd40e62349038a307509c6bb4fb59f6a19ea21ec43d1862460c7b448e780d601b40d846618cf219fc1b292a8887b10f44738c2688cb19842324f9b8dd23e6aa14ce990ab6218a5b3c09d16cd271e4e38aa69f033e0465080f9191d3e0607580ed1d8d38b638585ea98e738b42ed8f80862f0c5c6394e0b9eb23db424c8f7c98bf024c04c8c5e9b7f382c65281d71b9532666ff8c9903ae36fa98fc113263d3d967b2869d1db94ab636e92aca84f509c2b8856b1e69509e79b856d1e89359e6a88d7b085a359a83ac0690a1241d222dc04708b5155e2ac8557006905ae103818b02d550962b68ef2a84713fc34e852ea63f084c98f54218bde087c2f353efa7de4f1a746c5431d19507e2c1924c988f11fc62350a784d60d341844d3d8c120c3c33d4d39831a429a107c20f041a081c1098d9e841f34e4102820f1a9134e669e8d38a4af3e3c33d42b78816495a0b8c213078e05c415b4877813e21da859c095216550762b58794a837039c00254198196037c2a4533ba6762872a0bc5b716315056303860915d5504ea098e270b9e348aa09c5d11a4550463378f22a42b3ca490a8e7e8e9313fc3a44fd99fb21e52a07c097068a1d32a06c10d0a912c7e4ea8b1f0afa276211acf251c9a3c6478682351cf5437694090dd23fd46ae36b85530aaa37548d54b1793aa277c58b858716691f9e09887e70abd502e2b4856b1ae9502636886d50c890cde278833709d943e633590f8a1530c3c30490a8a80f0c3c1405405889a1932a01c55502b54b0e2aa92c2a80311b41529376a7ff46a436991c892df06dc4b753fd881e291a9fdc60905014fe60dc935c968710543e2935c947328e42d78b42a7ef16bc58d48b391661afa4b7c96f086126ce2d789b2999f2e1c0c68cce96f7062c5bd536581360cea3e1c70b0a1e1f0a852d0a526c94e9e9d38a0aa7eb00a40ad53f3846e332c5be53f195da16bc50e53ef8d2e466a9f6c297054600d299dd33b14454e9e2d78aa299bf337c12c85eaa36b10c43e987d50f6a21548da538b81fa09628d8c237236140ee81d8a86a6ff0764218481d8db620729b2d1bf06753fde7fb8f96a6bb1054946533b882a2832675cceb22b2354299acef71d861a7477f531389c213c2961c0b702b534366868e01030635a295ec6770db10d3e1a9834f1cc90e7e6e48ca303ae0e7a95cd12904bd4ade095935c8ae71b742a685b70ae54ab636f8ac695d705040a780348f5f08143d742b786a60ada243c507090d002e07b800a89bb137457552958db64cd28b1c21f22c54a0628092bca4db04349b2514f89f6453a43ac66910e948261fe8cf8a40f04349bf518b8c0a4ab281cc5fb2071449e0739294a0d700dc9615055833e49b2808c1872411402e2b492068a8b19ac2a24cd38dde334a7a6c1e5274d0886049928083a308840e84e2580d6449a6dcc70f1c49338627f8db899731b7465c4c21830e40425b7c39b19c102ae0558b6e8ebb3f443ae84f098334cec17f486380b2402a3d7c0e926251e5610692b68c67069c4b2400f8ec21e3c007918a890b0c6495c437980ca084c3a8423584ce01543ca87f10c4a14248868f050c66328c11a8497090a10ec1bc463384ce015482a873100824c046008f2325a60bcc764423584ce01543ca87f10c4a4434782823506f313a478b423584ce01543ca87f10c4a3d343c787af101a1e341aa850900d210ec8648c1918023b2493f80f906f218cc6108863046a38227a6c26700aa1e543f88625012602646518f1709ce3c6488684e91e0930867ed819f1a2635bc02281130e35306631292830f2a1fc441d8c0105e63c8a5b9c0eb16e5305e075906b0149217e367885e982b305460c84a3093e126c60b4c15a716305425484a5184130567a684ab18294e2e9c58f4e8027004c78553eb8e22179a8c7d18f17094fa61b786870d414f9e1b685210d454f961fa8cf8a7c716ac0f784f09feb10543b54c1fa0261b3c7fa461988da118430c86d30bfe158c60d8c1ea7c3197426953df89a6447426853dd9f7e144406585c6a7b7103c8ef53d98e221c129ebc65b1fd91dae1c8876aa7ab05e47ce817ea52317c4307514ba522452c2af53d388ba))) (q (q (ReplayFast.packedGroup 6 0x1430c494d800a313a4a5c00521bd23ae00288ea8c0700143014693800a1a4a4a4c00520cd25060029202927700148464921800a484a48cc0051f4d245e00291b6921b001466c4905800a43ea481c0051761110e002844291ff001476f4399800a0e6247ec0051bf523de0028ee091c300147b748dd800a2f12467c0051ba92236002888c9193001493148c1800a48aa45bc005241d22b60028916914b00148d048a1800a46ba3cdc0050f35227e00290e881c700140714035800a00d244dc0051f2922667e8864c912b46142d44861885e0c0c1b6925a8e4f105436f838d203e218439392e9026a06dc1b8822f105e2972445c60121cd21ae02b886a90db094c8f9486581720cfa41dc5f3208520862ce8b128ecb014c2b146afa04e03fc1c3463f907e356a2fbc6d90bbf001431f45dd800a38d22bec9751b06356a268cb1f162d133e1818b64884b422410044138432079412c42e3800a026c01a8f951b390a960f8910702b5098e078904882a700140a98f7e82e71c4c2124165824205e20a4cfa302f1036e42f855e81b30d54a0d40d7886a1162064c65d25bd01f63128f2480e3482c1dd406f802e0efa036d20b077d01ae5dc8d45031a37f2030c8e11fd9009627d8482804700dc4b540178dae158a002c4130292009449d80db0192005c01180d705e20594035888b12960bac06c80610a4215244a086dd1f3e160c8b7885906e20dbc1b9872911821a7c46180050eca098c2ef910280d724ec0a48025002e008c06b8165082619b4175865d1132265c030852112b21b747cf858322de216442d836f06e61ca4410869f000a05cc131400580e201b40358005184615c45d4400580e201bc03680051d22361c72d816700f90016037806d000a15c46ae426380e201bc0358c331d3e00147b541738a42104c44c893b0b6a50ac11f85dc82cb253432e899481b3196c32e894e80c3009400b80d701b201844ac865d128103663288665129501865f680d901ae01c403584cb08a2197436e86f310b21ca44298829002e104c012807100de01b403588991336261445285830c1e1a8434f85f70bea03e40308c2317be2ea427d816525890186038806d00c200ec9a7913b0e620584829883b1b0d036606b81490dba0bc400b841300e201ac3418bed0996114413188990b063d94341893b0de6214c3e38829002e0094037806d00d60184131899b130a229430785f10d8e17dc2fa867b12324774181840917be35749498119007644ea06bc02301ae50bc4d380d900e201bc32380db19ca104c0b988a10b06257a0b9c6eb082601b4450890512be059c6cb40d7802e2662011c0170046009432b866b1295008e00b841302920094038806b0046254c4cc88a1099e134446782630d5e139406b8413019209844bf8017004a24ec11f81730b1215f44ae417380e201ac6a78bc71c3e388c6fe850110c9008e012865302e6252a00bc149004a005c01182a512a605ce46783fb02e50a96152801701b2188406d869900de01b491282e310da357c3128d9a90db15b44af42e380e201b40358c27031a362a152c4131141008e15289a6802f0b8c1528413029224ec038806d00d621b444d889f131a19ac17885f3133a005c4648be31129005e49d82a51136052417582f10826227c00b8237118622da00bc2a5113621b40a482eb05e2104c44f814901ae0324038806d00d6008c00b88c304b2476c0ad846307da132c4ae89030a6e059c4bf857d1a99226e336886c912b23dc5cd88470fa6148441491bb099521b617182a5029200945f3894907f60fd417882eb11ba23f41c5929d05162304461876591ba104c445893b01ae0324036806b0046005c45642e3854a0b8c332866317cd0b8e038806b24aa2fb2152c4130292009436d886d112a226c379885d0fb21d94445894911fe469c17182a511ee3a2247fc14905d600949ff89488ecb1d94332886d132523de49d806d00d60dc45cd8974912b21b4012889511fe2524486915c912b21b42098025121a23dc445846911292436335865f129123de209893b01ae032447b88cf12fe09842c4823f1c5523de012846d1291233e038806b1cb1226e012807100d625344c3866524a921b62f98c4d10a620a4436889b11ee38cc46789a0920310548288f90919f05241f68c4d10a617cc36d88cf11ff01c4035866b099d23de719893b0826009406b80c900da01ac011801711ee253446e83a7118223fc96488ad84b222b40ad813b27e62e3a47fc53d02e5233e01288fd0aba152c9dc890c9153055c2b2489b882601c4035888b113619ac8dd84ce90db24ec0a48c4d10a620a4377841323de0a0c43683ff11520dc442e87d910a61f1c49d8905119e102c620892091531b6c01288a912a521b649d8149189a214c41485f30c1e47bc024828310b21ca49f4869b10ba1f6430586ef0c42104c012807100de01ac47f886d111619bc1f682fb11ba0db4143842f08661a8411e82090d061a14862922517c2255c61348ff8292313442988290be6183c22883ed11ef05cc038806b1c89104e0a483f308262fb2473c13522652396a138d78914b488c4c2476580e201ac95244139b2205241fc83fd0eca01c403591db026a203c23184cb0a6e30f436f86f310a61ed47fd84131149230e20791e0915301c4035811b231a45ba05ec0bd00f5) (ReplayFast.packedGroup 6 0x4aae9c88b4ca54b4aac24c8bf8a1030384840517f845645fc070842aa527028427751ad8cda3f9267ec6e707f633f22a1c5430e264744a1091ac922b24542c18886a51f383c2f4527da8424e2a91cc7130a8648e47469421205144ce0468537226549ae59392638b1627aa26ec4dd11c1480690086031231495636e8a9ca39340c405d853f0bdd44ce8e084cb0cba330248bd141226647240a0814f122d48fe14186c2a45715fc9e85225813e026c19f5223813e026c991833ca42749c4818913a90db052c4364169883605a41e6520f93fa16bc5415203882a4d740ea92e8929b253435f51e3881e052c5b251d9818e034c1c351b9a2824c2469f91a8a36f450423691a91a3a34fa8dad24f099546be38589849eff3dfc1dd4d4b8506352a597cb2f145946ae4d8857f135d468689991c902aa05148a08916952f2a5c461518d88a204d48ec51858ca240b28b7c5370bd10d6e1ad82cea2cf19ac2664e8f9ff63a3c6484fef82f605f40958fee88c3118424848e78506239a2fed1c9228217f489951658922458e225855c9eff1b5c7bf515181f2508a2b9c57b0ae512160738484a28b03dc8a8424781ee091a001c0ef00052ee666e8bb8839b088c0e6513b8a7a13d288cc1a527854436085916298bf025462f43d987b24ada723c0671c8d441e27c932e8f27019c3c950ff80d248fa82dc0f120b51d261a587489033084440c48bf808222fa051c36d01451d5e0c98756a1f703d49ab50e98416459a873d097268d091e10582468c33450430c50df99ea05ec863c5550ac5423622985f50c1d261e3678986a113172466f497b816225ea833cd9d1789414679c8c13093a3cc2824c1851da90ade15b911902b2410e36b8d9d07311eb636787ac98df14f46718c6ea00b338c47550038dae15542a988cf07793ef62d8933a9f7311742ae4fa7816a017a5b9c09316e5008606380d104c20082564cac90b5a2b327d1c5af15953e7e22f8bc49f2f4c342d685af147d28ce2d685b11465375e36b8dd71efd3e565e288cf07813dfe1cb8bc507de0e627b7c08109f244f27b2c4fb221a03b47dc445d88d611745e28b169e4b0b1417c82fd05020d64045838691ef05ec67a85550abd0a7614e846b08ba0a8447b4ee1884609741164edf8c8e191425a91e29d6f01642b24ea98b6227a2692c9c71a492ece20780b31765133629c84631bea13d492784cc9d1311ac22e839896db02d45b64e598f8e1f6448047278dde1c9a71ac1a30abd38ce09093509c47033c1c34903920608022fcc5f9251e11046814e1385524ffa14dc555053537f62a9855c9bf7155c2d24cc1a49e13b214dc2ab053600d22fec5fd0bfe2f1250fc40d23a524d66b28ebf198230cc6ca89351bc5279650f82370476279226cc4d90b8d097e06780df04bd37c6389898490fb14e46fa846321e2493c27a87ef10f92ee680a8bb923d5375622e88fe9b37118c8e04d858c1219ea13fc27f0cf9360e0658d848d731a3c35c4d5fa13a0b346a64d4f8aa21b626a6c89b123115860268560978b05645e24d01888234026a2cd3f0abe157422f89529a7f154c44d895308de159266cc5c7044a16aa63ad2d50abd31be63f894f24e1314e3898c52989f1c4c9cc4c4180ba34fa61ec58b16312fbe8b281b2965f16bc5974bed97da2cdc2c489e097db15ec6f84be78a1e11325f1c123039d2f86462855e978f1b5c470846b23712f160a38034977311744a94175873a05d25b3c2cd21392b7609083e6829b0a9c0a6482f913636723eac4df27091cb659687278e5a1c9c55c8ac115ce28a43ea85b116411f5657e8a29105e10c45a187d30faa06e43da8855163a2c6480a8f9f13b604d40a88ffb15312ace3e381d9251920be11792708e5b2ae43938ac115ce2c9c57e872d16424ed47cb8bef10a608bc11f87c713b64a340a581b703f620bc2068a5f18ea2a62396cae70e2626144ed872d1503160c58c472d87221cb40b38b188e4f2cb43938b6715022b041c886df14522a6480f85af026a405458e4a8195662a0436f838b203e3344156472796ce2ae43938add10a61f1c5738ac107224a340db86df15322bf480f83a725d204d452f822f105d2ec627081c896cf2b044ac8ae715722d9c4298adc96cf1f1c9468a2915fa07649744959a64a055c4ac4b6581722afa56ec6f30dbe2b0234bc6950d2e038a55ccb2515ba2ae23aac03b0ea92b7659293ab15b9145634a83db0a2a466a592cae7082a2b02591cd77181e062470948999132466a3b4c2370ed12c7e2f9914492b325642af4b179136157a589c6d71f492b8e11b8974916305444584a1182660fbc01a42ad942216bc571429d8816158c03785550aa60ab414e803487030dec1c080e295f703347de4aeb843605f2572c0cf01be096255fd0150abe1554212c42503fd2a5e9f392c894bb217414181350fb2269a3b5c415047e400c3b549a7a3e631bc4614865881e2192393cae5164a2c8c57d8abf0e4e2a5a4d0c66f13330bf44cc82f8933b0bf417c8051133304140474997858a226c13c4995a61e11324c9c35f279d26363698eb6930f1b4c36b9404930b3aa40a582530aca13ac2f74005800a50a24bfc00524f921de002887692bf00145b34557800a155a4aec0052829218e002886292b300148d54957800a4fb24a9c00515d5253e00292e48c33)) (q (ReplayFast.packedGroup 6 0x19ec1b08e3b05ed19c63388e891b49224e38593bd0ab90aa644982a89d1319d4160d37d05820a02449c8eb112611b4337489391d61fe4010840b1c160ef40ac81511b1226641ad88931cc73e3c6c24e0b8042102c36a8397250603348138e0b24ae0be2154c021002e05440a3815911d6102c154866f13323e3c7158b07011e224a72fd20b0779362638581511fb6362200bc0170779380e254849b181523ae8a988eb1baf400c2af48eb80421c2c206840b0ff20ebc1db915311d6056472f918b058a05648a988eb0c02380c2ad8dd723364b4426d84e50bce43d42f74e039c06388c17b4e5f8c02454c44d8dd70cf60d84189901b019a398a6ebc63d0c5e26623fcc0211bae1fe2722c45d0abd375e69482a705320edc58b4cfd88ba158a3fcc7f9077a34a46eb4c3784be2e52564cc3709e52aee21192f08ff32aec010840b081a05442fe8159028e33d412e8d290846177c67e89990ff239143f78965011e0bcc2788b071b06138499a8ac89c8b097417b8d65168a409c1c38e031b0604343ae8d09268e275a3fcccf5157224fc99f8af51daa160423f8d6500e6388c22887f9255d38ee8138e029c471fbc4b284f499fb3e3c7968e2b06d23dfa55dc0210e1633f40108423081a05442688cf51df20974211933b1f9e24fc76a8e3b1aca3c8c17985b11dae2aea701cb45070e043427a4c47a6762ae449f8c4715e92b3e2ef8acf013e38aa6b9c0e1019e3dfc1c3827705ed2eee7918e0d031635ca492cbbb124a380a705c9091eb60be26d2cb0712124aac1b482f69b1325942f74c998dae4b52154c2a926ed31ae30389e7a73a4562010c02113ce50c40104b3595de2c2420a8ad0960f03340678698959f177c33980d31fa9264e3038f8a92130d7c1c3489393261a647118c1891033df45aa43bb9c160eec7aa849f1ea10eee252849b1ed10ee66088f3709423d0a1d8c66f1e9505ce32b8ea70d1e05ca1adc30106b60bf2038c67f1cbe19e2010c02102a201c211cc239046e2c1a041ccf517c616fc770402181060ee414c82a7004220bc66e80d501a201c415083b10776022c12c85c922dd20be44d8fb88777108c417809f0136031c06880d3247a096485191d11daa22041c38ace87630084041807107720a9c14c865d0cda0bb41d886ed077611747dc8cdd0aba3ee426080d101aa223e2e485e888bb1b4c98b889a87772b941dd845d018e034412c43bb9b123912010c0830772223c14c82a711260eec1d0802112112b3e75e8ed3063232ba50bc5df0d1e3a8a48dcb49121716b45a94909978a226c9e9488f8772223c17682a70532108c485889b0aa23bf44848a169217108c04183b905420974447889307760bb417287ef05322b3c04e8efd26764cf44848c9912360dc44854acfa7a62f12449c6d70762157a447c3b9054e0a64041888f07760f04417488f87620f04744942c8773020c6d283b8910f16fc59a8f59159e35e243dced71caa32b47428ed1248641b21e0c4231125020e43d83c10106031c8218299258921ee7ca80d1018e09642118cdd247a02746b28ed5110e21ec635888ea68f24cc992cf41181e128479a531d8cde304c79c84a31e8d249624e8e049127337491e825d11264c7448489249127224c2d6888ea087410c1dc482f905e2f127cad3250772497436b83971b3a3e52997c0e11c4533ae6758c0ea0df19a483750a1891e42848f280e104fd3a9e32b903525961a3c75347d588be1f527c5cf8b0cf14c9614c82a7258b20bc96244e38062138a978ced525e14c8e06e80cb070d4c3e607849d1e694bc62df8ebf1e894aae1c392f08c6f0c0417b86370d313a2e1b082f695934aac7458ac8a61b3afc77d53098e2a1c32972c495099520ae41586c70c214b6e3039158a5070c4c7bf44e389c607226e5c2151b9543362df90cc9fab181c7158fd50d31456626f867e9a5b34b42d350cd9eb23c82851cc051c1a06246b94f7d969616dc59d4f5996b22d3c2db8b4089df47942774f2d9a52177a6c0cd6d1dee0f1c73c4cbda5b632f269cc1191a7133ae7a084a71e5d30ae2ce8c2a99af33ac0c7818919ad1fce3f990cc986b30d4972849d094e3cca61acf2d181212847954c319b022eb260ecc35183a12a42528c30983b30742558f549dcb13b48f2843c9753363c8518ba893cf4c940ab89e697e32fc477284a11db930d67ac8f7d094e30d2776d1591759364e067833685734a0c15c83471dd936066c984a71b014bd636b8553178a0efa972cc0b09323032215c21d08554b6e25584a119652f464998bd0a44f489c5eb49dfa82213464ef84d0a58b0e6496249df93aa277a952ce7b031a3562862d35f218a039c6504bd19e1a2f4460052279cea128473c4f7fa6fa19ea72fc365062538ae33d867d0142177a6aece2b186a06246cb4bd397a6397c2508e5a99f733ec0c28d5c97bf38c463e831b1cc92dae5b58bde9d3b2f7c74884a11d393a2e77d8d71078e39f2227d229089d2dae745849d1d21298e58e941716411fce3f98b6a938327042c08a628783489c04781590781004e00992a525b62ffa4f3c45f1efd277e4f385870af2277a4f3c9e70b022cd2499c93317fe127c5fd4933894624ca96fc26725a64bd27c4cf891dd61a747be52aba5562d5a96ac6d5089d4b165e283baa56f277c59a8239145d2b3e4f38167159d) (q (ReplayFast.packedGroup 6 0x23c00f8d028757005c03682dd05d20bbc1fc82f5057249fc1d583c188160d021d5c3ab07821b4430089e71a050f0693f83bf0e160f040288fad011e040c2f693131c1d0f0630087ad0ac50eae0268fdb0c66023c06591c70756156c2f491cd1c1d0eae06780cb23d6223a036c95900d90aa62758fb3040101be30082c5280d01b6154920b002e0fec15c82a90e5a01b403783ab096a18042af83c10d9e139416882c90c860f6c1df840b06c245521d5c3ab002d073e0e7933a8757157c1e0811d0d9e1b5c168844d0f860efa037c6010ac61b3c2a98d03058a0b44164806f0816454c28a836112fe123433d915500be139c21e42a98c02005c1fd872d00da0ed41d683b302b2051c154855b0db20eac08e84eb08f6454c1ccc33f061e0e6223dc4ad08f60bea256c601058a0d8432084430d0111ee903864687573f4431d919a8553005c1d683fb0e5a01b460e87f30aba143c367844c839f16bc58293f1082a2b2a078c5af169d01de5a084cd13e101b600b82df05d60bc41fd83f905521cb403683ab0abe15542a986d30d9e01b420588f70aca405423781cf0846188444c91530d061a2c34a803504ca0a0433a80771f9e03c44e089f10b02333c59e8aff032215f203bc45108464ab432686f310b21fdc0788ed5267a24fc5c7886b21ea317c2788d431cc2148425684b308f615c403b8cfb2512358a078cc0f1d0a3b4472a8d171aee3cec6e88f3501e200ec1a38113041a43fa154c01705be0bac17883f907f60eb41d9872d02b218841d0860122a60e64140830f0c36156c31786d925a2466c31c84e909ca0aa432689f10b0228bc2d78b308c9b15fc2c589e08c3715749c286cf1fa219d432644cd82ce2b6a1ccd2f520cd0ae600b83f907f60ae433783990e5a108c2b2845109a2187c7a343998e2a2dda15cc01705720bd416e839907660f062af86cf1bed0ede02885628573256415c43af99ae3bb45c942b9802e0fec1fc825d05720e6600b83fb26110ae61d9855f202a13442aa8abb02f62e3a154cbd317e23a7413382b90f1a1e1c15480410f390aa665e8b7884f71a4c4a64021a3ca42840198992802f09ec00b9005004209ec0a8840d055248f49d481ae855309ec0a88dd684f70ebc231801704f60aa46718dd68553008400b827b075e1034385839905520eda1ccc3af04f611bc6ec83c104860bb4063839907790f06010827b081a0ede1e08dd6875f159413dc4cd08c6005c8378021099a1c2c00b8671076e016c30d827b1b12008438580170ce20edc266805b0c3609ec1d7840b081a1cb402d84510846187c32f80330a7a472498893468cbf051c02d86ed088e338c01a461b8cbe186c7a9808f06b509ee266805b00420ebc00b870b028e156c13d8fad011e031c1c28a170d7d09ee26680210e5a016c1db8671002e102c206870b0d723d4c1ad8301133a02ec0198f8f04f64c4408e926d0cf51ae6010840d081619c426683b7002e1ae443d86a70d6a398c17b487b88a21cb430f887b23ca364c8b4487b88464d1a35cc3c11f3d187e57a8fcf1daa4cfc9578d210b163352266c4cd0042005c2059212899b0084206815908161c2c00b83b70c3e3d4c05d81470ce213344cc808f1f1e0c04715926d09e9187e01080170cd619a426883b7081a09740ac842308161ae47e7861f0fde0b84179808f0196471c43d461f802e19a401086b91f9e19ac26883b70c3e1cb40ac81470ce2108c205840d0782177c44346b9802e0084335840b081a388c01080170cd20edc30f866b0e5a4b5c0ac81470ce2108c205840d0782177c35c8887910e38ac33c836123ca0bdc35a8c34910f1a9c67546b982b2051c010840d0782177c33880170cd20edc30f866b0e5a4b5c7218859106634842058af5267e17cc35c8e2b0cf20d848f282f70d6a004a35cc6830d524c0c31545438a8643e2338c0210e16102c00b86570c021a3c81a86b906c23b7a1cbc051011d0aa60288fad1902023a107c21b2295005e00b84630551005e15480210e16005c3368708802f008410783b7002d083e71d820f05520084206870b0ce2221c1cb84c7011a022c5674671841e0aa4010840b081a2cbc3384acfa84209642f7467180420ebc71d840b081a05640a3855d159e1b4c3384b2f8fde4e52417c159105d083e1078016910f382c1de43978042102c1cb4017802e158c14c82a708b9083e01083b7075e38ec15484970846102c206815902a215748f5825d19ea1b4c2a9845d17c6083c3f7808b1cbe34e44438f431d1213ca443c7ef0b7e097426382e11a1221ec98688870b062cba69cc7ef1f9e24fc76a85831e46131c27a420f8846083c2df8d651ae63b5455d8ebf092a38546bc8dd3182203bca138d38959f2b3c6d24f439cbe19ec792c36105f13a2e3048ace9c77454c71d8e8b05320a9c4bf4e8b9c76005a72fd027070d38ee010840b076e0aa432e83af0c023c948a98e0393ce2f12338cd73278e19c471d4397877a1b541cb8da5a506409c6d248eb8f86124a449cf431c064c3a154c02105520edc3fcc299054e3912154ce5f0ff20aa447588930042102c206870b02a2362438286cd1eb631dc7bf8fbb1d153d6e38585ef0bd63d562888f5189ca4f1a7a1cf2b1812128c7974ee19eee2e12449c893002d36966d2925705ed224e154889300413af64f380349c77) (ReplayFast.packedGroup 6 0x51c467847a8873177c7d286d905861172153c2c3058e4a0a0a6c14d1c7a00b20a6ce13029906e601d9300829b06e40a682a70cae005c37582cb24650e162f891ba854f10e41c282a7053200b40dc845d099a051c2af44cd877a100221cc385054e0a640a88e44870b10e401692cf0e160e540dc9179239e05340ac814710fa0ef401084010bbe0b0c1408999070a01be33a86a90d4e01bc17b438587660e1435a8acf13aa08d2256c5bf126911ee8e7814702b2177c1ca91790aa2138c5e282c305020c441e08fcb07c208a48ca87f4887322c401644018bbe3af21e0cbdd213e169a1d9c6bf12ca0bda0a6c1b9005a0e541fc814d076600b40dc83c10872027404f802901a2245498c8fcb05aa100221cc3c1054e0a6444d90670abd0ef60689319262e05e4855414d805a06e41ca814d02a20ef414c85650abe1b4c2aa900308864c521d9c02d072a06e41d983f98dd60b2c30086d91f4a05448a99002876706e401683c105320a9c1fc828323ee10e466986f110a620a49a285e523de17c41d98e0288730a0c8fb8cfd08a2334c3788853105218549a243f98aa20f0414c802d037247dc1ca84e1239a470c03891950d9a0f9c1f282c7213d0f362f38e0f159d0f0601681b9239e051c0ac86ef1d164c5c1dfd1cf02a205641ca89e7178a0b0c7d2919713410ece45a85af12d10eb6307845121a10c162f88070858317cc31542a18a3e4f1a14ed1b509d9073e2d78a1a823f4d7408f8f9083730fb401641738a7a4ad46294083847e08dc51e402d9c2605cc0169433010505ce0dc802d0106005c1fd8fcf143e4cfc0b98af5023611448e9829d039d06e6041802d28660b04150802d0106005c1fd8b5d143e005c1fc83fb13e2291c56d8af9005a05cc5b086e30be608dc2188b430fa606dc0dc93b9169e152c8e642c1805a020c3899103005a020c50f82a1002e0fe40b982c1139a2b5c50691b118990b0618282c1075a45344fc8a43189a324c4298e5910b90eb65208237243e150c93542c193720b044f64305939e42e450e42c1989a214c55992e885430a8400b83fb16210a86041802d143e2c2ca198173161a046c2288514853b0ecc8eb4083805a020c150838307820a7459a80b91f790a7600b83fb053a2d6414e802d01064d04181801707f22c2457789e915a21b7c0a18f9107221f243e387c10fa60f340c58430853b005c1fd829d005a020c9a0830307f22c4457c89f115b608fc3e28f90853b020c016934107060a841e0801707f60fe4181838301720a742c2872d0cd614e435e86751be90a7614e924b243e16c4506429d899a2b8455e8ff70805047e18181b7276d020e4ac802d0106459c146811e847308e4036823f1479047e00b83fb146a005c08f83b3202a3e5a08fc11f051b138496e411f802e0fec39683f925ae00b404180210846073c7a38423005a005c17a912d2649020e016801707f2195c81a92cb0d1e454c753865506c2136c27085390a8a1c2ca0490bd23e2038c04183be80df1fbc278406d93a208e4510402d9c2601bc036801707f60a74016849716c63f3c57c8b6113522d7453b89a516222b6c2f983710dc6426c21783050fa620a43e393b923de4abc9468439051a047c7f5429d80de01b400b847b005b0a84205925d005a0a741d68159105e177c69e830f058111ee0378d21002e0fe423d84ad13de2d6c57b8b0f15b2046c8a6845111522912256c01707f21bcc429885d10521f6425685f30c1e114445485150afa4cf476a8ae3267515f6217843106e2270c11b89f88a2b4ebc9a144ada67e12b223dcd21171211ea277c1c50bbd13365708391157912b65858cff14e111ee5868a7316be2bd467f43db819a2c1c13f43b180b6014c9ca43ab875606540c58b9e87572ef40c68d4880df01bc8ed806c8733180433d83610c890ce60868e5e8573397c17d406f82ae005c1d983ad076a01b41fd806f057103ae19c8fce80df118c07584ed09ea454c26f87ef00de2f1215cc01707f60ae41d980eb00d90ae6036846305710ce676a8583127d0ae69f0806c81d714dc984406d857203ac206801707f201b493f82e902ae08040ff83bf049a0954906808f00a24982036c01707f601b41fc83ab115203ae00b83fb00da19bc1fc83a106721cb41cc927f05de0ba416e842301d611440288e5d0c3e023c79c8e57195e3b4c7438b0704ce4b4c02a83b081d7108c1ed8e571a3232bc7698e871e62011c18e80eb04ce0a443c4874103c202921edd1d7039d0e6600b83fb00da1cb41cc83f90757114439684230c3e397498e439987320ce400b83fb00da0ae41d584e70a6623649e343ab8cde3b921ccc01707f61cb400b83fb00da11ea19cc01707f601b41fc83b5075a0ecc19c927f009a18cc04780c70e5a0e642ad925d0bbe3a8a1ccc66f09de0eea19cc01707660ed41fd806d0cde0e6416b8f8f0756014c19c872d01764e0c5838ee509d219f21d5cf8f0cde1cb41d5805b24ba0f6c08e84e51d1619fa1edd1e5222e19f21ccc017076a0fec036866f05f60e6404d8b4506520dec7bf86070c122f121ccc01707f601b433783b505f60ecc1ed802d073111ee33783aa87b719bc39683ab00b649743ea8e8b2622397c086811c875713cc8f287f280db0ae400b83f900da0bd493f82e905ba0eac206815704020efc12a86d10daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108c77c8883267a0e9c53f4467802e0ffc305941087231bbc00b863907fe13643058537106e13847f484f108ce221c1c886010cba4e1c3578f248723182c00b883709c2136429b8fe908ce221c31c811f09e202bc22886ef07fe1bdc42988290c1e17c49c386af1f1e0e42443c2b104e2447a41bc4d90a6e1bbc00b863907fe047c231901323b64e5427686d303e21abc26d85e90b9208ac3eacef91dae4cf41d38a8e8dc713c433c867f015e21da31cc63909b2047c12986e322a618040a58fff1bb21b3c69f82c51a064b9c8a591fb045238b40fd46e389b2047c129814b1ffe159436986e30a663d42371c5ef0bd238dc27482a08c73364408f42a1854219e226cc01709b118de26f803489b3047c26c86ef0e2a3ea228bcc930d862a8226cc6e30dde145c1ff811f0c7233742a884e1183647348e1871509b2071438684011e5a41dc9f1939b06224b447d6851126723f9c31b46e38a2e056231cc6ef0a2e0ffc11ccd25074e08e228bc11f23c6145c2c2c11f0c163644393847b88f615fc2c283a714c1145e08f86ef0e2a3ea437b811f1b2218e430086e30aa2145a371c6f7023e364431c87d50296376442c872904720e9c43e8aaf273e11442ae88370d9e123444586831ab61b8a11cca6b0b5a08e231cc6ef023e1bb431c855109c2306c8e68661038a3cb231cc85d0fb2216439488510c720e9c43e8c93151a2a946f48aaa90fb21743ec88530f8e21f42d68a7915062404544487d90ba1f6442987c7151629ec4808a848c7318e435c85ad14d22c7c52a457594ca270c5378a530aea29aa43dc53b204921ce34088fe90d709c417b483781c2136c13f882f89b6144c27647f9861a496a2a2c545011d1dce0aa8db08a2f138428b86608d53226c2fb462b8c56372c69d462b841a08446b8457b85ea13220e4c6f70de61b7c0e44545820e40921c8c2f705f2090c27984ed098e49fa182c36b0cf508e63548aa683932b442bd8ac6823f005c08f41c7990a189465b41699e721894743411f838e072411c86df19de1bcc09a88530f8e047c0b49203202a4fc20b4ccef026a16bc80a8b04823f1b7c37988510f7e214c3e38cef07160c5499d8d2f1446287408f8f9126ba20dc2f98c910b3205a211cc1c90472214c95686f2847308e47d18a0c84731ed455b81d999a23f8a0e4c9770de6214c42e87c70fb229fc54781c9241e4d7420a843103b2282a0e3c7d50de621743ec81c7074e4cf45298cef14b210c40ef89f8838f071c3ea86f310ba1f6442987c714fe2a3c11c8a8726ba10549bf4239a676282469889f28393047c5434169942a28ac7c8935d079605a485381150ee5071e0e38f970dde071c27092cb1a421bcc42988290aa24ebc8d991cd08a2089437692910a89071e31581c9038e348405886f30472071c69086f310a61f1c058860b0e4e0c145d3868307221fe42bf854d10e617cc2d78a428ff324fc57493bb14610e465638ad7066b17cc65c43059a421bcc42987c7159633bc1828a37166648ac576430596062c7c56f423990a61f1c6908aa3151e08e453f93f9150d071e29e87130d1e2e32058cce30a7a1c4c270870d1fd213c402b80b1066a0cbc35f93b71296071c34941c98faa0e443fc86f310a620a40e483048fab1b7c3ea897687231c4c9994305874e4e9a11cc9fd13f6280c5038a01072208e20e4c55109c24ebc0e48451005e0c1430746b994da293c53086b914cd1fe653785b113f11f561d38a528f931f6c86c462b88c618aa26cc4e10aa2118c8d991cd044a13623e2c7c50b5a16bc4fb47c594ce16c44fa47c380b244840ad47ad8aa22dbc5dc479d8276507a3c3c60112311b8e54783a714b11ae62f9925082b305641d389c48d530e9c537400f878e003a340c5531b390e7e1cf8e088ce3005c4cb465f9bb2284213cc01704f1195672089028c9b103c5b242e380a60b8a323c0451c8d191607b90ae8c8310dc88342a580a60a9231dc5b52825003e1a9800e8c732924525462fa492467a315d1eb2471187e1a58e6c8c37110c6fd45838c36160c2bf89da8c3730f44f046078a9a1c822fec55f18ea2fca2eec5510bb915162a885451a9d109600d81550849179686381788b8f171c81e851f0d7d17768738d2c8b1716fc7908f0d1e3230042508a628b1308a43fa457da356162c2c18a248a8b4644696447b88f61614548454389c24b449e3851f01be225228ac4231df23c34266c93f157211fc57a4293869a0a4a23dca9b0afe2a5221cc21b02fd0fee289833687f3099c9698054815b02b45d543ed861e4e821dfc8dd09e90a0614086d8877b23f40a688a50bdd0a06140889a87674d441f542998c02226211cc54d1b5505660ac85890af626f20acc9bf0b0629820a3cded1aae06245ea402d946628e200bc02d07da0e541fc802d002e49e411c8017005a1ba4421839507f634a414c814702b2054421c4299802e00b442182391a520fec6eb4239805a399c00b414d91fa13c200bc959002d01be23f89d8802f00b471e83bf22ce0e541f6814d08f6051c0ac8151002e0ef426685df00660a6416182810bba266438589f100de0ecc35a83cd04ba13442df8f59047238a2271d07116590efe23d802d07da38f40a8814702b20ef474584cd053217f41df447b805a0fb43fc91ce88bb031c0474017802e154466e815109c6) (ReplayFast.packedGroup 6 0x3741bf808f04c220f213fc06d0dd208e4374866b0d26020a131c5890c3640041f04083991a056c4708adc80f301e4037c4d100dd01e635c855e80db01b4161869313aa4e8a037d015219901b603c884309a2433416582c309a220dc786869309a20974704806d256e020c03789e480f309fc16589df1afa0b2c4ef86e9058e0b0c17082db05aa230c2128c8d0922098c2569419207a059403c805311c2109c1f2407982ca230c12e831506824294939938d1a5a01e48f68a6304ba492c49240799d7e300c6528dbf00f112b616182cb05c20b6c16a88c3084a098c27a80531219098e12e89df0dd21a94131442585aa0b8416184ad084a223a256c2c3080311bc58b427f8596277c13f8d7c87231c2c71b81ff0432496213fc39104fd0fee0aa853487230b2c36982db05c20b1c3ea42638b7e0f0c2378391022204840918d650c563afc6018ecb1c9e098c6b843678a261a6213fc2c30d260b2c9e6849104ba19bc37482e1058e0f0c35283fb0b7e1a64200855d0abe09fc8948bdd06ce33c42728d65095a3afc4998dbf135d223e02f897e8f334b4c0dd46b3810e2c5c161861d8abe17fe36786b28ac300bc00d82b084d7019c135434d811e090c2b042af9c4e38bc34e8dfe853f0a7c157855c84d709ac1a68798853f17fc14f861c855f1b4c157889a911708649e0487d92ae0cea381c6e90e221c0a41bd1f9249e124422585a48dc7493c95f8e5d09d9194637493d8855717ec8c285fb08da245c68e82ab113625fc1dc89528bf31bac32882cb0bf2457214dc68127fe0a6c8d4440186c20b1c37482391efe1b8c8558c750abe048420045158dd614521cecfa1212d05de36b839b073a31d42af817702b5009e646802687f7033c26d83fb04fd1f567bf82a70ee747c417b475d8dd608e416586810cd6226c01a85190abd17de1cd85f6866f033c26d8533066d1af635e85848e93476c1d8816a8dc7210c36982a70d711b161cd82c31fa648ec9fd46bda39a071474546b98dd21ace3698b128b1333a42c485408d4b15442c291c3239a1b54674900107c91a4e34088ff08de05542b24519873a048428c466b803631d436b900e89b31bac16584d88cc3297c1458a988cab3f443ae84f28c732c1c4844609a50e15722fbc297215116168e192d1270e47346c1822510ed15d62718b608a831544696453588de3e9a28cc2cb18f101c62708fe924c201c400e93828a2f136c13f451598f2048480744ef819e14ec97244d98cae48ca23dce2b0cfe1464490446ba5e6035a212c0b712fd02ce0598424889f021422742cd859a403a227c0b7029e11bc02f43b988be122426f844e8723226c01a85f708be122426f9229193109ee96d845f09be0cb42794251813e4d92125c0b30546021c235815500bd08e6017839b0586403a0bbcdd5121905ae809940323b5056600b84632026476c9ca91332585032608f81590172103c18a80c90d36074c377801707062ecc92d830d084605ac29c85350a8244b40e483ff011e30147668ca71dfa0d240bb41c9829619520bbc037182d05ae0ac80c9023e0e0c461828324b6182c9648edb08a2136c26f86750d7a19ac32b889105d60bb43938d2112664e7a0acc0c902b214e430587270a7a005c23d80c902b214e4753853d0392214c4148541023e05ac66e84e102ee08e434985511d4108e62708cdd25a209fc33e86d306fe3e3c2d581c50bbe02d4620926082ef138435392d10da617c42d5912d03de46ec930416b8192056429c8ea7084614f40e4801704f616fc2778f4482b303240ac811f23a649c4075c24d04aa03aa0acc01702d6056400b858482d7047c66d801701921bbc0bb823902d63a9c1ff824a82d703240bb8239002e195c0b5423982ee047c66d801701921bbc11c8ea70dda13642df84ef1f09092e377811f0dda13642df84ef1e4d08e608f814b1bb205dc66d801701921bbc32b84910dda0e44125825101d61c3435286b309b216fc277823905be0bd46198f7b1ed63e1c774934d1d3d08e600b8238810342fc04043918192195c377811f0c1605dc0a586ed0dee37642488cdb002e108c39384d90b7e0e4413d84ef05ea0ee2277c9c7074e3dd226cccdd09c21544750866109de34b21c8c5bf0dee2144211827b1c023bec77b89c70ba60e9c35c427ba67a145c1d3887c82ef005c064811f0dde3644407866b03920ffc2df88511e4e3fcc4e383a70ae905ae37783ff0192008428a40eb8e1607d427880a109b609ea064c4d9023e0e4431c80c902ee136429b8582819318e4064858302ed032608f8cdb0dde005c31c83ff02ee13642e581d3092e118c407901323b623dc868939510f613b4369855503d607c426d8e5f0bd2172406e8203045603ac7008ef71b8235a4761818b01ee025408c806527621d243bf8eff0ec21a6433880c902d5119e27482250dc50fb63628efc82ef136408f81770723103c34082c91f664b2476d8cdb014223fc14b860907d90b26340840f18da47cc3b9814511fe255c187886482ef136408f86ef0c720e44233915302ee14cc29f87d5049a3ecc450869703e60b244c3855e8fab1bbc26c86390722119c30081770a7e397c00b83ff08461f520bbc6810dde047c26c86390722119c8a9801719b623fc017918b058a05dc126825511421a5c85a41778dde0ffc26c85e902ee)) (q (ReplayFast.packedGroup 6 0x82c07f8e6b01f62f5c03480051cf21e240dc8e65068a1c9442586448373015c73b80ff01f62f5c0028e7910c206e419691130fa906e65eb81b91c6121860028e7909fa1e2407287310e76414c40690c90a5e212e310869b160d07360e6873b101a1e240028e7909fa227a0e6c0fb17ae00144258e788047001473c8e7d09fa008c0e68e7710c231f407d8bd711ce202439a884b89d2212a430ce7d0046073473b886117ae0414735834b068a171e2e38e8092671cd483541cd800a39e427e878911ce202440387350ffa1cfc0e68e6b01fe04240828c7d1bde2f5c01b8921a6da39ea0e6c789000a39e41a4834b1ce2248463e81cd1ce641ac4928bd6839b1ac448e85930b3a074c0e68da6924b033c22084b90919248607d8bd71cfe3a040028e792692212e9958e728047001473c8e7d09fa008c63e80fb01fa239c5eb8def000a39e43c480e50462212a473c789000a39e444fc0e50a51212e0318809100a1cd4874800100f5008e0028e791cfa13f43c4884b1bde040c0118bd690cf2f5c430c037000a39e427e878912d5212e73e820b0126001473c84fd0f1203947db822f0f1200140318bd7011617a44a14789800a39e406784971cf6129424f8e7326f639d22d0ccf30a8f06ac73b40058202041c63e8bd70b42455c0028e81020e2f5c2a387391cf51d569188da68e7312a42518e731cfe4d2473a45478b420014740810717ae040463e810d1cd6193c2a341ab83a6075c6d3812303551aae4768da68c9f481418c85c78cea39922a3ce770a8e193c73a45479cf61cc482980051d02041c5eb8063020231f4049810b1bde043473580cb0a0247fc94c90fb0ad218847388e7d22861aac2a385c68c9f00147408107021a0bfc3538635160d16860838bd7021637bc118c1951cf5001673d80051ce60434735834b020e2f5c031810118fa00dc049810b1bde0394254936d0e6208c473e850b0416208a118c0e5020e040463e810b1bde00147398bd7006e12a49b687330e7e08c48af8da684631ccc39f8731021a39ac1a5810717ae018c0808c7d006e024c0858def01ca08c487d88231ce2081c6ac82758252029c0e992308463032c06680c70a0a39dc2d088fd1fc100160868e6b0696041c5eb8063020231f401b8093021637bc07284b51cea142473d84a326da1cc4399873921f6208c39f87b11ce208141038da71ab2001471890f3063a08c2002c107021600140da8ce8800b04a4083810b0196031c41a83d907ba25042238275000917660b28cf28baf139473b45d59bde2f5c8b6818f221233ca2acc0b90d710e4e05c926107a613849688d3d0cfa1b4c36a86cd061a47341c98941068114660ff830317b510261c686f7249a29743274375881217642ea83748813219c2eb884687f73f8c3d99085071a103c43288c306060db42048b8b036e08bc880437f882a0dfa1e9c1c50ab247321e8c229207904ce5728c7712be43bc09943939db6227c2d2437f86fe04d47f187b30f6a42143e9886122690dfe05c840f23e607fc117896e86d33f8c473909285af15445d842d19f9e032499f42c1a2a61a5a159c3691f1e3dfa148c5192305098e1e1818102ce0a440188d8705ea2bac0ce8c231c3e063c6934031892e098c72e8491257e00c40bd8ba88523060424b829104c6397424892bf006205ec61842918302361c575819d24a63884695818f184d051e36d8d551899012600b837f155201241f980c88093005c55682b30dde0dfc554881d0db60b44379885910660b04284885d0fb2214c54782d705ba0b7c1ff89c907a20f4c161814707f601246278aae8093005c5568aa90be61f1c4148a8f11f223d48f792af12ea1a1c0248a87086210cc11e84190e9a1d2c3c4907b052247f41c98409109606dc2a58599239a2a8a1fdcaa711f616c450583fb10e50dfe16882df234d051e117837f047e08dc0a38d670eaa304a48ac01d25750b9648a82f305b20b947288e7f23ba3ca248acc070c4a301416d8bd69213164c2df490382aa226a47fc22b116d23965d28fe28c7f4bf431f48dd8ad215c46cb48d9a412196c3678fed04ba1c043858abe88bb006422e48cf83e6104245aca9921262b9a458c6f30db62ca2454c6cd0daa42b485548998c4a1424944489580d20264280874c91230d1c0dd488f844e0592445c4d9019122065fe8c030b3a2eba41ec18b031a2f2241bd0d50faa017475b40d99ce22fdc7798c9b01b23bfa3f9cc1d22ea1fca3eac271002e0ac23ccc99509191d760a591af04a6080235cc537271d1a9631a92288cd713e442b462b8fb61ac2283d05f20a615c4283932911e1162e01e807b108a03bc6f945899d2e2c1c5c186988a6b2e3c6658535184206445cb453599962dec5be43ab87562c8a28cd40b11c912b6186833e884b160449f43e59d82333c0c98187173d0f06100888b03fd0dfe6b3842d03122fd213fce97172906160c28d8684c7124c24880cf26cd01f6013849080db1d7403789d50dde01b473d826300fa3c8a131cf23078649fc17982ed19463b247268261868e1e6203ec9df0bfe39ec2ae8e5d04c23c342df858b1e421a9c03e888080f3276c4f6847f13c101be03680790dd633e411c84d1219a17fc037851918ea098c2ae406f99f201ba03cc06d00f209fc26889df219a17fc130c3c318ea16241f083c12252) (ReplayFast.packedGroup 6 0x18c07f8e6b000639f401d8def0416001473c85d3004613f4000878901ca032c85b87310e6e1cec3c0880d241a09244278da706de42ca005c1cb001631f201dc001019e032c06688a5021231f4735803b062a0c64732827d062500ee01d87410196033406788a518fa040c5eb803701ca02a201dc03b19e6032c06680cf114a31f40818bd70f121cd4893812b832639ea01dc023000639f47a68da70422000401d82730196033406788a518fa024c0818bd7006e042473580051cf2000c73e84fd0f1241ac8628733068a1cfc7328313062a20e201dc0cb019a033c4528c7d02062f5c01b81091cd61e240728e31090241aa011c00300021b5c2c985a70046074c00080cb2321008e0028e79000639f40dc80231bde002c63e800304ea39f2011c0051cf2000c73e84fd000203942e9820b004639c41ec8d59007616e440d8783048a062c73d403b800639f42b58e7a8047000c73e80051cf2008c123842d1cd604145eb91bd1cf5008e0018e7d000a39e42e984fd0f120394953400b800a39e40018e7d0002039407d80ff01fa2f5c7358def00c6174c00583d91ce210b41a482470ef648b42f4892a8017001473c80031cfa03f46f785d301f603946ac916d27621dfc39a800a8007383c8f58e7b00062f5c07d8c7d0002008c6f780cb0076074c0eb91911b4d00ee01d800317ae00040118def0292001473c8d0b0f0620340d5812b0882451473a41ab800a39e401d80231bde00040a48d0b0efa1cfc0018bd701f631f407280a6829308241038e7107b23562095c0fb18fa000436886d7018e010401f8e3119e60494712403b804637bc00086d50da2032c0c0818b02923562001c0231bde001473c80cf019601cc01d812b1ab2081c73d85db000639d4220848d096e002c39b873b0f0220344a283dd1cee06ac0e68c7c835707740d543dd800a39e427c88e6800715b4001412b80e6008c000812b26a206d400080cb025605fc1cd83d91ce2008c6f792771cf60f740e992dd1c1d0f76104800512b639e201dc02300021b5436880cb030205248b6402380021b5436880cb02062f5c01180c7019e03344608e6b0196229463e810317ae1e2489387330e7e0004066920510d20c5418c8e311cca09cc189402383020524952400d9cf6062c6ac400b97ae1e2485b400790261632000c00d1ce639ec0038bd7039631f407e8def032a001473c85db01fe39ac03180230f12039406580c7090e39d427d852b1d020d2c34e915100164cb44028d59000200e401d90fb104620d46798e311ce2081409083dd1b4e111c431859f209514ae0e58c7d1cf6001c5eb80fd1bde06543c490b7000a39e40e58c7d1cf6001c5eb80fd1bde06542ed80ff1cd6039439b87810a564d8c738452b819643aa243c00d1ce6033c220848d089312dc73f400d9cf6001c5eb81cb18fa03f46f78195000a39e42ed80ff1cd6008c3c48451001a162c39d880d22a219ac7408e7708923f448b5863509a5072e0038bd71cf6032c243852b1ce6031c0678023019a072c6f788c11cd6001c5eb8e7b0f12001473c9127240a1cc439d83190fb6203473290731d0219d48238e768a57031c0678023019a072c6f788c11cd6001c5eb87890a56481418a831d063238c4732805d0faa185c73f452f89f239da295c00717ae39ec065848783024a940c985d88397001c5eb80371cf6008c3c480051cf2176c9b687330e761cfc4068789000a39e407280cb11d2029c2948cf309f2151a0d5c1ab19e5001e73d80230f12001473c80e5019603ec0818c7d1bde176c2438e73000e074c0ee81d719e6369c0d581cb1cee164c27c87c90d61001e07d8c7d000a39e42438e73000e39d40828e6b0f1224743a3880d21a63a0473f84bf0d49121e00389251ce9001e0028e7909f6040c6f780fb18fa39ec01187890196451440488070fd61ff439f88e919e6121c00384830ada35640cd8164890f03ec63e81031bde23a467980e50196029c24381d303ae164c0e58da6890f039406588e9014e4a042d0400d81fa37bc07f8e6b01f62f5c0028e791cea13ec034878901ca00f48cc807b0c421cc439d87350fb62034006869b0d3a3a048a18e7104124d54196d0471cca19d473b400d800a39e407e8def01fe39ac27d80690f120394295852f1cee172c2dd8da7012a0814006940f0b8d073607f82fe8047001473c8e7d004606e62e78e7a804739f40118e75037231f40e68def04eb040c43341cd812601a40028e7909fa1e240728275039a001473c84fd0f120cb45eb81051cd60d1473288e71012201c3f587fd0cea39dc21d91ff2436135c2b88da70b2607446ac432d800a39e427e878901ca4de401b87890e6a24820e6ce81039a39ac0828bd7021237bc0348789000a39e4065832d090e213c4048735224e0604322916c890f073473581091bde04145eb80051cf213f43c480e50d0e4de43c480cb0fd61cd424391271ab20604322c18f0bb10cb66f78093000a39e427e878901ca09d687490d8839b024c03480051cf213f43c480e506961a748a88645100e20146f7873f104648b48598103042a39c46d38bd71ab200dc13a41b9804639d40348e7d0f12001473c80ff01fa39ac6f781cd1cee02640dc8e8106961a7432241b981f62f5c0028e791cfa1e2419681b91ce50cb627e9372837339dc04c80fd1bde))) (q (q (ReplayFast.packedGroup 6 0x369c10280230b96002c0e98e7901ee09143bf8735006e42da01dc4e90a5e14a201bc03b1cf100160e9804317ae00146f780371cf200ec0d54037809e369c0f680051bde010c5eb80231cf6074c01b80e7014e170c3a18e7d0f0246f2027c0051bde010c5eb803701ce008c0e985cb0016451c3d740058086001473981d3004607941268da7009e23146ac404f8016083402785e11cfa39eca0e875f0ede4ac42ce85d6809f2f5c0738063012639e473f8231009e13ec27c8e751cee12dc7e8423197ae00dc073915a809f0834005905f0eda208c82b9217068610741e184211ce1010e0028e73004600040218def04a6013a021c2311cf2008c0028e730086000473d81d30b96002c1398e75093e13ec0e58d590336013a0e5c207276215b40e5877a84e7016c12dc4b90296023a118c0051ce6052c7d6404381da03a473c8def04a63eb2002c023000a03b407380e91cf22f5c6f785371fb5001673d845103a6096c6ac804317ae066c00240438086002c254823084b7010c0e980230b96002c139856d0ad639d473e827503ca096a13ac51b0086074c01185cb0016369c1068119014e1cf43a1876d0f0206f49d8859321ea37ba139c04303a648640e980230b96002c7eb87810f2a4ec46d381e51bdd096e6f79147276108c689380e720c1072e829905f090600440b641b989d23dbc73b41ab81ee002c01b916083332f5c00590ce804704d400580231cf239ec0cc81b91cea072c6ac81cd04622f5c07981ab0882096c4eb8151029606cc54a8a27045e08442c688111026417c39b8795224e4a5c3bc81e2842315ac108425b837239d40d58441004639e473d81990b9e084689c8e7c835708c45eb80231cf239ec0cc81b91cea39cc8f582110016211439d880d0cd606aa118c0231cf239ec0cc81b91cea072c6ac81cd00ca3f6c6f780f70bb6081c4a38e7f0d020bcc3458e6b1d02454427f834b0e45073603284a5095639cc73f8bd705da0bcc9a48fdb1c6239ac7408def01f213fc1a5869d0bb6081c5b98c7d09d20f1404c8e768397066473d80231cf200040e584a5095639cc73f8bd70ab6066c1a641cb9cf6008c73c8199037239d40e68e7d0b9e002c4eb814b1fa2072a0e6d18723d63f7a0e5ce771cfa46cc58d8b99243906e673d80231cf2127c0cc8b190ad215b40dc8e7d1ab2052c46282291bde176c51385dd27ed066673d80231cf2125c0cc84631ce647ac1188e750996091c0e581cd18f9091e2b681b903363562118c00b097e2f5c422873b101a08443358e77249e18d474084ff10ad073623191eb1ce6066424b8e7b004639e400581cd1cea12fc5eb88450e6e204c2c682118bb6173c6f78e7d0a363f220e6c4631ce6125c73d80231cf2002c23a914f09961fb4409858d0bb6173c6f78e7d0346087c0f8825a8397453c021846a833306640118d9a837315a42b68e7d1c6635620ccc80f033106ae7e88e768333002c2df8ebf1cf9008e0118e7502571a049b88e7e81533d64064891a80471a0473d800b015237bc0958e7323d6126c21a93ad004639f429885c1040608ac112822907c2369c6ac81190ada05b43af87670fbe205422b80c90b2104ae0548def1cf6002c2728e77087604ac0b18bd709464eb41e88e7c82c7066c7d6413f894604fa095c4e51cee1404275816318fa02a46f780691cf600046ac856d025639fc0bd84a304862f5a0bdcdef1ab2002c0a0814b03660bb41798e311cd621a43a0873d0ec243ec3ca87551ce104ae2b6843b00164eb48ff90dd1cfa1fb42c985110b8a3f5c11287951b4d02a673d800b015213ac23184e518fa39dc0958fdb03322f5c6ac8149894615b409fd0e5224d04ae73d800b1f5a2f5c25189da815339ec0058e7323d63ec47a688c51cfa369c6ac856b1fb2402a011d1311cea126c58c856d0ad2356473e82291f5d000e00187328017002c6f7802317ae39ec9528193118a33ca011c0231cf206040548cf312ca131c73f40ff82b6035e093855c8153008c73c81811f5a249a041d1db24fd008e0c080010106002c6f780a904b2020c011818101ae49fc0ac87ee81af002c6f7821b01ad02a6041800b1bde060412e40838046002c6f781f119e6020c011800b1bde07c467980a91ab2061c73d40e580d2000412182ed1ce638c421a8047229e1fa43ef90450e36116c143813e8153008c0c0927f001637bc10d81f101361acc0be40238152008c06bd2a517ad008e0118e73030200040289170815306040058def043605f42ff8be0810704ac5eb404f848639fa01dc4ab1cf5008e63e80ed0302000401184970932129c73a8bd71cfe0bb404782f31c62007c735831d10d21a2c3a28e810f620d2c9ac402398fa1144290802300764a4c5eb8043001637bc006932b12d61ccc39f85b1123900ee0118bd71cd631f449987410ffe202441c90d306320cb4740402398fa00ec00f804f1c6239fc021802305e639ac43487410e8e1f8440690d31d021a2c06b8e74807731f40c08001011e39fc011c4bf1cf60c1c73a400d89fe13f474089051cf9002e006800b19e6064473d400b830208c45eb8001009a023c23181210302223c963817a800b15742ff8d7e80071f7c06b4001818e032c00086d1007637bc0e58c7d01f62f5c00581d3000606040c785d519e60e5402980828007072c63e80fb17ae) (ReplayFast.packedGroup 6 0x72e819936c8077048473980431ce20d5c73d8e7d035639d4034803b037313ac73c403b81ae39dc04c80f70bb600ec96041ab8972461a09ec0d71cee10dc0018cf3008e002c22c87dd0fc61f6c3ad84d7027a164c0e981d51732369a0ccc0d71cee10dc0018cf3008e1162021c0430233000c2b240439cfa04640218bd71cfe08ac0008511116e399417682f31c6239ac134800319e624b4052c4eb18f9010e08c8e7b0086128c25a8e74808703bc0018cf3007239f411580010232144445b8e651cf64db4399873f09d631f40ee80a5090a2f7c0218e6a823339ec06b8e77000633cc0058e7902ba03dc2ed8c7d02322f5c01c800509564db4739873b0077203401d411982ba31f473d8e790bb603dc73e800319e605ec0cc8e75035639cc08c9176835739fc26281ab03670bcc73f41ab845e057463e8e7d1cf205ec000809b0f363a04735869d16564dac80041998002026c3cd8e810456035c73b851b01c60d0c1ae8e6b22a21a744058641102e39cc3448441097245220bdce7b092e129424f8e7302db461c73a4163909a43ec3d5415d800633cc0ee8010824f33642df4121800633da08cc7e11012451206bc0d718fa000c67340ed8002086c0cf808f003605e206bc00301ae000c67981e10021035e27285648183439403d40819c620c747358e7f000633cc01f800b05e62f5c0739136809f110c33c401180220202021c2e71cfd004600882ed1cfd004673f80811c62000c679804f022a369c04e81131ab2004473c80ed007e002c00082f3048639ac0cf831d21e639ec6f787450bb6259c75587b10182082c73883771cfa1e6c021408197ae000c6798e7901da00fc0059136809f39e4076800319e600fc00590ba80871a7474040119cf239cc00884a51cf5004673c8e730016000c679891d0e821d64076921100221f9201ec8e918f900de07a90c0804715a473d400da27a01ea003c00319e6002c114821f044a35646f78da703aa4ec2002c845217e19aa001c0230086000c73a80051ab2001c8f588c50bd208a48144007800639d42878007091a000c73a804322c5001e29b8022800b001402180d6800b000c73a80431ce639ec00284a5025639e2002c15d000639d402180050046001c6d3800d006e2f5c026801702b6157436786d726a617a428d808d089900de6f780431ce639ec00280230b96002c0008073007a06cc39b87810f5e31f404d805319e20adc0ad400d808639cc00280230002013c73e85e3043e178473c808117ae003401b8c7d09fe33c4740912510ee18241714081809a068c00b815a809f001c6d38e7b0046172c005856b26d25072003c043000e47ac7a64007809e39f473d856b000639d40218e730046172c0058def0bd202045eb803d000e1cda040c4bd1631013e0218005115e157201ec03d26d9000e0218e731cf6001401185cb0016126c2ae8127000635642b6929b1022414c82f850723fe1e5473e86ab1ced000e021855d024e39cc21a8e7b0936002c4628def275a39f49a8819b17ae00f4077800300f5010e73d80050046172c005804f1cea010c73c84eb18fa020473b811902422f5c893813f0e6e15a42b687811cfa35642f082291bde1ebc8e38da6824304640278e75008639e473d84c302c635642b68b188233013c73a80811cee14040218e7909d631f404980691cf6125c2518bd71cfe058c7d68fdb1ab215b40bd40818086139473c4043809e39d473d849f01022f5c079804301e639ec24f84fb21b6008a040ce751cf6127c12384631631013e02d8e7b000211040278bd70972023c0cd8d590422020473c81cd163102060278bd708823eaa027c04f096a39e2027c08118fa013c006c00b1cf612ac893873b101a1cdc3c080e7000a008c2e5852909fa13fc27c8e7d1d0239dc47680a10c9e369c73587af001a37ba040ce7b001613ac73c812117ae03cc2558081023104862758e790882016c027809b000239ec01184b9011e3f6c0cd85e9225e46dc2ad8d591ffa073430189190e59013e220805b1cf6008c2e5800b000200bc01481110242048c6ac8da7041a013c63e84eb1cf2029c108816d0ece203408c8bd71a8a023a08cc4eb1cf239ec01185cb01e612ac01d40a78016125c25c8bd701e606e2027c441089204846ac81231b4e08340938125022239ec01185cb001608440b687611fae1dfc39b87af1bde3f6c5eb9127095639e473f850f0c61010e0cc8808806f008c2e5800b26ea2112002c00b006e39cc0218e79000a31f40f88def03d6369c10280230b96074c07b82450efe1cd44228bd70f0620343bd8e7b0bd213b4252852909fe3a043b186751ce20c2c7324043806e39cc0028c7d03e237bc0f58da7040a008c0e985cb0016010c5eb803d01de09143bf873500f612a473d4043800a31f40f58da703ee014c0e98023000239ec02184bd011e066c6ac81190b96139c73b85c31cfa16742b585031031010e73d80371ce6001463e81eb1b4e07dc0118e750936139c29b8e770b8639f42d48569104100de0028c7d09d6001463e81f11bde07ac6d3820503a6008c2e5800b1cf203dc122877f0e6a00dc0218bd7244e42da021ce79006e39d427d800518fa07c46f780230b96002c0e980f71cf617a424f81cb1ab2066c7194037800a31f40298001006e096c5eb4037800a31f40f88def03d6)) (q (ReplayFast.packedGroup 6 0x41a410a82131cca39f4738851b119100360958009800e37bc0018009001a00440cf9122802339d45eb803b000633cc01c802301ae39dc73a800b00fd003600680071bde002424b80ed244d003673c800d01e603e40328bd6801b001c6f780090016000c67980d71cee008c73a91ff0fe21cec58a8bd7033e00340e9801118fa079c6d381151cf202640728e7e801b008c0048e75000e37bc06b8e77000633cc00580251cf200347e18bd7244e00e407980c0801b001c6f78009043600042e5800d033e0962006c0251cf2035c73b8e750a022f5c913800c804b008c0048e75000e37bc06b8e77001600f42e58e7b004a00fc0cf8bd709464bec8ff403f800e2bac6f74025804a001c6f7803d1cf6008c0048e75033e2f5c2518537163100f601180071bde002406b8e771cea10ec0018cf300163f0c5eb80391cf604fc2518c7d017e13ac3ef91771ce5008e0038def1cea000c73d85691cfa008c73c90151f61008e73a8e7b0012001c6f78023007a3f0c5eb84a301ae39dc005800319e600e4079807b0e621f6c3b8403d9cea39ec2b48e7d000e37bc004821b01ae39dc28085cb0bc239e424f800d007a2f5a012c5ff008d00360018cf3001600e4079800c804700fc5eb81d3000e37bc0048e751cf615a473e802500364d4412980071bde002410d8043207a31f473c8057004639ca012ce751cf615a473e803f17ae001c6f780090436000c02582530049012e73a8e7b0946011c004812d000633cc01c81d3000e37bc10d80d71cee39d421d80690132002c0218c7d0136079c81e8da71cf20454079802300f639cc39884450e2e099401a40478006157a021c0071bde002410d903d002100fe0038def0012086c01ec003033e009630e817c801339d46ac8d4701ae39dc73a843b0a020024424875e8013035c73b8e751ab210ec2808009000633cc08980690132002c0b7879525de0f0c6d38e711cfe0bb4718804509aa1ffc38e826921223992004cd591cea035c73b800319e6002c5eb8039004a00f400491fe807b2f5c73a803b894639ea012cd591a8e39d2011c0d71cee002c42287310fb6411a004c7ed0fe23f5c39d80bd2039001e004803d1ce600ec0038e790ba616d4117802300c601a45eb8e750bd239fc17993491cd63a0434e89790cae3972011c007001239e42e980f701ae39dc281820b0132000c679800b0046077c82640238012057463e803d1ce600ec0038e790ba603dc06b8e770a06082c005803f1ab2010c0118d011d020d2c1a88e6b1cca012c1e4869b03a614b46f582448047002473c8e750046127c73d402381ae39dc21d87eb001239e40118024808700240ae8c7d007a39cc02b809b000e39e42e980f7041616d406b8e77000633cc00580010efe202412282491f8a074c0ea836f0176369c7358329066604a45cc861b250e169201fc009000e39e42e980f70416000c679800b007e39ac023869b00963a0402187610efe0ad2021c00319e6044c01e8e730076001c005804280970d0c004815d18fa00041a88e6506520e1a023c00319e600240038e790ba603dc06b8e770a0614b44048761202239ea01fc00319e6044c01e8e730076001c0048e790ba603dc06b8e770a06082c04c800b0c3e3a0401f852d10121d84021c8f11a0239d201fc00319e6044c01e8e73000e002473c85d301ee082c005836f1cfe09249a4877f1cea1d84478403d8012035c22884ec8077001c0048e790ba603dc06b8e770a06000c6798497007639cc0238437057d00ee01d8e750012057463e80071cf2174c053403b892e035c73b843b000e002473c85d301ee140c294880900461fac01240238046001a004c1191cf60024003820b0016174401d824501d2029201dc77d0e7e13ac001803d19e500260018cf303ba0292003c0d71cee39f4003850109f239d473c812123ea39ca003ce7d000e00240bd8e78801300ec7408e7b000e1ce45eb8081092e010c73882091cfa08bc06b8e770132000c00081211ce63eb40d78229230e21dc73a8e65069e01a43a88e7f0f620bb41798e310e3239aa003c03b1d02010c73882091cf639f406b8e770132000c679800100122f5c01c80ef26da05b43998737069e1cfc3c08877007e001c1128c7d0bb6369c73c81d50eae13ac739400980763a040218e7101020024025834900cb06cc73540099cfa019400480691ab239d40d5813d1ce5020673e822f000603dc07480f51cf231f4735809b127608a40d78082809739f401d8e810a3e010c73882091cf6035c73b8099000633cc000874b0ea2208c39f87b10ef600fc63e809b009602040e981d50176369c18a822501c60d7c87b8e6a8103082406b8e770132208c3bd874d0fc2002c82680371a16172c7358e7924da130c0cc8e72807f08240018cf3001607740ae8911006e0c549038e6a8077010c73882091cf639f406b8e770132000c679800b0d060d5c0908e73007631f401f80e903ba0574040816d23ea39d4034843b20ea468c172877b006e39aa0b6c063039502060908e731cf639f424b808117ae128c0b64081807631f40ae800319e6077407481211ce6010c7388357041239f406b8e77013247d473a80690e9639fc39f82ed0102244201dc1211ce639f401d817b037100ee0218e7106ae082473d80d71cee02640018cf300762f5c031803901de) (ReplayFast.packedGroup 6 0xbc96e83cd09d6317c84482030a7a4914195832700b219e48cd86cd24d21c1416780d9127e01047428bd909463a0a020c0e700c6010472984a31799018e65484a316e1010602080f100c63b3c6058d75031a416a078c8bf09462fa2073ce551da232b445f8f3481b30a4499f8af51daa071c23f82631cb632cc6118ddb00c63a4453f828701ce410202cc3670ce61b9c74c40498e163ea488180d8808f010c7ed870b22063ea4462825d15ca009c01f8047043a087ca1084e709ca157407f86cf00b21c1438082f100fe0fd416f813d05222ae457a8ed5038e11fc5b582631cb632cc97c8edc808f1c2c7d4825d22062b94013803f04b2042c03d83cc80871c2c7d4910315ca009c01f870b1f5209742af86d300c2159480a8c77079a1394275867911b21a9c1b34027804e123201fc70b1f52097401f8ce30a7a04b45da403f80861c2c7d48c7715ca00fc922832f09e100fe01f870b1f5231dc8b9804315ca0974881926521124f34068821b008e0364228846f1f5a03c40e680f316c2238407993c719a61b4c2f886cd21561bcc2af83eb10a604d402488290f6a3f8c3078af081e718046af40f18cde073416581ca81b303fc05b84f2808f47a49ff403f80861c2c7d48c7715ca188434c867d065e4f1c2fd85f1008e00fc9fe86f310a613cc41484510c1e290201fc0430e163ea463b8ae50c421a6433e8327065e0cac04f93c727121b54369804704ba13cc0a680d908de032c10c821f007e03bc0998111026a03c4310830105f6012480f838d0b0605b2021d4010e163ea463b81b322e603640e681b301b21384079804301421c2c7d48c7715ca04940ee81be824b45cc9ad88a9024906fe05081bf06020bec1e786d90cee0cec274855c83bb1c2c7d48c7715ca06fc88193cd22e6097415188e12196086c84441bf8e163ea463b8ae504ba1b3437681250bee313c0df832b1efd06fe36881dd07aa0f5c0df82fa83bb1b4417c830107be06fe7ed810312be197a0d9c0f3008602842a9855512ae1544369870b1f5231dc572825d024a313c7bf830f113611bc2b281351fb60c0417d87f31632209459681b30092408c1564125864e0e0c7da40f3808602843858fa918ee18048b980f3037e0cc409286cf0aaa2634324867105b21cb4168846f20a10496092909d02920bf44ce874e837f010c07986750c0202840df82c5024a154c2aa889b016e21f20dfd09d02920be498282fe824b18f413c81250abd03ce300867b0c860cac19386cf0dd6052418080d99fb6040c1db808e80871c2c7d4825d18ee036433a832f03ba010c07982df03c60b2c8b981be83c71c2c7d4825d174e19ba079c70b1f52097433a832f03ba0c9c17b814903c203cc33741e18dd60a620eec103069a0b8412186cf053244ec33740d98086036493f82f30675036606c80430142077419d870b1f5203f4567825c83bb1c2c7d48c7715ca4d6c45682f105b60f845e8872c81b3010c050870b1f5231dc572825d0bc2042c27384e519be43bc19d855d043a0bcc16d815f0399010e050870b1f5231dc8819305052e0a8c44d888d05d6010c27280fe80870b541418bd10e5a45cc74a86eb0085004e21e82f10025012e02580d8839b05240df41cb87c2238497183f50cdd071e76a8425157106fe39682d1009506e600b8aae83672a044ed41ab99da094c3ae91af1ffe052c27581fb0262472a0cccfe315dd05f600b8aa682f7424c5774173805e00a46a2416d9bca3de47c28f6d12522004861415da5fa1f4c41f8de880df1bbc93c8d7d07ea198c037407b8e221c3480a855100f60a320a4c01707fd04fe2d789b881ff03fc2b2413d927e224c58c4057876a015a096cc7715ca087c2e484e1077904ae3888b34806f082401b412988d20a7a059c40f016502b620780ac824318145b340478db6011a08cc6952169045686883be81e71c4c0b940ef8c023a2a01ec03d1ad103a659380e9158103b68a0829a81d34efc07480ed0de61b7458c40ed90a61ed41b48ae681d3254414d40e5861e1a4a06bc31f099e356a060c4630a6e157427a855119e240c494740bf8dba1bc442c88330fee214c41485f308fe32e47c68613252a3b8c25840bd8bee351205dca97231a269a053c869037e078a052cb35084635ea041c1c719910206332861880ff1b9c9eb4011a4c215448eb8011239901ee0f691cc80cb3cfc6bd8c13195e3ce40a48f4680c7018c281850b1ec5018e7af85051ee5015e02c815a80973be477984a317ed011e3708b4080872cb445888530f6a22d201fc5bd0b5100f667a8d7f1fdd00ee00b8a7c8073168c7cc4025824641f2011c3b123b5007e29f90248023014c09181eb02b50036855804907d5002e20780b90a322192004c033003e0ac2003c4b71cb9001631d8c731a45000e28e851309910006000800902421124739400180120004246844b000e000c2b14001800e39cc0008bd70012035c73b800b0a1e146c73c8e7d094e21140028b190e6216dc315400780022f5c0038e7901e6035c73b80091cfe4d2474085050882000c6798039001639ec255807b0e76203429485cf1cfa466c7fe4007896a0022000ce7f1cf6002408c84b90882001c6f7800100a2023c0cf8d590422000c679811301ae39dc0068e7909f20264005934905da0bcc7408e311cd60d2c07c869d20ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1ef474740c381922d3a05fc083092e06044b68acb02a62d3c59993970afe02fc0618b4b10a621644148729273e183c8468287051e13641f982cb0d8e2d340f08001203e1a0c15d869f0f1a1e44292871b027216ca0a9cf9b1f3a0fdc385870f168e2d3459985250af23c647828f9709d63ffc0a5839d03fd04be00b8aa281473224051831b1c7d02ce1b1809f11922fba04cc6e91ac1024e270880f07a615449c08f2d0b09024609a800a8107020c04888530125025e93383a2812302443e388791245025626d882f0cf1024e37980830dba2582048c01711f1020e048808312e216bc45c4091851a020e041891f010624e400b88f30122232c04a809710f2072c5c087c7026a0a0c3e989a68123020c49c80950126025c00b88f3123e21e45c087cb05060a2c3d3898f064248bc4cf408383ba02cc041809107ea025404c8093012e327c6e28eaf17ca06bc77a40b392460244041893d0846025404c8093012e23444838415251a373c65587cb03de054a041c0910166020c2dd8093012e260449e88d1124604bc0ab87d30f461f1c1908879134623e441b840d07e1055e4c08093012e210c4d18371064235043d088a3210a22ec43c88f8825f248c468893d012a024c04b8423120e10549468c5b0f961e9c19089a30e1e192c6cf823f114602541fe8dc08167020c2dd8095012e24f449181570846241c20a8dae8107260404b8083016607140498c8b03ce37e4048893d035e08fc75d88a308460fdc75a40b38166025404b8981127a248c20387c70fa61732059c083038a02440d780b3025d06be0f781eb035d02ce0498097016506be0498097127a23444918415120e405c47c88790f96054e3d3832123be268a097c93d124610544834083838a024433a8677039a020c666898102a6079c357812f13463bbc1578f890bb63e0a097c1ef0e1a19d433b8ccd0d5e1be437f81af1476070c06e831109d2188c36c812f037d070e1b0877282a7024433a81cd010633340e28093198e32fc4d1869d198a325c80d83592646007432d86230d7a2f2a041c1cd0cee024433a8361038a024c28684e702a61c3c329899b010607a435d84bb23c9054e049809106c2054c66281c303c615220e1c09303a212ec0f4899a82a726040e1815283a31b9c5bf40838cea0d8480d86b5006614e49888082835f079c0f581af25a207420f1c0cd25a22f2a0e6c6770cea4b440f641c5838a19d40e28091012a024c33b81cd18ca379c2738de1199a1abc6de869d134507360e2809106c207340f184e7012a024c63341e3812a024c0f184e718aa318c2e8898083c7024404a809303c61c3c32986670c96266c8f28c5718d2189462e41e38a1a139c5ca865903c5073604a8093039a31844c0820d1b4607c4673420d812a17446ef41cd812208344c081cd188a268a106c70f1302268c0e6c5d311a224f404980970399071604a80971b6e08842738db3012a025c4c085cf1b69055e04b809507ea36b2059c3f5190d024604c8091012602e40ab8c5f03a231440e28cbb09e2418c4b084b50ae232c2048c4db017202cc110809110ca496c1c081c109be255a0a9c5ad12e102ce0e281570172024c33a80b30dd21b9c4cd924f1f1e07b40f440b382ae02cc0a9920d0c464af20a9c1c502ae02e404a809303da3192059c6750172103c0488d3d091202cc0ff813502a60832059c4891a7a055c04881c1016600d20f6c961130216dc4b841c58172103c0e28225043e07f20e2c157017242642e241578172103c048930b0aa207b47ff8c1b038a00d40a683c1026a055c106c923039623e20f6c1fd0fea087c2a041dda4ea07720f4cc83198e189465a41dd802e07720f1c99b012a024c04b8c5918be0d8433a8c5718d2189462e84bb18cd077638881dd2482192c35c41dd8e22024c04b81dd11b6237c45e8bc311ae078c47783210f4a26143e089c911c63fd473388d483c7024404a809324e214f463f81e90c96094c12a894f18c213d4631824309562da20eecbc30e2226140ee88d103c607b44898581121d07b60f1807f121e244c04a8093133623ac23f8cb303de376a0f1c0950126025c43c81cb17021f2c09a828b0f4e01840f183210cc624ba0f1c6690cc626220eec093012e222443f888510f21f2c3d383230642225c86a889c839b0c846dd89748397471443c417d82fa03241d381cb1176052c6c89255154e2a3c54e8a990de621643948d07155e222c556811b08fe11442b991d71545072e1d38017154e272454789c5047e1bdc42e87d912ea2abc4458aad023611442d68011154505f60be83a7002e282a0e3c0e10a2d06fe27684f5016a04ca0d9c017074e2a9a0bec3a70b6205f200cc01927e900c647b80311b0d06664e48fe3139d05b60cc8aa68143027c05080d301aa49120adcd6517a2276a0a6d0b1068104ce0508636825b09ec01a4125806a346c0ad40599aba20f402c411d9d8a3bcc2168e0481e715942ae9287120501362b2804d01fd018e031913881e312dc89c40e7915e17f206ccaeb250a17aa031c51b22d619647e64059975a06546a840498c5e312a023c9c911ca273a021c11d1cba3072001c003278901067b592bf1ef500fe7aa85ee804f1c2c7d4825d22062b94013803f008e4b740218fdb2312231463b90f5009211b438591031f52009c024805b02b6) (ReplayFast.packedGroup 6 0xa4e00b8463022a33b40089279006216b45ac427d99da4344349855d0d9e08e48ed826324f24e3c0fb870d029e136438a414f8d02118c24a857b0539045600b846301661d2400881148167118c868808d07e6476c4ae814f1a8a1574340808b058617dc76c885f19e24e149c784db220a02cc33d416b901e28d208ad2791469038e2d6880f0061022e231808b0a764f8427740538da61b3c00b846300a602ac43d92b280a71b4c231827d002e038c0b58053022a0384163815f116e0c12071c6d3262e025448180e305860c44182815e84fb05942f2427b8b5a05b213cc6550a1e34120a1c0ed028509d67ff875d04a633b48d784eb03f604c42f4414381922c2c00b807b15aa2aa40a1857f1671050e36f9337187611c4429885110ba01143e387bf0fb2050c57942738b5e00c2136c5ad006109a67f38f7e84cb161c03d4249881e005c12440918f8e1ed48498fe305060242131c531260d002e00583fa84b70ff436793d8818303048ed40bb894a01ea049c30d204e0cf203dc0bb00f601fc04940e987fa4f6203dc07b165203a49f280ba801704d400540e995fa005c54c8ac1164216c451480e918921ed42d687d3006215447ff89db164a4022074cb21153216c451480e9164e2b04330837f15cd03a604986270175024e594807b817603a403d80310b5e16b45149275164101ee05d807b01762c842d88a2927b6024a074c25b15ce297c00b8a99071a0f0c9e480e884b72b0452f8017153236340768b2682a71b34816406d87ea01b205dc0171532096c59680ed02a61c9c04b885d0fb221643948b271656214c3da8829074e1b0c1418afd0176297a12dca290b5e0a34018415381da2c9c59680c904b62cb4076815314be28a42d785b1006202c4590425b965a03b40a9801714be103c124d2230491092e1be87f8849302e420782490d261adc0a6424999b617dc4394153812e214c00b8b2702fa4bf40a989c91be227fc2d7828d1525091e34190948287050c48082930795028e64480a3062e323a122cf791f0a16746f242438b622a9a0b4c291167605a47a5417b82f62a9a11fc3f702e903167a485d11c2d00de1048349006e1e0406240bf8802159204bc0170de61b6c36e8b3b0dee08fc04b8b3717da1eb42d680be812f08fc37986dd153a025c53286db167618044b1848b0bee05641258d4c847f1bcc36e8a9d012e29944b186f7017a160a04bc23f0de61b7459f83a71672025c9ff423f8de61b6c36e84d9167508c638986010d1e454c29e8c7f24e2046484a9079118108965a980d782fa29ba04bc283012e1e9442080d7050630fc37988530f6a424c57040979fe2215404b416383960af2041c08302c5088604193308437020c44c421181060de2106c08321f507fe041864683df020c9b741ed81064b020f4c0830f25079e041904e83c7020c67041dd810641720e6c0830e3d072e041871a838b020c3a940c5810603120e1c0830e9506fe041874c835f020c3a84015810600520abc0830e39054e0a981570e26005c3308fa915ce2c643ce8a2882af1b0c0a9c017153104be638879b212904a61b3851309ca4fba035cb9b00d5030e3878cc28017002c3e889a6814f43f418f40319666030c5a38b05017e2b2c018815713c500c60538b4f00622c7433680c30b7e02fc56586e508ca2d2400b8aa31b520ff490486cf169617cc2af8f231e4e04d42b38ba08187029c5a78031163a11945a48017154602fc5658e111696030c7f680610d9e04d42ae8ffb08a21ee441692ae8187029c5a780310cda2c7205fc0a7169e00c493c8b1c814f04bc0538a6b017e0e9c5a440bf80622c742348927017e0ea43de885d272e1bca05fc0311a962c72053c0a7169200c458e89730251029e0188b1d014e15640ac40a7968e1b0c58282831f2e230c1b6838306ea2d32018c0a7169e00c49048b4b0062029c5a783fd02a63c8c599849708fe3c340039164814f029c0618b4d035e29ac05f84d9169506be0618b4d002e2a8c1d390d5169102fe04180a70786005c55181530dee216441988530f6a00c44b681af146e0e3c8dc8b33169211fc19a80bf252a0d5422a845304da401a0d7c0c3169a00c405383c3002e2a8c86a8b491b4202fa061c0830062029c1f983c3002e2a8c0a986f710b21ca442987b51052125c4b680c30c420b2c000826d05761e342fc8b4925fa02fc84686c314d6114422a871b05060e3c54b8a368187005c5518031092e25cc0618a6b074e0aac5a440c3806246e40a9869b0062029c1f986ef092e5042053c01715461bbc0188acb01864bfc5a48283122d00c65828017154600c45a789e302a64e5c37a885310b621743bb87b50e561f640d78a3722f608dc09d838f20422efc0cb84311006084c1a4841f0f9a1dbc39f80a6835f00c45a7801702a64e5c37a88530f6a2a8c0d78b4923420a0c8498aec835f00c45a78153272e1bd4429801715464bf4535840915d900c658280171666278c4b98031168e01bc56581578ed62bb2018c07f1cce2ccc5a5847f13c6054c56581670061054e0df81531692055c5a783fd0cc63f940d7415382a606fe4f185811665054e0df8153159506fe0ab8b4f1f3a06be5a385791665055e2bf8b3282a70f0c061801715460ff467c8b4b0be6054c95784510aba15942a581351929054e5a588271062)) (q (ReplayFast.packedGroup 6 0x94405e4025802a0e0c46180570a7a1c4c016802480af032400a838304a2230c2fb800d0742025c42987b5051a00c42d6816d026a02fa012c3410e1622ca006c017019200542fb802500ae136447d80870162003400d82d6801b138426e8557239a16942c2919520021b340064087802e00c402b80930e26021a049c0170062032402b84d9002a0e0c878807b155a2a742f985ad1972091c5534057804a005c02b809d013e229c9db827280af005c5578025019200542fb809710a620a4340809300364e9c270855725b21e1c02b86cd0a85024e04b868110b21ca401a80b7274e13845d884f10da6148488892d0804b0054064860b004a09240dc4025802a03242fb809710b21ca442988290d3600547d480b9081e1bbc050871501260a0c4618a97095a0db435086a30d0614841c9848924be228410081fd00b60092049c0b9081e184430a85f108a2024c9648a9709e6025445088fd054604cc0e081fc80e316940184021a02a00c200ac01700e2005401080c90786025c1d3885310b22174557882910661ca43ec8f931ab633fc4ba820901ee0d5c27f83a702fa172c47a81bf035e07143c78817101a14a434686db0be6046c8f78499103e18b2054c7f5006101c60388017151d01c61d3801594b2005c52680c9012e21743ec88590e52008453a801506e610cc07b86a2802b0084064809710a61f1c42e87d914ae0e3407180a90b9601c43da8fe301660f0c41480b50d860a3c14388cd14ea035c0b180150f3e055c42c872903ce03cc07f81150d3e051c29184f914e601ec37582cb0cba47f41cc8e690cea3a6a08ac0210b9601c404b88530f6a295c7f180b3119a1b0c1478287105202d400a879f039a416453a87c703a61a0c28586850a1229cc8fe82cb246a4694000865d037a0fcc4dd85990e5e299207fc6a103de1a8a079c0d7119a0e3400a879f0612100a071c4190862081420240d786de105a05ac1350bea33dc30740b3826e06ac4e140ab8dba181a02bc55119ba475c6ec83ef08a2238402b860e8153295c064809710a61ed4414801714de234c52685ad0b623f8c58f803113f204d453985511bb2475c60d83851231008601080710b9605f44fc80210b6201c2010c02102fa295c305802102fa08942d6803109c24b2c539801702fa2c7c526402181920084055800300f6287c04b8859106621441e180a90f6a233452690931fc60a3c14384d914e61b6c2f98721022e299419a847f0a9e18b41aa8162804314f4001807b143e1c4c05492fd0356222c66d8021155a2a7408d833508a21a0c2a280130d7d02ae0548a5725fa287c54340a990a6025c064407181ae005c208811f012e214c41480a901560a2c05a91d309c201c419b84510c1e17c405940c190a61ed40ec40b5806216bc4fc40ab802e104408f809710a620a4055860f0be20cdc8e993a709c202ce9c3854327de1bac2a892a88157005c2288411274e01c60388fe90da6170c8e140a9802e047c04b88530f6a20a430886150be21b1c22883a300e24e9a045c0030285015e2f88d4e80a73054265807a805b49f42f74023936215344d689b1136a26dc1c586e51075000e00b80030046404c3678d988007008c80986cf08c600b4676866d0e024c8401190130d9e0044231802d00ae19b4380870b0aa6022c2118c1f101e16fc01886d323b604d43498003058a354c0e880a9097a014c83186ad05f60a0c1368aa702562bbc84385970b363cf2029c2c50e021c2c01884e700a60a0c055822f0b5a2a9c0958ab50f6e2c22055c70b006207f40db85ad154e04ac8c98aee815300442318ced21be476c9c781f103d608b434b40038046404c336801108c633b486f880f0b7e154c0188c1f22160ba416e80f30006020425e8cc08103108c0b4893f166a2bd42db8ea480af008c80986cf201900b601190130d9e403401183fd0046404c231804d0022437c2a9880f006200b432c80570b5a26ca02bc25d00b1014e9b082fb067e0ce2016c66d2215008e00b80810022014c02b80c90046203c01640818102008c231855d23b603fc3698472810f16b45534081a3b604d4029801100ae02040718ab51586407a040d1db02a2014c40780231409015e011816b00a7008c0ac80c0804700442318ced21be008c8ed8959272a04d40a481f1084640e41688e011ad23be40c589f103324ab483f402388c633b440780110b7e0204054842302920b4477d40118022118c67680b28023005c23180110062014c0118537012e214c3da892704f5008e23190d1271e13b426d84df010e015c24a802319da4b24055855d1d1a053c36982a70bfd02ae231827d0047008c23190d11fd200c4029809710a61ed400b80b30e9202ac2fb897f026a09ea055c0b3002e118c3a48fe9207202ac029402388c64e3c81c8053016a008c05b8fe9015700c42d6802d03661f12043c6d70eca238202bc46321a219748e086eb059613b49b0811509b218049c786d91f4a155402b8281010e02ac05b82b880af015c8ed4115802e118c868865d0dd60b2c2769361022a18047f4803109be014c04b88530f6a2db45e38281050616b40bd411588c619748e082cb21a2005c3a491db02ee134c07982e90a29014e23190d1002e045467682630526476c29b86b90aba1a4c0bb82a50d9e014c16182390bd2053c719822b25c5) (ReplayFast.packedGroup 6 0x1b4c7b8802505ea3d9c07f8c24807b00340018037081e02e47d486550e2a092c8418127039224240af84d11ed50036049800d007a021c04a81c121261ee4416803f0462029c045403d810e21b405c840f012600341c68091107e00f402b92c922761484045800b05061a7c94e8683017d015e2288093001a002c1418bce807f07140064037806e000c01f80d7015500de05880370abd00f604e842300ee052401e40378026027c43680870126015c0598029026a3f8c3d987bf1fea00dc0aa81450136103c23a80030172002c0558121025902c6009809f10da015c04d8093016600a4043838d081e11d4006854b029a04d44818fe30f661ef43df86cb1fea02c405c8121006d0536009864d013d0486375802f02420e6c16682f10299035e2d681bc813f021c0018095039a027c0498029001a0a2c84987b90e521e9c045837102ba0c9435180d7179d073675380aa838b47bc05841c1812a00341458028837b046409341b998023c1409b8f0c824f017c0718127036f038c0ac41b5a5d606ba077c15f12123daa064c133023e349c69b80c91a3d034e7e8827909d901766be82d501a60174077805d1f3a06d422f8d2911c106d66be82d507ee3e7437486d921c60f9c2ad8f9b044e06d43858abf257106366b68f19031a062c5ff8fdb1c0d06ce07f8bfa835f17ac70d917c83332e746b7812f1ad5060e61c8c2b176d05f62b285ef0bd63eb4950853482f73284763831d1c9505de27581f882d713940934163a05e42042a4415f807e16dc02b415980be01c203dc4af00f5055e23c807a82a311f403d414f893201ea0a3c52300f5050e24f807a826f127403d4133894201ea097c4a300f5047e253807a80eb01d403d411b895201ea08bc45300f50456292807a8223126c03d40ff895601ea079c58100f503c623f807a81d715e403d40e58b2640aa018c5ab0061038e2708030804f009c03d40d789323d92069c6e9047d032622080f0818302648c740bf81620b2c91a865d03c1029e145863f0d064b84181831f014e20ac3d24029802e00a2009c28d006216bc00940bd9e8e15b46bd40b791ba362c2b58f6c816b13241dd807a8087010c03d400d801a2d72059c00d13e102c60068b60815700342ba409f801a138a03bc00d00ed02760068fce813700344d54097801a163a04ac00d14ed024e0068b10811700345b14087801a2be202bc00d168100fe0068b58806f003456d4029801a2ac2009ca47001b022c0768013001a4d140068097002e021c0608aa8803f169c018401380521b3c36680130b0a007a012c4e523a9004e001801300521b3c076807b001a3ffc931803723a6000c0a186eb0d9e1bbc076866f001a117c3ba809710a23fcc03d855f28223db409a83d71b2e009459c856f249a237480c8af0806f00a43678013006e07cc2af4037881e1c2c3678fff0006050c37586cd007e31c41538036807f000c0a186eb0d9a015c01f4037881e1c2c23780ed0006005c3778c710bda19bc19c84e51f5a221c17d4029802611bc001814300521b4c36b85550ab64c5c35482c3006e09d402b809509ca13ac15485330a7e19e433f870b278a024c16092ed03f10256001855b04ea050c16186d3262e15542378095012617a4100846703f5024e369824d0125025636993170aaa000c0a1870b284217bc049c17904aa057c8df847a80af474c938853d01d500de01b80298006050c3628029081e015c847869280af103c8e980a10d2500a600181430d8a004c23780ed002e491c34980ed0006050c04b88590e52003404f8029013624c446390e11c5614849038f9318f61a9c4c540138026157401bc551003f00c4076800d1215006e20780b911864b244bd83831591004e01b801311864b24868837b0a662284164401399da000c0a1807b00ae006c389853d22764b348e9801f19b649fc0fb81f51fa225fc0098563025e31c401782c307361b3c1d9401b8036024c076800d14e1024e67680ed001a2c2c076800300f600349318143012e21743ec88511fe6216439488530f6a005c7c98cff1ab625d4291852716720d5c10486dd0126264455489eb0d92424c9268289050a04dc0c181e708ee15da049c0ed010f0034579405f8aa200c200dc0ed0035015e07680030286025c42c8729001a4c6c49888c719c614847c9898a806f0a0c0768003001a050c04b88530f6a00948498af2804b03b400b800d1551006e0068b5a803303d401b40158fe601ea006c00d247e003406480150006025c42987b5105217dc00c844f003604d40a083a50d8e0e241d680350bbe226c90083b88037113c2fb8e44803300341d08057004a000c30586ef0036031c06880d301aa454c66e845d00320964937866f00620ebc04389ce803700341d08057279a0324012800300f6025c42c872910a620a41e1805f003604442aa878701260a3401881cf0d8642342d7828f050e284c50788ab14324fa423f81631039024e00680c900be006c00a85f7012e214c3da8fe3026a2c5a043c00d00ae16bc58f8a4280bf00341d08057279a032400a85f7012e214c3da82d7006a00c405b846f153e14840438fe3026a017c03985af0192025c42987b5001a424c001807b10b21fdc428857d096618340558a30810f4fc402bc015081e219491280e4805b12447e892ca804b032401280150706))) (q (q (ReplayFast.packedGroup 6 0xbcc76380a505c20bb427480011c963c5400c804d112203a477b836b06c63c7c7588625269501367858f19025e2ffc04d8f1d05c20bb472581111e0613a478a801901ba10ec000826702e60bcc76383c3009a381c0bf80f5000235b46c0820706d6086c78f404d8002099c034819f034635b46c08d1102260dac02281cb1e3e1e3402a40199e3204bc5ff809b01da0f0c00c819f0856360200cc0ed0786140478c8f1d025e2ffc08882f31d8e00041a3809b009a381c07a80191ada36042b6912b0852088c6e3401981ea1404133834700d201340cd843f1a223bdc022820d01a20824041801921fe1e1497b8055246e04e414a40ed9e323c740978bff05e63b1c0008347013622443c8878f1fae03a477b80ed1c0e03d444a8203084d03b6026819f034635b4688856d02dd03a621d834701a203d4703819f034635b40ff8d1081a340fc3c78501112a08441048d6d033e381a052c00d1e323c740978bff0cd23c741798f8119423b1c034809b05da392c0bd82e100020d1c13392df25a606ec02a81511e3e02941b2836b1d623bdc135841b0f2d02961e18001068e1a648f390811e363bdc6c08217033e3f742168e068137003478c806d01223c2c097811117fe3c74781927f072e0bcc650906f05c20bb45838ec70002392c1fc8f1e81231b8c036ccf9001901360368091009a06349c9404d809a381c0368bff118a34440c98f18809b01b40268bfe812301fc006406d801a005c0368e0703023c640c581911ada34440b28cf5225e0344037406d801a01b40c0809124b2415410e83e105c235f2048c00d00da0f0c0c091ad0e064c1493f82e105e6392c650800104c23b1a036c00d0206060403691ad15d6446c6b68d11030e3c6203fc66d1e3901b6036800105c23c72036c18124b2087477b821f1e3641546b683c71e3215ac563404d832a3c62024c0df019e0384288809a8027461c009401b81222cfa005c00d001621d4006800b0036114459b89e9108619a456890df02ce029200dc00d002e2a9c005801b00fa4e9400689e9166e03b45a9870f161201240b38a6f0ed23ea451f401b801a21d4005c017154e01340768b5300361144584806d05060a2c537800b15dd01b65e78aee80372d5c0768b53009a2c24553897d19da27a400d8a6f051618fc1b892fd0fa620fc11e8975085e3e4c1198357028e07b40e187cf0e7e01b452d88e90f5101b62f9868c803701344c1801b052e0a8c486404d947e2c24553804d00da01fa026c25d009901fe0068b0916ae2cdc3eb920907fa01fc5aa86e3045e2bec12f8c3701e210cc34c8f0b0d3a3c4a03fc00d147e2cdc3dc920907fa2d5407886e31c0a077c0b6406d906620b40068b3724120ff45aa80f100da198c2308f1080db2cdc07886e113062d4c95785f3233a11443148a6f0aba159434185531a7a254a026c00d009e492c026807d1d5204ec2d88b3716aa2d5c4c1807f0f761ed439587d3032e25d40b38a6f15a22dd4036407f827605b203ec07d13c203ac4f4407d81e603a2026d24b0c4201f403f804d00f203c4074c265166d0136925862100fa01fc02680e9178203fc70e84e5283240f42d7815881d3003422e839700de033406581050852047417a8e20809b013470c811b178101fe70f80f10b622cda027c0ef009e27245478237153a01fc556800301e603c408c800d153a2ab40788aaf139203cc12e8ae50e22124c7b68f0d05e23b741b88a4d004e1c3203fc24300fe0032027c00d2412013c8db8aa8809f003455680ef155e2a3c090822f04762a9c897852101d217cc54786cf0d9a15742af8c7508a20504307923710521a0c41f8f93009d04862f985b102422a9a027ca4d1a7a013a090c00d1f3a0484228825b0ab90486547860f10621f6481d843081df03bc121411980fa387a077c00d0e1e19a463740e789ca056206bcae5043e45f205fd3d9001902ce1fa800c816319b400640ab8cc60032053cfad020e2b2204fcaa7159a01245a8409d805e15841ad409b9292056204ad29f1101007e00691890e0a1b3c00f40939d7227a2048c76b15ed022e04580911816046c79a4091822204dc607408b9e5e30240978f2a810f2fdc77c812f02363bcc72e8ef080ef079412e4065823a044476b40578cb60032025c669001900fe0758f0c805b3d9c7bd812f185d00a60068711004a102c013912f0bd6039c01481af036a08a4016855d0d9e1c1409f83ab00fe0fd401f813c805b00343888025004e17ac897840b01ce00a40da845109d611b401688710ab605f44e4865b004700349348c471886008a016c00d004e44bc27287110bd6102c0739271005206bc06e8e1b005a3f9c922402d801a157c2058915026a009c89784eb09ca1c442f580e724e200a40d78229036a00b47f687050cb60bc4934833b060600f41d5893f007f13340798d872546308a01eced5008d00b600684eb0452037436686e70dd204a4167802d0dfa00de02c8ed500c900b66b28ed5009500a602f92210061009e0138c7722e500965e1800d81da0032009cfd102b1003600980290006003401e8c6b004a00b401b849101a604649bd403782be242401b8f0f01de13441f9809d08463cda016c1b7024e147c0e34025807a003401281270d22071a012c003007a31ac016800d006e24240af8f0f01de13440a58fff0aca) (ReplayFast.packedGroup 6 0xf600480b102ba3f047908fdb037205cc2728f1702b2167494f8dc8805b35bc0c081b11a260bb41708113203a3934000875f04ce01140e54029801a060400480b100da0064012819f03460bcc17682e100523b2468980f9092635bc00c806d02ba08d4786910f278a13ec77c8883263e3aca014c019001202c40a1806d004a0b84000800d0346067c0c0815d0052443c9e2803d006e3ab46b589371a1d00a600480b1028601b401282e100020bcc00681a3033e00a40c084230dc600dc1a9802c807b02c4048402d806e35ac7898d0f1d8a0f1c10984ff007900a60068009016201b40ae8141172a0064012905503460b8406d4025804a300408f81331e0a44547864025817603fc0a18bf9222a2fea006c02500da002405884930072057400b802d04ba31dc077815102ca5084567917d001a0424081802100520b3c3e182f6805b009401680ef02a250848be8b91004100b600b802d02764c84037402d804a01b400480b109260574016800d018e1a4a016ce391d26422c4af80a9003e0e5c88d8564803f00cc016801f127d009600480b102ba005c5ca80ef01361b3c046855f119e0092046c009016205745ca80ef1f52009c012400982ba04b40468e970012000c5ca4009825a023474b806d0012010c2498103072e02d2004c06d025a04840468e971d2609740a48aeb02ba1624385800927be3b6c0a4924f00560b4c16c91e0811b0294367812d00da0574046800300863ffc61b408d814a02063678e3480e3506481e85490a1a01c2025c12d00da48542d68b548013002402580a50d9a1b3c0a4806d02ba18e415980988013012c0a4812d007201b40ae801701024c8c997810923b2435c749809d0056124c24a808d00120bf204ec01720aa02740bf4081829200e400b80810ac210e400b8039009602943678dcd056209bc04cce3505fd020602580a50d9e38d4180404b825a3a5c036908b029205747dd8017007216245758e93014a097460c81032302257c04082f9059e09dc36781210e161e2c047804b054a157a040c00907d21254015404b81464cf477e403d81f2088201cc0ab02a6029201bcef302863be2015c423005500ce01b803301fe050c6054037981a3ccc0978f408067303c0998f34805f00dc0838105001a030402586c0803b38240a18e04801b007401b8107001a051c0678126805705a457a893f016e3a9200ec0cf006e041c00681470196076c019848d019a00bc01c801d05ea069c0bc817b02920b7434c8080803b00e40678033006e041c07d84f1001a051c06581db091a00bc2af86cf007a007413b8675251600ac0bc8149010100ae04c81a10101007600e8033019e00ac01785df091a0334057403d806e0bd401cc01d005600bc0678033006e041c07d84f10bbe00340a380cb03b6123406680ad007a157c9d98039015f05ec7bf4039a252032c01c8033019e123401b80fb001a00bc13b8675027a3b640bf8c4701120a446868c43136102b600e802b005e177c06780cb03b6033409480a50d323dfc068827702fe020201ec135006e041c00c801d005600bc067803301f6177c00680cb091a041400b80cd01ca44a4056870d0136030c0688f7f04d202241708303073e00f40a180f3023a2c02056c0cb005e039407d870b03fa022448a4037815a003406580370132061a01bc0dd015a033c0218101002e00cc00a9129091e0034065802f005605e4272853f00de00da056c0ad003a00cc01588e101a202cc161912907c502b6065800d030e00bc0bf8017019a10a4067803301ba123c05780ad122a008429a81db1daa0a444f040af8a7e051a056c0af019600340258187005e05fc067803301ba123c05680fd021e0bc40ad40fd89ca03f2056c0af015a13c20c3c083170902b6065903d02b2039405683da81fb032c0668429019e00cc06e848f011615740c5805e81bb033c019848d02f500b601680dd184a050c61940dd81fe04cc7b5401f8b6e002a006c10b020600cc067848d00a605ec021804b021203f4583801f01ea03740c382c30472003417b4187820604246c28f8f10d5007e0858033019e123400b80cb030e007c0a8825722fa2454010401f820604ec81780cb2296033c749825d010606c409d801f0b5e16b499d82911459061e01980cf091a040c085817b0086012c09d8187160e09540c6809b0d9a19ea0c6c2eb05be4a1c2af91190e19061e81780cb229605ec085810300a604240678f8f04e20bdc07680832476156c02f917d02a2061c0c5c5ad1669061e1f2829113b905ee06180571aa505be28d805d892a44746fe400d80ba003204cc0990019018e031800c80df01bc006412b825600320b6c8d900190596328800c82bf46b4006415da0de0032030c061001905469f5800c829b4f5400641499afa00320a3d12f001905067ce800c827f36e4006413d9852003209dd269001904e6329800c825b3f9400641299f8e0032090c70900190466380800c81eb1bfc00640ef8e220032076c6fd001903a637d800c81bb1be400640d18dd20032061c6e700190306387800c814b1c1c006409b8e0a0032041c3fd001901fe6998c2d1e8241246c74055801a030c00693cb011a19b47fc93df249e038406780df1832030476d8386809b03ac0054019801a01fc0068cf90dc63c6404d8f0b025e04445ff8f1d1e06)) (q (ReplayFast.packedGroup 6 0x2c5c0ac8123000d0056004801111ee003c01e80ef0182010ca0c903d0d020054272805902b216b44f4400f807a03bc060800d002209fc007804280a303c40798c22809f02c401f8032800318cc000404d833a0002025c2dd000101260d38000808b06a4000403f85ea000201ec0f5000100ee0768000807303a4000403785e20002018c2ef000100be1758000805b0694000402780b6005c0138001034a07945f940278ab6009c0718030804f00040068fdb004e010c07a81a50e1a07cc12e80d702a1009e0008fdb002e156c0d2810b09ca44342098031000e03d438681f3004e1042014c0291eb9001e1228183025e001a012c2df0001003602b800c803f030c89f400d8002020c061811901de0974006801f0abe02e40b6401f802e030c08c80ef04ba4c84006870b03e205540a28681024a255c3fd400d800202cc006401b804201dc05440198f32007a006c0c3023203bc09c801121163eec00c80030019006652c8a6f14a629944e1876b14ad003610780ef001601f413f800f001a006458089d3157a2c3c0b381151b1d00661b889ef00362b62008c0830001003e077825d24fe3f6c1c8400d9dd63b9c07f8bf4801302cc00040079ec23dc42ce8ddc8003000c000816502ba001c00c8d29002e01bca0c80d11a8a00bc161839b0a920f8c0708426800300040368b0d00022c040788009000e00640008b0100da4afc01f800a80130024077809b0d9e1b3400e8007003201b40ae922105410006211800700320044083806d02ba00047df8511017e1b3c3668f510ab900060038019002201b495f8009001e047476b8065001a00e400e804d00020b847374001967600043129237167100460038019001205740088ee1030e506407793268023003c47b8010803b03bc2f540118012001c00c806d257e04746b28078801f001c00c810d001e0bcc16c812d24da0574096800700320294367807100da4afc025400f800e0064086800902ba003c052812d0d9e506499c8071170a20d46b280931e4d003e1b680070032057416d8011281a13dc004800700320574a0c8b85106a359403692bf174600340438199000227a4109800f06a606fc12088468023001c00c806d257e002407785eb1dc203646b28087033200041e389cc801b003403686e302ba01b45af800b167e03ac0788f0c801b01b40ae8b5f01de026c3678007003201b495f812d001a002401c815d0aba157c2f58e1b08a204d40088ad300762b145f580f114a23c3407989cb1dc213ac04482ed05e60cec47f811c8023057400880f1167d0046077809b0d9e1574003801900da4afc0048e051e1a00440c081951f5a2fea008c0ef01361b3c0ae8017002227247ff804f14110046077809b0d9e157c09a855d08a200242f5800702ba3fec3dc87f713de01ec0398ee0801b05745874007800e1484004800d02be02c402a801d002227a41f68bba8023001c290801d002200242118d08803b00340588121000e004409580b10a4200240024011801a02c479180070a42003402a928502be02c40048e0d1776176c4f4400d800e1484004803900da057400b800d08a2051c72e801d0022050c07f85db1e222fec17982e11d8a00040338025023a45fc787820b005a42048878f12805b1a7404f81e2804b01345804011801201b40068e5d003a03dc003852102ba3c3403484fb008a3c8c179805105da0b847648e4d046a00041338b07011e06040b98011221e4f1477c8ed71d66082481b401181be147c840817f1e423be46b7857102e10036290800900da00347828e09029e3c348fc8f210bd2174c005400d8a42002403680bb02863c0424991f90bd20032003c06d0022059400380250176050c780800d09250096003806d00223c140a7802c800f05240368011006e0b84000806701a200940ba808505da0bcc0ae83c30012001c00e80f7007a13ec0a18ec91c9a0d1c448878f25a602842ef81bf1946082c27482a11e4100f607b806702ca0f0c7628e49068e22443c792d3193a13a478484f9037e082c1038f0f1ad624240cd8020806f00dc022800703663c32012c165002201b400b806f01aa11740124037806e02ec07f8bf8806f3c1408f8c00801b050c780851b1e0e173c0054009807a003400480b1006e04ec0b2870b1d2e097c0208fff19da012400c804505c2415442f404989d62afa022c1430266300201bc03d001a0024058806d210200dc266808680833a5c0a5825e806f0034840803d001202c403686e31fb6157c2b286cf017e026c12f870b099a2afc01b84eb003100f60228009016200f402080ff017601b4371800d09ee033c7808bfb072e3f6c17982e10302067c687855f1d8a000442f8d6b022603e41a3908103ba084c7794045801202c401e804101fe01b4371800d078642041078d6b17f60b8493d4041801202c403686e3001a057400c8fc10a1a012478785951e1100f600480b100da00b63718f0c805301042ce8dda801b003400480b100da05740148b951f82094c1278493005a01140978081007a05cc272809502b1020604080be808b0024058802d017e1b3c127825302ba3f0471a8f0f17f6046c780817309ca3c240ac859d253e370a01ec111025e2fe2016c24f04a60024058815d1f823c84786803d005a05cc0a6402d80d202c40368d6f042a15c459d81570059) (q (ReplayFast.packedGroup 5 0x157436b805f007e2424003893f01d616dc6198f57023e04dc7bd8be71ed5001e6848be7011500060038b350016051c00e8035001a008c0268001002a007e49f801100ae00dc0128ed515ea1334079806b00a2387c6c3886f1d2100560038b350016051c00680230002013400e8035000a046436780c3099a388402c8ed5035643b499d87e7196e075c6ee400d800e2cd40058147000a02c408c80610d9e01342ae84c300b2003a005c003001a001c59a80050dc6002c08c80610d9e009c2ae400b8016003400386e3099a2bd4107893f002a000401680271daa009401780ab01e6014403a933f1b0e3d3c72d8e91078e058408b81e8802b001c59a800b0bc2148400686e3099a24fc01085650abe1394022802901e6003e0088ed4801700340038b350dc6133457a820f000a179ca108015001600842b2917d019e003c008893f08463b54079805100fe0614064400b801a1b8c01f802700a5001e21180070006002c59b800d041e1b8c00f810b0bc200e401085650abe13940228047001e0f9401e40479e763d142ce8dd0808b086484b403d812e204482f803d025e3cdc6ba90111a2900f66088b9f20222e1a01cc00d0dc6009c01c400b8006108c01e800b003a008c01a80390002011c6098f47025e3ce2011c42300c2008c2b2403d828e002e59b80078006001c211800b00790106288816a807b001408c86cf0186157c37180408017108c01d800b0aba159436b8be70071002e01d800b084612d400888f7027e4f74148400b8846002c00e8035007a01140238023803a157c09880210982005c2288035000a004402b80ab02fa272427581f90045011e2608017084604d402680010756004401b802f008e0c0c27589550676270a022c06100833ce402680bc807b108c005801d006a00142b2855d0d9e046405880398002022a01ac005096a37f4031400b801a178410782910a1e0172003c423000e002c00fc00d000a179c0b7804f002b003400285e702de018405a8003004d002e0038423001a083c00580030dc60a440198d83001f01141cb400b801a15742b2805f0082242402e8290800f051c001800a800b000c07780c10022001493f800f014e001a007c011000a49fc32a4007800a0044025800911ee00f40778039018202d41cb80cd019e360c672801f005500160038009002223dc007803d01de1a0400a913900b200144f44015800e015423780c101de34a43408015007a00e46a98035162e180474c405581de03040698052800f002400a801111ee003c01e80ef007203040b182791aa6001c04580591da9001e06080ef1a521a04a0c903d04f200f423784e5006a) (ReplayFast.packedGroup 3 0x1200042e5800300223a5c74985ad0035000e00180010b96001400381190d9e030c2af86e3009a002c02180490062012c88d80cd019e360c36086990055002e00280070232030c37186cf0aba00042e584230082002c49f84cd01d63db2005c0c51e8d001e0038001001616b400085cb0846017c009803f00660104073400b800e002c0108013009a00fc00f400b807e000449f80eb0b6e172c48480071c52002c69a803b002e108c619818f1daa06b48fd914b1bc6037c0ea801902ee4cea005c001127e03ac026803f1b2a30cc0c4800e800f00ec00085cb0846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31527 : (runProg 6 (evenMask 217) (s31527,get4 s31527 0) p31527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h93 h96 h102 h106 h107 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31527 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z704 u110 110),(R Z4943 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1461,(R (R Z6844 u28 28) u108 108),Z1461,Z1461⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7444 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z166 u20 20),Z3984,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z859,(R Z5328 u93 93),Z859,Z859⟩,⟨Z1779,Z6965,Z1779,Z1779⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7596 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4346,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1022 84),(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1990 7),(R Z7114 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7741 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z546,(R (R Z4671 u63 63) u127 127),Z546,Z546⟩,⟨(R u84 Z1220 84),Z6735,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2251,(R Z7270 u52 52),Z2251,Z2251⟩,⟨Z3472,(R Z7846 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z742 71),(R Z4989 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1600 u93 93) u96 96),Z6864,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2613,(R Z7472 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4046 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z901 84),Z5392,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,(R Z6996 u28 28),Z1825,Z1825⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7628 u52 52) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5692 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2030,Z7151,Z2030,Z2030⟩,⟨Z3325,(R (R Z7763 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z580,(R (R Z4726 u63 63) u127 127),Z580,Z580⟩,⟨Z1288,Z6756,Z1288,Z1288⟩,⟨Z2336,Z7300,Z2336,Z2336⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z778,(R (R Z5046 u63 63) u127 127),Z778,Z778⟩,⟨(R u65 Z1689 65),Z6890,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z7513,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z4206,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z944 84),(R (R Z5453 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1856,(R Z7031 u108 108),Z1856,Z1856⟩,⟨(R Z2930 u118 118),Z7672,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4478 u107 107),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1128 u118 118),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u102 Z2072 102),(R Z7184 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3375,(R Z7787 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z626,Z4782,Z626,Z626⟩,⟨(R Z1340 u122 122),Z6786,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2449 u107 107),(R Z7353 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R Z809 u96 96),(R Z5278 u107 107),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u102 Z1744 102),Z6927,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2706,(R Z7561 u108 108),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z332 71),(R Z4278 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1006 84),(R (R (R (R Z5520 u63 63) u93 93) u96 96) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z7071,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z3032 57),(R Z7716 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z497,(R (R (R Z4619 u63 63) u107 107) u127 127),Z497,Z497⟩,⟨(R u71 Z1167 71),(R (R Z5868 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z7234 u108 108),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3425,(R Z7821 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1388,(R Z6816 u52 52),Z1388,Z1388⟩,⟨Z2489,Z7389,Z2489,Z2489⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z713 7),Z4949,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6848,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7449 u28 28) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u84 Z184 84),(R Z3999 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z881,(R Z5344 u96 96),Z881,Z881⟩,⟨Z1791,Z6973,Z1791,Z1791⟩,⟨(R Z2848 u53 53),Z7605,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4368 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1046 u53 53),(R (R (R Z5637 u63 63) u96 96) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1996 7),(R Z7124 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7748 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z551,Z4683,Z551,Z551⟩,⟨Z1235,Z6740,Z1235,Z1235⟩,⟨Z2261,Z7275,Z2261,Z2261⟩,⟨Z3491,(R (R Z7851 u52 52) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z749 71),(R (R Z5001 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6870 u108 108),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2634 u52 52),(R Z7483 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z270 u38 38),Z4062,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z905 84),(R (R Z5407 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,Z7002,Z1833,Z1833⟩,⟨Z2911,Z7634,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4434 u96 96) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1105,(R (R Z5701 u63 63) u127 127),Z1105,Z1105⟩,⟨(R Z2052 u38 38),Z7155,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3335,(R (R Z7768 u28 28) u52 52),Z3335,Z3335⟩⟩,⟨⟨Z589,(R (R Z4731 u63 63) u127 127),Z589,Z589⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6760 u108 108),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7325,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z783,Z5200,Z783,Z783⟩,⟨(R u65 Z1698 65),Z6895,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,(R Z7524 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z950 84),Z5485,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1865 u108 108),(R Z7036 u52 52),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7693 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z478,Z4490,Z478,Z478⟩,⟨(R u7 Z1137 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2081,Z7193,Z2081,Z2081⟩,⟨Z3382,(R Z7794 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4798 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1361,(R Z6791 u52 52),Z1361,Z1361⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7358 u28 28) u108 108),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),Z5287,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1752 106),Z6931,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2710 84),(R Z7576 u52 52),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z336 7),Z4286,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1010 84),(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1957 102),(R Z7078 u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3048 121),(R Z7727 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z512,Z4632,Z512,Z512⟩,⟨(R u71 Z1174 71),Z6715,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,(R Z7248 u28 28),Z2194,Z2194⟩,⟨Z3433,(R Z7825 u52 52),Z3433,Z3433⟩⟩,⟨⟨Z681,(R (R Z4888 u63 63) u127 127),Z681,Z681⟩,⟨Z1392,Z6830,Z1392,Z1392⟩,⟨(R (R Z2502 u108 108) u110 110),Z7404,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z720 7),(R Z4967 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1547 u93 93) u96 96),Z6853,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7456,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z194,Z4022,Z194,Z194⟩,⟨(R Z885 u20 20),(R Z5354 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1815 u107 107),Z6983,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2854 117),(R Z7614 u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z387,(R (R Z4386 u93 93) u107 107),Z387,Z387⟩,⟨(R u117 Z1062 117),(R (R (R Z5652 u63 63) u96 96) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2012 71),(R Z7132 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3302 126),(R (R Z7752 u28 28) u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z559,(R (R Z4689 u63 63) u127 127),Z559,Z559⟩,⟨(R u57 Z1248 57),Z6745,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u42 42),Z7284,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z761,(R (R (R Z5028 u63 63) u107 107) u127 127),Z761,Z761⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6876 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2642,(R Z7491 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u102 Z289 102),Z4092,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z915,(R (R Z5417 u63 63) u127 127),Z915,Z915⟩,⟨(R Z1842 u52 52),Z7016,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2921,(R Z7647 u28 28),Z2921,Z2921⟩⟩,⟨⟨(R u65 Z431 65),(R Z4448 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1113,(R Z5794 u107 107),Z1113,Z1113⟩,⟨(R u102 Z2057 102),Z7162,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3351,(R Z7774 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z596 u108 108),(R Z4742 u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1322,Z6771,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7336,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z795,Z5219,Z795,Z795⟩,⟨Z1712,Z6911,Z1712,Z1712⟩,⟨(R u84 Z2696 84),(R (R Z7529 u28 28) u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4251 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z998 84),(R (R Z5493 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1869 u108 108),Z7046,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2957 121),(R Z7701 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4508,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u7 Z1145 7),Z5840,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7200 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3388,(R Z7801 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),(R Z4836 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1372,Z6799,Z1372,Z1372⟩,⟨Z2461,(R Z7366 u108 108),Z2461,Z2461⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z843 65),(R (R Z5302 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1757 102),(R Z6942 u108 108),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u117 Z2757 117),(R Z7588 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4306,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1014 84),(R Z5572 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z7096,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7733 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4647 u63 63) u127 127),Z518,Z518⟩,⟨Z1197,Z6722,Z1197,Z1197⟩,⟨Z2207,(R Z7254 u28 28),Z2207,Z2207⟩,⟨Z3445,(R Z7830 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z689,(R (R Z4903 u63 63) u127 127),Z689,Z689⟩,⟨Z1424,(R Z6835 u108 108),Z1424,Z1424⟩,⟨Z2507,Z7416,Z2507,Z2507⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z733 71),(R Z4974 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,(R Z6859 u108 108),Z1556,Z1556⟩,⟨(R (R Z2607 u118 118) u122 122),Z7461,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4030,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z5362 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,(R Z6990 u52 52),Z1819,Z1819⟩,⟨(R Z2876 u127 127),(R Z7619 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4402 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1079,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z7143 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R (R Z7759 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z573,(R (R Z4706 u63 63) u127 127),Z573,Z573⟩,⟨(R u121 Z1271 121),Z6750,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2302 46),(R Z7289 u108 108),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z771,Z5036,Z771,Z771⟩,⟨(R u1 Z1668 1),(R Z6881 u52 52),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2647,Z7503,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4119 u63 63) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z940 u20 20),(R Z5431 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1848,(R Z7023 u108 108),Z1848,Z1848⟩,⟨(R Z2925 u118 118),Z7653,(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨Z446,(R Z4463 u96 96),Z446,Z446⟩,⟨(R Z1124 u118 118),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z2068 102),Z7173,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3357,(R Z7780 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z609,(R (R Z4750 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1336 u122 122),Z6782,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2423,Z7346,Z2423,Z2423⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z805 u96 96),(R (R (R Z5246 u63 63) u96 96) u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6920,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2700,Z7547,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z328 71),(R Z4262 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1002 84),(R (R Z5507 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1899 102),Z7052,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7712,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4602 u107 107),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z1158 71),(R (R Z5852 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z7217 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,(R (R Z7813 u52 52) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u46 Z656 46),Z4847,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1379,Z6809,Z1379,Z1379⟩,⟨(R u46 Z2469 46),Z7378,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3619⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3974,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z851 65),Z5319,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,(R Z6955 u108 108),Z1768,Z1768⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7592 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4311 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1018 84),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1981 7),Z7101,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3102,(R (R Z7737 u28 28) u108 108),Z3102,Z3102⟩⟩,⟨⟨(R Z541 u107 107),Z4661,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1207 u20 20),(R Z6727 u108 108),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2247,Z7262,Z2247,Z2247⟩,⟨Z3454,(R (R Z7838 u52 52) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4936 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1434 84),(R Z6840 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2535 121),Z7431,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z705,Z4944,Z705,Z705⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6845 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7445 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u84 Z179 84),Z3990,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z864,(R Z5332 u93 93),Z864,Z864⟩,⟨Z1787,Z6968,Z1787,Z1787⟩,⟨Z2825,Z7598,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),Z4362,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1023,(R Z5627 u96 96),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z7120,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u122 122),(R Z7743 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z547,(R (R Z4672 u63 63) u127 127),Z547,Z547⟩,⟨(R u84 Z1221 84),Z6737,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2252,Z7272,Z2252,Z2252⟩,⟨Z3475,Z7847,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z6865 u108 108),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2629,(R Z7475 u108 108),Z2629,Z2629⟩⟩,⟨⟨Z247,(R (R Z4047 u63 63) u127 127),Z247,Z247⟩,⟨(R u84 Z902 84),(R (R Z5396 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,(R (R Z6997 u28 28) u108 108),Z1827,Z1827⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7629 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5695,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2036,Z7152,Z2036,Z2036⟩,⟨Z3326,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z583,(R (R Z4727 u63 63) u127 127),Z583,Z583⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6757,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z7302,Z2339,Z2339⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z779,(R (R Z5050 u63 63) u127 127),Z779,Z779⟩,⟨(R u65 Z1692 65),Z6892,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z7515,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z315 7),(R Z4218 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z945 84),(R Z5474 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1857,(R (R Z7032 u52 52) u108 108),Z1857,Z1857⟩,⟨(R u57 Z2939 57),(R Z7688 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z472,Z4485,Z472,Z472⟩,⟨Z1129,Z5817,Z1129,Z1129⟩,⟨Z2073,Z7185,Z2073,Z2073⟩,⟨Z3376,Z7788,Z3376,Z3376⟩⟩,⟨⟨Z629,(R (R Z4783 u63 63) u127 127),Z629,Z629⟩,⟨Z1341,Z6787,Z1341,Z1341⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7355 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z810 u96 96),(R Z5283 u107 107),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6928 u108 108),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u84 Z2707 84),(R (R Z7562 u52 52) u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4279 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1007 84),(R Z5524 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1914 117),Z7073,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3033 57),(R Z7719 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,(R (R (R Z4620 u63 63) u107 107) u127 127),Z499,Z499⟩,⟨(R u71 Z1169 71),(R (R Z5872 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7241,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3427,Z7822,Z3427,Z3427⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4882 u63 63) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1389,Z6822,Z1389,Z1389⟩,⟨Z2490,(R Z7392 u108 108),Z2490,Z2490⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),(R (R Z4951 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),Z6849,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,(R Z7450 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u84 Z186 84),Z4002,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z882,(R Z5345 u96 96),Z882,Z882⟩,⟨Z1794,Z6979,Z1794,Z1794⟩,⟨(R Z2850 u63 63),(R Z7608 u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4372 u93 93) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5642 u63 63) u96 96) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1997 7),Z7127,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),(R Z7749 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z553,Z4684,Z553,Z553⟩,⟨(R u57 Z1239 57),Z6741,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2262,(R Z7276 u52 52),Z2262,Z2262⟩,⟨Z3498,(R Z7852 u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z751 71),(R Z5021 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6872 u52 52),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2635 u52 52),(R (R Z7484 u52 52) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4065 u93 93),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z906 84),Z5409,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,Z7003,Z1836,Z1836⟩,⟨Z2912,(R Z7641 u52 52),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z427 65),(R Z4443 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1107,(R (R Z5706 u63 63) u127 127),Z1107,Z1107⟩,⟨(R Z2053 u38 38),(R Z7156 u52 52),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3337,Z7769,Z3337,Z3337⟩⟩,⟨⟨Z593,(R (R Z4732 u63 63) u127 127),Z593,Z593⟩,⟨Z1315,Z6761,Z1315,Z1315⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7328 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z785,Z5201,Z785,Z785⟩,⟨(R u65 Z1700 65),(R Z6897 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2664,(R Z7526 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z320 71),Z4247,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z952 84),(R (R Z5487 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1866 u108 108),Z7038,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7694 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u106 Z479 106),Z4494,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u7 Z1139 7),(R (R Z5831 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z7195,Z2083,Z2083⟩,⟨Z3384,(R Z7796 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z647,Z4810,Z647,Z647⟩,⟨(R Z1363 u28 28),Z6794,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z7359 u28 28),Z2454,Z2454⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3923 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z823 1),(R (R Z5291 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1753 106),Z6937,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2711 84),(R Z7578 u28 28),(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u7 Z337 7),Z4288,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1011 84),(R Z5559 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z1963 102),(R Z7080 u52 52),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z3059 121),(R (R Z7728 u52 52) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,Z4642,Z514,Z514⟩,⟨(R u71 Z1175 71),Z6717,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z7250 u28 28),Z2196,Z2196⟩,⟨Z3437,(R Z7827 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z683,(R (R Z4893 u63 63) u127 127),Z683,Z683⟩,⟨Z1393,Z6831,Z1393,Z1393⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7407 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z722 7),(R (R Z4970 u93 93) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R Z6854 u52 52),Z1553,Z1553⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7457 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4024,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z887 u20 20),Z5355,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1816 u107 107),Z6985,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2855 117),Z7615,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4387 u93 93) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1070 u93 93),(R Z5672 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2013 71),(R (R Z7133 u28 28) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3304 126),(R Z7753 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z561,(R (R Z4690 u63 63) u127 127),Z561,Z561⟩,⟨(R u57 Z1253 57),(R Z6746 u52 52),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,(R Z7285 u52 52),Z2295,Z2295⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z764,Z5030,Z764,Z764⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6878 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2644,Z7494,Z2644,Z2644⟩⟩,⟨⟨Z290,Z4096,Z290,Z290⟩,⟨Z917,(R Z5419 u93 93),Z917,Z917⟩,⟨(R Z1844 u52 52),(R Z7018 u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2922,(R (R Z7648 u28 28) u108 108),Z2922,Z2922⟩⟩,⟨⟨Z436,(R Z4450 u96 96),Z436,Z436⟩,⟨Z1114,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1114,Z1114⟩,⟨(R u102 Z2058 102),(R Z7163 u108 108),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3352,Z7777,Z3352,Z3352⟩⟩,⟨⟨(R Z597 u108 108),Z4744,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1326,Z6772,Z1326,Z1326⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z7338,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z797,(R (R Z5221 u63 63) u127 127),Z797,Z797⟩,⟨Z1715,(R Z6913 u108 108),Z1715,Z1715⟩,⟨Z2697,Z7532,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4252 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z999 84),Z5496,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1870 u108 108),Z7047,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2961 121),(R Z7703 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z483,(R (R Z4510 u63 63) u127 127),Z483,Z483⟩,⟨(R u7 Z1146 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7208,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3390,(R Z7808 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z652,(R (R (R Z4837 u63 63) u96 96) u127 127),Z652,Z652⟩,⟨Z1375,(R Z6802 u108 108),Z1375,Z1375⟩,⟨Z2463,Z7367,Z2463,Z2463⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,⟨(R u65 Z845 65),(R (R Z5306 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1758 106),(R Z6949 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u117 Z2758 117),(R Z7589 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4307,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1015 84),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z7097 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7734 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4648 u63 63) u127 127),Z519,Z519⟩,⟨Z1202,Z6723,Z1202,Z1202⟩,⟨Z2210,(R (R Z7255 u28 28) u52 52),Z2210,Z2210⟩,⟨Z3446,Z7831,Z3446,Z3446⟩⟩,⟨⟨Z690,Z4921,Z690,Z690⟩,⟨(R u84 Z1428 84),Z6836,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2509 57),Z7418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z736 71),(R Z4976 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1559,Z6860,Z1559,Z1559⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7464 u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4038,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z894 84),(R Z5383 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1820,(R Z6992 u28 28),Z1820,Z1820⟩,⟨Z2878,(R Z7621 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z401 1),(R Z4412 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1082,Z5680,Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z7145,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z7760 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z574,(R (R Z4707 u63 63) u127 127),Z574,Z574⟩,⟨(R u121 Z1276 121),Z6753,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2304 46),(R Z7292 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z774,Z5037,Z774,Z774⟩,⟨(R u1 Z1672 1),Z6884,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z7505,Z2651,Z2651⟩⟩,⟨⟨Z294,Z4190,Z294,Z294⟩,⟨(R Z941 u20 20),(R Z5436 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1850,Z7024,Z1850,Z1850⟩,⟨(R Z2926 u118 118),Z7657,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨Z452,(R (R (R Z4466 u63 63) u96 96) u127 127),Z452,Z452⟩,⟨(R Z1125 u118 118),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u102 Z2069 102),(R Z7178 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3359,(R Z7783 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z620,Z4772,Z620,Z620⟩,⟨(R Z1337 u122 122),(R Z6783 u28 28),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2426 u63 63),(R Z7349 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z806,(R Z5249 u107 107),Z806,Z806⟩,⟨(R Z1736 u42 42),Z6923,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2701 84),(R Z7548 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4263 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1003 84),(R (R Z5508 u63 63) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z7057,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z3020 57),Z7713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,(R Z4610 u107 107),Z487,Z487⟩,⟨(R u71 Z1161 71),(R (R Z5861 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2171 106),Z7220,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3417,(R Z7814 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z657,(R (R Z4848 u63 63) u127 127),Z657,Z657⟩,⟨Z1384,Z6810,Z1384,Z1384⟩,⟨Z2472,(R Z7379 u108 108),Z2472,Z2472⟩,Z3620⟩⟩,⟨⟨⟨Z163,Z3976,Z163,Z163⟩,⟨(R u65 Z853 65),Z5320,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,(R Z6957 u52 52),Z1770,Z1770⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7593 u28 28) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4312 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1019 84),(R Z5592 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1984 7),(R Z7103 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3104,(R Z7738 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z543 u107 107),Z4666,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1209 84),Z6731,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2248,(R Z7263 u52 52),Z2248,Z2248⟩,⟨Z3469,(R Z7843 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z701 u110 110),Z4937,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 Z1435 84),(R Z6841 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7437,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z707 7),Z4945,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6846 u28 28) u52 52),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z7446 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u84 Z181 84),(R Z3995 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z869,(R Z5333 u93 93),Z869,Z869⟩,⟨Z1788,(R Z6969 u52 52),Z1788,Z1788⟩,⟨Z2831,(R Z7601 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4366 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1028,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1028,Z1028⟩,⟨(R u7 Z1993 7),Z7121,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7744 u28 28) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z548,Z4674,Z548,Z548⟩,⟨(R u84 Z1227 84),(R Z6738 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,Z7273,Z2259,Z2259⟩,⟨Z3488,(R (R Z7849 u52 52) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z746 71),(R Z4993 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z6866,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2632,(R Z7479 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z268,Z4058,Z268,Z268⟩,⟨(R u84 Z903 84),Z5398,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1829,(R Z6998 u28 28),Z1829,Z1829⟩,⟨Z2909,(R Z7630 u52 52),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5696,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2047,Z7153,Z2047,Z2047⟩,⟨Z3328,(R (R Z7765 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z584,(R (R Z4729 u63 63) u127 127),Z584,Z584⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6758,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7313,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z780,(R (R Z5055 u63 63) u127 127),Z780,Z780⟩,⟨(R u65 Z1694 65),Z6893,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R Z7518 u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z317 7),Z4226,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z947 84),(R Z5478 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1860,(R Z7034 u52 52),Z1860,Z1860⟩,⟨(R u57 Z2941 57),(R Z7690 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4486,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u7 Z1132 7),Z5821,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2075,Z7191,Z2075,Z2075⟩,⟨Z3378,(R Z7791 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z632,(R Z4790 u107 107),Z632,Z632⟩,⟨Z1355,Z6788,Z1355,Z1355⟩,⟨(R Z2451 u127 127),(R Z7356 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,(R (R (R Z5284 u63 63) u107 107) u127 127),Z811,Z811⟩,⟨(R u102 Z1750 102),Z6929,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u84 Z2708 84),(R Z7568 u28 28),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z334,Z4282,Z334,Z334⟩,⟨(R u84 Z1008 84),(R Z5526 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1951 102),Z7075,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3034 57),(R Z7723 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z500,Z4624,Z500,Z500⟩,⟨(R u71 Z1171 71),Z6713,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7244 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3428,(R Z7823 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z679,Z4884,Z679,Z679⟩,⟨Z1390,(R Z6825 u108 108),Z1390,Z1390⟩,⟨Z2500,(R (R Z7393 u52 52) u108 108),Z2500,Z2500⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z716 7),(R (R Z4965 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1545 126),Z6851,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2570,(R (R Z7451 u28 28) u52 52),Z2570,Z2570⟩⟩,⟨⟨(R u84 Z187 84),(R Z4014 u107 107),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z883,(R Z5347 u96 96),Z883,Z883⟩,⟨(R Z1813 u107 107),(R Z6980 u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7612,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4374 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u117 Z1053 117),(R (R (R Z5646 u63 63) u96 96) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),(R Z7128 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z7750 u28 28) u108 108),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z555,Z4686,Z555,Z555⟩,⟨(R u57 Z1242 57),Z6743,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u42 42),(R Z7279 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z754,(R Z5022 u107 107),Z754,Z754⟩,⟨Z1614,(R Z6874 u108 108),Z1614,Z1614⟩,⟨(R Z2637 u52 52),(R Z7486 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z287,Z4074,Z287,Z287⟩,⟨Z907,(R (R Z5411 u63 63) u127 127),Z907,Z907⟩,⟨(R Z1839 u52 52),(R Z7005 u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2913,(R Z7645 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z428 65),(R Z4446 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1108,(R (R Z5707 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z2054 u38 38),Z7157,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3339,Z7771,Z3339,Z3339⟩⟩,⟨⟨(R Z594 u108 108),Z4736,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1317,(R Z6762 u52 52),Z1317,Z1317⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7333 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z788,(R (R Z5207 u63 63) u127 127),Z788,Z788⟩,⟨(R u65 Z1701 65),Z6900,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,(R (R Z7527 u28 28) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4249 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z958,Z5491,Z958,Z958⟩,⟨Z1867,Z7040,Z1867,Z1867⟩,⟨(R u121 Z2955 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z480,Z4502,Z480,Z480⟩,⟨(R u7 Z1141 7),(R (R Z5836 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z7198 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,Z7798,Z3385,Z3385⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4812 u63 63) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1364 u28 28),Z6797,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2458 46),(R (R Z7360 u28 28) u52 52),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z825 1),Z5293,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6939,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u84 Z2712 84),Z7581,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4302,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1012 84),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z7081,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7729 u108 108),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z515,(R (R Z4645 u63 63) u127 127),Z515,Z515⟩,⟨Z1182,Z6719,Z1182,Z1182⟩,⟨Z2198,(R Z7252 u28 28),Z2198,Z2198⟩,⟨Z3441,(R (R Z7828 u52 52) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z684,(R (R Z4897 u63 63) u127 127),Z684,Z684⟩,⟨(R u84 Z1422 84),Z6832,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2504 u110 110),(R Z7409 u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z723 7),(R Z4971 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,Z6856,Z1554,Z1554⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7458,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4026,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z888 u20 20),Z5356,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1817 u107 107),(R Z6988 u108 108),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2863 117),(R Z7616 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4388 u93 93) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,(R Z5673 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z7138,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7754 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z564,Z4698,Z564,Z564⟩,⟨(R u121 Z1265 121),Z6748,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2297 46),(R Z7287 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z768,Z5034,Z768,Z768⟩,⟨(R u1 Z1663 1),(R (R Z6879 u52 52) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R Z7497 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u102 Z291 102),Z4104,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z928,(R Z5424 u93 93),Z928,Z928⟩,⟨Z1845,Z7019,Z1845,Z1845⟩,⟨Z2923,(R Z7649 u28 28),Z2923,Z2923⟩⟩,⟨⟨Z440,(R Z4458 u96 96),Z440,Z440⟩,⟨Z1116,(R Z5800 u107 107),Z1116,Z1116⟩,⟨(R u102 Z2059 102),(R Z7167 u108 108),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3353,(R Z7778 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z598 u108 108),Z4745,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1328,(R Z6775 u108 108),Z1328,Z1328⟩,⟨Z2401,(R Z7339 u108 108),Z2401,Z2401⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z799,(R Z5227 u93 93),Z799,Z799⟩,⟨Z1728,Z6917,Z1728,Z1728⟩,⟨Z2698,(R Z7535 u108 108),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z326 71),Z4255,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1000 84),(R (R Z5498 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7049 u108 108),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2962 121),Z7705,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4590 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u7 Z1148 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7211 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3412,(R Z7810 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z653,(R Z4840 u107 107),Z653,Z653⟩,⟨Z1376,(R Z6804 u52 52),Z1376,Z1376⟩,⟨(R u46 Z2465 46),Z7370,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3616⟩⟩,⟨⟨⟨Z156,Z3967,Z156,Z156⟩,⟨(R u65 Z847 65),(R (R Z5311 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6950,Z1765,Z1765⟩,⟨(R u117 Z2761 117),(R Z7590 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4309 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1016 84),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z7099,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7735 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4650,Z522,Z522⟩,⟨(R Z1203 u20 20),Z6724,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2212,Z7258,Z2212,Z2212⟩,⟨Z3447,(R Z7832 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z692,Z4929,Z692,Z692⟩,⟨(R u84 Z1429 84),(R Z6837 u52 52),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2515 57),(R Z7419 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z739 71),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1564,(R Z6861 u52 52),Z1564,Z1564⟩,⟨(R (R Z2611 u118 118) u122 122),Z7469,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4039,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z895,(R (R (R Z5389 u63 63) u107 107) u127 127),Z895,Z895⟩,⟨Z1822,(R Z6994 u28 28),Z1822,Z1822⟩,⟨Z2888,(R Z7623 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z402 1),(R Z4414 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1088,(R (R Z5686 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z7146,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,(R (R Z7761 u28 28) u52 52),Z3321,Z3321⟩⟩,⟨⟨Z575,Z4722,Z575,Z575⟩,⟨(R u121 Z1277 121),(R Z6754 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z7294,Z2310,Z2310⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z775,Z5040,Z775,Z775⟩,⟨(R u1 Z1674 1),Z6886,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2652,(R Z7510 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z4191,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z942 u20 20),(R (R (R Z5442 u63 63) u96 96) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1851,(R Z7027 u108 108),Z1851,Z1851⟩,⟨(R Z2927 u118 118),(R Z7658 u52 52),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4467 u63 63) u96 96) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1126 u118 118),(R Z5814 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u102 Z2070 102),Z7179,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3372,Z7784,Z3372,Z3372⟩⟩,⟨⟨Z621,(R Z4775 u107 107),Z621,Z621⟩,⟨(R Z1338 u122 122),Z6784,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2431,Z7350,Z2431,Z2431⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z807 u96 96),Z5252,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u106 Z1740 106),Z6925,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u84 Z2702 84),(R Z7550 u52 52),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z330 71),Z4266,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1004 84),(R (R Z5509 u93 93) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1902 102),Z7059,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3021 57),(R Z7714 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4614 u107 107),Z493,Z493⟩,⟨(R u71 Z1163 71),(R (R Z5862 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z7223 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3422,(R Z7819 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z663,(R Z4869 u107 107),Z663,Z663⟩,⟨Z1386,Z6811,Z1386,Z1386⟩,⟨(R Z2479 u64 64),(R Z7381 u52 52),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3982,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z854 65),Z5324,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z6961 u28 28),Z1771,Z1771⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7594 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4322,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1020 84),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1986 7),Z7106,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3106,(R (R Z7739 u28 28) u52 52),Z3106,Z3106⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4669 u63 63) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1212,Z6733,Z1212,Z1212⟩,⟨Z2249,Z7265,Z2249,Z2249⟩,⟨Z3470,(R (R Z7844 u52 52) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z702 u110 110),(R Z4938 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1440 84),(R Z6842 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2541 121),(R Z7440 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z710 7),Z4947,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6847 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7448 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u84 Z183 84),(R Z3996 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z873,(R (R (R Z5339 u63 63) u93 93) u127 127),Z873,Z873⟩,⟨Z1790,(R Z6972 u28 28),Z1790,Z1790⟩,⟨Z2832,(R Z7603 u52 52),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4367 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1044,(R Z5636 u96 96),Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z7122,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7745 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z550,Z4682,Z550,Z550⟩,⟨(R Z1232 u96 96),Z6739,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2260,(R Z7274 u108 108),Z2260,Z2260⟩,⟨Z3489,(R Z7850 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),Z4995,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z6867 u52 52),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2633,(R Z7481 u52 52),Z2633,Z2633⟩⟩,⟨⟨(R Z269 u38 38),Z4060,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z904 84),(R (R Z5402 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,(R (R Z6999 u28 28) u52 52),Z1831,Z1831⟩,⟨Z2910,(R Z7633 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z422 65),(R Z4422 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1104,(R (R Z5697 u63 63) u127 127),Z1104,Z1104⟩,⟨Z2049,(R Z7154 u108 108),Z2049,Z2049⟩,⟨Z3333,(R (R Z7766 u28 28) u52 52),Z3333,Z3333⟩⟩,⟨⟨Z586,(R (R Z4730 u63 63) u127 127),Z586,Z586⟩,⟨(R (R Z1312 u28 28) u58 58),Z6759,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7322 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z782,(R (R Z5056 u63 63) u127 127),Z782,Z782⟩,⟨(R u65 Z1695 65),Z6894,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2662,(R Z7520 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z318 71),Z4232,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1863,Z7035,Z1863,Z1863⟩,⟨(R u57 Z2946 57),(R Z7692 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4487,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u7 Z1135 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R Z7192 u28 28),Z2076,Z2076⟩,⟨Z3380,(R (R Z7792 u52 52) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z638,Z4792,Z638,Z638⟩,⟨Z1358,(R Z6789 u108 108),Z1358,Z1358⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7357 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z5285,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1751 102),(R Z6930 u52 52),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2709,Z7571,Z2709,Z2709⟩⟩,⟨⟨(R u7 Z335 7),Z4284,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1009 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1954 102),Z7076,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z3046 121),(R Z7725 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,Z4630,Z503,Z503⟩,⟨(R u71 Z1172 71),Z6714,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2190,(R Z7246 u52 52),Z2190,Z2190⟩,⟨Z3430,Z7824,Z3430,Z3430⟩⟩,⟨⟨Z680,Z4887,Z680,Z680⟩,⟨Z1391,(R Z6829 u28 28),Z1391,Z1391⟩,⟨(R (R Z2501 u108 108) u110 110),Z7396,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z719 7),(R (R Z4966 u93 93) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1546 126),(R Z6852 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7454,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z189,Z4020,Z189,Z189⟩,⟨Z884,(R (R (R Z5351 u63 63) u96 96) u127 127),Z884,Z884⟩,⟨Z1814,(R Z6982 u28 28),Z1814,Z1814⟩,⟨(R u117 Z2852 117),Z7613,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z386,(R Z4375 u93 93),Z386,Z386⟩,⟨(R u117 Z1056 117),(R (R (R Z5651 u63 63) u96 96) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2010 71),(R Z7130 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3301 126),(R Z7751 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z557,Z4687,Z557,Z557⟩,⟨(R u57 Z1245 57),(R Z6744 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2265 u42 42),(R Z7283 u108 108),(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,(R Z5027 u107 107),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6875,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2640,(R Z7488 u52 52),Z2640,Z2640⟩⟩,⟨⟨(R u102 Z288 102),(R Z4086 u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z909,(R (R Z5416 u63 63) u127 127),Z909,Z909⟩,⟨(R Z1841 u52 52),(R Z7007 u52 52),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2914,(R Z7646 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z430 65),(R Z4447 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1110,(R Z5789 u107 107),Z1110,Z1110⟩,⟨Z2055,(R Z7159 u108 108),Z2055,Z2055⟩,⟨Z3341,(R Z7772 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z595 u108 108),Z4739,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1320,(R Z6769 u28 28),Z1320,Z1320⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7334,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z791,Z5215,Z791,Z791⟩,⟨Z1706,Z6910,Z1706,Z1706⟩,⟨Z2694,(R Z7528 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4250 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z969,Z5492,Z969,Z969⟩,⟨(R Z1868 u108 108),Z7044,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2956 121),Z7698,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u106 Z481 106),Z4506,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u7 Z1143 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),Z7199,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3386,(R Z7799 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4825 u63 63) u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1369,Z6798,Z1369,Z1369⟩,⟨Z2459,Z7364,Z2459,Z2459⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z840 65),(R (R Z5297 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6940,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2713,(R Z7584 u108 108),Z2713,Z2713⟩⟩,⟨⟨(R u7 Z339 7),Z4303,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1013 84),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7088,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z3071,(R Z7730 u52 52),Z3071,Z3071⟩⟩,⟨⟨Z517,(R (R Z4646 u63 63) u127 127),Z517,Z517⟩,⟨Z1191,(R Z6721 u28 28),Z1191,Z1191⟩,⟨Z2204,(R (R Z7253 u28 28) u108 108),Z2204,Z2204⟩,⟨Z3443,(R Z7829 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z686,(R (R Z4902 u63 63) u127 127),Z686,Z686⟩,⟨Z1423,Z6834,Z1423,Z1423⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7413 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z725 7),(R Z4972 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1555,Z6858,Z1555,Z1555⟩,⟨Z2602,(R Z7459 u52 52),Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4027,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z891 84),Z5357,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1818,Z6989,Z1818,Z1818⟩,⟨(R u117 Z2864 117),Z7617,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4394 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1077,(R Z5678 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z7141 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,(R (R Z7755 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z569 u28 28),Z4702,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1270 121),Z6749,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2299 46),(R (R Z7288 u52 52) u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z770,(R (R Z5035 u63 63) u127 127),Z770,Z770⟩,⟨(R u1 Z1666 1),(R Z6880 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R Z7502 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u102 Z292 102),Z4114,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z938 u20 20),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1847,(R Z7020 u52 52),Z1847,Z1847⟩,⟨Z2924,(R (R Z7650 u28 28) u52 52),Z2924,Z2924⟩⟩,⟨⟨Z443,(R Z4462 u96 96),Z443,Z443⟩,⟨Z1119,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1119,Z1119⟩,⟨(R u102 Z2067 102),(R (R Z7168 u52 52) u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3355,Z7779,Z3355,Z3355⟩⟩,⟨⟨Z599,Z4746,Z599,Z599⟩,⟨Z1331,(R Z6777 u52 52),Z1331,Z1331⟩,⟨Z2402,Z7340,Z2402,Z2402⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z802,(R (R (R Z5234 u63 63) u93 93) u127 127),Z802,Z802⟩,⟨(R (R Z1733 u38 38) u42 42),Z6919,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u84 Z2699 84),(R Z7537 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4259 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1001 84),(R (R Z5502 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1897 u53 53),(R Z7051 u52 52),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2963 121),(R Z7708 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4594 u107 107),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u7 Z1149 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z7213 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,(R Z7812 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z654,Z4842,Z654,Z654⟩,⟨Z1377,(R Z6808 u28 28),Z1377,Z1377⟩,⟨(R u46 Z2467 46),Z7377,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3617⟩⟩,⟨⟨⟨Z159,(R (R Z3971 u63 63) u127 127),Z159,Z159⟩,⟨(R u65 Z849 65),(R (R Z5312 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,Z6952,Z1767,Z1767⟩,⟨(R u117 Z2764 117),(R Z7591 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4310 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1017 84),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,Z7100,Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7736 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z540,Z4654,Z540,Z540⟩,⟨(R Z1205 u20 20),Z6725,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2213,(R Z7261 u108 108),Z2213,Z2213⟩,⟨Z3452,(R Z7837 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z695,Z4930,Z695,Z695⟩,⟨Z1430,(R Z6839 u28 28),Z1430,Z1430⟩,⟨(R u57 Z2516 57),(R Z7430 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z740 71),(R Z4986 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1579 u63 63),Z6863,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7470 u108 108),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4042,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z897,Z5390,Z897,Z897⟩,⟨Z1823,(R Z6995 u28 28),Z1823,Z1823⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7627 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4415 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5691,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z7148 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R Z7762 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z577,Z4723,Z577,Z577⟩,⟨(R Z1282 u93 93),Z6755,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2334,Z7298,Z2334,Z2334⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z777,(R (R Z5041 u63 63) u127 127),Z777,Z777⟩,⟨(R u1 Z1675 1),Z6888,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2656,(R Z7512 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),Z4194,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z943,Z5448,Z943,Z943⟩,⟨Z1854,Z7028,Z1854,Z1854⟩,⟨(R Z2928 u118 118),(R Z7671 u52 52),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R Z465 u42 42),(R (R (R Z4468 u63 63) u96 96) u127 127),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1127 u118 118),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z2071 102),Z7181,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3373,(R Z7785 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z625,Z4777,Z625,Z625⟩,⟨(R Z1339 u122 122),Z6785,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7351 u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3572⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨(R Z808 u96 96),(R (R Z5257 u63 63) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6926,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u84 Z2705 84),(R Z7557 u108 108),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4267,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1005 84),(R (R Z5513 u93 93) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7061,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z3022 57),Z7715,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z496,(R (R (R Z4618 u63 63) u107 107) u127 127),Z496,Z496⟩,⟨(R u71 Z1165 71),(R (R Z5867 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z7225 u52 52),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3424,Z7820,Z3424,Z3424⟩⟩,⟨⟨(R u46 Z665 46),(R Z4874 u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1387,(R Z6814 u108 108),Z1387,Z1387⟩,⟨Z2488,(R Z7388 u108 108),Z2488,Z2488⟩,Z3633⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3983,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u65 Z856 65),(R (R Z5326 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z6964,Z1773,Z1773⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7595 u28 28) u52 52),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4338,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1021 84),(R (R Z5623 u96 96) u107 107),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1987 7),Z7110,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3115,(R Z7740 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4670 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1215 84),Z6734,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2250,(R Z7268 u108 108),Z2250,Z2250⟩,⟨Z3471,(R Z7845 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z703 u110 110),Z4940,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1443 u96 96),(R Z6843 u28 28),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u121 Z2542 121),(R Z7442 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31527 ok31527)
