import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s42954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 1071961172301643838) (lf 57349)) (node (lf 123705863954585) (lf 1080963978207559734) (lf 123705863954585) (lf 123705863954585)) (node (lf 1679437) (lf 1117015861346893920) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 134702925938750) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 221195) (lf 16644104312) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 125356540198966) (lf 11879620745) (lf 11879620745)) (node (lf 14430150867) (lf 138001058463756) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 8191102041038283653128) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 7822239225953552613400) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 14362165334) (lf 3691405347) (lf 3691405347)) (node (lf 15101305051) (lf 138001058578458) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 8191291199919214952470) (lf 3260685) (lf 3260685))) (node (node (lf 101715631349909) (lf 125356406571108) (lf 101715631349909) (lf 101715631349909)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 1103492970520854566) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260743) (lf 855775194571587622) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597573) (lf 3473791) (lf 1071971067906162768) (lf 1597573)) (node (lf 11476983971) (lf 1026932877306921036) (lf 11476983971) (lf 11476983971)) (node (lf 8117504253868195217548) (lf 1117019159881777254) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 134705073340486) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647185) (lf 1117010364392734806) (lf 647185) (lf 647185)) (node (lf 11544125602) (lf 8855392018564662329398) (lf 11544125602) (lf 11544125602)) (node (lf 1531270608053633044) (lf 1103472078591655956) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140754200461496) (lf 855760900920426508) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12147925125) (lf 7822338305145354944536) (lf 12147925125) (lf 12147925125)) (node (lf 30239992635415) (lf 15301689444) (lf 30239992635415) (lf 30239992635415)) (node (lf 105784551419033653416149022) (lf 134702523744288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 792721501253402656) (lf 3227927) (lf 3227927))) (node (node (lf 14698143899) (lf 1409130) (lf 14698143899) (lf 14698143899)) (node (lf 11953940565910645915652) (lf 8486484176279750525014) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808136231) (lf 1130514568553513002) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 855777394668585002) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 83571944275992) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 1026938374865059926) (lf 12148121765) (lf 12148121765)) (node (lf 14966989007) (lf 1130494775062216712) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 134704133898320) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 1080990363466727526) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1026920777712959542) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631447) (lf 137998642249748) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884026638398) (lf 81370840498196) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615985504407) (lf 8412679151501408124952) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 8265105227498765598796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1004422578034032798) (lf 1103473179177041956) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195173) (lf 909815091565248544) (lf 3195173) (lf 3195173))) (node (node (lf 120957017686156) (lf 117659287765078) (lf 120957017686156) (lf 120957017686156)) (node (lf 12027736546106338197510) (lf 1035945569153761366) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801067) (lf 134701986283568) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211615) (lf 114361557975110) (lf 3211615) (lf 3211615)))) (node (node (node (lf 319495) (lf 117659824873558) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1035953270701211748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174948559) (lf 1103503963624030216) (lf 16174948559) (lf 16174948559)) (node (lf 2040053) (lf 7010429355525432049672) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1116987275789402136) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 13691076684) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 134700241305622) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326211) (lf 101165136658454) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 8855464059666025971736) (lf 18143619768329) (lf 18143619768329)) (node (lf 8523341879) (lf 1080976069211586636) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714698912) (lf 1130525563267301412) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359031) (lf 8781505953182282924068) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 1080990365949755494) (lf 10671579287) (lf 10671579287)) (node (lf 58829174300739) (lf 8855473103149164445786) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129856897071) (lf 16443179096) (lf 62129856897071) (lf 62129856897071)) (node (lf 3457383) (lf 8781532989073698357310) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548869) (lf 3424633) (lf 111057654333510) (lf 548869)) (node (lf 123705863905425) (lf 14362771542) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 1035953267077333092) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 138001863196740) (lf 1974385) (lf 1974385))) (node (node (lf 1206973497100812292) (lf 1008922873824018516) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101166882275492) (lf 136351656640566) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698602707) (lf 137998105100300) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 936849886690279432) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 819738702179123224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 125358956118106) (lf 12148170899) (lf 12148170899)) (node (lf 15101305037) (lf 1130514567479771162) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 82470352125974) (lf 3211535) (lf 3211535))) (node (node (lf 720660063086346376) (lf 12081004670) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 1035944469642133588) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 134701315194918) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 909818389160575014) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 136348502523915) (lf 130849266532440) (lf 1335443)) (node (lf 15235113123) (lf 112162266660940) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 1103458883646619656) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 134706147213382) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385055) (lf 1117012563415990362) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 8412679167994082541622) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 1103478675661520916) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056413) (lf 675621313871790100) (lf 2056413) (lf 2056413))) (node (node (lf 7822230218758660702340) (lf 8486421091800106762264) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 15435907174) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195735) (lf 1130511269347491872) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408153) (lf 101165807747104) (lf 3408153) (lf 3408153))) (node (node (lf 10805797005) (lf 112161729790028) (lf 10805797005) (lf 10805797005)) (node (lf 117111747289283) (lf 981902374967394390) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 134701583761450) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424599) (lf 8191210149419573297200) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074084997) (lf 12081004679) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 117659824799830) (lf 15369412773) (lf 15369412773)) (node (lf 16040845519) (lf 134702523547656) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 138003608223832) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 1117024658043895920) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1035927978309894198) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553951382) (lf 1103469879702585366) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248952545) (lf 8191075027137100775446) (lf 17248952545) (lf 17248952545))) (node (node (lf 118208171532435) (lf 9150548914451132366872) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 1008918475173527628) (lf 12416639157) (lf 12416639157)) (node (lf 53332689952801) (lf 1130500274499485732) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 87967910264864) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 1026940573351444570) (lf 4228128799) (lf 4228128799)) (node (lf 14027366537) (lf 1117010363385987158) (lf 14027366537) (lf 14027366537)) (node (lf 1630361895557480490) (lf 134701986414640) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3318163) (lf 130854232637510) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 136351522545784) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 1080990366486626406) (lf 12282355879) (lf 12282355879)) (node (lf 14027432081) (lf 1103512759717183496) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 7010438362724686807048) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 918833290231250968) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (node (lf 12691900403601495457816) (lf 134700241453078) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3514795) (lf 999900282413105174) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233365) (lf 8855473066865280729112) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819284142) (lf 8486466160781729382484) (lf 12819284142) (lf 12819284142)) (node (lf 1153045214430625952) (lf 1130534359360454692) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3277119) (lf 855785095410728998) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 11543756906) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 119855224012890) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 16845832296) (lf 61030076833839) (lf 61030076833839)) (node (lf 3441003) (lf 104460584534078) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548875) (lf 3539321) (lf 6980042822) (lf 548875)) (node (lf 2885984291) (lf 15436513382) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082829) (lf 9150666049822886068324) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 134703328591940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11611021453) (lf 1117009264881107028) (lf 11611021453) (lf 11611021453)) (node (lf 101166882259080) (lf 8486421108292781178934) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698569875) (lf 1130525561656688652) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 855758702970912776) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10268876947) (lf 117657945423896) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740197) (lf 136354072559706) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810637) (lf 137999044902938) (lf 1810637) (lf 1810637)) (node (lf 3326223) (lf 936849887898239002) (lf 3326223) (lf 3326223))) (node (node (lf 828750302635262088) (lf 1116992774689718326) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1017928978064244931) (lf 1080980466318524500) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9003074083391570215076) (lf 137999850209318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 8781559997477323096102) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 10201653272) (lf 872488965) (lf 872488965)) (node (lf 160535408844834) (lf 1026937275353432148) (lf 160535408844834) (lf 160535408844834)) (node (lf 7449747535) (lf 1103464381204840456) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011597390000) (lf 138002265997386) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1187975) (lf 1080987064931844192) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 963870384271835190) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653250196) (lf 1130507970007253012) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007277) (lf 828753600833699860) (lf 2007277) (lf 2007277))) (node (node (lf 84022336846697872777953286) (lf 8412670144302153367576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 16107044970) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025162911) (lf 1130514567882424352) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244315) (lf 1071957877122252832) (lf 3244315) (lf 3244315))) (node (node (lf 10805747853) (lf 116559776137300) (lf 10805747853) (lf 10805747853)) (node (lf 13758931077) (lf 8855446079352376918102) (lf 13758931077) (lf 13758931077)) (node (lf 135255434215590) (lf 138001058758704) (lf 135255434215590) (lf 135255434215590)) (node (lf 3277145) (lf 1071953475720118320) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 123156846141536) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 1080983769416859738) (lf 125905692565637) (lf 125905692565637)) (node (lf 12396716473473078771788) (lf 1103489669972656136) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2023603) (lf 134705073422430) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 11543969816) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 9150666024534118629430) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 1130496975025029142) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 738672809240461334) (lf 3195139) (lf 3195139))) (node (node (lf 7895918115861830975622) (lf 8412724187497681911832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614297241) (lf 1026932873683042380) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401054597152) (lf 1130507971080994852) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 119858311184474) (lf 6375596059) (lf 6375596059)) (node (lf 1605768) (lf 1117010363788755030) (lf 1605768) (lf 1605768)) (node (lf 15906676941) (lf 138001461477438) (lf 15906676941) (lf 15906676941)) (node (lf 3440993) (lf 114361558171728) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188959098322862084) (lf 1008906381149601846) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 1117024661063794800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206673) (lf 1130491476795719692) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 828750301493461000) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1008905282778824728) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 14227947604) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275530) (lf 137998776467478) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 855766398478565398) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421438472) (lf 9150666008041444212760) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015575691422) (lf 963886876946251860) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 134702523793446) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567))) (node (node (lf 2214846489) (lf 12215287862) (lf 2214846489) (lf 2214846489)) (node (lf 120410282221763) (lf 1026943867457142880) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291503) (lf 134702925660222) (lf 69826438291503) (lf 69826438291503)) (node (lf 3285391) (lf 936853182003937342) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 8191291228506517274698) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1474686) (lf 11208532131) (lf 11208532131)) (node (lf 114912724033677) (lf 1117019159479009382) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792259289136) (lf 138002265882694) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 139275) (lf 1008923970718318603) (lf 139275) (lf 139275)) (node (lf 1342130966160039946) (lf 8265096208204882935862) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 48933972254741) (lf 1103464382010146836) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200477940) (lf 828753600296828940) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10268876933) (lf 10201415704) (lf 10268876933) (lf 10268876933)) (node (lf 1098979476296319124) (lf 15033253984) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701911) (lf 1130494776672829472) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 828753601639006240) (lf 3277077) (lf 3277077))) (node (node (lf 1270064574955216906) (lf 14631141466) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 55531042086981) (lf 1080980467258097748) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 138001058709546) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 999890383721447462) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 981868290710913048) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 1117009267901005908) (lf 15369281699) (lf 15369281699)) (node (lf 6375989319) (lf 1130491476527284232) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 1103512764146368586) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 1080989263955099748) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 8486511180285328752694) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 1130514567077117972) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 101165002588180) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 9150539907251877609496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 16107159664) (lf 135802505322647) (lf 135802505322647)) (node (lf 8265145767599913156766) (lf 1130525562998865952) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211553) (lf 8191210140623480274976) (lf 3211553) (lf 3211553))) (node (node (lf 87971266199692) (lf 981902378054402134) (lf 87971266199692) (lf 87971266199692)) (node (lf 125908377247941) (lf 1026938369899003990) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 138000521019440) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 104465953390654) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7231862348606289805445) (lf 1474571) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 1035951071677956192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716473473078771728) (lf 1130514566271811592) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859795) (lf 138004682096744) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1008900884732313624) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 119860458373196) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348761) (lf 138001058545686) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 8191102048734865047574) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 9150593950447406153752) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1035940072937799756) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 1103492970386636836) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309867) (lf 101166076330020) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 1035953270164340836) (lf 10805829787) (lf 10805829787)) (node (lf 50033081294923) (lf 9150593986731289870426) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 134703731900490) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 130854232637528) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10268844169) (lf 14362402902) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 116560447045686) (lf 12416589991) (lf 12416589991)) (node (lf 5839167571) (lf 1130496974353940492) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 720650714149552136) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 1116991673835913240) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 119861129461846) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675210) (lf 1130494776270176282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 82469278236694) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929289) (lf 116560313548884) (lf 88520954929289) (lf 88520954929289)) (node (lf 401441) (lf 1008922871877861460) (lf 401441) (lf 401441)) (node (lf 15504007363) (lf 1103489671985922086) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 1071957877524906022) (lf 3342661) (lf 3342661))) (node (node (lf 6509830169) (lf 981884786405228598) (lf 6509830169) (lf 6509830169)) (node (lf 113263389532354) (lf 1035951068054077536) (lf 113263389532354) (lf 113263389532354)) (node (lf 132507192058063) (lf 134702925807678) (lf 132507192058063) (lf 132507192058063)) (node (lf 3441009) (lf 999903577189843006) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 107759119564868) (lf 90117)) (node (lf 10805780625) (lf 100067638755382) (lf 10805780625) (lf 10805780625)) (node (lf 44535388921925) (lf 1035953265735155812) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436039342) (lf 138001460822078) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 352267) (lf 1106046) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 126456051843126) (lf 12416491657) (lf 12416491657)) (node (lf 14698586323) (lf 1130507969470382092) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 7010555456314998652936) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 7896026202248525037592) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 131955757547606) (lf 3691405331) (lf 3691405331)) (node (lf 14832853205) (lf 1130507970409906202) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 936831192845123606) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 126455918198886) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033746499) (lf 1026937270387376212) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1130514568285077542) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 8191210143922015158310) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 3506559) (lf 999913473465630800) (lf 1204359)) (node (lf 12013854883) (lf 1035940076561678412) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132620) (lf 1117024657037197418) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057660081) (lf 138003608223814) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 385035) (lf 117656804900950) (lf 385035) (lf 385035)) (node (lf 11678343330) (lf 9150539923744552026166) (lf 11678343330) (lf 11678343330)) (node (lf 1531272257522401300) (lf 1103473178103300116) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056411) (lf 5903633724897170210836) (lf 2056411) (lf 2056411))) (node (node (lf 14295408773) (lf 7896125281440327368728) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 131956697071716) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424664121374) (lf 138001058627616) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 792721502327144480) (lf 3277079) (lf 3277079))) (node (node (lf 14698111123) (lf 16107536496) (lf 14698111123) (lf 14698111123)) (node (lf 13758931139) (lf 981902373625217110) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 1130517867088445482) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 936849889374634032) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 1080947482513244184) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 1035945574119817302) (lf 11611185285) (lf 11611185285)) (node (lf 16040730831) (lf 1130496974085505032) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 138002668781648) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 1117019160485757030) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 8855464076158700388406) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068439) (lf 1103512760522489876) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884494345342271550) (lf 828750302432985110) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 118208171548823) (lf 8486466127796380549144) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 8486466156383682871372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 936836690403262496) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 1117010366875762774) (lf 1302559) (lf 1302559)) (node (lf 12027736550504384708614) (lf 9150621006130030886998) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076604459) (lf 138000521166896) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244383) (lf 12348751942) (lf 3244383) (lf 3244383)))) (node (node (node (lf 581639) (lf 117659824472075) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 1080989266974998628) (lf 11745419427) (lf 11745419427)) (node (lf 132506252353743) (lf 1130525561388253192) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007269) (lf 666607517547266056) (lf 2007269) (lf 2007269))) (node (node (lf 14026940557) (lf 94568201568280) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 131955086458956) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 137998776188950) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 909828289865531414) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233367) (lf 9150611964845915668504) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216672815) (lf 1117004866230616140) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564941984) (lf 134701181108260) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424567) (lf 90166933520420) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 1117019162968784998) (lf 12819095707) (lf 12819095707)) (node (lf 58829979639883) (lf 1035947769519194202) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574799) (lf 134705074077790) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309929) (lf 936853181466984510) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 1071967769371164742) (lf 155655)) (node (lf 1008894837821472912) (lf 14631207002) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1495239061920104516) (lf 1080989262411546724) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913489) (lf 1130517868833275972) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797105876965343236) (lf 1026937272333533268) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96768164659336) (lf 12214845494) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430134467) (lf 1103492968776024076) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 101164197281800) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220629) (lf 9150404799263056248856) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (node (lf 1843421) (lf 1130517866014703642) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 1071939182068957206) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635278484) (lf 12215222326) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235326147) (lf 8855473099850629562452) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 137999850078246) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244363) (lf 91265371258918) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 94568201642008) (lf 1071978764487688286) (lf 1597587)) (node (lf 8338730055520019054755) (lf 963886880570130516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 1130480481410842632) (lf 5436465227) (lf 5436465227)) (node (lf 1085498367919390896) (lf 138004682096710) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 647199) (lf 119855828156506) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 8486466144289054965814) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269653364884) (lf 1130500273425743892) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105589) (lf 8191029990041315360788) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 9150503878454858579992) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 131956831289446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195727) (lf 134700912394272) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490073) (lf 936849888300892192) (lf 3490073) (lf 3490073))) (node (node (lf 10403094669) (lf 963886880033259604) (lf 10403094669) (lf 10403094669)) (node (lf 125908377182403) (lf 8412724221582542372950) (lf 125908377182403) (lf 125908377182403)) (node (lf 135255904018658) (lf 138000118644778) (lf 135255904018658) (lf 135255904018658)) (node (lf 3490135) (lf 8781505959779352690736) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 1409031) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 1008926175378800730) (lf 15369281669) (lf 15369281669)) (node (lf 1071978771065200842) (lf 138001058430984) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056439) (lf 16442523736) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 136348502573176) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1080963973644107830) (lf 7449468971) (lf 7449468971)) (node (lf 135254360342678) (lf 1130491477466808342) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303889133792) (lf 720658410730946582) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 118209782145171) (lf 963853891597418520) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 8486529206778466173004) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287299617) (lf 134702523777060) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 1071944679627096096) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 1035947772606201946) (lf 6375612447) (lf 6375612447)) (node (lf 1704132) (lf 117656200757334) (lf 1704132) (lf 1704132)) (node (lf 16175177957) (lf 138000521297968) (lf 16175177957) (lf 16175177957)) (node (lf 3342687) (lf 111063023157322) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122313) (lf 12080701566) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 1117019163505655910) (lf 15503581351) (lf 15503581351)) (node (lf 132506252353741) (lf 1130534357481406472) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523817079) (lf 675614716802023432) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 954862087250280472) (lf 11879587985) (lf 11879587985)) (node (lf 7583703057) (lf 123159530176596) (lf 7583703057) (lf 7583703057)) (node (lf 12691900407449987498008) (lf 137998776336406) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3547567) (lf 101165136936982) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 9150620972045170425880) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819284126) (lf 963886875604074580) (lf 12819284126) (lf 12819284126)) (node (lf 1859683) (lf 1130496976098770982) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 1117024660526923888) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385788735498) (lf 9150666044325327929434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 134706147819630) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457387) (lf 1071961172301365310) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 130849266401350) (lf 286739)) (node (lf 2886000675) (lf 1474666) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 1080989263351119972) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662138960) (lf 138001863475268) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11610988677) (lf 116557293273172) (lf 11610988677) (lf 11610988677)) (node (lf 1400875) (lf 918834386655871030) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 134699570495500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161176) (lf 999873890375745544) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12147925139) (lf 123155503644696) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 14630764634) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 1130534358689366042) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 855768598575562778) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 13691617356) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1117009263874359380) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 1103512761730449446) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211601) (lf 936839987864404006) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 918817891967762439) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 1035944474608189524) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302214727) (lf 1130485978969063432) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1130525565817438282) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 1117015861950873696) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 8486484158687564480566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 1103489670777962516) (lf 1761367) (lf 1761367)) (node (lf 2007261) (lf 747678907909849108) (lf 2007261) (lf 2007261))) (node (node (lf 84023517438318590189256710) (lf 8486457120597125791768) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 16643981418) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245099727) (lf 1130517866417356832) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 855771894828744736) (lf 3277083) (lf 3277083))) (node (node (lf 14832378005) (lf 1080980470345105492) (lf 14832378005) (lf 14832378005)) (node (lf 15369674949) (lf 9150593984532266614870) (lf 15369674949) (lf 15369674949)) (node (lf 135255904018598) (lf 1130507971886301232) (lf 135255904018598) (lf 135255904018598)) (node (lf 3342681) (lf 104465953243198) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074183301) (lf 136350985674872) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 1117012566435889242) (lf 125906229436549) (lf 125906229436549)) (node (lf 12396644407632502292496) (lf 134699301781512) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056419) (lf 138003608305758) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 954857689203769368) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1080963974583681078) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 1103478675795738646) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 828753600967917590) (lf 3219847) (lf 3219847))) (node (node (lf 7896026202252887867526) (lf 8486511163792654336024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 1035940071595622476) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212113) (lf 1103489671851704356) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 7010510435711887654948) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 1035951071141085280) (lf 4228112407) (lf 4228112407)) (node (lf 1704072) (lf 8412724223781565628506) (lf 1704072) (lf 1704072)) (node (lf 15906676909) (lf 134703329247300) (lf 15906676909) (lf 15906676909)) (node (lf 3490145) (lf 1071971072872398928) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188963496369373188) (lf 1035927978913873974) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879637157) (lf 131953475960944) (lf 11879637157) (lf 11879637157)) (node (lf 16174948497) (lf 1103472078054785036) (lf 16174948497) (lf 16174948497)) (node (lf 8523800679) (lf 7010483398720960593928) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 1026919681288339480) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 131955623329876) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275482) (lf 1130534358420930582) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 8191210135125922136086) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929301) (lf 1116976278928293912) (lf 88520954929301) (lf 88520954929301)) (node (lf 516145) (lf 9150566961834990714964) (lf 516145) (lf 516145)) (node (lf 15504023779) (lf 138001058676774) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 101166210547750) (lf 3178821) (lf 3178821))) (node (node (lf 53328528793625) (lf 918834391621926966) (lf 53328528793625) (lf 53328528793625)) (node (lf 120410416439491) (lf 9150612004428334268512) (lf 120410416439491) (lf 120410416439491)) (node (lf 110620845065368920025317422) (lf 138001460543550) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3309935) (lf 8191291221909447508030) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1071967769371279434) (lf 1106053)) (node (lf 11476967587) (lf 954875283268862028) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 126452293779558) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107217) (lf 134704133701702) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 139271) (lf 1035945571099918422) (lf 139271) (lf 139271)) (node (lf 10994736874783047434250) (lf 8412670160794827784246) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531272257522516036) (lf 1130485979774369812) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1153058410315284664) (lf 828759097855049740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147957909) (lf 131951596797976) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 131956428636256) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364451415) (lf 1130496975696117792) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326229) (lf 7010510433512864399392) (lf 3326229) (lf 3326229))) (node (node (lf 1270064574753816586) (lf 15033794656) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 55530505150469) (lf 1117009264277127252) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731273252903) (lf 1130507971483648042) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 8781650069469870669862) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 1008889888475185176) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 116560313172052) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731143) (lf 1103472077786349576) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 1130534361910591562) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 1117018060974129252) (lf 1433735) (lf 1433735)) (node (lf 1062946280693858444) (lf 1008906379203444790) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 47834326425623) (lf 1130517865612050452) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640414) (lf 855765298966937620) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87421443301523) (lf 954846692342661144) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 16644030584) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708973726) (lf 134700912672800) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244321) (lf 855771897110446112) (lf 3244321) (lf 3244321))) (node (node (lf 120957017735316) (lf 1008923975818674262) (lf 120957017735316) (lf 120957017735316)) (node (lf 125908377182341) (lf 8855464093750886432854) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 1103492971191943216) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 999903583229689918) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 112162266251271) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 1080987067951743072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448525) (lf 1130517864806744072) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 5534689829625983565832) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1035922482496585752) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 123158993305676) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 1130507970141470742) (lf 66526426882073) (lf 66526426882073)) (node (lf 3285391) (lf 7674638250666331865110) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768341) (lf 1008889887871205400) (lf 18143619768341) (lf 18143619768341)) (node (lf 1116994424628740248) (lf 1080976068272013388) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123709890896033) (lf 1130514568150859812) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178801) (lf 855774093852000292) (lf 3178801) (lf 3178801))) (node (node (lf 10805829783) (lf 1080989266438127716) (lf 10805829783) (lf 10805829783)) (node (lf 58829174317131) (lf 9150612001129799385178) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929895) (lf 138002266783818) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424613) (lf 122058139566174) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1187977) (lf 14630838362) (lf 1187977) (lf 1187977)) (node (lf 11879637129) (lf 117659958689846) (lf 11879637129) (lf 11879637129)) (node (lf 6107603027) (lf 1103478675124649996) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 738665112659066888) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 98966248079384) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 123159664394326) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956933029675162) (lf 1130496975293464602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 999881586957139990) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349911) (lf 117659825176662) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926021586976) (lf 8855446078252865290324) (lf 175926021586976) (lf 175926021586976)) (node (lf 15504007331) (lf 1130511269750145062) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 7231979452087373643814) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164884619280) (lf 1008906384169500726) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 119860593524939) (lf 123153758896224) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507192058031) (lf 138001460691006) (lf 132507192058031) (lf 132507192058031)) (node (lf 3457393) (lf 104460584681534) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 936859778536783942) (lf 155653)) (node (lf 15100813465) (lf 13691682892) (lf 15100813465) (lf 15100813465)) (node (lf 44535388921869) (lf 8855473108646722584676) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317645164718) (lf 1103512763341062206) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 614411) (lf 1035940073541779532) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 12214681654) (lf 12416589961) (lf 12416589961)) (node (lf 14295916739) (lf 1103489670241091596) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 792708308187611144) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 8264961083723387158552) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 14362329174) (lf 12282405043) (lf 12282405043)) (node (lf 1810651) (lf 1130511268944838682) (lf 1810651) (lf 1810651)) (node (lf 3326221) (lf 8781587010278994346006) (lf 3326221) (lf 3326221))) (node (node (lf 101715631349897) (lf 131953476337776) (lf 101715631349897) (lf 101715631349897)) (node (lf 5570617411) (lf 8855464092651374805076) (lf 5570617411) (lf 5570617411)) (node (lf 1603338648727093284) (lf 1103496269055787046) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342663) (lf 855775195645329446) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 3539327) (lf 122052770775128) (lf 1335431)) (node (lf 15235080355) (lf 1080976072835465292) (lf 15235080355) (lf 15235080355)) (node (lf 8707854107422429315212) (lf 136347898544234) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419117745) (lf 16442523718) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 647179) (lf 1035947770123173978) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 8043744286519220420662) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 1130494775867523092) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 828744804740546580) (lf 2105595) (lf 2105595))) (node (node (lf 14295670933) (lf 8265060162915189489688) (lf 14295670933) (lf 14295670933)) (node (lf 11437260579116744491030) (lf 136354743648356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105785658228184424395685918) (lf 1130507970812559392) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 8781442900588476366880) (lf 3293463) (lf 3293463))) (node (node (lf 119857371898002) (lf 16644407416) (lf 119857371898002) (lf 119857371898002)) (node (lf 14295802051) (lf 8855419057754612645974) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 138000118513706) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 101166881636400) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 1116976279532273688) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 1080981570393604182) (lf 15369347237) (lf 15369347237)) (node (lf 14966972619) (lf 1103478674856214536) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1130534362313244752) (lf 2007267) (lf 2007267))) (node (node (lf 927837191354318982) (lf 126452897923174) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 1035927976967716918) (lf 7449485359) (lf 7449485359)) (node (lf 135254830145746) (lf 1130534358286712852) (lf 135254830145746) (lf 135254830145746)) (node (lf 17249018097) (lf 7010483406417541988374) (lf 17249018097) (lf 17249018097))) (node (node (lf 118209782161559) (lf 963853890255241240) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 8855401037858544992332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018385) (lf 1130496975964553252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309861) (lf 8781587015776552484896) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 117659287928918) (lf 2214846491) (lf 2214846491)) (node (lf 12027736550504854511622) (lf 1035945570495938646) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1630363545429098570) (lf 1103503966308384816) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3277151) (lf 122058139484230) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 123157383012448) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 1117018063994028132) (lf 12282290339) (lf 12282290339)) (node (lf 15101206733) (lf 134699302060040) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 5903633718300100444168) (lf 2007253) (lf 2007253))) (node (node (lf 10805715081) (lf 819754098428919832) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 136353133035596) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987498068) (lf 1130514567211335702) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3449251) (lf 936849887629803542) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 1026904286380720152) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732696719070564040734) (lf 8265105231896812109908) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9445746397716005126304) (lf 137999715991588) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522871) (lf 828755801064947750) (lf 3522871) (lf 3522871))) (node (node (lf 14966579355) (lf 126455380951142) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 1080983764853407834) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574767) (lf 138003608961118) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342697) (lf 104459510792254) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 155659) (lf 3473785) (lf 114355115524166) (lf 155659)) (node (lf 1335331) (lf 15033860192) (lf 1335331) (lf 1335331)) (node (lf 1495239061920055308) (lf 1117018059967381604) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856913457) (lf 138001863344196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797105876965343236) (lf 1035944471588290644) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101166211170440) (lf 7822338321638029361206) (lf 101166211170440) (lf 101166211170440)) (node (lf 14430134419) (lf 1130514566540247052) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 855758701897170952) (lf 2039929) (lf 2039929))) (node (node (lf 1243006692703223812) (lf 819738703521300504) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12282388627) (lf 14630600794) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 137999044771866) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 999881587628425238) (lf 3260687) (lf 3260687))) (node (node (lf 828746454143238280) (lf 954863188104085558) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161633475) (lf 9150621005030519259220) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260004) (lf 1130525563401519142) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391821) (lf 999890383050162214) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 98966248153112) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 981901279079645268) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 1103463281693196296) (lf 5436465223) (lf 5436465223)) (node (lf 9445818464107209818288) (lf 1130517869235929162) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 647215) (lf 1026943869403299936) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 963870382929657910) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098995421161226388) (lf 134702523645972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105581) (lf 828750302298767380) (lf 2105581) (lf 2105581))) (node (node (lf 47832447000599) (lf 7896161310237346398232) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503480342) (lf 136354877866086) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025195679) (lf 137999447277600) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 101165807894560) (lf 3162395) (lf 3162395))) (node (node (lf 14832328853) (lf 1008922876307046484) (lf 14832328853) (lf 14832328853)) (node (lf 14295867589) (lf 8486511197877514797142) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720846502) (lf 1130534359763107882) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178841) (lf 936845485422542896) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 116559776374868) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 1026940573888315482) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 1103486371437723656) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 134706147213400) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 98967590469656) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1116992771199942710) (lf 4228243495) (lf 4228243495)) (node (lf 135254830145686) (lf 1130493676490096662) (lf 135254830145686) (lf 135254830145686)) (node (lf 3162371) (lf 828752501456273430) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 8265123213309972791320) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 8855464088253328293964) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457315920) (lf 138001058660388) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260711) (lf 999887085186564128) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 119858311020634) (lf 2080595991) (lf 2080595991)) (node (lf 13960249480) (lf 9150666042126304673878) (lf 13960249480) (lf 13960249480)) (node (lf 16175177933) (lf 1103512762401538096) (lf 16175177933) (lf 16175177933)) (node (lf 3375457) (lf 114361558040656) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9739988966106397196292) (lf 954863185621057590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 126455917822054) (lf 15503646887) (lf 15503646887)) (node (lf 132505178579089) (lf 1130485979237498892) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 8191029983444245594120) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 963869286505037848) (lf 14027071633) (lf 14027071633)) (node (lf 1369155862660497424) (lf 125358553464916) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1794139) (lf 1130525562327777302) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 855766397270605846) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233353) (lf 1080947480969691160) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819218590) (lf 8855401042256591503444) (lf 12819218590) (lf 12819218590)) (node (lf 6913040483) (lf 1103478676869480486) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 101166210400294) (lf 3506497) (lf 3506497))) (node (node (lf 8191210140627843104918) (lf 131952939090032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 113813212455107) (lf 1080983765792981082) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324271) (lf 138004682702958) (lf 69826438324271) (lf 69826438324271)) (node (lf 3211631) (lf 909831584239665214) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 122052770775110) (lf 548883)) (node (lf 3422871587) (lf 16107602032) (lf 3422871587) (lf 3422871587)) (node (lf 130305886871693) (lf 1117018060370149476) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662138928) (lf 1130534361507938372) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13758734477) (lf 981902375571374166) (lf 13758734477) (lf 13758734477)) (node (lf 1342097980609806346) (lf 918834387998048310) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1744981) (lf 1103512759985618956) (lf 1744981) (lf 1744981)) (node (lf 206716307046488) (lf 999873890375893000) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14295408787) (lf 125354526933016) (lf 14295408787) (lf 14295408787)) (node (lf 101716973625493) (lf 125359358771296) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690034775) (lf 1103472079396962336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 84669375381530) (lf 3195157) (lf 3195157))) (node (node (lf 1270031589404983306) (lf 14228488276) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 55530505150531) (lf 116556689129556) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 999890383050309670) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 954846692946640920) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 116560313008212) (lf 11611185315) (lf 11611185315)) (node (lf 6375989323) (lf 1130488177992351752) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 134703731245130) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 123154363039840) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 981884782781349942) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 134700107087892) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 855785094202769428) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546404981246148614) (lf 954846691000483864) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 1032298) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245099679) (lf 134700912541728) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293467) (lf 7674701306558673305632) (lf 3293467) (lf 3293467))) (node (node (lf 14832377997) (lf 1117009267364134996) (lf 14832377997) (lf 14832377997)) (node (lf 14295801989) (lf 1008923972731666518) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720846502) (lf 1130511270421233712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359067) (lf 909831590682116158) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 100067638829110) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 119858848055386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12396716465226540220432) (lf 137997836664840) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056403) (lf 1130534363252768862) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 963864888458526744) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 1116992771602710582) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 1130500273559961622) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227907) (lf 747680006213517334) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900678) (lf 1008889886529028120) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622837) (lf 8855473095452583051340) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490641) (lf 134701180829732) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 855785095276511268) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 1117015864433901664) (lf 6375596055) (lf 6375596055)) (node (lf 13960249480) (lf 8486511200076538052698) (lf 13960249480) (lf 13960249480)) (node (lf 15906480301) (lf 16443179078) (lf 15906480301) (lf 15906480301)) (node (lf 3514795) (lf 122058139484248) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188963496839159814) (lf 1116992772206690358) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416508069) (lf 136351522472056) (lf 12416508069) (lf 12416508069)) (node (lf 8855446076609906966672) (lf 1130493675819008012) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800663) (lf 720650713075810312) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 1035926880543096856) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 136353669906516) (lf 11879686289) (lf 11879686289)) (node (lf 1558295504352788506) (lf 1130491477735243802) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 855766399552307222) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 100067639132214) (lf 84122774184073) (lf 84122774184073)) (node (lf 516129) (lf 8412724220483030745172) (lf 516129) (lf 516129)) (node (lf 15369789635) (lf 1103486373450989606) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 999900283486847014) (lf 3195205) (lf 3195205))) (node (node (lf 6509830175) (lf 954863188640956470) (lf 6509830175) (lf 6509830175)) (node (lf 981897982156300482) (lf 1026943868799320160) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 110621361578709332567638062) (lf 1130514569895690302) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3375473) (lf 936853183077679166) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1071967769371410506) (lf 1204357)) (node (lf 12013838499) (lf 963882482523619404) (lf 12013838499) (lf 12013838499)) (node (lf 130305886822541) (lf 9150666050922397696102) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363537) (lf 138002668585030) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 253969) (lf 1035945568885194763) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 8486457137089800208438) (lf 96218878664867) (lf 96218878664867)) (node (lf 1531272257522515988) (lf 1103469879568367636) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1153058410315284664) (lf 855785093665898508) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295441557) (lf 136349643374616) (lf 14295441557) (lf 14295441557)) (node (lf 1098979476296204436) (lf 15033417824) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364451407) (lf 1103478676466827296) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 747685504979615776) (lf 3162391) (lf 3162391))) (node (node (lf 10404368998033136959498) (lf 15302230116) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042021381) (lf 8265123247394833252438) (lf 55531042021381) (lf 55531042021381)) (node (lf 56631493189671) (lf 1130511270018580522) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 936849888971980842) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 1026904286984699928) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 981902378591273046) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 1130493675550572552) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 138002668650576) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 125353386295396) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1008906380545622070) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1130525562193559572) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640382) (lf 999880487445512212) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615582834835) (lf 8043744270026546003992) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 7896161338824648720460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708908190) (lf 137999447556128) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 8781505950983259668512) (lf 3277089) (lf 3277089))) (node (node (lf 120957017735308) (lf 1026938374328189014) (lf 120957017735308) (lf 120957017735308)) (node (lf 8412670172895966150788) (lf 9150611998930776129622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 1130514568956166192) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490139) (lf 104465953521726) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 116560313245780) (lf 73735) (lf 73735)) (node (lf 10847144912192639614982) (lf 1117015864970772576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 132505178595533) (lf 134699301928968) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 5903624711100845686792) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 94568201404440) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 125358016593996) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1103489670912180246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 792716004769005590) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 8486529178191163850776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 112158642618444) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 134701180977188) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211569) (lf 855774095059959844) (lf 3211569) (lf 3211569))) (node (node (lf 12819112095) (lf 1117018063457157220) (lf 12819112095) (lf 12819112095)) (node (lf 50032947060803) (lf 1026940570264436826) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574827) (lf 134704134553680) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457381) (lf 882809985267433534) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253513) (lf 15436144742) (lf 1253513) (lf 1253513)) (node (lf 12416508041) (lf 119858981978166) (lf 12416508041) (lf 12416508041)) (node (lf 5704933395) (lf 1130500272888872972) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 828753600028393480) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 125358687682646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224371956933029609626) (lf 1130500273828397082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 82470351978518) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 119858848432218) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 134701315047462) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 855775193363628070) (lf 3211591) (lf 3211591))) (node (node (lf 10805829785) (lf 1026920782679015478) (lf 10805829785) (lf 10805829785)) (node (lf 119860459299010) (lf 9150666047623862812768) (lf 119860459299010) (lf 119860459299010)) (node (lf 131957436235982) (lf 1103503967247908926) (lf 131957436235982) (lf 131957436235982)) (node (lf 3482023) (lf 1071961172301512766) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 999910174259494982) (lf 286725)) (node (lf 15100813457) (lf 14228553812) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 9150621013826612281444) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 1130534361105285182) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 963886877550231636) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 131953610063926) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916691) (lf 134699570216972) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 855785093397463048) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 8412535036313332006936) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 123159932829786) (lf 12148170915) (lf 12148170915)) (node (lf 15101305045) (lf 137999044624410) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 999881586957287446) (lf 3162383) (lf 3162383))) (node (node (lf 6789122479188201341064) (lf 136351522848888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1130517866820010022) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 8781505954281794551846) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 83571943604235) (lf 1071978764487606360) (lf 1597575)) (node (lf 12013887651) (lf 1117004869854494796) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898083468) (lf 1117024657439916144) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153054011731837136) (lf 16845176902) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 253959) (lf 1080983766396960858) (lf 253959) (lf 253959)) (node (lf 97318390292621) (lf 8265105215404137693238) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 1130496974890811412) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 7010438369321756573716) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283269) (lf 8412634115505134338072) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578662) (lf 15301853284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658223678075989245982) (lf 1103489671583268896) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 855785095008075808) (lf 3326231) (lf 3326231))) (node (node (lf 10805797013) (lf 1409150) (lf 10805797013) (lf 10805797013)) (node (lf 15369543875) (lf 9150566962934502342742) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526567) (lf 1130525563669954602) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408215) (lf 855780692129726512) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000343173) (lf 83571944439832) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 1117010367412633686) (lf 12148056197) (lf 12148056197)) (node (lf 16040714443) (lf 1130500272620437512) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 134705073340504) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 126452293746699) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8855473083357955145782) (lf 3154468903) (lf 3154468903)) (node (lf 122060220809366) (lf 1130488178931875862) (lf 122060220809366) (lf 122060220809366)) (node (lf 17249018081) (lf 720658409657204758) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615985488019) (lf 8855401009271242670104) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 9150548943038434689100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 1103478676735262756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 999887084515426336) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 1008926174841929818) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 1080981565830152278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 1130525564072607792) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3293535) (lf 12348883014) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1237127) (lf 126455917895782) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 125356406194276) (lf 15503515811) (lf 15503515811)) (node (lf 16174948557) (lf 137997836943368) (lf 16174948557) (lf 16174948557)) (node (lf 2007221) (lf 828744803935240200) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 12080840728) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 13691240524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691792317210438565912) (lf 1130517865746268182) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3482023) (lf 101165136805910) (lf 3482023) (lf 3482023))) (node (node (lf 18143619751945) (lf 1035911484293300248) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015575691422) (lf 8412679184486756958292) (lf 105015575691422) (lf 105015575691422)) (node (lf 1153045214564843680) (lf 1103512761596231716) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244351) (lf 828759099599880230) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 131952938975338) (lf 12819095703) (lf 12819095703)) (node (lf 99739700883462732043010058) (lf 1117012562409242714) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 16443179112) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 999903577189695550) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286731) (lf 3506553) (lf 122052099637318) (lf 286731)) (node (lf 2617548835) (lf 15302295652) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 125352782151780) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 1130525565414785092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1207006482650996746) (lf 1080980467862077524) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 101166882275464) (lf 7896125297933001785398) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698569923) (lf 1130517865075179532) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264484952) (lf 8191210127429340741640) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10182981044251920580612) (lf 116558433779736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 819754100241744018) (lf 131956025983066) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1810645) (lf 1130525562596212762) (lf 1810645) (lf 1810645)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455))) (node (node (lf 828750302635278472) (lf 100067101720630) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235375299) (lf 1035944470984310868) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 134701315325990) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457357) (lf 909818391173873702) (lf 3457357) (lf 3457357)))) (node (node (node (lf 873787397950718084) (lf 819738704125280280) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 160531180961796) (lf 1008922876843917396) (lf 160531180961796) (lf 160531180961796)) (node (lf 6376005711) (lf 1130484879457419272) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011731607728) (lf 134703731114058) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 81605370723245044590002182) (lf 1035951068658057312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 9150548930943806783542) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 138001058529300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105565) (lf 720657310145576980) (lf 2105565) (lf 2105565))) (node (node (lf 47832446984211) (lf 8265096191712208519192) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091751) (lf 15436071014) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025162959) (lf 1103492970118201376) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195163) (lf 101165808025632) (lf 3195163) (lf 3195163))) (node (node (lf 14832328845) (lf 1035944474071318612) (lf 14832328845) (lf 14832328845)) (node (lf 15369609413) (lf 1008923971389489238) (lf 15369609413) (lf 15369609413)) (node (lf 130857387704486) (lf 134702523875376) (lf 130857387704486) (lf 130857387704486)) (node (lf 3227993) (lf 96764003287088) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074117765) (lf 117659288002646) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 1035947773143072858) (lf 125906229502117) (lf 125906229502117)) (node (lf 62128917192781) (lf 1130507969201946632) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 138004682096728) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 819749700382408728) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 100064014712886) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951382) (lf 1130494776001740822) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 738672808166719510) (lf 3187075) (lf 3187075))) (node (node (lf 6715326495144419672198) (lf 981868290106933272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 9150611993433217990732) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457315872) (lf 1103486373316771876) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309863) (lf 1071944679627227168) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 1117012565899018330) (lf 4228112411) (lf 4228112411)) (node (lf 13960249480) (lf 1080981566769725526) (lf 13960249480) (lf 13960249480)) (node (lf 16175177901) (lf 1130534360165761072) (lf 16175177901) (lf 16175177901)) (node (lf 3408225) (lf 999913478834339920) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9739988966106397196292) (lf 963870384875814966) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 136351522422890) (lf 127005875298467) (lf 127005875298467)) (node (lf 16175079633) (lf 1130488178260787212) (lf 16175079633) (lf 16175079633)) (node (lf 8121147479) (lf 675614717875765256) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 981883685014552600) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 126458065109076) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 134700241584150) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7674701301061115166742) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421454868) (lf 83571340296216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015575691422) (lf 9150548947436481200212) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 1130500274633703462) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 909828290939273254) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 136350985601144) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1117012562812010586) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291535) (lf 1130511271360757822) (lf 69826438291535) (lf 69826438291535)) (node (lf 3244399) (lf 909831585313407038) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 1071978764487606342) (lf 548899)) (node (lf 6644097059) (lf 16644472952) (lf 6644097059) (lf 6644097059)) (node (lf 130306155323589) (lf 1080990361923174502) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792661942320) (lf 134703730999366) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 918828891648401540) (lf 1008923973335646294) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10994736874783047434250) (lf 7896161326730020814902) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972369477) (lf 1130534357749841932) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956299961) (lf 74773770731528) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 117110136283283) (lf 126454038577176) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319140) (lf 126458870415456) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701915) (lf 1130493677161185312) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 738678306798600224) (lf 3227925) (lf 3227925))) (node (node (lf 10404368998033136959498) (lf 14362706006) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042021443) (lf 9150666041026793046100) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616135) (lf 1130500274902138922) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293521) (lf 91266445148198) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630585349) (lf 963853892201398296) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 1080980470881976404) (lf 12148056227) (lf 12148056227)) (node (lf 7449731147) (lf 1103469878763061256) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 138002266128458) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 1035953267681312868) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 8412724203990356328502) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 137998641971220) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058959936815324) (lf 936849887495585812) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 84023517546408279848181766) (lf 8855392002071987912728) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 136355548954736) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708973774) (lf 137999447425056) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178785) (lf 855771896036704288) (lf 3178785) (lf 3178785))) (node (node (lf 14832279693) (lf 116559776301140) (lf 14832279693) (lf 14832279693)) (node (lf 15369543813) (lf 8486529212276024311894) (lf 15369543813) (lf 15369543813)) (node (lf 62129454243941) (lf 134701986136112) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391835) (lf 936853188446388286) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 1474695) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 1026943872423198816) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298487312) (lf 1103492968507588616) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056371) (lf 134706147213416) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 981879286968041496) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 117661435084876) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 134702523662358) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 747680007421476886) (lf 3252619) (lf 3252619))) (node (node (lf 7896026205551422750854) (lf 8855446045267516456984) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136901614280857) (lf 9150621000632472748108) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025113761) (lf 137999715713060) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 936849888569327652) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 123156846067808) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (node (lf 1080994217999302828) (lf 16845832262) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3375461) (lf 12348883032) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122437) (lf 100064618856502) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 112162400469046) (lf 11208532105) (lf 11208532105)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 8191075019440519381000) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 1080962876816883736) (lf 1812127763) (lf 1812127763)) (node (lf 16174686381) (lf 14228111444) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 1130493676758532122) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 8781505945485701529622) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 1474732) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228259873) (lf 8486511196778003169364) (lf 4228259873) (lf 4228259873)) (node (lf 15369789603) (lf 1130507971215212582) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 101166210678822) (lf 3227973) (lf 3227973))) (node (node (lf 2214797329) (lf 963870387895713846) (lf 2214797329) (lf 2214797329)) (node (lf 981897982156300482) (lf 9150621011627589025888) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 110621361578709332299202606) (lf 1130517868430622782) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3408241) (lf 8781587032269226901566) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 114356189331536) (lf 1335429)) (node (lf 15235063971) (lf 1008918478797406284) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898132676) (lf 1080990362862747750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419363505) (lf 16442392646) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 385041) (lf 1080981567373705302) (lf 385041) (lf 385041)) (node (lf 11678351531) (lf 954863183674900534) (lf 11678351531) (lf 11678351531)) (node (lf 12544182333624451366932) (lf 1130491477332590612) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905708437688) (lf 936849886958714892) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136316053) (lf 10201579544) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664186958) (lf 1130500274231050272) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3211543) (lf 7674638256163890004000) (lf 3211543) (lf 3211543))) (node (node (lf 10671579283) (lf 15436447846) (lf 10671579283) (lf 10671579283)) (node (lf 11953868503918561476612) (lf 8412697199984778100822) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 65428391780423) (lf 138000118366250) (lf 65428391780423) (lf 65428391780423)) (node (lf 3424597) (lf 855777393594843178) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 1035911486239457304) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436579) (lf 1008923976355545174) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027448523) (lf 1103473177297993736) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 1130525566220091472) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 126450951569419) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 8486529194683838267446) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 134700107366420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563509310) (lf 999880487445659668) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118207768879251) (lf 8265105198911463276568) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 8043744298613848326220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926440472734) (lf 1130534359092019232) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326241) (lf 87966836375584) (lf 3326241) (lf 3326241))) (node (node (lf 120956615032972) (lf 1035945573582946390) (lf 120956615032972) (lf 120956615032972)) (node (lf 12027664488512300269574) (lf 1026938371241181270) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098150) (lf 1130517867491098672) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162463) (lf 1071961177267748926) (lf 3162463) (lf 3162463)))) (node (node (node (lf 188423) (lf 117659824472071) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 123157382938720) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15101206735) (lf 137997836812296) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056518695862450) (lf 828743704423596040) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 1080958478770372632) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 126457528238156) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 1130511268676403222) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 1026904285038542872) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309039) (lf 9150666036628746534988) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942032) (lf 1103503965503078436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244337) (lf 855774096133701668) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 126455380787302) (lf 14966595743) (lf 14966595743)) (node (lf 58829979623499) (lf 1035947768177016922) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 138002669437008) (lf 69826572574823) (lf 69826572574823)) (node (lf 3506533) (lf 882809986475393086) (lf 3506533) (lf 3506533)))) (node (node (node (lf 106507) (lf 868359) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 123157516910646) (lf 12416589989) (lf 12416589989)) (node (lf 6107619411) (lf 134702523580428) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 747672310840082440) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 7527091320773662916632) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 134702523695130) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 1071939182068809750) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 123157383315552) (lf 88520954912905) (lf 88520954912905)) (node (lf 4765294659) (lf 1008922873220038740) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 137999849930790) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227975) (lf 7674701309857208188966) (lf 3227975) (lf 3227975))) (node (node (lf 15100813471) (lf 1035927981933772854) (lf 15100813471) (lf 15100813471)) (node (lf 119860593516738) (lf 1080987064327864416) (lf 119860593516738) (lf 119860593516738)) (node (lf 131957436235950) (lf 1130525565012131902) (lf 131957436235950) (lf 131957436235950)) (node (lf 3359091) (lf 999903577860980798) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p42954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441e16586a305da183c66c8ddf00be27348658ddaa20b42f46cc47338fe21cca4e6c2cb01061a8c21b85c3139a0a5c3aa86d30e1202bc06b8cf509de34e286ec221054542b685680a6a18316541e350bd865e0da2053d0c1014e1a9c86e81c3217a34fc87382b521e70b741b650dd9b2a43cc6e782d7220a0db405390dd054e36b4163808300c207ac72a90b5015e1c2c36b874b21fd44168798dcf21ce34fc0688c6b21ca079c1b486570c960a141a150f3a18235a46ca820f014e1a9c17482b505ba0a8c01490db1a260204879910101ae438469f5103898a0542879c2dd054600948798429216a03140f58e54a2030b0403080af0e161b5c1b4874b063e0962860d0dd014e0aa41568dad1b9e020c15f90c1038607ac0f381dd1caa33cc69f90b500be035c057870b0dae1d2c8568d9521ff02a487ec31f06d142b68568368a1ab0b841b649b993721d1a860c369063e437405382ad1b9e43f463580d300ba430469f82a91b5a0afc1b682e10362365466280a900661d1c36786ef00da37b40ae833119e5430686090fd18d543061b682e11b2a0da486e80a7055a373c1548dad04260afc18f90d5218143f61418deca1f3204c3a350dd992e029c87a90e71a7e032c03f86a721f236b415c90ff03d6079c0f18e5519e6344c86e816121f9437602f90b5217a437405782c704e6365287fc0a721ca43d287ec28118d543ee40a872ea1f3325c05390f521ce34fc06590bd05ae01fc35182a5054635a4014802d0076436c68980890df61b3c396836d018207ac0f383ff1caa33cc71d80f721ef13bc0cb50f58d4e0adc15d82dd21dd43ce05980b506d943c615d90ef84360a8a866c1dd0d4643342a0506188021a8c20984111c5638547228063085a0dfc8758e55088a14f42a0854309664182876c8130ef543ae216806303a202bc383870b0d9e1b5c3c8877f08a614541df50e98e5e205438450e783ba439616b836ca1c71cdc0fd50dd81ee017c86e50e183ba0db286fc0f7015e437638387090e161b3c36986d70e6e1cbc39081fb032e145409950db83c642ba86cc0f9029d435e36b86f300e9435603082590e8e1b3c37780d3217a43540b0800500d9435603081610262433e12c90b18e461fc43a650ab826201b438e89b990261bba1b5c8150e29029e1b4836b0d4642ac4e889b906da0b841b480a7218636b432b864b06ba33cc1a190b1069e0d3433a89cf11ae1af481d903693731a8c32a864b03d6079c72a8cf31c56133c25e89b8a15742ac4d350cb88220fea855d0ab2196029c3518cf3219e39541b680c305ba15046d684b32163435407880f72161435602f836906da0c7c15e82e102723654869c72504260964868c6df0e9d433e28d85130caa192c2678996a19b030c1b650cb8d521a9435186550c9603040f581e703c6077472a8d130a36145c2778e3b07f6133c4dd81bd08221592864c81d0fcf205c3f350c78e9e02bc36f870ea18b1a8c85d50c385ba0a7a85fc33106d1029e0e180a706d942f60e186a3038a071c85e40a984260962053c1c30152029c35180c305c20b7485f8d951b5a3954109854109660da418f82590e9a1b6c39190c31a260694078810101f633cc662813502be393a861c1cd21830dac67950bf8d4607540e890bd99e6344c85dc101034942e6057875b216f204c38350b5887238aa3fdc0b3016a0dc2373c6e70ff542ce81d868ea163344c857c6a3034940fe335903ea15b0cbc6f650ab86d20dae1988dec86d30dac05f8368a1530b9430380c106d91d9633283ad0a1a12a2375c6eb0ec9429e332869c8447088c112865ea14b1274851c7a30d261ba6374880e8ddb1bb440c50a1828a0d0a84fc66b0d7d4276333909c8ddb1bb44028692a13b0c1418c509b818614fa84cc6610d8a1a6a84bc6610d8a1a6284ac66b0d25424e10e802ea12319dc35f476190361d82847c6650902143c08e84aaa11b01f41e9479f90161e7a395c6e90e551ed63da881b1009422e33086988dcb1b943b183288f4b206c3d250898d76184c3fac81910361fd2843c54d210b202440587d0a107198c2c586b50951420633b8361064d41fe23c849aa0db10b4308906c969b2d3483f85b70b7a2d5a83fcb5f0b722d525a6cb4f169a16ec5a54ae595ba2b942de8ae28d431b1c3504001800e0004160825b20fb0bb43a388130eb541ee0048005000210b425c83bf026641e63c090778fe21c8a83ac1df0a7941ce05e802e843b087410f865ea0e311141ff506f8c4e18c416c8ebf88920312249c0ff09253af6220906e9d573afc75584b91d7941be0ef8538a0db002400083bf20ba1152835c67f0d3d41a62158456a0cf13b482990548f7f204c3df50658a12109a831c6610d4141861df905f88a641763bd905b90261e4282cc2d90c09415e32584c916011336266864f098d15562ae855b0d6d154e2aa85530d6d415662c84ef18c5413e33382490b2514ee1c3904e8a6f14ec0608536a0a7077c2ab9051888214f2827c40f209b10fc1fb423f84a608fc017504b8a221ada824c6910b02411e40387d9902e1f62822c5090d6d410e1ef84f4a083117c23880c4a07f1a4481ec6bd2077201481cc81b103140de33784db0d2540d681a8b7b09a62ec281ac4d709ba2db2819c6710d2540c62428487005d40be11082db04e140b628a847f09e1) (q (ReplayFast.packedGroup 6 0x456616e8d98a2af079c1b65155a17e0a246cc82dd22a70aa414f4e138c96194c2da82c50d4e1a9436d83c90c52384c3068b2a9c2738347138e131b2210ec1bf89bf078245263a787c90f051b6e0418e0d0c96194c2da82c50d4e1a9431686db229226fc3a586d70e162cac3078e1d1a1638fc21d81d1015d45266f48d869c1b01840318d7e8db70b1436d8de98c1e2caa36dc6a31b0e38744df843b2291026e06e89cd0c96194c2da81e7215a026416286a30136028406b80db0db637a47068d871c3a26fc8a4c74f0dbe1e0c1e083c5070612cc7169147888a1502706c6a70d4a1a8c22090530c5244fc69e8d310c1a170c60b4de983ce019c3518de90882414c06282dd1a3537a60f380671b46361c70e82dd06e2031418f844504be38b43a783830dbe1e0c1e046db81b6026c16289ed1bd21b6c7068da31b0e0b7489bc25b1c7b08341514e0d80fa01140f380670d4e195c32a86530c96190c1e4858b098a05540a8831f066200a407c825f05120c646b582a904a937a66d382dd053e42fc154828893db27b46e1d0bf1bc927b604d82c50db626fc85f8d72937f084c12d46db81b6028404d874f0dbe1e0c36d90bf1bad1b6e1e083c506fe12d471e83c91c1902664e690ad1ade0184167913b137e27b404c86db03ce43cc6cb8213226e36fc6f48dc7228e096c3a786df0f0636e41e284b51b8537a60f382cf00c237a43c186df0e9e45226f4d13b00c237a42228db91b7a16848a5c383078144de10981e7218a33f4167914b0e921d3c36986df226e1e0c6e39151888244ec03086a3227e36f48a7c541096636e48a6c5a107060f1a8a5c2cf00c2452289bc7550f1244dc89f8dbd0b860a5a89fc6a321951b6e4f6809d137e42b44e68d6f059e018466a913f21e6365c109914b188e034468f81a921fa33f412c80f70e9a1b6c391813102ba06c4655514b939a42b44df913f21e627b40638db1008a35bc6cb86a70d4a194c3258643050618a42d68dcb1a92163415a8599012e452c6df860b13c1452e20c84111b6a36f42be85c3180544fe66a89ed018e02644df90ad227627346b782cf017e03040f581e303ba371c67e8d1f01ee03640688dbf188e450c1418dcb0b3244fa8a1c6570c960d0c1b4513f808a01843538d49041e096c3a4874f0da61b7c3688783227e00b41be82a300320ad40218097083236d289fc6a307fe36f46dc9113870612f41e349eda15a44ec4e68d6f059e01844f680bf0386078c67e8081015e1c2c36b874b1b96166412d820d04260a8c6cb49ed937e27346b790ad228643cc6cb836d018627b4889913e93db084c167806113da452612d91478b4236e24f6d0c519fa44ec16780610d461d2c3a786d70dbe1c2c3c180af13da074468f8dc720a637a46df51458b420f028a1c081010633f46cb90af05ba450601482a2a27f44ec1678061015e1c2c36b874b21fa44f60308259015208346cb913985ba0a8a889c9ed222643360d48d1e937f26fc1b449ed838a071c67e90c519a926fe4e68d6f21ea430c6cb821318fa42b489d82cf00c2194c325831f04b21d2c36b870b13da16d44df49ed80fe070c0ee80af0196347a4dfd0cd1b7e35bc87a90c31b2e084c1678061063e09643a686db0e461d2c36b870b18fa01fc89d86a30caa192c4f680af0196347c82991391b8e33546e585991b86132425b89bea27710ec6dc513998fa01fc35190531b8e10f405780c9188e05e43519053218a019c35486550c9606fc07c9102a26f10f421f8dbd1b7244d62e1838309de0faa4f6c6a313da431467e81d1038a371c8298d1ea19b35bc87a90c31b2e084c1678061063e09643a686db0e461d2c36b870b18fa01fc0678431015e070c4f690c519fa07446e3806100fe10c4167874b0dae1c2c06780af03861d3c36f87830e921b4c3c48de9088a36f46dc85c3080a0e0c1f44de9886201843518541096636e42d083c493db070c18f8d6f00c2335488981c703aa42bc68f8dc701e203ec8668cab096604d40af8dc2939b0b844e681c306d9279e4f089ed13cd27368569135139a37a24f6c5e713d937a617090bd06d20db419b81eb1b620b2c0418c81019a379466c843d00be02bc38386cf0eb60bb43068de8a26b273487a90c3220944ce3908130a26303c407b90db19f544be07b9120a25b01b40028130a2571bf4894c8150eb9442621f80c4939b273413a89cd05c2437485690d5038607ac0f381e303ba0da418f827719b244246d85127a24602ba884d1172211448689080aea24b200c39051238e42200c38551099896017c16280d31a463404884816101ee4486386911fa0ee04c288ec1cd03a233b288dc009078144662e18ce4a22f02040418cfaa22b036c0698c5a939b0b844e6836ca22733f40e68cd4a22333ec0e68cd0a1bf204c38e49cd85c2437485681c303d6079c0f181dd220a020c16589cd1a92333467b8d171ac2035c21e90df02c2353413e8c3c939b42b417090dd220a0b2c04181dd03ce07ac0e189cd1a3e33546e3843d221e444462350df80be437a888c27d1b61443e02f803501a20584886c06d220f02bc85bd0b70ddd273685682e121ba441410881dd03c6079c0f581c301821a9c15a90bd220e1a8c04d80d701b6273469990cb1a61442e25e8138a20f0b2c04191070eb61b3c383910999b2379402f843d015d) (ReplayFast.packedGroup 6 0x17c8ce82bf217246648cd8c62a33b017c621919b82c201d28ccc439086a31548c08e18a32f194c32585b0a32b10e46bf519383ce0cc41b8519181f6436a8c7c5b10c0d46368c78cc7038a332a88fc1c31a3607140e38cfb218a33422f7d11f00c21c343a680af0bde09828c3c8130ea546068bd8ce3006245d60b0806ca2d31a8c1fd917b0802450e018808aa22b084c2d08260a223200c3a5510199a2329c62190ff82ba04c26b2c0d3019a30aa45fc8030de51b5e03091808da7170c6c146cf80be02bc891813881371a8c87f4099939a42b43518099058a026c36986cf1b06333c8c3805f1afe10ec45f8d6b01060da418f8d651a32077487080c307fe00ac86d8cf9039a03dc057870b0dae1c8409c90ff896612f42a08d8c9acb020c21d805f058a071c8ba46cf813627343679142982f036c05746cf80c21b4c04d90ad01320b144e686a70d4a194c325918b0d9e0a0c31485ad182e339462c8e370c1a16644b481611a62438416e91691b41305e3f7911521ea44fc59589e78c1e183472147ef8b32168471346cf8fde1b4c04c89cd215a1a9c35286530c9618a42d686cf1ab6359445f8599056a4452367c6a70d9e22fc15a89e70bb6445245fc6a323211b3e1078061058a1a9c8bc8e3704b644543068747056a1b3c16e875b21c20bb406b8d308fdf1b4c04d90ad01320b144e687ef117e333c67185a122e522fe4e680990c9642b432985b5117e1a9c3528629182d22fe4e690ad01321b4c1b4831f01361fbc02f8083058a084c87f47efa15a464c3f78da11b060b7415190e106da083469881c303d6078c06b8e331a1210f404091008fdf017c1b4831f215a0b1435186530c9616d48c680c305ba0ffc6b58d9f005610ec2d090db117e097c888874b0dae1c2c3f780af05d617ca8c6c6a30caa192c1b680c103d60ffc267802d054646346b551938d463394668919185ba0a8c1b6802d01820ffa8c6cd9f1b4e168425e8bc0a2f71a8c1fd8c890822387260bcd910c1a35fc2cb8c16a2e3035c0698c38a1ff45c405446d3a15a1b4c2e1917b010a0264162821300c243fa8c5c34d06d11b4e85680990136021421b917b231646348c886d32186031c06b80db01a6033468d8da3188631e40ee8185008a025c232820a8da7430c8c981c722221b4c68d519380c20b1485c860d1b551b4e86181e3215e03ec6538061058a06a41b48c79063e00e404486fb0dfa1b3c36987470eba097c17685db0bbe27a28c8d18d231645ec03090ad086e021404d8099058a1a9c87a9191056a0a0c6d58c430c1a034c85c81c7222206a468d5191a1ea46348bd90ad086e021404c89cd0d4e1a9435186530c960b7415190e10052083486d918f2202035c31485ad1a7a18342cc8be1182e0f7c04a8b54a31f071c0e68cf4a31b45ec8568437010a026c04c89cd231a334416e82a321c200a41068ccb21b6035c66381c5220146362e1918ca25344a4176518d8d4e1a94329864b0c5216b4678860d0b32305a8c5c9cd0136450a8c0c03300d945ee85689cd0132026c8bd8d6b0b861a9c35286291b221834598517b999e017c21b8085058a0b74151802921b633e40e690e11a32035c8bad0b90c1a364204dc9cd215a079c04d917505ba0dc41988dd70b4235ca8bccd830b4238628bac09b03ce43148568099058a273435386a50d46445c8ba917b2302360c8c391790bb6179c59c862d227e10fc29d8c7707f635ec01e840105da4626895808ca307205437e50b9a1720bb28bcc9cd0132461c856918322f1461e06d80cd230b361c89f8c76a2f342b404c82c505da1d6c3679178a307183c2ef8d87227e43d44f4518183ce431404d917b22ea445c85685a10426018404c82c51c3243fc85685db0bce460489f90f5134d460635386a50c5a2ce28bfc31f015145f667c85a11a0d45ee85691750b861a9c4d082b50482284a8bcc753053145de81c87d6a1ff0a5c3aa86d30e9243fa8bac09b215a27346b585a11b3d45ce0418061042626fc8b8c2970e9245be40a8754a2db01844df516b8bba2f8a8b4cd8318b226fc069907ca2cf07148b2c0af0116456638388130df5384e02880968dbf2cbc2ee8b288db71aa40228047037d026e04d9157217e4562143c0311bd201c412d86ef002e1b3c3bd83c08137079c862809b21ea273432586530b6a42b404c86a3050e1b6c70986df087e0fec233911593be27b64f285dd13c11b6e35180d701a603346388c2b20a627b2143c6db01b60334647409b939a192c32985b503ce431404c90ad01360a1c8b291150db5459636f913f887e44fa36fc2c50d46458c36f80d701a630e461a8c5920ce170c5ef5163886e10ec70c46df9c1a1b7c8b18e188dbf45944df874f1bd21b7c62c8783229545966c191638b862ca2371c785015e1b8c3884de98e8e1d3c36786df0dde1e0c88d4287939a0a1c706864b0ca616d48568099058a35ac6cf8c430876034c6f480e322c6030c89f8da107060f043bd87830d9e1b7c377874f00e2001c12d516383ce431467d911700ce0dc4062831f0882097c6d3874b03a2458636b915f8e1602ba6f4c6a70d4a18b46f4428783ce0b7414f837105520cc41434de99bd2368a8aac0af0e0e1c2c36786d70dde1dfc88dd11b00e1026e4e681e7218a42b404c809b1c2645528aec0af07821c2c8adc8030efd))) (q (ReplayFast.packedGroup 6 0x43140f191d719b6076490ccccb06ee33528ebc1d900d648648eb921781a245c468f51d7814607640f290c50386030402e9217059a42ac6758161193e34e40d58c7100fe44b43a787c923ad44b605f80a904b238f468d50ab80ba44b43e4874f04b2004c00390aaa433028c0ec81e5038602fc02e9217059a487490c8d3902c244b43e4874f0152096471e8da6a25b017437b87252259487690b82cd014607640e180bf00ba03440648c71035647dc64f8d1b02ba03cc05490b10261486690b82cd0146070c06080bf00ba48643f8870d0e9a096412f800f0b2a02bc303921b887a42d290cd217014643140f186570c96095c1a3921924262a2c325825703b2030405f86530d72463c69f5219814643140f186570c96095c1a39214a42f028c86281e30cae192c12b834703b207940e1805d0d4646a46928dff01a2058403686ef0de61bd440988030fe21c7439d9213026e2ad428c81faa42b1a8c53e52138e7a1c8c0e1805d02c204dc28a81faa41f346c1528d168147028c0ec81e3218a332c66d920f06ee4812907d0c503ca33b490381e319b60b340ec8ccb01a2070c05f805d241a02bc38388130df6483c636921180620222907d0c503ca33b490381e319b60b340ec8ccb01a2070c02e80bf241a02bc38388130dde06ac64d803302ce01b2906c08300fe3344905d1f718d9481e21c8ce2814707640f180bf00ba0c8c8d48d2501a2058403686ef0de2204c40a87070e3a1bf490380a305820b1c6d98d9b23ee0224641520783c60764692816103ca37fc0e1805d240e32c40798133097a37ca904c435015d481e0f181d91a4a03440f28dff0386030402e81ab190601fc0578435085e10e48b48df4a40b36cc1918cd4a407449439852018e1e0a543acc7c90eb143be6a490ef1b2d47fe16c8606854b086c15251fd8efe0efa8fdc3ff1b791dde4018776a3f31c441e287858ed61e128fbc2a7053d45668ac80aea3eb1c2405750e9815e43a40ca51f3815e116482d8706a3e30b6431351ef80660174068806f0e2a04328e9c0d1019234640d48c76854b0a941504ceb82ba474a62fcceb18bd47b602e80c9011201bc8f5c8bf0dfd47a607b8130a3cf11fc28a84f2a3cb078c87251e381060a528f0c5f923bf194c32585aaa3bb1a9c8edc2bb0572476616982a2a3af1c3c38180af085e10d421c91691a614756892873aa3a7059c66551d18f321dac38251cf8eb21f24381422184420b6c15151cd8eb200648dec7c90db942de85b806ea37701140e04d378fe21c32675cceb199605b46194ceb82ca058c61c4c5f99d634dc0b08c5ea317188430150a588f6138485246e98dd21e8a8b9d0850a9d43d633586908f6f205c3db48099016202286ec70f015d41f668190c519b51eae87390f48f3b1eac3ea88228ebb205c3ce42978d46462c83e91bb218a46f46d98cdb00be1d7469280d7038e0a5c05f80c103ca37fc8b98d9b054643740168d7707fe0b046fa8085086a42e43048603238f471c703517381ae020c15f91731c0e180c30490b9239310e46f95173887a472214bd0c5237a336c3ae8d25038e017c6d986a90d4606940148023005603ec0e091cd1b360a5c8b98e07239210a421b91cb87fe37d28e4c2bf0106035c8e451739a4a336c354864b0d4a19548948443089237dc6ff85651be6133c2a484bd175d44a635286a7018a180c0718630852f36cc6cd82bf0106035c35180c307fe37d48e582e31aee45cc1098595052e17f43aa86092251472e6d98d9b057e020c06b91cb1c0d47368628cdb038e035c02f86a3235e0a8c04a80c3057a0b7c1fd8e071bea02148e5c437239342e48e3c60d1c051d768de90c519b6017c6d986a303b206940d48029005603ec6418cb100fe033401c80890dfa1bec40a88130e121d743a991c70546030c15e82df07fe0bb47038df50c1e10dc6fb80af20a607546ff51c7990601fc6d98d9b057e0a5c10982111aee354413a8dd0a38b0a8c6cd51bda18a195c32586a7134247041a3834104d243748de51c1a3822cd28e1c60f166146ee83e8d03166a0d845428d010692284a898c0610152096471e8cfaa0fb462c8d38099237633f48988cf900c20b041b4836d21520c7c06081dd0b2a180c67a825f0c12035c83e51bf8e9609628dec2750569462e32b864b166a268417b82ef1662462c8de90c523860d048df51c396622cd432186570ca6192c353827904fe0d1c2c68a8516420d8470185b70b622ca28decb350c86194c3538d0306c22a14680827f069e34442c68b330b7a2c828c5c36d03c634048738cf5234e462c1429193237a24628e0c361150946fe54283611ba146f66638161186946ee8d391b983c60db28dbc6750a321afa8dad17b1be946ce6fa84371c0d46c60f18370a35f0a8414f8029017e42ba8d6c03700e146ae2dc904883e7036405781f308a543160f090c4a35300c40198c83035632c28d3c2e5213f0b5c04c505585ca0db24f4c419012d206640d8819213d1c5638a88150de1274667d85c31a11271682a8c3493531a8c4f489d1138a26a425e83df1c31469635186a50d4e414c22491a38c62180a8abd15706854686329864b231d467e22180c4a33b001c038513185d2467404c510b80be369c6cf913103aa442a8cec36904da42a28cdc2e901320b941b680c10c0e465c1368368a333) (q (ReplayFast.packedGroup 6 0x48bc052812b0146195c325835d068e470490a923118be0c8c16681c3018202fc02e8a8b24661f243a7825f0b2a179c3038e54a467017439291e902ca392262fc323059a04ac0e1805d00d6077c3a6cc5f23d21c8c3f8874d225948c668781df19e948561919214a37f200c8df5215a42a144c095864b0caa2a2c28d84c914f548be052812b017e195c32586551a3243840ef83471aee36346bf84cf097a489e53d83611609475e351921506c22c4a86bd0d70ebd44ce02e91329b1703dc04091d70329029605292271b1548b60518d0301ee07bc09581ed02c203440e1805d0d521a8c352806f0dde204c38e8133096615a429b51c5817e083410991c4a44f058406881c3244e07ec39d88030de6485a913c1ef01460c7c1b483231a0603dc09581ed02c2070c02e86a30a8614dc25981330e3a204c377921782c2484e068920d80ba01d28ebc6a30e621cbc40188150e421ce409981fb23a712cc2a185369b17029418f836902c203440f780a3038601743548cf91aee020407b8361123e06ec0ca811d0e621cbc57b8d8b100620543908739026613440fd5133806a01b2893c5950c0d09766d682a51ad104be3038dce814b029435481ef014606f402e8161038604bc8f4871d10261bbc39187f10e9a058406881c3018202fc02e90ab00da0b0416382cf000e00d4877825d23ee16543038dac825f058406880a3038602fc85582c1058e33f48fb8cfa814b028c0b081c300ba33e404080f723d21c8440187310329028e06080bf0d46195c32590c503c607940ec80a323ae0294097834723a635dc6c68d1922ea48346b582a3005a0ffc6c1808506ee48546b7921323ee1fc463b8701011133ae0448c76825f475c0ec81e5218a030405f86a3044204bc44c8ceb086a10f42178439216a180c70e910fa43a386244cc6a90c961a9432a808300fe021468d8c791b42367c89f84bd099e15946d18549113133ae0978221014a475c0ec81e503c643140e1805d19d6366c68d80d102c2449c057870b221e200c0029132a24f088468d80c1017e1aa432586a50caa0b441618dad1b2e180c31085651b46133c9138d9ea21f475c0ec82211a36058406890b699d7475c0ec81e3218a070c02e910f224e33ac0b08d2523320b248f6c031015e1c1c40986fb0111449e88780a523ae078c0e1805d23da00148d481310592449a887c1d900d603448b880c9221e347a8f6c1d900d647b490b81e323da48a40e1922b80ba4432914c2c9057e36ca8f6c12f23ae07640f281e3218a070c06080bf00ba1aa432586a50caa47b488790b7015e0b241658d251c0e180c31085651bee133c6f992278a9212f457d50b780ba42da8cccc710356327a887c193052e076406080bf01a203546998c71227e4664698412f83b207940f18dff1a720ddc6f282791b8d02968eb80a303b207940f181c3018202fc05c805d0d460c7c0528d8d1bfe34e411080d102c2369c6f28083059209d46b080350422443c03686ef10261dec36692271c660ffc711802d06fa09c400c8595025e0f0a913c4331c450d7e2e18e32814b028c0ec81e30386030405f805d0d4602948e98d771a3246548ba920d1ad60a8c01683ff1b0602141af88150dfa022463b91f7243f0ddc6b7435f8e120d7c057520d814645d48ca91d703b234640b081e31aee474c0e1805d01060b248865175806200cc63b81ab1949351602e803700dd02968eb81d9018235140528435085e10e470c8d2d22f6058401891ec9a8b475c0ec81e300ba48343bd88130dde351401a921f22ea349290fcd45006a48343bd88130dde08848eb81d900ba487c68d917581a245d2910c2d11b59487e906877f10061c2c0ec81c300ba01ac04182c9245202bc068917104f2347a8ccc5c3231634fa6a2d20d0efe200c38581d903c6070c02e919904ea35146a88d1701060b249135199a41a1dfc401870b044207640f181c31b32466404192291aa146660f191d704423664906877f10061c2c3bd88130dde0c7c0c9829703b2079486281c3018202fc05c806b0d4a1a9c10c827104e648846ed80850b86487c30186090c6211349148d251b6603448cc522980ba0b24691922781a202ba912cdb91a5a0ddc6f95221818202fc329864b0b56180c35286a70c620304351921d88ce0fea906c31f23ae030405f80b900ba1a8c9069221243a086413a82711bb616541ff8dd724470df41e0521d818201743518d5b07fe48746ab4d458442366413a8d44a443475c02e81e3063e4834860822101821a8c9108da11b3e48741ff50c1818202fc05c86a31bea0ffc6f9802d06fa12f48608270a443020c90691d703b2070c060805d0d460b248878d3107fe34b490ec37d097a0efa906c22123ae064c14b81d903c6070c042920d0b86366c68d82d11b3209d48878d44a41b0c7c8eb805d241a48742ca91131aae09d46eb521f9ad209d46f6521d818202fc05c82710c0e08646b4520d810a08848eb81d903c6070c06080bf243a181c042822100ba16548898df31a5a48346cf521d9c0e34fc6d6920d8592443a8ebd0c503c6336c0518ccf03b2332c1bb8cd904f2335288dc0c1017e017430385952236338a71ec54908b1028e0ec81e503c643140e180bf00ba028c8eb8ccb19b633b406882cd240e487490680af0e16200c3a580bf0152096471e8cd0a43b) (ReplayFast.packedGroup 6 0x471e86b90c32182029406080bf0c0e16540518221222e070c02e81db03ba336c8c08df31bfe12f421c86e30789430602e80a3014a435c4e6822123020dcc86050f7818201743518e3307fe488c71150c18442445c0e190c31a4a340c6ff81db2392336c05780f70e12205439790f703864724057870b10061dfc860831f1be646d625e86cea1af029406080bf21ae180c4e691b506ee471a8dac0a50442030405f90d70c0627348c081ef01461aa490580c106ee381c9288431086e10ec8da52518146029411091172497070c02e90b8a48f05848f45163a2c638ac2198e3aa43f37fc0f48cdaa417021c0de46f38de6200c3af82eca38b1c1c057511ba27e37d286bc0a522361824110919b23020ddc02e8dff03d2336c176816121ad446e06086a30d4a1a9c88d84350872443c318511b8c12028c0528221222e070c02e911b139a471288dc0a3014a088488b81c300ba446c8e2d0b9230348a41618d9aa237029485e80a503ce08841b4831f22360afc6cc511b8146029411091170386017405787070e16204c40186ef0efe1c8488d816123d234028b4c213218d43be21c8d068e9b034c06a8d1f0c4234ca293c0bf041a084c3a640a5a42a02940f385271af735ec16782d11aed35ee6ca82cd1c0d149e90580a503b646042938d3f1af6395285ad2331ad135ee0518d130102070c02e90b5015e1c2440a872f01821a8c0ca8199002a00142778e3b07f638ac2009167192e44fc8758e448a4f482c8c085271b1a35ec21d8e229af735ec6d382130146343c04081c30182017435180af0e121c2c40a88030eaa1dfc14d85c31c660ffc711837d228935ee0518d0f0102070c06080bf00ba1a8c151802d04360ffc6b08e33006a10dc9204527a41602940ed81e70386017421e85271af6491c04080af0e16200c3bf916921de346490f8d76a1df492c0f381db017e083410791c5054643bc927c3771a35492e21e81c300ba0204057870b10061d2c0f381db218e09642d0831f1be6492c698924d89de475a925c37723ae49262778dbca48f02940f381db014647b26bdc0a503ce076c29380a31af647b66818cf506ee33f2293c43d2416028c0e180c100ba1a8c293829723da445c4e880af07fe1c2c8be8d0706fa200c922c77f078147b605181c3017e01748fb8c6f00fe47b2920c0af241f1c1c40986ef00e1149e21e920b014a076c0f381c3017e02e402e8081015e1c1c385870d1026200c3f886ef0efe1d2c3e28d7b22d2490468c8d251a62346c90786b909de0a8c8998527005244b40ac84b3063e054a920c43d2416070c02e8081015e1c2c401877f1af645a438687f10f8a1c1c40986fb014a079c05f92450d7249042778da123ee48446465245810202fc6cd91f72422320a920c0a503b6070c29185471b4a028c05f86a923ee06f291dc4ef162548d63518d9b1b421ae42778be2a2d3030405f805d0d460ffc016837d054635ac8a28d9e9af710f490581c300ba0204057870b10061d2c38388130df602940ed81e701821a8c329864b246a0fec1ff85b5080248ec1c3844d227e35ec92091689af702046bd8c77006e022a920c05d247b16844df523b81821a8c05281e703b610f40e1805d010202bc91a83ff06fa1c2c401877f247634648a28d2ca477460405281db0d4a1aa42b286a30182079c21e81c300ba0204057923507f6100438388130f221bec91d86b9165e2c742a491690b42361a91dcdf70a92114a91ac6a3240e0dd49208df4a40f1a8c903520b814a076c8c080a3017e1a8c06880d30192035467a8d391a7e347c6388d3323ee44fc68d9207a48234c2052d181014a028c0e180bf00ba331c6678ced010248ec903923519a2491467982cf247a431c06980c924163352922c0a50146331c8c08ced018202fc91a8cd1199e0a7c903923b0102070c02e86070c06165492190c705820bdc66a50c7a18e096a91ac0a5230233b49038ccf2476028c66380810386030405f805d058e48d467986070c06165412d874f0f921c3c057924381a6035466a862119cd48d60528ccf058e460467692070146331c351923519ca4906277923f8b862c3291ad23b0146331c04081c30182017435183ff19c60df41c385a119be00dc1e0877d0efe205440186d10e16006405780f501a2032464d8ccb036231b28c0c0a503d2333c0f58cdb03be332c32b864b068e030405f86532382475c91a923b0146331c04082cd01a2070c060805d247e1d3c3e4870f0dee02bc1f1843108764604672523f859a096c91ec5a119c548ee05f820d04260a8c6685235a31e33ca919c03500e148be21d8d2ca42b030462fc0bf23411d361518d1a814b029405180bf18be430c3a68d0321c233d2861c1df03d634923a6c0bf0256029462f9215245e03043a69233246a0b0416382cf2186481291cd0f71be948de0048070a46b471407b805d246e096c3a787c90f0648e46fa84ef246948e606086a307fe37cc1be84bd08720f1a91bc0c1017e16543038e070b4237ca91ac08103861cd40cb4801902e200431f5233a38a070c02e923304b21d3c3e4872523d205946fd5233818202fc16082c7059e36cc861cd9b1c0e48cc14f474da45e029406080bf21c20da418f874d05820b1c1678d1f1a3634fc861923385ee180a3a6c05d0256070c035874ca42b37fc8708d3898bf)))) (q (q (ReplayFast.packedGroup 6 0x339a921cda718f2368c277913f1b4147ee32a836303be192c0ed84cf025e035406980c1017e1a8c301924323f6494c31092491b8d494e3518e3f249312f457c51fb825e034c06080bf0c060d8c0ef80c923f6481e3108c7d1b8e44fc92451fb86c604bc06081df01aa032403586a31c7e323c2778e2d239b0fec20983ce87bb365c3108da286c704bc06880c918e20354699913f1a6202941108d1b06c634fc2e186a3239a0e045868d2907ba106457051cd825e03440648c7101aa34cc89f8d31014a088468d83631a7e170c0698d1f013e028c88b92071a7207a466580f70e9a09cc68b474d80ba00d410891cd05350d8e09780d1018202fc3a68602825f0d8c09791fb0149492e925921f99da13bc67251fb84f2375a89ad135059237ca89ac2211b3d430640186d49b1748849324cdf80ba49021b1c0a3014a088488b81c300ba0d8c8608cdf1a2633ec92f82cb015d337e9298363014a08843518cdf161a362c0f58d9b1c0e498c861c5c31be9362e35191fb19be2c34589913506c6028c329864b03da42b42f385ab1615337e89a92530386017466f81eb2186362c66d4cdfa3f644d48608363014602941109117038601740f690ad19be02bc165921f01ee334266fccdf23f744d49298363014a0884351864b0caa07bc0ee81df23f6366c703926319b6133c25e8df50b8613bc5d152659b360b2c703521f814a088405181c30182017435181ed215a0b2c68d8cd11b4e12f427792551b421c8c1ff87f106fa1e041df4cdf8e16200c3909135014a028c0e1805d03da42f46918cdf02c243f48f44cdfa26a03043518ced09de33941ff921d070e337a89ad25321820d8c05180a50442445c0e1805d0256079c90f8d9b1c0e0b2c0578709102a1e2493191351be9498e05180a50442445c86081c300ba494c1b18e071b360b2c05780c10d4649861ff921d070e37ba929d0c106c6028c0528221222e070c02e9221015e494c92fc36301460304351923907fe48741c38d04a4bb10041fd525b82ba01ba92cc40108a5495e0ae8132a4ab01740b08132a4a7028c0528221222e43040e1805d06c648840578709102a1cbc38388130dde01c40028194a4a303c40ca524b81ee065291dc6550a26192c26786a316262c1427784bd19c948e60528221014648b614b89d11a250fae2e183eaa4430b249105223815e487638388130dde01748d650f78d5206f2860c3630146070c02e843b0872344c72a81df03d234fc6798d8b82c2362a1b1c12f018202fc03586a30c0618841b18433085a38b4388c3ff070e0f3a1b1d0c1025e030405f86030c421824303859501460294110911703860174351920b243a1c441b183c5078212f41be838307fe33940ed8d3086c7445c0e180c10d461dfc3c088030fe21c2c39180af0592346c67d8da303b61154668840101ee12f41fd81391b420d8c91d471180ba03040e180a50442028c88b80bf0c0e1654860920b025e180c310860921ee077c6d387111c7d43de90e805d0182070c05282210146445c05f86070b2a4304905812f0c0618843048d1b1a661c461648459015e150c388878521ed487602e80c10386029411080a3222e02fc30385952182482c30186090d46488c90e84590a8643dc3bf878110061fc43858723015e0b2467d8da703d214dc66884b302c203dc09950f780ba1a8c1e283c109660e0c29b90f6a43b430409780c1017e180c31086070b2a028c0528221222e070c90e522380ba03040e180a50442028c88b80bf0c0e1654860920b025e180c31086091c7a48766d182c922a9482e35187950f32200c3b5877f0e220f04057837d07060b241ff8da0a3e715248f950c1814a028c8608d03217a3402860c12f018202fc30186210c12181c2ca80a3014a088488b81c300ba1a8c86091fb241634946fb81db19b603dc25e83c50ef61df440988150f221cbc22a840107f648e2905c0a5217a077469151fba18637fc0ee8d38a18304bc06080bf0c06188430486070b2a070c02e86a32182144c0f5921f1bee058407b91fb07821dec3c088130fe21e44391845923a604ca8fdc0092459430605290c11bfe472e85e8de4a18304bc06080bf0c06188430486070b2a070c02e91cb03ce47ec07b90c0a39703043518df70a9211643ca88030efe0f041be8383239547ee0f780a5014607b485e8cd8a3f322fc3ca50c180ba05848fc412f814a028c0e180c1017e01748608cfd025e36cc0ee81e703d6273468f8cd51b8e181c0b080f70b2a36e421c91f9897a04cc83c83c4825f430406080bf0d461a94353812f2276373c30186311b7210cc90e8dbc825f43040978db8a38f170c14d80130329443e1648015002e06741f2829a825f028c0528221222e43046cb82c903860174057870b10061dfc06086a31b9604bc1e0837d070647ea097c0c1017e16542cb812ea1af12f435c8b04a183030405f90c10c0618248e390d703be443c05180a50442445c161924aa21f1a94353863101821a8c8fc8e23086a443a8fcc6a50d4e18c406086a3087210cc90e8e32a1af471c16186a5018202fc86086030d4e029431886070b2a435c0518221222e070c3518d2d22aa10cc90e8d30a2ab01748aa51c7a182029406080bf0c0e165486b80a30442445c0e1805d2186471c68d8d251a5a34e415f81e70872332c05784bd23f1) (q (ReplayFast.packedGroup 6 0xb8c6c682130ea549fe22386a307fe009c91fd23f0c0549ce040805d01aa10b493982bd05ca37fc0e79240a4e710b406a86030c0e18242ca845520ba45a2894c74d010201747199129057a0b6417182e505be371c6c68dff1b4e034c10981cf1c4610cc86392458b36394a894d12908861d347198081014601ac30186211b8e483c6d39245039e44746ff919306e20cdc1475245857e181c2ca8e232447034c2199154a2531d34719808100ba38fc06a842b2252030c15e82d905c60b9416f8dc71b1a37fc6d38213039e48ea8a5c42b00ba452a887c6070b2a10ac06a808100ba0b2405787090e162054401872f0eaa1dfc8878e2322d301741e051298e9a38cc71f91291bfe028c1b651298e9a388c1c1842b01aa020402e81cf2252369c16480af0e0e1c243858813102a200c3c887550efe0f042ca85ff0c1211541ef8298a253017411082a31b1a086c16680a51ac11d363a6844d22520b7c17182d9057a030c27781d101021a8c91183fb227e0ffc1be926b24de119c02e85fd0b2a49148b48d7ea48b017421c9161248949be06980c918f9491602e9244a4d70744040805d2486367c064803108724902911c2e305b20af46de8d831c6e488c70c475380e21bbc40987530529488e06984390b3645528b4c2130bfa165412d874b10061d5c14a474da2520b9415e80c309de1a8c3a68df31bea37dc1fd83ff08020df482b474da2520b8c16c82bd018613bc0e8808100ba1a8c3a6926b07f60ffc200837d070e45a42ca85fd0c1249bc6df8e1d1c16034c21c9222a4df0744040805d01aa10bc05787071026497e3c88454a2d3074404091691b7e3874069925ea2d30744040805d01aa10bc82b91691afd49ae02e8e2d1b7a360c06a842f042648ee05790c70e0e165440985fd0eb61824176512989de028c93991290886180c93392398d4649fa894c0a30d521a8c3539239225249cc9375239a4e649ac27781d10102028c354864b0d4a195421484471c3237d491c8e2d06e2133c90f923b01aa0c7c07b84bd0a2e1b3c57d82bf0aca4a068738dbca4d713bc051926b22ce0db46cd527389de028c35192730886180c93b927f87fe009c91f52778146110c301862124fa031403491a0a41f0a8c012920ea4e7028c35486a30d4e49cc223912987f60ffc0139128a4e71d34164927709de0744040805d243e38b407b80d5085e43a23a6c4ef03a2020435192730e9a111c01383fea4ef13bc051806724ee110c3018621247e031493ecdbd01da49ee1bb8d30a47f1a8c91f83faa41f1a9c14f82a3018a086c907527780ce028c35486a30d4e1d341649277088e0fec1ff9129818a0e1c8948426a4f310bc06a805d08b214541e25277810213bc71680d503a2017421780af0e16200c3bf8709102a1cbc38388130dde019c0518e19032a03c400a800524eb0efc037919d896605640a84e4f80ba46723a6c4ef03a2020493991671b3e393c3a652739c5a10bc1b15271804e0312937c4ef24d7028c933c36d1be9497e21c9154a253038489452538886194c32582e506e2181c19b85b0a47337d41729238a47f11b40625239a326376a907c0e30575459e16f82a3005a1a8c22383fe9c9f10e4277808101461aa435186a706c6111c1fd83ff080200b41be8387084e393c06f9057018a0b7c6d1436380ba3684716822105be03541b1474d887213bc040805d0d461d34226844321d6368468d924307f60344018840122ce0af416183dd0c0543ae22186530c96088416f918e8e9b10e4277808101461aa435186a70e9a111c1fd83ff080200b41be8387084e021c72790572486430e16f82a2a0af020406a90ea9c9f0af416180c5054603846cb474d80ba34c46d080d104420b7c1b1c2a31b06086c166812f9ab602960578035241d028e05f80c1014604bc06980c901aa029467e8c6f1a1644fc8c59238814b04bc06a80c901a6030405f86a306c6077c3a6917b20ae47ec0528e4f1c6648fc72a4e4f814a415c09780c901aa03043a6917b06c607743518b0d1626393c35c90c29c9f415c35180bf018204bc06980d50e9a47ec1b181db19e6494c57c84b71c9d029605f80c1014a04bc06980d50e9a47ec82b836303be07740ed82210d46366c6688da71b5a1ae49298ba9096e3692929c36303be076c3258655099147ee3018db90c42387282bc12f01920354060874d22f60d8c0ef81dd03b6034c05f864b0caa37cc92991fb1c56415c71986b9099238c425b8b04a0af1d341b181df017e0304052812f01a6032406a91fb1c5608846cf81dd1be6076c92986570c96195427785c31c92415c0b2891904022c648e084d706820d4459951fb8c06481c70e474d86c6077c0ee81db025e035406480a504421a8c3258655099e47ec3a6926924d62c3457c8b1324da170c35c925f24ce33b2936ce55097a33ca935c6550c96133c3518dff19b6381c6fb8c83097a44fc8618ba2a4d3195432584cf0d46366c6688da71b5a12f435c8ba88e9b47ec32a836303be192c0ed84cf03ba04bc06a80c901a6494c88d926724be13bc3a68dc6a4cf498c86b9265992244fc71f5263992e44fc722525f9c7638cc35c923a8e9b0294110812f019203541b181df2486076c92980f723f6027c0519117070613bc72a85c30e9a09cc6b0511b9bfe37dc64184ef2235494e90f8c6d227e) (ReplayFast.packedGroup 6 0x184472c50b58d46498c722909f887e1da692e914286cb486c02e80af0e1e1f243f980a30d4a1a9c86a83650d722cd43b485db0c4e2ce23b4c5f70c124a221b2c0a321aa486c02e80af0e1a1fc43b4870b10061dfc38388130f221bbc0348e2b1c8a2c141b2831f22aa165413882192169415e3b3812f0e9a458482b909f01a6032406a911b05ae487284fc74d025e1d9c8b090570d46030c1ff837d057a486c0e8808100ba02bc38588030efe427c3a68d9d00ba37cc8a28d76a0af1a8c06183ff06fa0af432586530b6a0a4c90d81d1010201741ae82e720ae02bc06480d522f6498c35c8b2f0b42461282bc64b0ca616d482b86b9165e2cd42ed82f31671415e38588030efe192c32985b5243601746ca8e2b20ae146c1df5161825e028c8b0919301a2034c06480d52236487491ed0d521ce34ca8c9c7670e9a45848c99251243602040e88d9d05960174057870b10061d2c91e80991aed494604c8df2a3271d3490d808103a21d9c8b08d9d05960174057870b10061d2c3bf870710261e44325812f0ca616d405186a90d4a43548c99247165e2cd42ed925124d737cc8738d2d0aca4a12928c5a11c7a35dc8738d18a48f028c582924186da37ca8c9d1931c3948e61b68d76a1ab1a8c86a51938596028c02e8d871bee084c2d08371063e09828b0c74d025e1d9c0e8808122c21ae459a864b0ca616d459785db16721a9435380a32472464c3165239887e48e28c9c6b9166a192c35186530b6a2cbc2ed8b391106028c35486a723260fec1ff80c5247248061c380e1084d464e35c8b350c96194c2da8b2f0bb62ce435286a7087e189a8b0d1610192035493151619b2a084c164921b00ba442e90080aea1ab10fc077927107fd2c1602e8b04a0af2cbc703c59b1cb12c16351851b0a2e0efc229837d08020ff23b3c0a30ece2c1411090d51b352c163a687671b3a486c0e88081160a381c15e82dd05a637cc6bb8db30b4238c606991549c0f2c143a687671b3a04bc05190611c0e383e1b68d7a9c0f1a8c151802d07fa100414f921b03a202047184d9da15a381a582c767025e1d3490d81d1010201746d68d6b1b360b3c6ce906122c22c126cec74d1b5a35ac1678d9f025e1a8c06183fb07fe10041be905724d52c1639080a306e20c7c8858cd1232636623b3c12f0e9a486c0e8808100ba1a8c3b380c3057a0ffc1c38b0504420b546ce8d97006e034c9204b05825e1a8c3b380c307fe00b415e8e0f05a60a84582924381a6035490ed26f227e36fa582c74d0c961a8c09786530b6a0ffc1c383fb24360744040805d0caa02bc38388130dde46b435c921d166a2cbc2ed8b3908d62c7428a84c51609487635486a723c3025421351ad80ba46b470a4e0f8e9a383c6d64767825e1d3490d81d10102017435190610ece088491080af23c214ec90e8d9ca3c308846d691bf8d7244a635286a70c4e4a22830c0a3018e034c06480d524860a8c01280c5087e36fc8fb8c8e8ecf1d341ae8d7b0d4604bc90d81d101020174057870710261bec3b38e0f053e0a8c01683fd080238c602e80af0e0e204c37d808f012a31dc64485a122a9383e35c874d0c96194c2da8d9f1ad6168459747678102028c3518dad054600b410d83fd1ad210048308035011a325a097c4ef025e4a2c277812f0ece0b541b98dbc8ecf1d342778e3b0d72383c6d0812f057a02ec90d81d10102028c02e8d83042644a405780d11a621d9c18f8323243e376c0bd891f029e03e4718816b19711d9e02e8365237e1d9a894c4ef1b06084c04092009c1f04bc15e80bb0e9a13bc71d921b03a20204051805d05ba08841698df51b0636f435c80d3015e1c2438688150fe21cbc3b48365063e0c8c1bb921f1bb634c40bd9251029d04be707874d09de38ec90d81d10102028c02e812f1b420b2c89491e11bea0dc418f927d015e1c24385881510061d543909247250549f606880d3250234c28f0c6b911060314077927ca2531d342778e3b025e3684165921b03a2020402e9129015e03440698d311b7a439c6fa86b9251238648f08e370b2e2cba894c74d09de38ec0978da105960744051805d0e16200c390874b251a37d41b8831f2252360c923d24713994a3638787c90fe638ec165921b0d72386471d92890c1217dc2cb8e36a5132cd4329864b1672176c943c5ab165d49ce71d86530c964a22097c74d09de38ec90d81d1010204bc06980c91b7a47dc6464e0f8e9a13bc90d81d10102028c02e8e2d01aa49cc15e80af0e1a1fc43b492871b42383c945d1a71be9383e05a84ef1c5a38ec35286a70d72383c16a928a9c1f13bc7078e3aa51316d48bc8b2ea50f38b471d86a50d4e0b741698df50c5a36f435c9288a4e713bc71680d50e9a38ec90d81d10102028c02e9273025e368416580af0e121c2c40a88030eaa1c849418069250e37d41b889cd063e491e19b90e7243e491c69852879c5a38ec35286a70d72031494380eb251718b46de92898c1e2ce2943ce2d0d521a942b28d31250b152458e52839b06084c1658081052904be02e82210546360c10d82cf025d49ce3a6844aa25301740544e0f83a20b2c35c836509de1aa43528d8306ea0c8c698921f1bb605ec2af820a8e9b0204051805d0d461d34894844707f6459c1ff8e230802369c1be83871c1e00dc9398e3f227e3244064927f057a))) (q (ReplayFast.packedGroup 6 0x38640978e4f238e1a8c05184290a7a10ac1ec83e315c249648b182e32449496621492510ece458a928c6a31c3a36e4923d05306ee34b2912c60308d638728e3c6a3086610b48b18e2d20a649dc69882d906ee36f28d6c6a3014614f42a182e323124694912518985aa0ba48fd86030c1211628bdc4491c55393e03682c90102073c02e80af0e1220543aa870710261bbc7278294a0c30b240e78081238d38562a184589a8711042248e4486c7017435183bf23a6114a036c1cf025e0204351806d088a0fec1ff8401005a0e1c1b18dc322ce0a8c1698e151c5636e47048431006e45ec8c48d429c2b10ec2168e1524c646b401b91eb0119370e3518445014614f41fd8d9f085a11946d143638d46028c222854109660ffc1c3837d005a0d7402e83630442459c1518d7b05a602bc383870b1026200c377877f235a418402e83be86c71a8c05184450a7a150c1ff837d07f6100402e8d9f24661dec3bf881310061e443858453015e368c15e927f244101b6097836322c6370c16881cf025e020402e80af0e16200c3bf806d044236846cf8383248e48ce051805d0d4648ca923c2210882368c8a585971b5501b66e182d1039e04bc9238c7500da04bc0e7808105a2017405790618e0e204c3ad8db91a870b4435182ed06ee183c675cd2d20a63872036c2d10102073c02e80af0e16200c3a5877f0e0e204c37780a319d6360c8bc825b04be083400b8007063e0c8c15183c700da339405d84b320c133ae040805d015e1c2c401877f01461a8c1c18ceb1a86030c919c54109660efa6a1c70710261bbc02e82a3043648cc6a14ceb87060174057870b10061dfc05186a30b420f1c259854101860a8c10690c698eb020402e80af05a60a9482b82a3041a31d46754d5781d615a2675c70710261bec0408d57191200d40444c7581020174057870710261bec63a803519d6484602e915498eb1c1c40986fb0102484463a524785a202040e7805d015e1c2c401877f1b4235ac6cf92438146017435183830b420f1c8a584b31b46454e22085409b8704bc1b18e3b22c636b4110835d1af6073c040805d015e1c1c385881310061bbc3bf8e2b0706028c02e86a3077e01c42598031006a150464b8d690186454a1b1c1cf0102028c02e86a3089214f42a18dc304420b8c3018d9f23ee18241b1877b0efe204c40187910e16116405782c307b9370e43e912723ee370a90ec323215547de89b8e191b3e10ac8758e1ca26f10cc2168da121d638b2893c2c3059a35ba6e1c449039e020402e80af0e16200c3bf874b06c6367c6e182df224d370e02e8d7f1b3e0b7c89b43638d46028c2248541096601741b18383077d0d8e6d090eb06c521f622487678ca6192c16c918e8e9b03ac062436586461b3a097c74d025e0d94711876710fa1da46ff909f1b86447284fce55213e0b2c21d808100ba472e10991558b42431a3b4c87d0102073c3b4487d8192035493247699caa0b2c3518e2308760174057870710261bec43e8dc722aa44a471f913f087e1da464851298d4a1a9c226860f0c5a2ce42f38b3090fb3954711843b05960174057870710261bbc38588030efe1d2c43e8709102a1d543c880a305aa435471f912922d2165c729512985961a8c1be801707fa0a6c20091290bba115243ece550596388c21d80a300ba194c3258d8d0b6a084c2d0826110fa0f041e2831f064600242598ced00de41860ac81548ecf1d340978e551c4610ec0408da70442363416785a120c21d9c6ff81cf239541860978da706ca034c83082d31b8d472e8aa8e2286cb1d340978e550ca6192c719836501a603246e38c9120ae369c2e18e230b56394c8c2c597165145866c68e550ca6192c711911b8b6a43ce2d08b28a0af0b4c8fb4365825e38cc1b290571bfd427e8e58d8ca0af1d3404c8b05814643923b3c0a321e50d963a6812f1caa10dc040805d039e0b440578709102a1cbc3aa83650442471c6d343658e9a04bc72a84370102073c02e82d1015e1c2440a87551b1a0d946d385c304260a6a1b2c12f0e9a395421b8081039e017416880af06ca0dcc6e343658e0e204c37d812f01020b4c8fb9211192104be3a680a3025e1d9c82b8365160a034406480d522360b8491e89cc960b1d9c3a6812f20ae0d946ce82cb24360744040805d0d4602bc383870b0e1e204c40187c90df61e443bf87f322c227346d98df30bea37dc84f911a8beb2c1430789e70be945863a6921b010207443b3812f20ae0d946ce82cb00ba02bc38588030efe1c1c409879101460b5486a90b50146435435486a5248e2cd493589e780ba1a8c8a285db13cd451602e86a3228942d66fb90bd1bbd279e22c84550a2a10041df837d07f90d960e8808106ca0b54921836505aa0b24149921b00ba1a9c05790b50e0e1c2c35c881310061e443bf916113ce44fc15b89a686cb0d9406480d524c61ae48c280d5014601a406380c5087e38748c9c5971c854616329864b250d0d9616480690d46486c051805d015e1c1c385881310061e443bf8365216a1ae48b089e7087e0fec234c4690189279e35286a70c5a36fc4f38b38a2c32cd4351921b00ba1a94353844d0c5a2ce42ed860f1b7245168b483c506fa145492c83fca16b486c164805d015e1c2c401877f0e0e204c3c886fb0d4a1a9c7158dcf216a1134582862d1672) (q (ReplayFast.packedGroup 6 0x4a9602e928ca54710bc71152a180ba02bc38388130dde01c400390c6a53f0a7c17cc2f901894a7638488150e5e073c036808103314a6e03692998d46388c71592978d722c4a63bcd6b20ae31da94ac6b917c54a4e22686a50d52159403686a31caa4a4669f928f8a922c1a946c3bf078a0df41c1924122f238ea945c59b1c05499e64190571b3504be09783bea4a70174384870b102a200c397877f07b20efa678c44d00d60f4a63acc750b36363425e8cce98eb394c25e8cf087b3073c0368081025f00540ce406d814604bc03683d901a2034c06a924321ca464a1ecc0a307b231d48728098a16b02bc891813287b301b41ec8df320ab028c82a4c7587b201b46f943d9825e1a8c0518c750a8212cc036808100ba0f6485a926724a636744e6843b1b6637ec92182c5038a05b4944c0af0e0e1c2c40988030dde1dfc0378009077d494e351812f0146150403680810c961a94353865505c6180c303923d0b2a18c48d2927f2506132c9298db32452488c6fa5267a16a0f6463a806d025e020402e92671b3a10ec9198e0b0efe200c38580af038a0264921c6a32485499e63a90b5231e499c219812f0d46028c29e806d23420b946fb8df5250f11941fd518f8ca6192c15e918ea50b0df41c192411c59499e85a812f0d46028c63a85410966020402e9267246f02bc383870b1026200c377877f246e0efa933c06d025e1a8c0e291a105ca490e6fb90531a4942d61ec86a3025e028c63a853d0a861504259806d00ba10b485a91fd1b3a27346d9860f08b21e54401877f22520f128fec2e31c1d42d61ec86a3025e028c63a853d0a861504259806d00ba41746ce864b0ca616d49219266a0bb10b402e8e0f057a0b9416f8d9b1aee084c6ab83bf06fa0e0c9208df49aaf1dec3c188130f921e443a7845904b618242ca85fc87b31a8c09780a318ea14f42a0806d01020174325865507b2489416a8d5724c641746ce9163247a0b2c94180af23fa42d46fa5283832607148c68d2524e30cdc1b851fd870612cc02e870b100647f291ec2210d46150432586551b3642d61b883370995417616a86030c4242d26abcc75025e1a8c051853d07b2113435486a51aae4a02707c42d0c06181c30483f58b2a41721eccc7500da04bc04080a300ba1d9c6ce843b07ea383c919877f10061c2c05781c507b2498c6988d2505ae48f2931c6a320a6439c6fb43d980da31d43b38d9d0876020405183f51c1e017409792330efe200c38580af038a1dec40986fb03261aa435183d724e2446c043803101160f7c93183d8a46710ec35180a30a8212cc02e923306fa0e0c92091790789490635183fe9c1f0af47075233887648ca1fac06d18ea1d9c6ce843b0d4604bc051853d0a861504259808100ba49041fa92850b424a0c6bb82cb21ce02bc0e28d18a50b017463a812f0d46028c2a084b30a7a150c03687671b3a192c32985b524cd4a0e35191790b420ffc6b5802d23b1499e21d86df20bb0f1482e845887eb10ec35187070e16204c40187910efe114c1df83c508020df41fa9178a48301b463a87671b3a10ec32586530b6a1a8c09780a30a7a150c2a084b300ba0e0c1df877b10261e4422c845307be48e63048b350bbe447a63ac0a3018601b492080a3018601b4097844118ea0db46fb51c38b86470a63ac06d025e111491c8c751bea42f46ed4c7580da04bc2248d9d18ea110435286a70b862cd48ef8b290bbe189c598523980da04bc63a84450186028c933812f0892192c32985b500da367406180a30b862ca42d0923898eb04bc224806d18ea4a0c11089cd1b354a0e097844908821a943538c750c5a01b46ce86530c9616d488f92438b4244a46b7511f8dbe2caa882c60f2171382e16282cf1add31d60368c75044244146cd4c7580da04bc2248d9d088a110421480c30102028c02e86530c9616d49338ceb18ea415c6cd8d6b21ce0b3c921911f0dc531d60368c8318ea439c0e28c7099d71aa43538087080a108c5708ae70bce2b7a63ac06d025e11246ce842918f231dc1678c7486c700c41c1840501161bfc37e8803102a1dfc3c9836280db04bc351806d01a203547058ceaa4fb170c54251cd88823872705c12f00da034406480d524fa034c8c9911b018e028c03586a31c164a04938913f23994a0603482d50189382e09784451c1549f63518c8f20a631c2938c6a30ca6192c3b385b524d6414c6988d3f1a32170c879526b9c5a39142e183d8a3271a8c68f90531b7d446e351906120a6346c82b8c70a0c3323c82b8da29c9f36b482b8c969c1701b406a80c901a60284097805d0882350c7168dbf191e0e0c82b8da30ea620543be919307811d4e397875520c10f66329864b2236361a036c12f01461a8c03682c907b2111429e8e4f1c161d4c912925124cb1a94353844d086238ac704c2e323451d4e351812f088a0ffc1c38e09010235fc109803700ba1d4a931d0530379382e72786a3025e028c1ec84450a7a01b435286a7087610b493186cd05c6489493f91a28d9b1a8c22283ff070e0df40158027014614f41fd846505920204051805d1b0e382c109803700e21bbc40986cd0e8e006405480f501ee0c7c65d8ce7029e05dc6ef52638d4604bc22280a30a7a49661fd84651c89489635183ff070e009c1fd86a705aa435406280e120c90f660978e4f238e) (ReplayFast.packedGroup 6 0x2f9635286a71c110f66097808100ba0f6491492ac9753020402e812f245202bc38588030efe1c2440a872f0e0e204c377806d01461a8c43d819d01e2005400280f7077e01bc8ce8cd487b304bc1ec92af224e0b046bb43d9825e36cc6cb916705be0f62052c44d025e01b435186a50d4e02941108ba9139a18b46d290bd039e4afc6ce8d9b088a183c6fa85c317c942f609780a504422ea44e692c69b4b1a8c6e78b0d162617745874ba9814a030c051844917524afc938911c9753030c051836d175133c66e384bd19a92ea6097806d010201745d4922925812ea622480a5044204bc040805d1b36369c5d48d96814b1134097806d0ca6192c35286a7014a18b42da8da5217a073c6ce8be10c1e33c46d94be18d462fb45f285e717c133c602e8d6f19e216846f450bd825e02946d292ae9c1736cc9628dce9b4b35ec70580a6814b030c0518449014a0db495f40a58186028c1b680a499e3028c0618371063e44f46b740a5889202040528d8d1bfe0b3492292a0814b111c061812f010201746d28cf10546086c1ec8d771b66354416080a487b31134097808100ba1a943539127015e0f64856c595213f18c42ff4da5888e030c097808100ba48a4057870707b2204c2ca87910bfe182422c92bd217236ca678c12f010201746cb8d9b17530b0c05792530f1312d46d2412f81460ba467882d5025e10a42f6878923f6486c5d1d2b71c451e262f6842905aa10cc21c871121aa462c8b147118d4638fc71692250a7917b621486a3085a10ac951853d244a3862097ccf105aa028c388812f039e4a0c8739263257d04be67882d501460db4097871119e20b5403482e900da028c1f591fb0bda47f48d645ed8bda37da3a6cda30bdb03bc06243eba39a0f746f992c51c450f76715833788863872097c71119e20b54110806d0102028c351812f06ba0dc485e831f066e0f7495a90ad0e9a03dc2f6909f0a8248f425982cb0d9d0f760978cf101460b541b88337063e439c388822100da020402e83dd215a1d342f6909f088211146d18e2d05960faa2f6c64b0caa144c26785ec8e9b04bc67880a305aa0dc419b8711044201b4040805d19ce334486a82cb19ca0fae05783eb25521c222f6c0810d4603dc25e8ba3175217b436743dd8d52192c35286550892110c8b48565099e4b2a097c71119e20b54110806d0102028c02e874d07ba362c0578709102a1e2489a812f010233c411082d50e221d341ee806900da028c8fec6a316261ae406280ef1c890f76174805d0c06181c8c583dd0b2a37dc94282c922b945a622484431c7d1d363888cf1044201b402e874d258d44d66cd8df71b3a43541f58df48e9b02042218df72586368a388ccf105aa01a405192bb0e22073c3a692828ed3132c2a04711a59a4aec678808100ba1c4489a80af0e0e204c3c8876922d246b6110806d01461a8c711853d1c5648946cf8b0d2313170c70c5169a35a388a3b4c08100ba33c43889135015e1c1c40987910ed2482c6f94769a57633c416a8069014646242a4874d1a591c4695d8cf1044201b404080a300ba1a8c8b487111b1602bc38488150f1204bc6cd8d9d1bfe0fac29e92251be904be38588030efe1c2440a87890e5e33c4110806d0102028c02e86a30ed21504259812e8ed301b40408e551b4e1da41f58e328e2333c416a8221221e1c446ff510f8146017435185410a7a12cc2a191fc8e23113403586a31b4e443c3888e32a2d34aec678822100da020402e86a322d2362c0578709102a1e249058d9b1b3a0fac9308df4a4174aec67882d500d2028c3a6851300da1a8c94b9292a2d34aec67882d500d201b4051920b22d21d3469251698a2645a2905ccf105aa4aec30385950c061824110806901461d34226808100ba01ac351920b257202bc38883d8a417482c71e52bba5764b3667880a305aa0db21f5c38307d5427e84f8da6a5971a8c5898b070a322be2964c1cf1be54b163519296a57733c495d81cf25894aee678822125764b1e6c592aea58b09e46e852bb99e20884036808100ba112495f92bb1be6367c961c2c9258302bc38488150e5e066295fc1cf03a237fa95dc08100ba4afc05792bb25820b246e852c199e2088495d8d98a2d3113435486a503de15242b29168a57f4aec223844919e20b5438383d9102616543c885ff0c1211646f28dd1257b01b435192530a322c4a95dc27919e14ae669282c91a3545a63518b0687b31c2c401877f0e122054397914b22d20f646fa4cf18146439467852b5a316377a92cc2c7015133c60368cf124b237dc95a842925714ad667892591bee01b495a8dff08824ae295accf124b237dc03681d1256a4ae68c58df3255736746bb86a30ca6192c955518b85b2462a95accf124b237dc6bb808100ba10fc2218df51be635ec94ecd9d070616848ae525999e201b494e8429256a1d9c92c92b78d4610a4051853d22c64a1c70e52598d4610a4051853d087649648b152b5a56a486c72a843b25314ad62148766a56705b40fd52ab8b6a4aca94ec1cf0102017495587671af64a7405752a79c7e369c07792a6a5574aac6bd92b0a567168458552b1839e4abe040805d255b02bc38488150e5e01b40cc52ab839e33c4040805d088e110c7168d871c3a0e0c16680af0e16200c3bf83c11c87166c72152a9902a1e22953c2d30189))))) (q (q (q (ReplayFast.packedGroup 6 0x1b422480a5088e10a41ed82c901061b3416c80a300ba1a8c05787070e16204c40186ef0e422e8c3718d0b22d243140d28ce701e203ec5d4c4bd24ae32ea5d1c06d014601743518d07218a069467180fb196e2c16019925a8dc701b4051805d0d46029c6848e33218a069467280f101f612f492b8cb88bdb43140d28ce501e20c8c8da43db8d9a0b6403680a30d521a8c37183db0442368c67d85ed034a03ec58292811623038407581c0960b01b467d90c519a21a8c05181a501f6329c0ae8033052e0174223844906be369c2f589cd87ca21ee25e806f0e9b0efc388d0ed0ddd1b36221918a825f01b405186a31a0604bc6cd43db8ece1b8c16c806d088e11241ed85eb06be029416686cc8dc7032406a90608d9b021421482d900da0174057870b10061dfc0538d0b22d2390c862911319cd17ae03680a30d46341c0978d9e87b701b405186a319f204bc6b5435f80da028c3518d091b4204be8a081a4814f01b414b83df013d02960e981d719da4314687409f810a017404c80af0b2a1c1c2ff88130c12497a04cc05d010a1b8c8a5406d814a0344069806d013e347c04c82e521c1027e582806d814a035406980d100da027c05391931c16371a053c12f014601b405280d30192035404f80a70d46194c32583db05aa43541af8d9d1bea37cc2e18e030b56165c5ef435f814601b405280d30192035404f80a707b60b5486a812f018e1a8c5869281088217ac962835e8bd701b404f83db0d46190c329864b0d4a1a9c13982790b1a39642d5869b16122c2c2dc8b1088db35dc6ce86a30ca6192c2da8df30b422f7a1edc6a301460294063806d10f6035404f83db018a0bbc4cc43db8d462c4c58686530c960fac2da8b0b0bce0cde7038d94825f01b405280d301aa027c068812f2326365c110905d1b7104be051806d014a034c06480d5013e029c06886530c96393c88d9267025e01a411082d51b4e43543a683eb1b5616ac2cb9234825f02940648c7701a2035488d809f1c9e028c036812f25321a8c329864b0b4216d44528be30d724a9a097c0a300da029406980c901aa027c05386530c9616d494d85a10d462f7c5f185dd08c22f82053c6a30ca6192c6df8df71c8a41849628b0d162638fc2e185e71c5a2c2c22287110b69027e053844323160294069806d1b66475c05180a70886462c05280d501a6273403686a3018e21ec06282e31ade027404f919c814f029406a80d3018e01b405186a31b7e0b6443d80c5014e09e46ef40a7866e1a8c329864b1b0e390c2d88b0a814b04bc052809920aa0296053812f00da1a8c1ed921b1b8644740528b0d162617ac89e40a5814e0f6c90d80a51b3a42f46ff43db814e028c8c786cd00d20b8c93f83db1be610cc6fa43db8852180c051927f00da1a8c93b8b0d07b603142368ad88d9b1b346f986cd231e2ea43519247232a01b45d180a723ae01b48d18d8ca32b2e8c03680a7232a475c03691a3815602b48cec08100ba0c7c054874f0f921cd40cc46cda31e2e8c053842901461a8c21984390d9a37fc6fa92870a791b36053843908660294097806d233a1b348e3519d85261a8c3538e33227e0adc4cc518f974602946fb8e1d025e029c2148be5014a10cc21c8e2d0d9a38fa5d4c0a70852029409780a31b7e2ea417191fb24fe10cc6de4ba9825e36cc5d18db9014e02940978433087236f43668dc69747029c052812f1752486c6e1911d22d610ec5d1516b8d46367489ece552277414c89bc3771a7d44d61a6833ea23b029c90d80a51c8a38fc85ec43b256d370e89d8dce9753029c5d48d9f087244dc6e18da69753459c8fb49cd9b7e365c16f920e814f04bc053809920aa029a1ecc60d17d9029e0528ba9010201741ec812f014e08848c092ac8da71b4c6ca40a7814a2ea405380a5139a2ea60e781c524864afa4e6c9cd025e48a495749cd939a110c875918f2562366a4e6c0a51b0e368c6fb82cd05be0a8c0e7820d13990f6609783d9013241541ecc12f1b7204bc6d981cf010201745d48dcf05a202bc38588030efe029403690bd04420f6285ecdcf1b7e41742209232975304bc6dc812f1b66073c0528dbf21d60f665d48d96814b04bc35286a7089a0294214842d24ca18c41ec4da5864629f21ecc42d086238ac21491970bf9029e6bd92ae814b0f64226812f0d4a1a9c053862d014a01b43518e2b0c1e2c3a4e6c08100ba02bc38588030e9601b412c831f23ad0fd6351860f0d722fb21ecc12f014a36e2053d055014a4b240528df3014a029c16192ae814f04bc6dc40a5889a04bc03686a30ca6192c35286a707b218b405289cd014e16d488e8be11ade16848b58bde814b113409786a50d4e0f6431680a500da028c02e86a31b4a42f40e792bf1b3a150429e860f223a12cc2a183f4a17b0f6485e8221258d42f6226812f0d4a1a9c1ec862d014a01b4040805d0ca6192c6bd85b5217a02bc0e78d9d223a36ca85ec64b0ca616d46bd844d0d4a1a9c31680a30d461c1c385881310061bbc3bf874b254a12cc2a0905d223a49b403390bca23b183c5f050bd8966028c02e8d9524da01c403a800702b2096418f8154a0bb192c32985b50d4636cc6b78dcf1b8e382635c85a117c50f66052844d025e1a9435383d905ca468a1ecc12f089a02945f280a30d460f640e792bf0a8214f4259854320b9) (q (ReplayFast.packedGroup 6 0x27c6bd828700da028c02e86a30bda150425985ef07fe00b4015837d215e344c67c917d08760f1c3c187c90e9e4764036805d137e33ea2f7c2870d46028c2f685410966027c6bd864b0caa17bc86284ca8bdf458c036805d1a2633e468483650b420e0c15283c719ee1e0c10787c90e9e096a2f6c64b013e194c2da8d7b050e01b4051805d0d4602942f683ff00560df48578d131a1e45f421d86b90782231c3bf88030e1602bc0648bdf227e31ba2f6c64b013e194c2da8d7b050e01b414b80a30cae19548b185ef13a243144e68347099e0b4c2f580831622170c8bc8e3319ca1ae42f64b118d46028c0d280f1218a01b40528cf324da365419186cf01a203244f349d18c96194c2da806d0146342c6898cf91a1e0d9407786b90b420b4c46280c48bdf027c8b1806d014a35ec14382970146017435186570c9603544e890c5034a27341a380f101f60b4c2f585ef010602bc38588030efe1c849529061097a44624e8c0d522c601b46898cf91a12168404c49cd8d521a8c588436580da48b2143c28706ca030c05e809f04420f7486286a30146069401491df13990f7603682970146342c68990d513a10d9603682871a86030c14b80a30d460d941ee8d07034a00a41518d9f0b86386486a8e1c9a87030c036829701461a8c2208d43088a342c71681a50b8600a41518da286cb192c04f86530b6a0a1c061806d014619541b290d51c8a342c6c38e3f0b42431435c8ce7099e17b625e8bc486cb01b4052809f1af6030c14b80a30d46195c3258365218a06941a3802901e203ec151835f01a203242f589e70b8634c40d48c8c8bd7192c32985b51b4e21ec2f643658852030c03682971a2633e468489d1010a415c1518c6f041a03249084287818602f404f80a30d46194c32582870bd6417486281a500520d922f5c06d050e17ac052809f1af642f22f5c0c300da0a5c8bd8445231217aa85ec0d50852030c051805d0d46417486281a5005203c407d82a31b3e35fc6718cb701060c8c0ae912086bf10a4036829700ba0d7c04180af0e16200c39090610b86360c6728ba31971418602e8cf3198a2e8c6ca435f8852030c02e806b06be35ac6688085064602bc8919100a0bb01b4683505581aa10a4061805d01320d7c721cce51972382e0418dab8066057488642878c96027c14390c5014e02f435180a3034a00a432980c306cb16ac4e640a781861a8c05181a500520a8c07d80f1218a01b414b86570c960d1c053844506ca33b60e98cf319ca1b4e2e18cd086cb488406a842900da0a5c02e836510f6020c057870b10061c84369805d0b4233cc6628ba3864643fa1b2c64b0ca616d406a84290186017404c8e3b1b060d7c6728cb90426020c1b240a7a18a195c325834701861a8c05181a500520a8c91080fb01e200ac06a844d085201b402e8655014a112c26783fd080217bc0539269010602bc38388130f22114c2a192ca93cf34fc0d48c968bdf01b4052864b0ca616d4910805d1caa369c6c68ced197a020c2d0821306cb0c8c0ae85ef1591029e91080d500da0a5c02e80a710f6020c05787070e16204c40187910efe114c4f3851519e60d946ca487b9b5a16846b540a78c96194c2da922101aa01742f68083014d17b66d68d6b19a20f6e35c832315910a1e226806d052e344c143822113a211148df8d0e850f01b468982d101aa10a414b86a30ca6192c2da8cf90b420a1c4e884451a1e0f6c94a428780da017482b828718dd0f6e0368d1319f2168432586530b6a0b4406a844d08520174052844b1a1e1ae446380a7815e1c1c385881310061e443bf9144813f01b405186a90d460b643668bdf013e340c0d2802301f60f6c036907d1a061a8c05181a501f632c40ae91a900ba10a422384491bea37fc6f9838310f5027e04f82d90c061d9c05182fb2501027e05386cd00da1a8c325865508922e8c04f8d0b22d243142f68ce6974701b422480a508521b345ef82d900ba17ac04182c9015e1c1c40986ef1745027e0368449088e029c351864b0caa027c6848e33218a33942f6c4cf2491027e2f6822100da11240528429017a1b345ef82d901460174351809f218a069401480f101f627342ca914b01321e0416487f11b4e3344653872318eb12f492b49cd8cae192c13882790681027e2f6822100da11240528429016e1b345ef82d919f60b2404f80990802100c20285951a0a31bc2ff805105ee025a2f6c06d0892029422384290d9a2f7c16c80a30d4627346c1835f1a1238cc16680830bd927360368449014a10a416c80a30d46273486281a500520a8c63a82c9191f0b346b54c75870602143668bdf00ba0264057870b10061dfc63a83be939b01b422480a508521b345ef8cf9059a0264371c59b1a21029e3668bdf05b201b405186a90d46029c68181a5004603ec1ed806d20fa340c35180a3034a03ec658815d23520a5c02e8429088e11246fa8dff139a37ca053c6cd17be0b6403680a30d521a8c37180a71a162c460d2802301f60f6e58880c4814f1b345ef86e300da028c35486a3014e0f6c68381a5250203ec58843db8d9a2f7c3718766814f0b643668bdf0dc6180c30486070b2a0f6c164808300da0174351842d0ece443c05280af014e1c1c385881310061e443bf927908aa49747194bdf80da034406480d51a66323c0d48d0a8dc7) (ReplayFast.packedGroup 6 0x10ec05787070e161c3c40988030f921e443bf87f306c649041be83bf096612f42a08d0e86cb01b4051805d218a33f488b8d1301a610ec05787070e161c3c40988030f921bbc3c8877f0fe60d8c920802b06fa0e1c682803724e90d8e0368d13087633f406986a50d4e10fc2228d0b0c5a343c2fa83f4814f01a422382e3247e2f9204dc6a3013201b4051805d0136027405580a5088a150492089d109660df41c390c51a0a341c01b874d00e1026e04f91270d4601b4051809b1b72341c6bf80d3218a069407d8bde8137027c04c912701361a8c05186570c9619541b190c5034a0d1c01583ff014e10fc2228ce71b0e391471f84cf06461ae425e8ab086c7449c04d806d00ba344c67e8cf922fa10ec06992a11bd2003c12d409b80da028c02e844722ce49040158387215e341467e8d0719f233ec01b80d300e21bbc40987470dc626fa04cc06d052e02641b1822106ca4314676809906c608841b286a30146069407d809f118e4314036829706be488404d805d078e38ac6728cb91b4200cc0ae8083216e02bc2149265243638b4719905306ee48ba1e3c09906c608841b286a30146069407d809f118e4314036829706be488402e8085078e02bc21a84370856395489d8e44878f01b414b82210da6017438388130dde0f1c2e18b05194d0f1e38388130dde01745828cc486c7026c82e90c506c6074c6714363813e026404d8d7b20ba1a8c05181a501f6231c8628c9b013235ec04f809b20ba431432b864b068e0d8c1e38dc3086a10dc215916b1c890f1e8d780850d46028c0d280fb01e2231c862805d015e1c1c385881310061bbc3909061078e0f748ba8ccf24b632921eec08500ba02bc38588030e961c1c409875b0df601b414b82ed0bb6475c863825f07be001c1078323011a33341548c6c878f017466a8cab174635ba1b1c6a30146069407d80f1218a17b42f7409b8132027c0368297013608841b290c5118e0d7c67683650d46028c0d280fb218a48848b1805d078e0d8c7218da086c71a8c05190c50c9619543b4922100ba0214057870710261bbc0368297218a1a8c05181a501f611046a183dd06c6170c1bb89e6878f0d9435180a3034a03ec07890c522c601b414b805d078e0214057870b10061c8436986df0b8649b492b8cc48dbf01746538c751b4d1b4e3698cf2878f01746d08ce5197238cc041815d097a42d21afcdbd1b2e170c6e7409b8132027c0368d7b078e431404d80a513a2029c6a1409b813e02646bd83c70d46028c0d280fb01e200a432590c5118e19541af8769013235ec04f83c7218a231c35180a3034a00a407880fb06be458c02e889d015e1c2c40187210136026404f8d7b078e431444e86a30146069407888c722c61b7c391489d8caa192c26786530b6a021471d8ce51c6645e425e889c8dbf192c32985b500ba2c4485c85a10dbd1c8e6de920519aa33c404286ce86bf030c151835e878f192c32985b522c601b435186a50d4e344c6848cf90b420f1c0e480a519ea414c316911e878f1684042806d1c6233f204cc09f00da028c3518099078e32dc0348be505c6341c0d280c501f61c8a65bc09f01320f1c82e90c50146231c35181a501f6449c6bf89d117bf338c5ef8cb68e471aa46d543c78132027c05186a90d461c8c0d2802301f60f1c5f282e3018a36ae07680e303810f1e04c8723218a274404f88c70d46028c0d280fb224e468416f83c71937360c6728cb917bf0c8c0ae90aa93a301b405186a30c9619543b480a4918f034406990cd24dd0f1e1c18433010a449c35180a3034a03ec07890c500ba02bc38387090e16204c40a88030dde1b44390874b078e231c04dcccf194a026c92b48c78d46028c0d280fb01e2431402e8213003200cc64d832301510f1e35180a3034a03ec8628ca719a20f1c6b547238132027c03686a319fa342416180850e462f9417186070b2a488c0e480a520a633d2391c3830866027c0368cfd0586034c67c91a105be33ec10987231a1a1a8c051853d0a861504259806d00ba0efc3bd8d571026342c377905300ea05b467a472380da33e48d082df19f6084c21980850586034c02e80a52475026604f806d0146017435180c30852110c2248bdf014a026486281a5005203ec15189cd0e4638646718cb7010a36aa391c09f01861a8c0518099034a00a415189cd01f643140368449014a110c3918595118d273691491811b2d231e82a8da31c5a36fc04192228e471a94353909e87bb2f7c02e8ca7160a33421e3c15d0dad02660368449014a110c5ef84290186017467e8d091a16343c68382c3010a026405785950e0e17fc40986090f221164143c5451a19027e036829701460174351809f050e340c83e8d9d034a46a401580fb196205741e380830596170c6fa83ff085210fc2228bdf1bfe075488643c7850e04bc1698d9a850f027c05186a90d461a9c14383c704420b544e683dd06ca11341fd83ff24024a021e3c28700da028c35183c70e460ffc683802b03491c8e1e3809f1af60a1c036829701461a8c82e90c5034a273407880fb05a617bc8c490c51b4233440e985ec8bdf01746798dad1b2a074c19190d320c117b635180a3034a03ec07890c500da0a5c02e8085086e170c6b58ca719a2057419181310e461fc438680af01a2032468d81a918f10bd617a80c4878f))) (q (ReplayFast.packedGroup 6 0x2361c1803b080a033c046801921821bfa3a3c6a70d52108c351921f19ce31b42028ad88e4701b43718c588e4300a401286570c961954142833f098a055a371c06d1882316c61e8c2b059a00ec20280cf22c90276329864b013a0fac91681cf1bea35dc6cd8d9d0b8616d48798df287d70fac681887d01490fae43e92be87bb475c277921f0646363204ec06d013a04be1f58c4e813b192c09786530b6a195c04e834707ba1b7e6c18ce51c7645e4228c32315050f761ee812f0cae192c04e834708a2192c32985b50dae36542e191c08daf0c8c6718cf30da643ca228c64b0ca616d45428a830b8636547038e2a87bb04bc32b864b013a0d1c6cd8d6b19a20c8c1b2c6530c96367c2da887b150504be32b864b013a0d1c0978d0319f2331c191864b0caa21f468384cf07ba343a097c09d0cae192c1a3887d025e0d941f5c2851ba10d9632a864b10fa133c8eb921f06ca360c70c8e3306460f7625e8a7a86cb195432584cf243e13bc6c68e23064629ec25c8e48825f195c325834700da1a8c6208c33189e27146d2409da22e0d9404e922d07ba04ba19bce550d521a941f5412f8dae039c03386a90c861a8c32b86530c961a9c32a812f02f21b8c259820b0a861b6c262828120a60a142c683cb067e053c01580f101f212ac1de840122c6383438e81950e621cbc40188150efe1e4c94684511c4e182c715412f8dae039c03386a90d461a9419b8df51be64aac2778dff018a14f42b486db025e06f219bc64b0ca616d40738067066e360c70c8e3b0b42447c225c2f301890cde32586530b6a1aa435186a5066e14f42b4844b0b862ca43f78d7f0b2e3642225c64b0ca616d43518d951c5639642cd8b0b16520f7c2328ade866f0cdc2e18b350d72458219bc64b0ca616d47158e5509de0cda1f5c565089639121eec09d06ca0f7436b86e302f202dc1f5852f04150f761b2809d0852028c88b83eb088238341ee8d831c3217bc8e58e3a87bb027488b83650dae0fac70684410852028c36f8d771be60f7494e46df8dbe1c769358e1c8dbf192c32985b51c1a10a436f85c30ea62ca440a8709015e036468c85a11a591b7e21480670cae192c69f80d9015e1c2440a872f032a03c407a8cc502ea1b7c0a7444b8d464b1494843eb889611341f58df51c6638ec236c6b924e50fae1f58e550b8645821f5c64b0ca616d427783eb066e11b42e18d9c866f1a8c962833716151b5e03686530c96310462c8c6b0b8616d48798c54813b019c16c809d01d6031404e806d0c96195422486d70e3a30d236bc449013a01b432586550e421b5c38e8c628e4301b4325865518b21c7626286e28daf10a404e80eb222e13bc22b88150efa1f0436b81790dc612cc290854304151c662d885fe8dc705e403386570c96055436fc285067d1b5e2778e0d089210a4366806d0d521a8c3528c5507062c4c36b855f160d1b5e28c83be88af1cbc2778198813b1b3416c8067014601b422b8c351a1633d407380d9013a031222bc4570ecd17d607380c488af1b340518449013a17bc22b8d3901b245a22f7ce2d01b234c222bc6a50d521594325865509de131496543dd9bee036469243c780da30e406c8c5a86cb01b462182851b3104be23282ef012d028e05182c9058e35da051cc8f1b350276706844908521b3488b806d015e0274051812f06c730d41428d00825f10a470680af0e16200c3a58449025e35dc6f9928b137d04be18f806d23ae27141428ddb014f13bc6f240a388523834057870b10061d2c16c80a3226233e2051c4291c1a02bc38588030e96112432b864b01460cfc0548d771b0649346c640a388523834057870b10061d2c38488150e5e112403680a3050a096462040a38026084c0ce8d8309de363204fd1970bfd027638687f10f8a10a46d08cfb1b3e368c6d38d1b09de15243c48520813711245f240998fe21c62036c06d234e028c1b6806d80da028c02e86a3013e02646818db320fa43140d288c7005200ac07880fb013637d41ff83fd1be6030c2148447087e1114200812f0546362c6ce8dff010607542f780ae813701b404c907d1a061a8c05181a501f632c40ae809f118e46a414b8085013635dc1108d9b139a170c6ce809d245607540e38dff1a4a11248298be4813b10cc6f9409b810a01b404c907d1a061a8c05181a501f632c40ae809f118e46a436b86f1102a1bf404d81d5038e37fc69292430352320c202808a8137027c04c8db300da41f468186a30146069407d8cb102ba231c36b86ef10261c7438382c1010a03c402e80af026610a421a84b30a8237fa04cc09f00da028c02e86a30132026c0348221139a029c1b1809d0156072405284450a8214f492083fb13a212cc1be8401218a33f46838d1319ea155c1df8d0b0ef6416c2f643638d4601b4051805d0c961a94353865506c638ac6dc8d071b3e034c86281a5010600ac1ff83fd085210fc2228401015e38743168e23099e1c1c30783f50d72204c5e787910a2a115a1b1c6a301460174325865506ca0d8c0d288c7005603c407d83ff07fa10a421f84450802133c1e383dd0bde02bc041807f19a2369c63c81a9113117be02e87070e16204c40187910e4217b46738ba91c7d17b6307845487bb01746d68cf31c1633121e3cdc719aa435c6e7436380da028c02e86a319fa331c88b8d1301a6) (q (ReplayFast.packedGroup 6 0x1fbc06e80c5088638343b38081039e449c390870b10061d2c35286a7215a096a28ec06d0d521a8c3528c471a3e371c06e84ef018a110c2b2928f1b7d027690a808d224e073c04086a3013a360c6d08061042611b428e872f0892414c43e472f80da31646c180611b7a449c0e780811c661cbc40a87090e8e38b422b877b830a376a22bc44301ca115c105474781b610bc057472f81021cbc0d88451197114766d08dbd0d461a9c15b8c8d019a266414a89a70eaa205438480af0a3a38cc8298e2d085a3862236d27b1b79115e329864b08de21ea04ec08d0d46194c32586a7013a110c463905301da2a3c559846d08ae01143a38a950dc51d1e3519053224e073c35384ef1b1a01843a388150e92379454880a88e8f02043bd44578d46414c0469127039e02040368c41138a318c0308457102a1d248bf91d688db023489381cf01021a8c35382b70e8e03344cc884b134213bc1f1846d1b192ace351905300da1a9c6238dc709de1b8c1418aa5856a2662547c0ed0d46414c2219127039e01b4329864b0d4e310c6cb8d6b1b4e018421a84ef0dc62a3c0228a9585060ad42d8809708ce17f2547c08118f2033405787070e12204c40a86fb0e5e03340408197000a0222463c08d118e023489380810d4e018436f8213151e1fbc1bb8d23052a1d5c401874b04b22a461b089a705060ad23f7c06d0fdd2a3e046809d13a2110c351853d21ee038c03686a7188e01146d8828308ca0ad404b49e787921092386c70d015d274604689bf13ce27442778a7b86ee34e24e8c6430d46194c35386e306ee0f2414185911a52345c4e88d3c93cf190c35186530d4e371c27786e307920a0c6da85911a92372c4e8c57d161126fe036889d988e1fbe1bb8c38813b023404e889d0fde3632463cd6f0ecf0ddc68c409d811a02743b3889d889221f244cc42b182d21f6329864b0d4a1a9c318887b8b6217f23c4c79108a51d9e0309127039e1d9c3f78e3f08561e223f7c6a90c961a9432a84ef098a157c96547898102371c06d80af0e1220543bdc72f0362114465e47678d521a8c35382b708461d1c36b87231c7d1d1e35382b70d463244391c4ef13311b8e32b864b067e475a36bc4051325027604686d7224e1aa435186a5013a066603081cf01021c8438488150e5e1b8c92581988e431c846df8d331c7e035c9044721885602bc06d80d91a3d1b8e03286a90c9619540dd80f902ea440a36fd24f1b2d1b5e89381cf010201b46208c5b1886311c03080db085611b6109910a88a303d40ca409d889215a429e408d8cae192c32a808d038602746818d0919f2021403082cd242a48b468982a520ae10dc67b8c6f007611448b280cb246233d428986b903b60d1c6638d0d09920c8c25b8ab088a301b461a8407080a34141e48d0a87d71a9435386271c8a325c72c83dd880a2d321edc06d18d60d964e292c518c50cde27792c5066d0d8e35286a90aca01b435189c518c6316c9478c3884bb1a8c5428a7d07be29da04ec09d00da04ba04ec64b011a03043b386530b6a195c04e8d831c7645e412e80c10ece38ec0f4846d1c65027604680c10ece192c354865706c60d1c1b281df07ba0f6c32586530b6a027436b8d7f1ad636442e1918487bb192c32985b51b2a33cc71583231cb2166c54143dba0ae06f21b2c6570c960d8c1a3808d01821d9c1ee43638c96023406087670cae07a43a38285067e029e05391d684bb0d1c2288ce4813b49f41b2408d811a01b41b1408d813a0a4c0469267054a354401d8d7700c20fac8d98d9d1bea02046bd82d3054608346f983830b42097466d80f7039a006436888150e121df40579113019e032c9218dfe84bb192c0368c4f013a0b4c1518029004a415c35486570ef502360e7808107d6027416982a3004a195c329864b0b6a1c841a383db0ed21b7c35386a920ae108c15282d30546009404081cf0dc6192c32985b51c1a0834149808d04ba1c8c1428d728e470c8c6738ceb18d9097682b829304ba1e2463b87231b0d0976351825d15651e262d08e1d19121c8e2028a930bce2a5212ecac507be2a42046c08119e63914727825d1c5603dc04643db8cae192c04081cf0e420d1c1f586530b6a1c8c6c18ce51c7645e41ed8e328e470fac04081cf0c961c8432b834707bb0f7432586530b6a1a8c3918d951afe36346c884ef0b2e2aca391c6550c96133c351872315662a943f7926d1c551c8e2778e550fde2a0a371d1631c1a01b462c86e30ed21d1a390c64b07d6458c706809d05a60a8c014802520ae0a9435486570e421da4391877b850a0cfc0a78175037d1da6077875b88820312390c3eb013a0b4c15187210e8f192c32985b500da1a8c6208c6b18aa27147048c6287d7027416982a320ae01b435486570c961a9c32a86cd08461d1c22483eb1a1e341c6818d09186a33e46858c6f0e4210141a38cc7099e0c8c25e8a8e87d702743a384490d4e1aa482b86cd08460b4c151829300da1a8c325865507d6313c6fa8df724ce37fc6f98721080a13bc66d84cf097a2cfa3a3c2d30546009494f860287d702041f586cd013a0b4c1519057054a0a4c706887d23ee1c8c39087471b06339470c8e2d191a38cc166832301ee1d3625e80cf0d9d1d1e43e864b0cae0d1c706808120ae1b3416982a3041a0a943a380f7249a38fc7118d611922) (ReplayFast.packedGroup 6 0x66418b82b5012e10640dd807d08ca12a41b2812887b704f40844337839e088488b86530c9609f413b85ab07b60cdc89b8dce86c7088436f4287814e023404e89bf039e08844e682870dbe09f413b86570c860c5c35382b50d4a192c34d86db222e194c8b185ab07b60d8c06e86a90d46192c35286a70caa025c20f81bb00fa0eb4094856906cb03e41b243638ca6190c353858d0d52108c1f5833786c6170c91c4287866e29ec6e340a7811a02744df81cf0442273488b86a705c6029c22684430c06182414386db04fa09dc15a83db07ea115c1b1c3630b6a347c0668c708b6b035c0658c7c88af03a4233809687eb10cc92843db80c6375a1b1c0af0e0e204c37d90b91a9231f414fc03b01110a1e17184430c06181c87b808704da475c2778a7b240d029e04682e3013a1a944df86a717ca112484f826d04fa029a04ec08d00da0a7c046806d050e0274046827b06c50d96265853686c708846c5806d18d6310c2e18753102a1df43f68c55086e01b41c183630c1217cc2cb8c6686c721fc59a8b310bbe0f0204ec08d00da0a7c04682d5013a112430385950c0618243668221222e1a8c0e783631b4238b42f78e190592018c21680af0e0e1c2c40988030f221dfc22c91d307890d8e0e7808d05aa027422486070b2a1b34110911704f601b462183c718b63154164842b00c60e0c8ae409d811a01b404e829f84f6313a143c27b18b10276046809d04f60f6a0cccde509de4b146f6409d811a1b3413d8362811b1a8c35286a7011a02746848199050e414c14f862d1a2633e4329864b0b5a0d94688429f99fa1a8c8298d0b01b610ac0ef8cf900c2340c89384490a7a15042a184b31a0e0e0c70783bf05be355c1098cfa850f066404e8cf900c23424042808d1a06449c0528d0f053e344c35c82871a02344c67e806d186a190c32986a50d4e0a0c1e48cf70c5234442c68d050c1a15f460942879a2634240428cfd052e1a94353862d1a160fd406d87470c1e0f7c38388130f220a1c834429f853e3404221806d186a061462f8456853f343c8778d03014a33e4030912719fa01b461a86a50d4e342c06d87470e0e204c3c88d01030a0a0c67b86311a22083c30890c70dc6165405f85fe8333027404691ec813b023435186a50d4e02746fa81990e320a7c829862d1b3a35dc329864b0b6a37cc2d0911e853f0a7c38cc1ef1aee36cc0368c4f0e32077c921871d1aa20a0c6e8471d8d4611242a084b30a7a150c06d842b058201841078df30706355c1df47199aee020495f8dff086a13bc6e8806d189e190c32986a705061c641e48def0b2243ac6a886a30d4e0ad44e4857d1c051c666d982c100c237dc6d980db217218447014199813a02340cc429f9bfe13bc6ce8db30ca6192c35286a70c5216b4701860d17c107de16f8606833334941bc8db2813b0204046806d0d46073c893809d033207dc0ef9053053e31646c18dbd1c7638b4030843101b6183c057870710261e443bd86e381ca3854105429f813a0234351819903ee414c0ef86e306e60a7a371d127039e02046e78d951c8a018421580db015e1c1c40987911bda036c0368c6b01ca06141058e590a860f663088458853f1a9435386a320a618b4329864b1ade16b41b28dca852b01b462191c318b507de04e808d03ee38ec71986b91c7636f46c186530c961a94353829483ef066404e808d053e07dc6c686530c961a9435386290b5a394c1b2c599223d07de329864b0d4a1a9c0fb42eb80da0d9214fd127039e020403686570c9631ac6ca8e5500ca0394030921b09de1b8c8eb818505060c7c1a38d6903b6083c10582590a861d3c3e487350f8e065c29080f10966054214ac6290b5a38dc3068599183d07de31485ad0d4613bc35c8be117d2176c5f14199811a11b40cc86a5011a027432b864b0d4e07dc0f4834706ea346469f8ccb0646470454586290bba2a1a0fbc08d013a01b414f8c471ade347c6e18dcf1b8e01840fb4199811a11b4046809d224e073c04086a303320a5414f83771a3234fc69187190a7a150425983d905d61a94354806d187215a469f8d190c86194c32586a70b6a34b42d083c9050611bc2c58d291a7a345c2be8c048e33018491784411a66036c88243d980c248bc0e78081015e1c2c401877f229a34b214fc08d013a0ddc35286a30d4e34fc69c84ef0d7218a41ec8d3c852b1a9489381cf010201b435486a3188e35bc68f8dc31b9e01840fb8dc7052a0a7c29e85690e3236e42d091512292147238cc20d041e0a841548d488a3b018412d429f80c2347c0618441054636fc6dc820d01b2455214ac061039e02043518c7d019602bc38588030efe0a54061914e852b1a9c878829e83ef449c0e780810d46195c32584ef0d721b8c8eb834702fa253c0fc81f70a4602bc69b87c48333023404e9127039e0204173851d03321fbc03290f701ba03142208e0d249e1c7444c8709102a1d5414a82130ea636520ccc08d013a27444df912703320cdc6c6451da24e0d7c6b78d971b9e21fc59a83610ea620543a491151b71027604686a7013a0b7c14f82a3004a086c15d851d01be1c6404e82df0e411c6606284430ca6192c35286a70c621c6228ec08d08da023404e82df0a3a1c8606091a08a3b1a9c16f829f0546086c15d820d004a01b428e8449018a037444e451d8a3a)))) (q (q (ReplayFast.packedGroup 6 0x1b8400c45eb8dba00622dac6d90031164e36a80188b231b4400c458f80c249620cbc1c5032d163633f908a8b171a0485345278cc21a8227fc66120d513f6331858c8637199c18d427180d209c2255c665095513ee35184fa89f31a8c27e44b18d4613fa257c6a309f1053e033814e82ab019c0aa415780ce055a0a9c06702a505460338150895b198c2c544a98cc6164a236c6630b1d115e331859088a3199425844378cca12b21fac66509510fae33284ae8633199c18c431d8cce0c7218bc667062d0f96330869e87c7198434e408d87ae02321f0c67f212d0f1e034902e86c701b4635435f80da318a152c06d18b10a7e0368c54852f01b4623429580da310212ec06d1865096e0368c34842701b462741f385ca467a0ccc1db00ce05cc86c419781021142097c41b0aa902be03381db02f2053a054c5d5056902963408698813f073c030832323d102762ab8ebc80eb034c03a409b83be1502046c03f23ca00fc1b4803f05ae195c3259157050a0c7c046803f05ae0db40f5806d0d462714586408d811a00fc16b836d03d6439c85f918d010a026c1529057050a01b461a8c39138a30f461580f70076032c04481970df6204c396409b807e439c85f918d050a01b46208c43058e170c04d8c6a811b00fc85f806d050a30ca01fc09f1bb600fc04f8dd0807f02bc04681a7035202140c986570c96431404f8341052e027405491d707c60f7c0528221139a336402f81d3025e09dc6a68caf190200fc0669164825f027404f8db0814b023432b864b218a027c1a0809d015e02a40d486a90d4e0664052825c815f027c6e8809f013a36c41bb8d22814b279c211409f813a0234862806d013e31646fa8dbd19ca09f4141912700be360c6ad8323041e09643a787c90e0602940d48c8d014f01fc066829e814b023404e809f08da37d204fd0c50c86195c325812f04fa0a0c1a3809f030a069c18d86430c961a9434c835a813f431405380850326027c83e8d771a4a36cc7018d51038e0b0406b820f014a42bc05f80c103ca37fc8e490c70b2a16643038d9c814b083c160808503260a5c07880fb196200fc05290c704b60f8414a40a58b3637ca04fd0c5014e195c3258347010a064c14b912723ae0f8c1f283df03e6074c10980a51a3e346468b83230a4e44b43a787c90e1e1b7405780cd233203cc04f40a583a6449c86280a706be06ac052435f8b6a0ddc63e8d4900764592109d0c5014e449c0f986a3034a03c407d82131a32345c64f8323041e00fc12c8295803246f43a742138d46069407d81d3224e4314052c377014e35bc6558d49240a083c86780a483e7431490c412f80da313c4df80a9810a069c0d490c500da1a8c6238c331aca30ac61782c300be074c01c80890dfa20543848899015e316c21a905318c50296079815b02610276036809d04f209ec62540a380560ef204fc03f0031027604690c500da1a8c32b864b068e02740ec81a500524764051812f0d4607640d2802923b203ac0d48193052e4314354864b0d4e195404f80a903320a048ee80a50426414c26483c9084a07cc71d8ce51c661ae44d442138d521a9c2118362813f0a1404f40a58d46069407880230326431435486a705b21b34062842308521124052825d1b4233947168c8d1c663864041874c8333066466c40a980da312a04fc06d0d521a9c6208c591866310c19185c304ba31ac3668422813b01b4097808d218a195c32583470d52190c04e835f050a0a0418b809f20ae0b4c151802903820f1c35486a708460a5204fc08d218a195c3258347013a0a1404f8281042602a21e3c07d0d52190c32a83c9095204a2109c09d050a064c14b90c50c9619542658ddb0d4607cc23285370426170c6f6436581f600ba1afc04706bd0d8e0f98dda86bf1aa48dd42138bd6367a0f9c6d304ba0c8c6b585c31b29027e04690c50cae192c1a3809d05b21b341428281013e0bdc8d780a9811a431432b864b068e028c6ed86530cae08ac8eb8065218a029c0c982970d521a9c04283e307ca0f7c6cc8cd903a6066412e8423083e06ac0228d73042602a43a787c90e1e1b743cb835f074600bc078801903e6327c01f8d1683e707cc6ef435f8e1e1c94057813101e6327c06c8cba852b376c66c825d03330c8c6b940a780be0184667409d83260a5c862806d0d46310462c8c3918660184166808503920c8c04d8c6b086e170c62182a520ae0b4c1518c3d185600a4065803b22ca42bc1ef81e5156a1ae4631409b810a018403682d90d9a316c1e3842b015e1c2c401874b0136098410682130546310a04dc06d18ce166c62a408d80da023404d8c3504fa340204dc08d00da029c04e81ef011a088435186a50d4e066404d827d04ee0ad46ed829520a618c41b1835f0d4a1a9c35190530c62192c32985ab1bda377c894911e86bf372c1af8dcf2326182c598436385c6469214ac6a30e46379204dc199013a0234110806d052a026c1b1827518950d8e35186a715490bae03481db0666053a04dc06d138a419c04d429580da311c62c86a30d4a1a9c63582eb20a618b414a4199811a09ec0cc433783b60312143c02d0779066603682791895027604e808d00da029e627827d1ba1027604e846d011a02744df80a7050e0d8c36d80e90442273435486430d46195c32586a70caa458c19b827d04ee) (q (ReplayFast.packedGroup 6 0x2540e04aff889241621abc67f15fe2c2c32883570d061a0433486410c96193c1b48a1912ee28244f88361196e283428c91b7103a208c3ae87b70e12336466886b70d2e12ac50384d11f71334628785110a0a281c5028cd1141533662e785d50ba628545028cdb141d32de3288aff06ae25dc50c867f161619a4320864b0d8e142c1028cb70d6e15a428985cf0ba6113450a8cd9141d336e2db8cda99a311e4268849b205a100c2a6435786ae0c62666ccd10a321e6c81c86ba95ff338c6668a1915fe042c34186810cd219043258a0913e228541b085df0d7a25dc40e811d0eba281c6688479141a1284363850b0d6e17542e98a050732283a671cccd1432042c34186810c82192c3628a0913e20d844bb85cf023a1adc503850b1972283266dc5df089e422266cc5df0b6e4222666c651199933562b6858099a311e4268849c999f15b42f74cb988f232e265ec4d10a3246dc65dc54f0e12208a65cc4d1236e12743cf881e996f142c2b14aff8cfe284433f8aff023e2bba585cb0b196e2bba585ca1115ff194457f835506312bfe65c868115fe11e43418a83165e042c24e879b20722c2c58bc36121212c2e3408aff165e193c289851b0a322c2c58b850109f61b1c0d38562997332f45968651199a245c65c8cbb15dd33361ab8ccb82360c6265ec651197a2bbc2708917198a2842663c241062d331608d8353063132f65088cbb8c9e143c5a64cb989c21354596868115fd32de3278cb18a1e12aa655c50707e9329e33590a4994b122427d4c9f8bba1af264dc3f50cb212b264bc4830ec9324624183f4991f11243024c8d81c611d23f4c57f0e4a1fa2644c0950575320e36286b69903038c04b4c7d8a06120c2554c798eba1f642bf8639093531de23c875d093531d6127831a98e31a242674c6f8d120d02636c3b308a131ae075855f03be41ba633c6c90d6d318e03e819098bf1b24237856898b712042554c598772115a62ac6670d6d313e1d990829897143c1fa4c4780fa0f52621c6430f251f463e787d10eba202424e86350d253106120831a987b07e42a84c3982460faa61ac5770aea00ba17cc44d0aa10bc617882f89867081c0ff80c4985f049418d4c2b823a12aa60bc249062d1b8637087ba97d302140418ba297c320243f44bdfa3ce1ee45d4c8090d252e8e2b785c8969b04942554b3f85ba46c2007c0610f06456c868915f001e147259ac0df01892c4e1fd83ff070e4192588d1830ef92c361c18b0987822c1638880708eb7077c076875a95b3034c0384ab58a160702559c03707822a96388806e952b0b643108a9188861802299c533091212ba547c5d50849159e05b80b50c0515862b386af0ac11fce04487f303f529ee0e98323026127a624485010a5212ba4f3c191029d1fb6067803d0fd927460ed820a939b077410549c98c420bf24e2c9c5085e10e480249c5a03210b480349bf8a1e1ada4dcc2d705f91a7e04182c921d117ae34f85ea8b1f0c8c079858f216204c24d4c48107e9106e157841a9333083c89989b904b1231e1828316913b10bc38c48998aae082a43fc031081221f6037887ba3d6022a425c6f90daa116240dc1e9029d0cde0338336902f0324018806f0c4b1bc48c180888c47189431186b6902b0324018806e90270b5c0f587688fdf07ac3f7480b89021d92401c54b08a51ffe1bf83be8ffb03e40ab41f383ce019c0f947f3a3061ce23f8c51d002e0f023d9c4490f651fbe1728ebe8fdb102404547eb8a9607ea130d0b104c11f9609985b5a0ee16d23f1c2b10d6d1f862a5920d0fbb1bd434c81fa8fb7151c25b81fb23aa04ca3e5c0d90f9508ce2be82328fab044c11b802e8fa7126408747cb8a961c6487147c983d61dc204cc0990b691b3e18f86ce8f8f13b40ce47c5806a01c23dec6670cc20d6a3d9c2e50c091ec61bf83c08837106c04b47af83ce1ea607c814e8f4715b4824479988de18c23cbc20b0a1606fa3c7c03901111e3623386308f0f00a4081831904a91dfe377920c8ef7038c4f4477987160e2432f477583a21c623b8c2e506dd1dbe36290628ed71c242a6476782a20d16344833e867b0cf432883448ec7097c3aad14907811d4e45f807080eb017403a474f80c2431a2f6c0db0bd91d3604292228e97018c6f44747885e38f23a2c0f523dd1d0e06d906c8e83071c92a473d80fe450a036c06d138901c602e807080e70174039406f80ba01ba0cac081032909660308258833b02040ce43c380c60f0a1e0c0630781022603f808887d302141f443bf80c60efa1e2c06307890986030826084bf018412f413980be04e2099c05f026504d602f8134826f017c09b413180be04c21f3c08507cd022e03f808a811f01fc047429b81060a6a14cc0830531066e040819a814b198405242eb82f60baa397c80b0f511cb640587628e4b202c3ed4723902e1e322c9c8030b251c8640187ae8e3b200c3a1471790061c5a38cc81323891c3e40987868e171dc43b747098faa1f4a383c7d50f791c0e3ea87a28dfb1ff43f546e38ffa1f82370c7fd0f1d1b7e3fe87dc8bdf206c2f746dd8ed61f9236dc76b0f951b663b587b28dab1dac3cc46d38ed61de2368c7c90fe51a863e487e28d3f1f243a2469d8fe21f1234dc7f10f611a663f8873c8b2320542c84643902a1dd231fc8150e8117be3ff863e8033) (ReplayFast.packedGroup 6 0x3bfe32f87791dfb15ec0174efb8cd642cc35d4ee98702100c1f3478b888a13dc29e42178a161b2410b45ff80420e1c6e783050f150cee2d785ab06761a140ab4219843209c22fec5fd018617fa76cc63f0e91310e204803d019e10b41bf8c430ffe1df48ad86430f2a0e7c26f84529887102401e80cf09aa13641cf8c4308a52df626a84d909b62df26e3c66d0ada371c3484ec99d92222426b88869d93137426988969c5b38b43484dff9076019c26884dd106e21146ff84cc99fb168467e4ebf8d8e1ada75ec6470c82133a759c47b09353a4e749880e9d5b11dc24d46ed8dda1aea74ac4ed0a713a0603384cd017a02e47404e938e121542740cc7d0a791db6384876c9cff075425e81329c7f071c0688e3e9cef032c0454e6d8d120d1a72cc50f18b5395601c810e9ca7043c38b87309c9f101c0454e498cb20faa722c0691c871a142d8406d8a2602f405c806700ca009c01186550c961a8c12e9241215e133c25e806d112938fe0b087dd8fba01ba71ec80d0d2938ee10782589c6f177c1b08d289c6719bc3494e3181a60b0438c8ceb0dde001403742c7858e45b210bc5cf0d6d02360328297017a01a40328027248202341524215842e08542f74e2d8bde2012715c78122b641dc8af800d0265389e2b984fc9c47196432684ca9c3b199c82546a1859a48722d9c8a111221a1435045af8b6619342d74e198c460a3a70ac66b0d75383e2ea91e09a6707346994e0d8e12153a6fac0b9016205641058df496130d3c6f44007802e001c5844e0b8b9612b2704c56d0afd37d603380651be9381e37790ed077d2c46588808a9c07174c35b435186a2113403283d295670dfc55943519bfe0d4237bc06900ce019473f8ed702c23c72350c0670902132a1a8c0690d423e540338f0706a237cc70180bb017202c4703820b1e8e05841a7882f06460dbc7fc46a186a2380c0338e091e020d646f98067017202c41058ec901a205b441d84d1106a019c77d80691db21a3405e80b100ca48341e88f0d0dee0eb42cd86a108ea18242df4e0986a212e46f981651c06381c1a780b900d23e3405d882f06460dbc7f34e0786b2380a6f9c06700ca3a5473684b91d250d4603384cd1c0602ec05c88971c0e3824705883706a20dbc6f9886e9c1702e4058806502b207e41058e769c13019c26688a3112e380c05d80b91c12382c41b835106de21bc1b08ef29c1702e4058806702b207e41058ec89c13019c2668e03112e02e40588359041620dc0fc81651e8d381e03384cd114602ec05c806900ca3e547408ed902ca20dc1a8836f10de0d847c14e039bfe019c26680691faa3f147748f7509720f9433f889b0b363f6a6ffc0bd0172019c29f853d0d0212242654df79d16058c7334df59bea37dc72f806700ca056c7334df780ce37d40328e709beb37d40b081671d4937d6756815d1d8537ce03380651cda0c8c7474def9bde3e647c685971f3537be6f790150b32405a6f7c59b0b4240aa6f6c6bf0ed71dac4114de9817602e4034806706da0cf26f2c2e90515377e28286b69bb701a403383050685375e2b985b08e971d2c28e4cfd859e14723c5cc4b02511d4e22987530f291d660108027005a40c421b47358856100c1f3839f0eee1e2a399c4130e030e1c1fb41958e020654002801319f91c0639a87330eb21c048f18007011133f615f8cfc9ba3073407b81389b9f122c1c7865e8c5f05cc0a8462b8c561ab43174dcb888e0e3c1fc47bb8dfa1eea6e3c8070fb215fa6e1c4811b7f1a2432f4dbd8d060d3c1f14db98ade15fa6dac50b0ac936ce1a5909c8c73145c6d986390c6a171486486ba9b67145c3838da09b6319ac3474dad8d6a06f40dd804d012d36ae2b984ac9b4f1a242624da58bba1fa62b787e90b89368e18481170635368628b84f09b3f176c2b885c49b37175404a82b69b330e9c1db802e9b2f0d4c03e818c8147007405147f99eca3dbc2e18f788e4b1c943fc4d9584820aca6c8c241063936363d284be9b17042c24e4d8780fa063a6c1c703093535fe2e586b69af70f7c8164d778a22108a6b7c07d07a11f463e8854e9ad71a142654d698a0e316a2fbc5f70da243726b2c56f0b0135861ef84f09ab711ec24e4d579aae05941918eb29aaf39840b28eba9aa311e426a849c9a9b0f7c2e44d498d6a06f2586c0310dd710cc58646e58dca207a194c3290dd620426a1c03110f934fe34083e29a7b1aac3528227844e08a432f4d398a7e02cc23a4d3781de11d2699c0f719d534c604284350e3134b607082a7012d34a633986bc9a4b03ac6784d2381d6347e0ef80c4903320644024d1ba0523e5c2d090109a3315bc8244d178b7a1614689d0470d21344603384cc969b142c2408b4c9a1f15bc2c14d0d97c2171a30ac6151a171b9c4064d09900e1d7424e4aa5954a0efa683c6d90df118de77e8eff0b323b52196c42d160a0f12192c3250c6e0cb2682c031080a022a681c4ef07cd3406029812899fb02248e791e299f7073407b81948fa701043e94cf985ba031267bc0d500dd1c5624c806f0e2a043a67ac84b00dd33ce2c886f099e307740624ced806601ba675c05f2169339e3408ce58d8e422a671c5790d0e197a66dc43b0b2e0f0266cd12b05d933460f0810102ad1c1e38388230f761bf42ee85c50c661aea157c2af196f038404b4b0b8a22))) (q (ReplayFast.packedGroup 6 0x9b490ac5790b61484622683cea41f0dbc17282e10b5d428634490a0a2030e648808f9aa4174744229520987323e6c85e8eb29c7b1b7c71e5205a40a1a52903c68f240b411c6b2520189c2134c49f51fb8fb21d746b291fb09391cbe141831a89e719f4096872f09e51b86370840a8d3b1c3434e8520a3ff207465dc75d1aa11afe65d86bea3fb07e426f854ea3f7042c8fbc22d063547c63409096a3df0d541f251ed86b20f925d2c5170a322e928f4c6750cee27da49ec5170a3224f2410c82123cb15bc2e351e382ee05ec0dd51e1875a458a8eec01f005204a2397c72f097d11a622d84688f771eec2e251d98a2a153a8ebc63105020f3a8eac1bb037a474e0268128a39f113c61e503da07a1a4a5efc66f17bd14e62248538a39b04140a951cb81da082c8e4c0c108e9471e085831aa38b11141fd51c3849211b28e0c48b0cbd46fe21f83faa2eb17748ba51bd86d61df2129c12104a60c6a3dcc35507c51e7e3dc879f1d6546ee8ce91b580a206fa8d9c5dd219946c61a783e4a35f0f7c6cf51ad876e11b28d5c44507f102661818301013204328d4c2670b6142861a690a08eaf08442c9875723c5469634385b0a347172c71351a18b9612a2851c67121463aca843d0870d2546760dd81bf01be025a8ccc24b095134366868690a07f177481f5025a03e3d242a49024959319ac338866d1591465e6cf89fea32b092418d51938ae2176c2e3518f8b6216ac1358602a31b463452a85151491463628c8517147945b61ef916ca317462c47884db147d462e27184d711d93fce28784509e73238426c89c29e6b3cd47f9854b1e713cd62a385451e69462679b8ff10a923fe28c2c1bb037e037c10550e3a1c610928c0c38707f145fe2ee8e14a2fb1204625517b87be18e2897c05f225d1dae28c84d70ed638528b1c50f22c545e628d8e14a2eb185487a51718bbe16ec3094dab8ba236aa8b6c47f0a361c1c278516b84ee16ba27ac19309e945a61c784aca2cf0e1c1fe50ad890242b2397c72f0f7145960a784cea2c704742284b9f8a2e2e7a8b0c361236d457613d85aea2af1a1c2bd865ea2ab146c28b8bb2a1d3143c87451518bb216bc13d862aa29f146c5d5514da2e61a4a8a5d0470d1d45262bb823909f94516342865ea193111c3154d298bce44348648d28a27f18ac2d7827b07a5435686a84c49a27344c6dc4d83a21a432489f47df9b061f7a8a1c47b0f0711e45d346d18da21e0a89bc43f226d4506364850b0abd44fe2f386730d7544f61cc8c78a2770e1c1e5513788d60fea898c6410c8a16aa88bc509222d44b6237862aa20344043ef512b8a321aea894c56d0cda46aa893c2fb0c61448e26e8a58a24347c4318511fa3fe18c288ec4891b4d446e2b991198d0e440a6dec6c51b79445e235855e88970bec22551159c4e444e2d782730c55443e26984dd175544362b885e70b89442e2378626a20b111c062510384da16c2877c2f721dd440638184a28c5b10fc223862ca1ff10fc1fc50f797e613445de50f3873241fa878c6850b5543be12282b4a1d340c41fa84ab070e045401750e387fe10fc21350dd81820dba842c54f210a1a3a3dac7b509e90d961fa84ab070e0d925cfc519173d2ea63358ba8a1b300ac0108128a1af0ebc14a4ebf8cc23afa86ac6590b55434e245802ea1a30bdc15d50cf889a0a52866c67706c21af2863c1fd0189431613685aea1830e4c14a50bf8d0a1312716c5710cda38b285ec7030fbd08a6114821b09f92f863368be11b3d2026404881ea16f12340174dab875e36aa85ac4470c0542ce4038694a1631f9c3fbc7f70c2542be33985df0d75429e8538b90a15b1a0426250ab8cfe16aa853c5df1711427e2ee85e7171542462ee85e714d1368623d8da0a107123432f507d8a362eb2836c48d029631c2641c661190515963648564a0d7428c251474b8e96063a834c0bf0415419e2a890850d2941862ed8b8ea0bb2064349505ba072415a410c6fd10421af2404c80921e9415e2ef8d28a0ab07640624efb8b363bea774c24509513a06403868e9cef01f40c44e5589ae24b2707c2df0c05371e26e84d1148d370e26e84df11f11d4e06a8752832b0b0c0ca47f381961fca4f3c1e913cd1f5612387d48fb7072c3ed469f839e1a7a3f0c0d50fc11e1e07c87869ad303547864d398b72371a39ac3810e69349606892b2999b19d46664cd5888234e2196c0d50659163e0e9858e8bdb10c42f6487f81d627423ccc0f51ca91e3601d808a8c73177431c478b8cca370a3a3c2d71a491d1636487988e7b17343c646cf819e21fa317c0d90e8d106e0b3874486e310ac774435f83ca1e2a152cd691d010a7e01c8e76852b1444707425d83b618ba12dc5b719a90236071841a80db032439e4025804a02ec1518023017242bc88b806700ca097412d80f7053e009c35180bd07fe0a94219808d00d20a54160806d06be150425981cd007e43848b886cf06e1414e3638d3ea05f046c6d9502b850a18aa80cc5a1000d405e22482df0189131e2638da703312a96944800300222a925f0cbe10d25405632d85b0a00f034c00350058cba0d0a1e1c37f07851d2e0aa87fd0321001e003874a9f8b11240f5853c963f16f42dd8b1e9f370e646874f998a0e12aa33cc6790cde19d46104f8d971a0e645ab4f0d8a961162780c48309f5) (q (ReplayFast.packedGroup 6 0x19441d84db1cd64c749668ec71cc603444328349062a21c4767903703e2083c01a880500e240e43d281250dde222487c87bf08f2429467e84bf219a10e4291531d817202c4105531b8c3e22cc033931b1076136c773531b8c3e22cc259806726323b24773531980ce019408e818ca62b01a40338ed3262a4c5e1a98864a62b019c034861f116620ec26d8ed68c3f01a403383510a26187c6888897262a3b5425a8ed6a62b2c2498a88708c3f187c58488708c3f187c98ac3510a26344444b84bd096e04b441d83591f85187e034806510ca0d54146824100d2019414780bb0162019c7758ee10b3622bc33f930f07c6187c17e4d099a121a3a989d1e5045a0a4c15a4c7798ee201a988c6871bb54c3e03485ae9c93174c7248456a26f12cc764889109a222ca589c3fb0b9a44dc589434b86960c624e2c51313894b4e28292d2951f02545474c2b8a1e30aa986c5d31dd131662e88c588f1b03343c6478f81961e3a652c501194949be282926e8aef174c2bb4c918a06324212ec0f904b917fe1c685fe9aaf05746ab4e2b80be38aa3aac5a10eaa33f2699c0811a6501260249092a61709ac2d65309895a45246cc530786120c62982c0ed233d4c0e1168584a23f0b646914eb9a23e189a6d8ceb91d1605747734819903236c2980c0bf0182180a97fc14b1c454bf60a58342a5f70d0413a8346a5634a8c95852f9827a0d0a97bc27706854bd617985fb0c554bce327865102114bc606e8096832b03340ca45338a0a14ca977d0e7007d4bb687d86f0a5d716a432f52e983d60db2299d273096214cc0f280c4a5cf050c0c752a187764a822bbc577047a13f2114c22905454b962fd82a28f571eac01f52e3816a41a2970c1d903494a6e02a812897b3455494d8bd8a5bf2dcc01752dd83ba06e2935c3fb007d470624583909b431a248e046798cf249aa3cfc79f1b4132962948ca49e733ce44ea462d8c5a00fa96dc11d18f94b661d5848507d5420e3429082a193172c27e445d88ba43226dfc6a31b7d466e1b0898a9b7f4a8c6df4297852e466c01f52d7888214fa96ac11b04154b4e08981a3037d49be0d1926e9b7f12246df52d183c205428c8c21b05412e9e0f08101029d2d1e5d38b471791436e01281bd0382436c07d919100aa00fc757c387005d3aa61fe8575070e115a731d2cd1d5e398c0b08ea8a59f03cc09952cda59639ac0b38ec6a597056c0ae8e74938b10d44e2429b8b860a6a86dc02d00521a8c0d290db0182490401f52c9871a0fda963c343067e4b160f38150a46748cc7dc5235816648d2961c11b03194b0632d864d1c46332c18c84c503d2044c0a752bf860a36fa3b3c76706792dce2828b72a4671ae47ec4b738922068c5b99073a35612c25b9c50524e613ec1fc81a320e51e0e919878316e54af60d084fa8c5b18b41fd43298cd60ca484a494d929a3aea95dc6872546197a95cc2d50b59279e4f38186a56f120c93952b586864ace082865ea5631a2484152af89fa196c2ba857706364ab6089802ea5570c1c184802ea5430eac95052a386164a8a3bdc0510ef54a9e0f4818ea54b04f40c452a3861a00ba854d0a9007d40f6335903c8ddb19ac3764e3180c238c2950c12525314a7e2878483096206ac63e47e182da1f8294ecfb70a963c9a94dc519174d4a666d1831b060e00ba94bcb330bce2cb294acfd30d723eda949c125063922ae45a88ab0a2a228a53ec689091a0c3432f46bb94fa1aea7e2c50f206200bc08a84aa98cf142c6334e6d9f8a14f429b81e91cd929f68668a7f0a2e29f2948c1fd03d935de04a8d76a51f046c18e528d9b4e1a24945c65d067d4a2626e8a78a50f08142b0494d929a3bc2942cfb91f4a0ddc796494d82ba3a3249ec93d129a146c49f494f929e14544a54aa580c62a92941c361151149fe0f4833ca4fb05346384ebf8a163afa93dc0fd01fe197a91dc66b247549e605b80c1041549de0ef853ea18f080c8634a8f8a222a3a93ac6af037549ce28284aea4e3082c0dc526f892213ea936c69121ea19bc935c66d178920264048e14a4d3006c0138065077a0f42933c51b2441361e1028145069a361a5b5cb6b09a613844a2526589b624da931cb9712e213545e652619492423c47d503f86c216f481f525fa4be134c27088d4a4bf26ac26d88d296d72dac26d89348843325c210525d99a2062292dc28307a549664da89c309aa23824c8c12d1321495e265881b098949561ad8fd695a719ac3388ad2a4a733440dd47658b7216f453444218a160eb4232876508a2121421086ad084e107c0d890710ac1108628585690abe06c48388420a49f0a4c92752518c9e0fd2927c3d70b9149362b785c4a49711bc1e94b4787be2d1a924cac90d1d491e0968ee6a48b0e4c921c46f079548fe1c983d0a47b0b5c1b74d8ba4360c5a3fbc3931a711e9e3ec87f689e719d43ce86ba832711e433e812d09e612fc0c987a703761d746c5523b8cea19dc55752398cfe339291ac0b70a8148ce23d847f16dd48c62718930a45f135c5b3522d824a3962915c6850cbe3bf62bc8efca35315ec8d4522989a62ed2912c4db12b5488e33a812d162e1e763ce84bea44316f4404917ea0bb19ac82e4e3d9c7a16025d4d1b71752207a90fc4d709ba26aa6c6cd8d10092f7e26b8bdea43b0e4c8b1521b846e091c01752198d0e) (ReplayFast.packedGroup 6 0x4ca635586b12242189c2fc90c6a64f038c06e83d284131acc3558471041215a22dac0410b69253e25c84b71c4124f649e894f12b54c9634383469a1b15c42ed85bb1a1926fe33289bea64731e474053218d6a0fd298fc5d3049e389a98ec2452637174c27e53178a1a0ee41fa52b1a56200ba88fc449223d4c56144828b00fa0d6a964c489259146de3318871083a174c709470d80ba034c15f870c9c2b145c70a479d88f219d48db851909a21e72459c50f11654bc602292f0a627013c64050a389ba428a6b0c66b1a2511fe23f8d60a3cf11248f352ed8c7e08ba968c5d109514a2e07d80ff09f549a61a488c6a11316dc2ef86732111496616f9304a41f1acc0dd4bc3978625ac26a8b8ca03b193c945400f8582166c007500b8d0a46a490a802ea01310ec80c4f91819201c27c7c50d08a13e267c48f8f2012168480e4f89a0163e242cb8f90a017166c2cc900a8eab10ec107837f0ea916762ce8618a3cf0b943014df79bee05b40b08ee6a36303dc099518981ee06728c2c73b22b61f328a6c44509ee1c02003c59b000d44de1c18433078104160828156938710fc8c0499183d20552470c8e11322270a897cf6d06463eca858c3c90ad141763698704a0a31a0c8d8502d81ca2742807c6c70ad1401e0f490508fd703643f54f359e6a46227cad18503b606ea3a7c10125a11b460238128802f0394105400f801e0f0400880170e9d17ce1c391aa86571b442f9406180be01841954f078d5a0ad2780c5cf05693bee0bb8ec781f2054a755c1e702a939160a2818e8de7034c37980709c7b015c14382549bff10ac22a4df588e637ce03d83d29b1b1a041f243e386aa092418b86510cb60f8c35684fc9753135c5d44d0b88de4232646c125213931de22283f697bf049463e4a7b94f6236426e88d293ab26d44ea84df11c129ee27184e1135922d692f92588f8314840ce90fb0f811c96392857e916740c41fa48b1891a132a457d05722ee096a37ec56f0dbe1bf4989858085e3119c2e682f11b360a5404a83b10576086c01748ada1621712455d071098922a602b8eae91471044646489389a631dc84a48898582401a43ec75b098921de0ec80ed221121c60da86b680331e1400c486b806603d4068819d25da01ba432c1d5096e4b3a41cc4390ffd20a621684b90ffd1f362198383077d1c56203887c8dcb151c0e58d248d4300cc38a45b586fe12641cf44bb8a063c02130cf7306463ee210ac35b1dcd04c606486ea813f19d437291b680b702f405c853f03e2019c03286a100b6063404f8131042a21144288350842b13646d8413180ce01940c68df5106d027e0338065031a027c41b84e31b61027e0338065031a135c6d888511fa9016e35080bd017214fc0f8806900ce20e402d866b013e4254402903910c214648db8df3201e3e547838eab11120b3425d887701e6074c0ae8131042a098204fc05b03e2135c430405b83e220e402d8519115d016e02d81f10d4222841a8886518fa221c26f83591bfd016e41c86a1017a02e429f806700ca016c4508359106e4c74731405b83e201a4033806500b6146433a83511be6403c7ca8f071d5620a401984bb02ba03cc422818903de21ac4488c7d1152153c3e787cd0f6e40e410a902d23ce46dc1c185b5013d21ae25d86750a32153c3e787cd0eba40e410a907f236e0dfc2da8a7a90731a840338065107206240f7886b06b2232a435c8a303e2019426b8e33100e203c3ae87090a9e219463e88ad112520e645181f1017202c40338065108e13641058e628d4321ac08580bd017214fc0f8806900ce008c00d88390252056443085191be60d4489b8f951e0e3f540c08f4701a2071c350851920ba32e4448483990c222c443280bd017214fc41c80bd017214fc6f9835103e202c4033811d108a1364783816104163d1a41cc67503e2135c0348f9500ce3c1c80784bb10e237cc08e88b302c203440e3883909ae19d482e82cd115522ce0f884d70cea4532458c1f1017a02e429f84830a0613ec458835110c237cc43484d700ce3c1c61581a7105a05847a348b183e2146443048af86a221a2456d07f1d8e1542455c693101e1c2440287a5100e1edc23f8bdf205a153425f8081085644ba44bc43b041e1d52444c06900ce3e541918f0690ef168477d4871a0ba0c8c6c68e3290cb07c445585190a2e2252428c8470a3220da41dc86f0a3221da30fc4dd22990a96002813283e321940f88897107621c430f88b3111222bc15288b10b7619b43488805207238dc45a483b8d1220ea152c1f1112e01a4032931507a62144233828b10ca092418a82a524d122260f8889700ce388c722459d9a161a420f8c59d115e21944448871116a0d840f848898d0e20ee1a48dda83e301a42ce88af0b5e176418f81f10966187c45980bd017222d429f903d096e12e49078fe68b3b219498b81f1111221c4096883b0c3e22cc034806506a60a3411682491eee3f1c45684b90b3a38f298bc1f1111221c4096883b0c3e22cc03480650b7222b4432824906a60a32444c889017602c40348065051e0a3498a82fd0482219298ac06900ca0a3c428c2f710a13b8603480671d9f196c32683429d8f0e4c9084e6b85fe17ba444c34910c907c630f88b300ce07c477c84db1076019c98b8ee083e34c6c98b931b262a187c459866f00ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc6160842d0b360f643ca915b22221fc22fac4470be91ec621687b09a63072c698519f81de467a975c73b117e4e5209cc13920f21f322d3c5a725d547ce0e591f2a72f10c4168915e8beb0b642fa519f85b2467a9cac0d102da01ba9c9c5d90b5d0a6e165829a9c5738ac1df5391844e0a8a9c7c0d5085e337a9c6c7270f0a0f129c5c4bd07894e2606a8cdea70f079c0ab538588560e041f452b382064aca8f9c42f23e517d603285f4a70707a40a85381806a4dfe06a807087b3036c1ec49c3881e270a901c2ad0ef537466e8920319f54df604881c0a6f713842718b74a6f3173c17b934ca6ef0d84540537586c22a0a8cdd19b134d4dc69b88af7123e137c2708c008433086414853739e5a39c40b28ec2a5074a0c59d5371a5064a269b3836125113a8e29a92bc94f705940b5816d1d45275653d89d4a57b141495e536f8a22107a09bc161026d115622a80889f1b0dfc66d4c079f1a301a786c42d1e194db672b8e250b42363a999c0570779350e0648d429bff01443318665070e4cca67ac4031bfd0a1e3318665003e0a1a670c0d519e9253e6708e1f196a253c0a151d1a3a216642cd8e28a3a3364c2cb8d7c88ab474422a4ceb99d638ac9b5c015077d4da61008562a6cf0d8453f536584da0a3a9b1c50b18bd4d862278550a6bf11e4269849ca6bb0d2484e535b876626a23ddc50718d913c61ef87bb09e14d6617b8628a097175482553578ca2196c2d553559e4e058476f4eb582ba3ad29a9c27d0b6140563289014a6a30f2481546dd8dba1d429a7c5010961452e13685b10cb60cfa2e8c5d109593696120928e9907173c6414427a29636e2211c42708460e4c1eb8da4a69b090415a5339873236e2996c959089e24aa881c6450c82440a993c6ab0d6218c26e1c5b912d129d63b28a610b76298a47cd2810b5904d60798134840743b43d641438406050c99c849911f101ce03987118e221f3247cc6630c82198433386471b8623e44348a4714ca2974635932714e229ac53a856d0afe1f5c81c932c91f3199c33184e111da23e447953398286080c33086650cce4ce44758a2b1472138c5178c6b264e28ec51b934d14654ce63329339110d4d3687a880520721904323932da15e144c26248f98cce198447c93271a7223d26e6c2cf05823732994c20f058214720a1c143265a4ca29a4c54308e94cee82f87cca667104c1de532d82b2080c03e8c65006601cc37a86990dde43b4085932d26664cf471283d107a61f3420c934f1c694cce085933aa65b39443728d3aa653050c0859328828701f40a18159021619043238205265a4ccc265817b1baa312401980730dde43b43e68dd9269a1114451934907992c4606787cd080a2c429a6c6b326994d2637790ed0f9a042c9a48dd9269f1acc3318665070e1c041de84f723694d26359934908264d361af81bea69343b43e68dd8a68f074c9675333a6924cb63328667265a28aa998c0eb05754cb61028661265a199c6e3532d8cce28fa6a2c0d51a893b2620287528287342c0a1487d8a62158a2c7d3390c82191c43e41438406449c0ac807d2616319401980730dde437c0a1858f265a198433280c526663b24450532d8386076c9678cee8b1f056435586b105e618a416f82e305ca36a46c7828f1c02163c0bd8cee8287080c03e930b224e042c35586b1031234ec0338143018a0bcc6e4862906ee0b947004143821606240a1933a97171aac35893390c82191c9984af581821aac358844120dd080e10193390cc619843338b8b264e48c457a934726594d0e33186610cca4d0a57ad339264e48c4330866518d64d3457a86610cce137c52e534d8cc2199c47c53498c82191c26253418c82191c0ef81db09914cce99c9333018948c6331923109c24d24635934112ba4d2e2dd8960a693138426e89530b722542918c6630cca2e046358b770b7248c45ba4b7796ee138c499534794ca16dc538495389ba13844a95341970216f42dc9340a68b13742708956a6872e1c5cb85b717194d062708968a64f4ce433186450c82199432385ab0b62132c262826d05c607a4224814f003a00ac062807b07a60f4423483bc971719143209327171609ac2d84b8b840619843338b8b14d64ce43318667268229843338764a68319943338c6b2247448c5774b8b84062e2c99fc6610cce285a5c5d3390b7216ec99f84dd17154cfe33186650cce28c25c5c6630cce295c6358a629703198c3328b8b0b7616f45c04b8b8cc619945c2cb850b722e2a893c6ab0d6211cc893533d8c82191c262844107a54c9e101807d2672042c3208647099613141e9814308824c9a99cc6410c8e019c26553298d660702993d0c70d66070499380c4840719841018667148d4c2e23083d2a4a70bcc134828e8407042c99c84e10d66198c101930b00fa4ca40c88189069a494a994c6632672138498584dd265216f4102910ea65308145d8530b928216f44a34203a672138426e933d040624fc41b8c6a8407081433186450c822eac0f885b903fa080c5d6932908c24cac98580c4a67b137408586b318be480403e933ba41e06440c4834d19a14ce63328667145531ae35986ab0d6231aa99bd11f0c4d31ae237874518d6317a99ac4e112814cce32086ab0d62191c05b8461266341bc262532f88e618c2996c6610cce29aa995c5fb2609) (q (ReplayFast.packedGroup 6 0x4f7e5fe84df172d34fe1a78d3ea7bb09f41a342c9859a0b247b242f585de0bd29bbd377164d4f6e32886490cae19749c853d982064e1a842c65b0ca2195c32e82270442430c2d648198ce219ac558467da47619f456a437590320dd484253d797b22fba67ec1c519f94ede33993b690d70714435538b806e4412895c439271504de0e381369e1b0364786470d8cea44aa041c0830e1922660ef889896e700a45b94195839e06529c2c40327091fd62ea87f4a68710b43ff4c758d0a31d24e4c0ef139136961a98da497032e049a14f9180623e42816c179205948563429214914710fc4514e0f888e383a432c15f10c920e625a88388cf31a3433c50bb83c242ea9eac64b0ca64f4e2d885fca77b03b401293bc832713540c945ff8d1217fa024c065009114ce2448532a56b0c3495a4e6d889239b26abc06b1aad2dce00e8b72a597034c3754787803a1e1a95fc15f2595480633392be8cf319ac33c51b189ba4802877c5d321dd455e1859156a1270864147405380a6424a67ec0cb03f51d460e691b08783083c67e87510f0a1d2431f85a108760f04004822ea7a313dc83847db82c61f6a66cc0cd19b202223b1c2cf0ec5401632790048bef075c35c85f6a22b11842e585f922294f3e28386c70abd4f3609181151df9445e3649116a6470e6426e9322a797143c08e8c6ca0cf0de483350c1a18231e29e4c2e9089a18626f6c5191bd94f1e2e789bea65f172c9974d7f8cc635fa8b9d1731c654f161da84369913175464452eda5da1df29e1c1050ffa12aa30ac6150d214f062248602a77f1a1486a47f5875e3ba230bc6bd0fea185a701c6631c054ef62218cf0a48f136c92353bb85c60a3a60ed18f088643c260ccc19183a179c6114c198bba177c60c53b99842309c2ed8c24a6ab4d5474347678ece053a3b1c43b0b421d8a9dbc5710bce16929dac57b05454ece0db8c54a7632dc4270894a8f4f17743d38db8a66f4cdc318450d8a1a0fd294ed29d1f714ebe075820aa75b132c07c9256a7571a048f653a99e323b4c0b08e7ca6e70b84138505ba0b61f5a631c11b18c5417601e839f20ba022a9acc4e321294ade1eb92b6a613135c7194ecd9ea23d541918ecca6070b9497452eb838e07ea969c1690fd54b460b487d290d7059c4354e0b8cb60c341858d991c154a3e3629358a35b0ebc96851a78242044c77e5199862a34028cac4e70f5a1c84876873b077e02ac05081fa840710e42a384b5077e080c2735105a5d61b92350c0f50d41340e21a8d029c0f4dfc2168e06a1a7014c02781be960b2c143e650d181fe434a865cc35049e0ca285cc4470e6541965ec8c009c1b14b495e4ccd86a64a3a279c675225613cc666882302b63832822cc3508d93e3e22786129d4b173436490449ccf173c12190d09cbf4c248a48c351b32466272ad2ab063536c61cc857e9a3f15cc8d64c758af216aa5eac2f70b9e1d125bec24124d12d965be8bd509c2138c5b24c4f80d20b8c8824b77887e432a4a9c95316ed31062228d1e97ab2df45ea8bb297db11948324bd596fa137c5b74bcf8a2a2f3a5d0cba10a322f525ebcbd7174a2fb2497c92f12b224e42688948975707940d24abd9b622af4752816b1ccd2af60b2815f1cbd24be55e9201125d2af626e8e54924b248449284dd1255275e327865d0681271e03f82bf21711b861ef86e108fd244e6fb93728f4b0c240898c748c77469c1b643ef875a3e3a194c5d308ad0bc6326864f189d08563428afb05e22af44eb864f07de244c09684db206e201c3ec87a507260ecc58a82150b0618ec1b08328842b08b43288215063628323d2c437024a283210ac67f0d0e1a1417883ef157a244c09684db024a3b1c10a43ef85e2193c61542f195d6275c55e836113ae0bc42699095100a1d843288abd207a17642d78257064a28340968cc512250bc634282f117564e844dd42f18d0a19a432882f1100e1a4c1f78b652402331451f43ef8cd21a4c32884d3206e465449742f187de0bc225fc39307ae2a3a1f7c651198a2832178c68515d61f9c3ae89c715f634244cd84790a0a275c3429201212a20143d28abd03e219a43278adb122602540968b19097e283428992d3095e4af41eb83ef07e2493417885dd1635271e34286690ca2271c4dd893f173a42946208a3e938f275c3429201212a2af432893030a36271c525875d26be31060858c40a60711e440287a50cd212fc0968912a32b33145174d0989a643ca5fdc31b07264c0a5a4c35d2079224e1c98892957b1a1c53f49d794be275c3278685176a4ea433486510d26201c3ae9195021604949af8b7e93af297c3278685176a4ea43438abd20662fd49d58b7f0c9e1a145da93a90cd2194440387d913ae2ffc2de8b491aca2fea5a4c5bd08f24ea4116831b021634224ebc685176a2dfc23c93ad17ea0e4c1cc8b4908ce0a544eb53ad8eba126c5bf53ab8d0a2ed432793ad100e1f649d553ada75238ca9d5c64f0ca2297c092831b045a10dc1c98d0f17f54ea626984db16fe30ac4ad53a783d614fa9d2c24d024e0c6a6bbc5d51aed4e8e32d864d067d4e862e982451c4d4e7e21781d70e3133c61728cf0a73b01947e2491f8826459a47ec8fd06c2247a9cdc6af03814b760f192dc93930b644e453998822320401090fe913b036444e45258a921492425c84b26fd) (ReplayFast.packedGroup 6 0x33943268ce707660d440128355263a2184426882d09aa019403480b101760f4c1e883af017a11d4672864d263a0bf414583b306a2008c01283552536198c033801b1cc5209e03283d107661db40128729104602e41a880b1041607c40348845112207e426f883090470d5442b4811a0023e1c2cd8fea8edb19b4408876d104e16ec348880d0dce01941e9844d104645c445e4823902219b43b68827104601942dd80bb016201a441582fd05160924424482b80ca0f441d98595017a02ec033931d0c02388c4278d1a904716ec1a8806900ca20f4415824510820a2c17486e88edb2044336835100ca1db4403869307a2501439481f109c620f41d988348edb1d743b68811072619b41a88065105e20f41e98729076611340f8883509ba41fc8438823106d20be1a880b901621ca40f8820b09c607e441786f690633c74417cf3f0b363d22413c351017a02c4032884311720f441e9839307660ebc447847509c21a4c403875d1d6641fc453889f0a523442411c5131a21204603287f707a11f460928ff28edb01941e8472980ca492a374c66d0dd11c0e2ed8a128dd3176c30a461f9fce3bca24ec5bd0b6e230a1b3c6590c9e01a42d84351804a0d4c42b424f8ba63afa0b7c3611979016e3b6837a804b00940b78830804b4c6401293db02362172012c351110205bc02d883080370094032802700360f4c1e884650aaa16241de405b80b6093c0f8405b82de0d9c02d81ef093a019c034833d06ba3b848028025105a480441b8ba9108d016e26e8543017202c402d820b1e59016e1b385430e0640bc02d436786ce1ba430f88790e07137403384cd27b6144c08587d08c3f1ba41b384dd0a8605bc05c80b100d2019c0328827041620bc7618f291e3239c433890330646187c408843903aa1c2c718837a8dd305bc0f78831093b019c032818e86cf13740b780bb0172019c0328e3308f2201c3ae849d02161ba40f78187105e3b9c1b3883a8dd3137471988070eba41fc1c9880f0e1201949088550849f019c0328205031d05be05d80b900d2019c0b7831f06de093c130c2611dcd093e05d80b902de0c7c1b7806500d2220c0b28e87064639f20b7c16f1bd221520b7c06700ca244c0ac835101620194127816f0dd222820b7c3512586093c44880b90162056455e810b0416142c034806702de04b443a833d26220d7446188cb0e521c0c6a84729804a208c82b88c910a61b2462a416f89aa07bc0b78cbb0e51093e436824f063e02e405d836f110604b443c486d8162056403286e8849f02c40ac8065049e1ba6688889907a5093e05c80b102b22af40d381b10216082c28592c306a201a403386e9200a376c98888c70cd2093c427c4e109b6221a127c0270d26201c3ae824f214a128c9af88950726213c25884fb17da46aa127c22d111a2134894824f11151ba69fd886f10da240c3748692957b019c0328abc9107019c76f836111054b0e0338065024a2af2374c6e926bd44be09284370cba0c62776c10b26bd20ee41d8069225e0c8c428c4b91ee520ee033883b1dbe12e47dc43519bd20d4241dc06900ce3bb21a8c0bb017202c4034806700ca0dbc2938d8d03e20d4441d92c310a2082c0fc93a926aa0c8c76152c3a80e019c03292c29ddb44bc77654078a4e363402d4c558b9e315268dc0691a35501603284dd07a611bc0f854038bb6184aa00c4bd1e154ffe7f38ef0a7fb15b42db857ea36b01548da53fb8cde19c443753db80ca019c0c642dd85ba4f6a64dc3b321161ab43578c9aa43f176c2e2c5c50c253e868008fef0b863e824d6d21f1376134c4d653ef92fe13744bc518d8056008c9ae87d524d101b6202806c8c4f1ac435586269f63182c3088fb0a047088415a4a4ba31a4fbc5254f4d8d561acc2af4e9b9e9a3a7c06d8e9a9e9b03340678fa29c573d342a5902299d706940dc401199d60044715538da71a04ca3c4c5490f1110ee21d83c49b431a242658e230caa19746d04139897a04e240cc66f10314fe62838450a56340c41f54da19b424ac2497cb65125d3f9e7f384bd096e3f927f3cfe709723fe2608cbf3182a3044606863917b53b767658ef506ee3b729fbc49904050e8624c804107414fd6351865f092312449fa50b79ad6122c85b53f5891e00ba792c6591e492fb62ea8beca7e710c43078458892712942494d0d8cda343281ad03517fa2f342688b969d6b3ad4743526589a649929f8c44707f11dd604087749a6312dc3a8478988560364698878880030b0406980010de540260649008a7df297c28d8a3ea29f453c5fa45c58806171281dd033207643329f6d3ed1e86151481253ed8a8e4092810c04b0779242e52484d31475240e81093ed1216134c48153ed89aa1384557502192022a5c26d8aa29f5b40843068fac9843308461385b718294ee65cd84df1801278e4f189eb0b6e27727acd0790ea10f067ec8f591f860f047b94c1998324ee29f2c5d327ca15dc6cc53eb8cba1214243921b185d4fa625a84b71dd94c5e328865b0b59438e04a85d521c53a9e223870098b34c5c32c8c589c0f0dfc7034e619cc205947534e5b82c6396a9f2d3e509594f9e32d8659029604229f2cc3504a212a234ec08109de10d434e53e3846a090c01753e1890232aa7a2c36113e13c960848efc9e3f3c9478f860d1e893c96308860b1e49))) (q (ReplayFast.packedGroup 6 0xbb608c886f04be1c346f4918b1456397c17685d916911c36386886f918a21bc6f48a48918b37a452f486f92961d7c12f9309101e1c2490c86871bd228ec47d8665187207e48ec8a550d46120c43788c50cbd252e90c89d90d0e09b41a68e0700fa4d9414682f7109a2622386c26d09ae4254402903927261c323afc75f176a138c4a5475f89ae48921aed095100a40e440387e70dda45e42898b19160e4adc92642ed84da4254402903924322ba472f8c390bb24c943768e150e9e144c25d8af884bf046412f8349236228645069095101e1c244738e331411046608c89d884bf37a44ec81192362486413686870b2a182418f8f7306ba3e949b282c100ee097c427911106861d7c8168f2d01ae0bb21aec26d05ee25ec4c4835d12fd046690c826d069a01f492993651cea1a1c873836d02820d0c0c38119109d39d61a68687229527860f580c493b339d44ec85bd0b721d945be89e09d030e940174e7593b216f46f48a149ce30e941e8435d8d0e0d7261cc50f0cba213c3cec3b518710d768d2865b27460d0c1ae812b0f39397e287826d0d0e16b472ac6591c7f23142554e338a3247f2718c5292239045e08b802e9c17136c26989309c0f0c3497c49d993b22c8a137c26f234937a6343902f060a4d748c6834924d209b43ea833f06864854962486f8cca1a8c2419157086e0ed41d683a510dd276650785bb26ba2df493487d5243227626f2c115005d006e08a801a9bb7143c88c88c518b536fe95a92c69b4322cc8a248a78916229a4f3c30913cd3666364846b0a1215a24f3c50b040a2ad410b8ea526264bc44f385649b1704944898f989ad7046c1a9818a813f04b404f4d57922612aa27ac51109e9348e2858205037642ec0c54d1b8c223fc268bc0351c7d34467fe8fdf1f023d743aa8fe499f33bc474681611e6d13e611382a087d7135c27c424d906a12aa013c3eb004e121c242824d047600ba679c0d50dd533c60ed81549977143c63e84ab090e1c9639281be98d708ec41a4c55a7920a520abc191031a07f40ab4c41974e3e5261ac12526b904e60ea80f30271006e00d92b09867006c80b4bed8036415259ac01b1b412c2600d93f48923006c2484af580363c9255ec01b216d014e00d80529227006c9f548cb80364f8a17ac01b05e9232600d93e4918b006c9e648c380364cda225c01b0895230600d9044917b006c70548bb8036395245cc01b219522de00d8c409167006c86848a980363bf2453c01b2455229600d91a69143006c884489f803622a244dc01b233d225600d8cf09123006c95d488f803630d2446c01b15e9222e00d88b29113006c805488780364caa442c01b24b1220e00d8c6a9103006c918487980364c1243bc01b10ed21d600d911e90e7006c72f486f80364b7a436c01b218d14ce00d853290d3006c957486780363aba430c01b1b7d217600d8fc490af006c955485580364a82429c01b2531213e00d92a288d3006c234484d8036486a1b2c01b06c9212600d90e8908f006c77f484580363662421c01b1a45210600d8cf88e8f006c3a3483f80362cd241ec01b18651d6e00d875a8fab006c3ea47ef80361fba409c01b10251da600d87689077006c837423f803608fa062c01b018920de00d9040805f006c0174835803640c227cc51522e5123e27c848f21fd20c61168d648fbf0a4c1748d9a8aff0e6499186330c6a1f7c2bf482fa27a3a02416c393219e154227ac095151e06fc1eb84f4905708b466648278baa025415c48238b9e4a3a3f4c3df0fd11db607082fc8ed7083467947298036362a392d2e103811bde00d812125591ba6364910a8c3303e40a845b3a566054224ec0371c0d009e013831a88170494617865d086d0d9e0928c2f0cba12aa1a8c5191fa902f605e831a83e3135483f40bd8cba3e6205dcce50c9e3e6205cd0f90dde2b62034c42d077d019e2dd86e880cb13b41fb40278cba0faa012c0970371008e1208c2e8037006c01180bb00d216bc05e86028037008c00d806511820f441e98393089a231401280671186009c84a8465100e2214391875d06ce22dc1d9888d1d66102c83f88a507ae27a444d40678036008c460806507a20f4c2268025118a02ec05e860506a220fc05c806900ce2c241b7887306c23ff47c08ef11fca3a342f281611aae402479b81b11d4100961a8883f004a223427084df09aa230c0f88ce7113500964628393004a0ecc45b836711860d54433436780d201943358d170b7a08b46f2859c8163198c2e98554804f230c03283d307a223041a8883f017a02e405881f1041611d40fc84e3075e3d2424e88b68047006c1a8802500ca208c01188c5108e0f441e98729261e18844e185b280471ca40f8801b06a202f4034806700ca009c1e9844d08ce008c2d783f90bb218842d9884506ce35ac3b588368b6702e41a880b1041607c400d81f90c32138c26f84d90b65186603286f71cea3cfc7a08f2108662222011c351107e230c27181f91d264d6200dc01b1046009200dc01b0eda22ec429806507a611341e883930ada165403480230516090442b402385d20bdc464849d0e4a186200dc76d00ce01941e883b30036008c4508e23263a214a011c89106a2211401284d5004604b443a834910d1008e03480671dae3be42cd8f088037209c03283d307a20ebc05880bd08ea) (q (ReplayFast.packedGroup 6 0x9249f742e7833e0ec408482e70faa26b43428dab235217e42fd853310da169a3eac1090d1a1f542a6892e8fab1a148d485330a9a169e2d3802b0916495a2d3c2471c620ef414183d08a9b0d4c6314533999a0f5418d812111664eb21eac65d0612495a173d3ef033d097e3428c7521aa16ac2d783f91c4609ac2999006833f067c8d1824912ed067e4d381090762262c3388693101e1c244bb83691d2617642d39191033e15e42d585af2226085413a844d246615320cfc247046e1f5442683bd1c620a0c13a827f07aa097c1738b75033e46722d3c1090762262c3388693100e20143b08e930bb225dc757872306d2182418b85af04fa09e41e983d10b4e11341c9919b132610347d38f5d00763362757c2ff262e095c8404e55862e0c7409088569b571a148d48dab0b5e09d472a4e93a076262a72acc7526ae1bdc18d4e318dee215c18c4dab98ea4d5c37b8318975316bc315826b16e92b6e0f581e709991cbe56d8aeb162a3e6c58c43b182121a346d5846712ee38c4397898b0ce21a4c40387d90fce466c4cd89a1133a269c5d489970d0a46a472a839307460ec468788570dee47da72ac4670b9a4dbc1e783d722a24932397c92f07960f4c342804b074646a442b86f70e5e0c62718c46700fa331466683070612091c01783a3079d17de21e85f69baf1a1471185b09b071a146eb4ca78b962dee12488692192196c1294aab8cde19c45554a7d8bf203121b3c50f024a4b641b384ab090e08fa52dc5f90c55279e1248ccc93cb2f7428a8bbe93bf0d8464f49d7889a4a1a4e9c3530cce331408d8ccd0cae279a4e5c0f9270525f62e982b49127284c4eb85bb14460f7c527486192a616ec59a479f85220cbc145446d85f64cba08cc3b308d904260848119071b0ecc28784ad071a0fd2236ccab095a0e362428487194d0516287935a8213046408485bb028a3a8c88d8a32828b046475181090b76051408c8e9308d904260848119071a3a8c51b438d82323a8c08c8109028a29cc522838d130911b65218a6d13060e36449930c828b042408c911b0bfa0514236879f0b7621844e584e112fa3a8c7188a1314da288c52785dd07be406c8e2838c9397046488d879f0b763a8c51948619d4623d23cfc119021211b40a2911b0bfa3a8c5098a69146e29cc47b909109c225f471889d71b06406c289838d87fa0e346d3446d8232042488d846d049209144c285bb130511b608c911b08da1e7c2dd9269235a15d45098a59144629b48bd8a4f1306174c5b988728f3f04240a28b3524d2042408c91ad08da15d443085d3095221cc1c98a3714b629cc5b98a5113ae1e7a430c109130911b608c91ad2236198c98e846d076e0e9c4308a7d0b76264c4e989e5139645ec4ef4a7d8232198c27e86a708da0edc1d38a7d108a09948d6886107fa49a4084911b0bfa29a44eb8f88966b4d145bd84e3126d275e5128a1307be29420a2c1450232198c4eb824b04722cd24ebc34d00fa0a3413489d6994f092c11c802e86970c1408f834a92fb0ebc23283ca917b03fc94d44ad88da12a432c9320828f02d40618474821304642e581090e8a11bc37488bd0d9244840a386630d923ae422390a918cd051e17d85cb10e61a1c8d1911504da09fc06281470685042608c85cb229221cc00e8109076620d408a8436821304642e5914902123ba417b8245056a06e41e490c30c5506e6110828a827301f41a68290821304642e58873003a39547578ca702121d3c07c814702720f4c978902d037104e62398c8124e1042608c88bd0b9621cc0158ca70d1a3abc49791491dae395418f8b7307fa25f4085813902120f4c03d828304fa40ac978828509fa18c4326939b068e49e444a41098232395475785cb229221cc0158ed7117a2dcc4be810b003a3204256819f25ba0424979865925f64322256c119117a172c439802b194e1a3475784ad079211cc72a91491dae24bc5b9897d04164b3447341398a6e3f547738fcb02723f0a76bc6f726b9329e08c85cb10e6052e344848d0296132a4bec8e7143225f465389789d5f04642e5887300fa0d3409e8111031912b68d083d10506172c25691a107a2193497b4ea3849249a2749d11b023139d6422888f0959397e525854c96ff04449524b7196fe135c5b84e55875e391623383ca89e315c42784e3389b62452705ce0b266a2d9a70ace1516d2136c4994e1589c2134c4a14e0789ae29024a8c95109ba24c208cc119141e2df44ce4de9874a21726ccd0bd0b0504662dc811918d728445be899e93af01f41a68689028a391487089d7099530e628086b697a7453c5e94be589123a8a5dad3a518d52dd6230847301890d961b2862a96930e4c83f4b07895e1acc32f4af9a45e2dd22d3c2d1058a3e9a1b2cbe5264e169a093c79d06c9045e093811693b314fc4a5c1e5096123162878e548a6b1b242e6846b222e230c6cc425f8d6a1abc314411993b2046413690c504be40542fd88c50a6237d406245318a6214d473648c5a18a17ec88c865904da097c836927d11120314225807708e60a2c02b83ce90df17ec062470d8e1a23ac26d8a2a8e1b134c27088ec82332764136825f023211bc97a82ec86bb4ec426984db12750bb6285883d18bd097e2fc85ae82330bb408c8de9147d0466437811905da097c6f4918b14ae28bc72f85d906b9) (ReplayFast.packedGroup 6 0x2b7414a86bb1b162e14270872f15b616e4595491b801e2b7450a829517ca042414a8d8b001e2b7458f800f15ba2c8c4d18241001e2b743b8810915a62a1c48d8b3115e62c0c819856f08f2201c400875d05fe471c6a84b1f961e09044d14b1b9496491a56ec5bd141e2c7c14a810915ba36941208d8b161e2c6a5dfcc13177d2c6e2de8109150216f47058b2118262c9a587c6850a6746a42994add8b7a267214ac2950212003c54381090b7a2a0414ac29515ba003c58789a289eb0e4c27a4b0f9b4a2852526c4dd0d26201c3ae807d211a0f442268393210e144c75690be9443478496d8a211af6293256ecadd052a16f4572cda513390a5614a8ae5161e16e40078b2a961f003c5918ae5963e0a560078295142a0a5456ec5bd141d0b9e13593012782459214ac00f052a268c7498b3516462c6c173868d2066201c4078af312362c0c3ae870903f241fc68485510726433c57242e78482003c08486851b5646a486188272066201c4078af312362b8c3ae870923fa0e642898eb305ce2c3a14ac5bd133a0904011895117e22c543388693101e1c24403875d15da245457e81f920fe15449b08393089a0a5456e4bf18b7a19c4346899d0482008c4a88693101e1c2400786851b5646a45f882412186209c48a91cf15c92fc62de8bf118262fd2011c0230816368c18383b51d01306e283884c92cb257c8d989649827177481d4be586a60814631424b957a0924713831b0d4e092c2b986631b06099c6d04ba99242136c59e48b98aee1e9442288b8832301f428582051cee064466891e296e3304c2dc8c1e95b7302c6028c13158f179c81d4abd8cb60c1c1848845238529561568cb69497054c76384871f31214e6e189608497092c68f4771a4ca2db427089468ecb134c5e0474d93f613744fa472f82122b0c2dc8ac68ddb13742698a3e8d771d9453145fb8bba30222fcc3b32619169e3278659231d133e327845da35220d212fcedf02ca3a1a0cfc4430c05003e0cf800f04be10d62878125004e0ed41d2824110a50ec61d991a0861f0b0437941e383c61dc20d0c1a110b9097e0cf868d05ee003c2e781091cce3b9c0fbc235106a32c408a88cb03430e94445400f833e003c0d081ed88ce35dc17b8d9b0c5611740fb41a1801e067c233809505ee3b5c315400f833e097c0d0800f0b9e042417b8bd51cce4de43158eaf03da0a4c2ec8ac90d26201c3f38d57164e16e48f28c1a84bf118423781a1001e067c2e7810905ee09046d28e6726f23abc1e38e5505160f2408483c703ee0da46889377042b16e45bd41a1833e0684007931f1cce4de497a82a3005a08520d0c00f033e173c17b824105764de43338221210a16bc18d90eb0c3a4eca007c19f02121a340d08df5001d068617b85cf274209140a4400f833e2f5417b800f0c5617640d081ed1aae29b42dc8a6683db423472a41a1833e0bdc007862b0bb2173c31886af1cce2f54084868d25ea17e40628ee7046a06840f683d300fa09dc4979215042b0ef41e541a18342124425892bd07f20e1c0ef802b079e01f48ea41ed845a042450981ed0cd6425440290390d7507b652a8a3b14524824533400f801e283c2dc8a1082934c5409dc3c70569003e230819f1cce2f5417b85cf0212003c342825f0b4e46a42fd861d07f62b6c01f8ed70276401c55e413b95b60522007c00f033e11847338bd505ee173c084868d125e01f4718813b0a0a3b9c11a849113b249ca09dc19f001e2f5409d868d125e01f42ca82f70b9e1824084853706d23b9c9448a4b1f523eec747827500023e0a09dcb7109ba48a2007c461033e0bdc00785fb17ca04240cf836908c20fec01f868d0b9e0bdc773822d001e08d47338bd5017e0a8c15b83b10bb2187409d81498292191c85f413b889a144c09d86ed0429052635b8871035e07b40a4802f061e229a1d8c1090d0a11348788659115205242678513027619ac10ac6711405003e0cf82f708c217ec084819f10321a342e782f71dce08b45ea844d017e003c28283b10a2604ee34988070fb2421c397400f833e173c17b868d02123b9c11a80bf05460adc0e1836908c22f541fd8537007e2ea430e813b050609dc6f08fa51f963dcc7ea8fc310e210d400780d71e5904ee0cf868d0212173c17b8ee7046a02fc15182b708c20fec5d4861d17aa2064349880f0e120da401f8537089a399c3a6828f06b63a2c35b81af252204ec45485b11cbe0852745c6410c8a16c23a6c19f0d1a04242e782f71dce11841fd81c306d2165413a8fb91f4a3f2c7458fc305861d325d4c2f722d616bc084836904ea070c2ca8fb91f4a3f0c7e58fd91d160b443a645fb818a17ec5d44e678126399a773d0232629355e6ab903c9dc3408c1454ed785ee173c15d82b7046a4b925bdd375165d25062dc8940827f04fc73b4af9a21e2be2555c66d1555067e0cf85cb16f625da757c24910d12e865d0851720f93a4e09289131961067e0cf899f0b72267272ac9530b722542718c9c307a1355e08493770b724dd24a8d37b12a121be287908f1099067e0cf850f12ee04946ab486d824a44bc18c8857876a0e9442b484d8d0a12043ead3ad18b5169e230847317ca21bc12f448f9caa091c11b8e3087632dd40d0848f25790b9e5f2848924de45920cfc19f08de4bd417685f9227d067e0cf82e72346)))) (q (q (ReplayFast.packedGroup 6 0x481c2b78427067708b4129c3930d0d019e00784352066201c3ec87e7101a1b9c129851d06860cec03388310a66265a3d2c5d30f4920c6418886917762edc3ef89bc90d340cc40387e70ce2003c903856f084e08b41c98687149d20c6819880d0dc6201c338800f08362efc5dd441b8fce481c2b78427227a0e745a28b431a1a176c6cf82110b464bb43e6406796da2da42b88d0d00ce26ac14982e9048202a49a68b3d0ba6487c6dc8b6686771474129843515d240cc403875d086a0cec299885507262b7219dc25315fa19c40078427072639140079033100e44f456b4253a066203437388070fce1f6421a800f0a3a0d0c19d8253083611e481988070eba20c4419c249157a3bb418d4831922e003c7168303060224542b89033100e1f9c338800f240e109c5f4913d072e0e741c988d10bd708b4343822f106617aa20dc933126e15c4686806711a60a4c174824101524d3449085d3243e36e44984253921e40cc40288070ce2003c129882d194e2572129c479001e38b417f8253001e19c48198807100a20b448a433b825a1474007833b1e1205546688eab1df6076c418841b050a3eba19dc33b1dd521562e5904e84a709242e5825310d100960aa8cd11d8e02cc0ed80248f4b413c1db88688a671e944644435886a003c587443591e210d45608533158a284c3fb87d0886b1474007843510a905262e782f7029123c60078b0f163623c44bb800f10a92c661c987d091e32c64287853315561a34443843506b62824007868f100a40e492388f122c223ea58dc9a1086a284a58cc5330d1a362c1ad800f08422aac34788070fb2284c0078b1916362c7c591c3931b7223ca58fccab192212141fe8fcb11d20f7c4774b1996320e4c6dc8a40963332ac648848507fa3f2c50e83df14792c3e1d983d1095a0a0c7eb47df9a1a1f7c033471581921c524e9d02f13a515fe26e857e9603036c9f9467d8cde19f2292c42f0a49200e06c8802917b129445e44938712124a446c0b711192266076889895f700ac5b94ae78d52436a547c33527b1271e03192368bff00ac2ff40cd819a271a4d9c04b27391c5601e87148f8307443e049198cb24b02489c03716091a860b586a0913b072c44e452583961492488ce151785237e06f91b6900710b440148879d8e3102343c827249e2a3a299c1570a3b003c1f6c68d24a90cee763930702a5055e28e8353205e331408d865b061201f42a68d9702ae07f41e9833b110e0fb228ec68d068614743438533245a275242acc35024a244c4c584370ce20e4c213899d04922152343c51d068614cc5a68551932a138446845338a3a003c4d08533045a0924902899c8a670d0c9348b0e8a3b0d0c342824116fa14ca0b8c10b02e10d0e007851d13420d0c5738e9324bd147628e868d04821544011892e8aa314749d0824116fa008c00788190d1e201481c8551162a2a0457e9161164d154600788190d1e203c38488052072201c2a88687105a2bac53c916115ed20b62b789b28d0f003c58c8af1123215fc63c81f9105a2b822a8c7d9160224445748afb1b7207e489e83930aa2433c56b451d801e14744d0834311be2b9a1a1c687060a09b41a4909d067e0d0c08992c495cf206434788070eba293c4ce85730492470c1c9885515bb265483f8996949f20642138393240e08b4205856f0d1e20144038995132e26ce23c8e6b23f514765ea851c91bf362c449c89309a613844884893921e136c574451d96fa09049d085951b1626cc52788df10c2224c01481530a3926ce3b88e0b13662daa527c819001e1a3c402903915ba293c571cae715e620bc5714ae7963e20bc53b8c1315cd2c7e57b8c1314f12b76007881915a72b84578882f1641293e5919377193e2c9a4d9c68d06ba40fc48149af8722193c2d848df8482331c1838861904e322417782a28a3b20641b4800f0d22201481c88df0a3a0e4c430491b85de0a2246fc8190d1a1dc41ae890313be2daa46dd0c30b5d230602a83bc917320f40dd451d9f2e3fec7b19003041e0b34021822f1db21472449c241044209e4054486186d2003c7848f971ff60c8c9bb84271509214e57b836114f120c67a483771ff51cbe2058857185d1aee4188ccc8d27091c02a831c88373c547608f4908363a5a2bac569125d0fb63428c1d21190f069a983ce852b0fb48c74117876a0e9408b88351f31092e8df83ca827f3ec47d6400f801e092c50a824b052a04242dd83c127961aec4c18577263a1fd49868575072621140888b730d26081409f81908d2728cc52c89ff2146293a1e0c5bb04960a5400781090d1a0d6c34981190a161aec4c182450aee4c742e986590c9a052417785fd04e20f0470a8e23275a13145d3852f108606ea35dd3a112ed1a4e084824b0d1a0d6c14a800f12ee09142bb931d27421fd498685d30aea0ecc422886116e63aa44498fca84970a54007810906ce279c1248abd0636042c1258253022622e446089b307262b4c83584e111bd092e14a8249157a0c6c08589e706ce16ec1298113117223041c9824b0e5e16ec0848ac90d26201c3ae84a30d762a72397c8db09c226ba125c295157a092418d811304a623041c988b90216279c1b381090496206492f8693100e1d74251898d0d7726c460989b6852b2b7414a800f12361aec5f2800f12362b74429800f1236) (q (ReplayFast.packedGroup 6 0x6c1188901001e2434335856f1a261a4482483930732201c11688ff0fce1a1c4674231828a006c74988e4828b019c2708145003629e20a2c0670036136c2878e93028a4d6c4fb414580ce3a4c287800f0036136c271814504624f841c9830193fa3584501423189b627da0a2cab7154e21344d487f71571006e00d88d100ce13840a2801b132905160a2801b1d2623320a2c01b00ce136c2718231028a141c9ad80670036136c2718231028a362c4bd4145828a26ea118ce930461006e00d8533072a0d9c338800f0d22201481c806700363a4c5ea839b060225944b043018ce21a4440387e70ade2fa4689904907320e4c0218397092e200418183010bd50e6e49d89df126d0e561b38671001e1a4440387e70d1a019c00d8e930a6625442b78d1320920e4c1168687124a0e6448743678ce2006c007806706ce1384348880520723a4c3338af706c2433464f85d90bce2bcc57791df042d0d9e03384e309c23a4c575401b8ce2019c007868d06b61a44402903906ce006c38688fb162e433428985d90bce4efc47a401b8ce2003c34888052072143c1ca839b11e6006c47b89df11f50e6e0078691100e1f9c3db856f1a2641241c9822d1fe64f846558c910d0e3b1c476848511de0ff4474847f07be12dc77143958ce21a4440387d9231612041fa83b316450d9e03384e1140e019c287823106ce0ecc3dd8cab02461964445823d06510d9e9ad918a8463143c03384db0ce2003c34888070fb21a341ad8367084208c49f083931b72283a118c671001e1a4440387b71496290450e885f10c615bc1188d13209218f418183010726010c1ca8cab1922164c2428a3d0e620ff41ef904319f63b8a1b3c4e30ce21a4440387d9231612041fa83931b72295a12cd1c5007d08c634888070ade344c4008393046108be34788070fce26141178a36846311dc655422f905e20c4512420f82460454447401b8a1e0ec446483b30aee094400d4149945e20bc50f406784b2019c0a4851d02ae2b141078533131d083e3368acb001e1a5440686e7100e1f64560825b27fa08b41c987d1153e20bc549898f18aa32220a4c25900ce1a341078149131d083e12c80671582263c17b825900ce003c28e815704820d0c5628c89157619b454993231a722c6454f406784b2262c11780670a3a083c0ab82590a66003c92488070fce2b245a6823115010d0e36486670482085c17b85cf0d4632241b4862c841f09644c5822f041e096428e8157001e14cc5408a7914fe2a0c543857f0fbe29da117c2591316096428e8157001e14cc564822f1501096612c89a1068614cc1a1824102ae0d9c12c83eb001e19c434788052072201c0f683ed105e0e6c64482e91662167422690c087db302c6018e37181d0e6e5ad8b531c6e2d720f6cb9103da2e221b3c2590686055c1b3839a87d709644d082f7001e19c412c868d02920d0c0ab824119122b4c1cdc7d107262c8469c8b288687284c12cc2590a3a14cc1a1432192ee052612293a10f4a052212cc25906420d0e0ab899f158e269a190c97704b3019c0079033101a1b9c12c851d02ae0c8456d8c131812176c5f087df07ae0d0c7c783df17ea27a45ee43218a3a09040ab825905ee4de42e782bb078e021c14982f72066201481c88070fce1c8c0078321012a0d0e5a88ac716950c8619085d90c5611342068f971ec61d548084321a19a171c2b88c0884b3019c12c800f07da055c1f68671084e481c417856f2066201c3f384b3106208bc1908b5918262d52190d033101a1b9c3718671158e2d8402185db1a1a500c2d1821125da4d0a117c68f240e08bc2134259841e265428e820f15da003c0ab90330ce2481c213822f100e1f9c118c83115c508be40387e7101a0bdc9bc85cf05260f1c37e8ba307023e5c44b9010841f1474916806682e319441ea4067886a019c0b88909155a40dc403875d041e262c1178a9e841f083c0b88067155a10d454f8909206e201c1a18ac51556003c560913d1526262c007824119120ba417b8acb0c2a177c567417180ce08c44e08231041e05c400783431556019c34788070eba10d441989b08463083c2998170845f2d2498641ed9c6e2e520b8c067134210d4033820f0686003c555868f100a40e40b881ed17822f1c71b8bca83db10d4033820f0686003c555868f02e2201481c81ed12ce25b471b896e83db10d4033820f0686003c555868f15e2201c0968241001e08bc41381ed1e1108be0078b21227a2b820b8caf1001e2aac347880f0e56201c12082f726f22f541e3828b1f2e01ac0f68f0906420c8c7fd822f05ba25145d7831b03f205c2117c479025a20044b3856d12bd083e0338a1283db054c0aa8029017e0a8a033c0671316147410781ed001e0d0c555868f100e1f9c03382410a6608bc413883105262b0c8c98abe845f2aac118868f100a08bc403423195561a3c40686e3100e106c554422f905a2a02107c00f00ce14741a181ed13162aac12082f726f20f1c7b18f971f5e083c16082590e9218fc118822f073a109a0f6c51d0686019c21a8a9d0ae2003c555868f101a1b9c40387e703da2a844c685330fbe2a6c546921f084d07b654e857115560e6c0f6898c87372a344c68a971202003c34788070fce2f5417b93790a662a641498a9b1f5e07e483385c9084e0e6c1f587349063) (ReplayFast.packedGroup 6 0x67a1fec27b20290fb6327839087d73dcc0b28ed287734e2466f80c91d3d0ec61d885990b363f221d8cf6d0b2e3de21cecf491d2e0584784439b8fce49321b3c4410ac504fe09f90291f5e183c80f434386860d9a1cbc65b07210e565b7812d15450dd633a8c9f103a1d740f8436797622ffc28d8bd686872e945e78bd6867703b423a432192ce2b140968bc086072e0c2688bb8860319fc3dc423b8d4614147014231911e213c3c541919c26320491a85608313120c0a283870961026667188a911210186337866b24c1006e00d80611509006e0c8806112ea08ec04c801b08ca435a00dc23b2742018400d80990312003c5648691100e1f9c1188a0113e627fc8d789f8846327a41eb91971429006e00d8d0b013106260c48191846208ea0c4c1890132018400d800f10321a44403875d0322042c4fb935f13e908ee007801b00c208ec54083010cd62a2a180c56f1056412211dc00f00c2062418089fd12ea08ec3358a02860327f418089f5047f0e644f9418980360264847836681330264030801b1b4a262a04cc099068608fa04cc09900c21d340c44099813208fa0c4c23f00c2003c34a88070fce1f644fe89770ade06246dc423f860608c411f430380c227c211fc0611316006c6d28061001e08fc4fe89f513f615fc4f9423f8036423c030800f103227dc4fd8a0309ae14641ba4061847e01844d0423f803636940308a128133478400d40618ce2003c34888052072018404c89a32366269a04cc0990fea08fa033cd5b1d66042c27a4061803602641d883030036046c04c8511047e003c033899d0b9a19c434888050ec2201c3f387d90ade344c6b28393073a0e5c116831b08ce0bfc20f806110020f5c23e839a80cf006c033908f047e2652181c977047f0264007801b0ce208ec6d28a0e845f15bc68981898676359204cc06700360264117823f040a142c08d8ab503764bc40c490bb13d214a49cc9286845f006c11789e7047f08fc338800f0d22201481c8a1923662852117c395001e006c033908f047e281c3388691100a40e41178a2923662892117c6710d22201481c88070fb24ce411791b314c508fe04c8d0b003508be3388691100e1f6499c8a6683db177440688090dce144c4eb8612813302640f680670036423c4ca84dd1335026600d8da50ce207b400d8067211e003c34888070fce08fc11780992742448c18184dd14190c0e51683df221a28ea11fca1b09ba287a117c6710d22201c3ec8a0709ba4ce452b41ed845e006c11f89e703d908fe4bb822f8036369411f822f01324c341c98a0d2146282a11fc22f0036019c847823f274228ca11fd08f158e28ea117c01b00ce19c4007822f047e0c0c5268a1e860719c44178a0e847f003c11f8a23158e28a211fc671105e29845638a66845f423c5188427072635ba04ccafb1191019e00d809900ce08bc11f8509040a046c0dd8cd11ad508fe00789e7060626b4338830315f208ee2b79049045a344c1c98691100e1f9c343422f8476006c04c83210476019c4d6822f013208fc00d422f8476019c04c801b045e0c86102850b02362ad419081ba845f26b4338800f045e1cbc1168d18845f19c41178af880cf026400d89e7003602640338da50ce2003c3488805100e26544ce882d132d07b600781ed13390e6e5f4924d17460b2c3ab43959b4a006a190d2f124b9019e00d8099047e019a181c11f07dd08ee00d8da50131019e00d86710132003c572842700ce481a117c11f001e458c615872f07260e9402b84871a2600bc11d899c81330c8404c801b072a0c0c1ca8671001e1a4440290390736134c685822f14890e569e5814886430c841ca800f00360ee4338819102161a44403875d12f64d7c4bc43b98036026419085d3032204444394321864202641a1c7f512ed0c864bb809906420e54338800f0d22201c3ae930d07260ee483f8a3f143a0d0c52243b9945e286c1a18a3687630ebc2338c468643026434683208687113c1a1439581324f2c00d40998036003c1ca8099076229042698a30876319c434888070fce1f642b78d1320920e4c11683b109a636c450e868712f50ec63388691100a40e41cdc1491a1628dc117d1b3121505263768a2b09ae28ba04cc3950292026400d8671001e1a44403875d146229049af810b0321052604c801b072a003c50481910216342c338822f18261a44403875d26be28ea04cca0f072a19c40078691100e006c0ac8a09240e08b4213804307261f9c5f4856f100a40e43ae89770d0e05248b08a3b08f220bc1cb935f0bde216c04c439580360d9c338800f0d22201c3db811d0a1e11441c98d131482288452b4367823a06421a1d0670b3908ee11d88ba847f047c1d98c6d086e1d6435a8659090e08fc22b411789ee07948a340bda7f2045c11d80bc8607142c1028c2b023a07040dd8ff319a20eec1dc8189106a15dc978423193ce006a0f6c6710d1e201c3ec86ba828b120c83984ba80cf08b41c9840a8037019c00d81451212136c27084e3155a2a7c55d850727c2306c9ad8393158a34e4560414583da006c0338145126a13744aa896f0ce2003c34888052072284c46e834312da38dc0ab896683db19c400d800f00ce13840a28691100a40e42718b79142626c45ea815703d9051658d801b80360514118890711ca14cc4674231828a))) (q (ReplayFast.packedGroup 6 0xda42ca891d26aa06c409843e386d24a12180c6c706010e3e1c7831719960c6411b824702261424247438f8d0a009432e83d5071e05c21eac52909890e3e08d8d228543030c86e4025891e0094150824105ee4de41108288854300943b7824b8036269210ad297167500960128215005a0c0c150838f06d2092c7df439b890a427c853438f842a00b48cd830384822182150c215004a0e8c1f183ec8497268c4d085db133d0856012838f083e0f5410a857f198d0856012838f083e0f546c6802b005a21141c9886d04960da415091ef0ca20c5c6658319045a054c085839b06420ff41e48281042a276c58a83031f4215c47fb86111f55085621a8215134510d67d089a087fb0ff41e943219ff63ff477885ef1fca165c190439b90a6489c47e84d507350f56015802d108a21b400d83692506306480083d513c5107e015802d071e21141c5886d004a42ac9ab90f1198e0c5c6658319125e1d521c7c86d0496009414a831704920fb41c7839723dd10562cc85971ef90ff60a3872b21250fb62bc83ed0b550f3e05a9092872f193c3268390871f006c60c928306d20a547f08cc7062e301c4f589dd045a22bc4f742958cba0e5a125c025071e0e1c14a90ab079e01ec12543f187fa0fc42be8fdd112e3dea1fecfe10afa3d821f9d0011fd23d7c44b8f8484970e1c12583cb07e611d21f8cf531eb63b343b143cf879e10fc69b814721250a561c3912f071e0f5c00d802506d2199c94191c307c6306414a8fe120020904603847d1ec234a42be8c0c87c70e1c2d79357062e09dc1e843d5998e36943288ffd07aa24ba14ac01b250630646ce86cb13d6175c35b89ef0a0a266c4d08639139d08562db899e804b0da40128215007e0a542e68e1d0c3a0f8c9b74295891e009410a82950bfa19fc18086ad074617f4288841f091e110c2bc918e852b0da410a801b0bfa4a0c14a802507c70e8c2474295852a13746654295a25e123c2bc91c10cf90856012848f070e391424783f10056111c30185fd0ace4c04171821507c619fc14a43e38d964f5470e4215834a144420a8d4925aa1c92012c0250ede08521cdd37710a62dec91384790ada366424f4215804a1d2401283e306d20e6c01f886d042a1a4c1de80a307120e2c1fe85fd0482199c33f85b1108e0b8c18986030ace4c049e092791c2649cc67543fd804a0c5c32883e487bb00d4679421589ba0c5c18c8247022608541ee864f27a60b8c13b819f079d085645485fc83fb02d405b8604804b00946d2807d0a9a42340fe89c9277621e2012c025198e0904183821505ee4de497283c7051108567498025198e1974184865124ae24bc6c8865b04820da41cd803f0cce4c7410a83fd05120b8c21a81b125090ff632e83fd15fe49cc35a421587a6114414840259d260e6c01292f1042a0f244ea86d6842b009410a839b1d2613d413b868f125e24648e0848e8d1f2154749848f06d216ec00d92831fca3f7c7fd8f810b36301a2ddc579135d13d618b84dd8cba196c1eec391091d009610a8369073600fc749866707a20f4c34989c90c3a186c14782910d6e0b8c124850521260ef42d4801b0ef20f549418025125e097c2dd42159d260e6c27a807725e21a3c1c983c90f0e08b4124827701460ef41c48215125e4dc492b921509b908561b487a3042a3fb47f88ffb07ba3a8210ac2150eb11e8e1b49215004a09844c547879d260c7418b81130cba194492b892f0dad1d3616c82fc8daf0da48cd8fed1fe21b5c750468f8e9a0f2a27ac3d3028e067a26ec6690d1e125c26e84f5115e2672347c68f12a51d669bb92830b0a411c924474d88861d323aac22d02161d5a3a4cccb0aff19448f7439b8736123c1c38d6e87370e6c247802d21864de466386511b96111c8c785fc8737123c1c3912f088e372c1eb86670e920c5c18c824902161d542bf839b0ede13fc302814707950e6e334822d0bb224bc1cd4757933a26544d09101132515fe3338dcb088e123c3a487550c960e1c34285fd079618742bf861b1bbd15fe22383fa8737006c2bf92830d7a277440e839b13411d56010802d16120fea3a4c48f070e111c33386570e921d3430d861d0d6e14141fd474d88ea01ec1e84749a276123a242cb9920c22e5223bc48508ed1cd64e4828e8e5703bc17e41319d3a3a1c7aa8fb31f6a00ec0984723a602226a386cf5d1fbe15f47fd46fd8036277214ac57905291bb63c381528d773fec7d38f811fe21fc47f2447d88fa308212fc25f1f711ad67eb83431fa91a3e72a87a312a119f64978fb88ce32e5c5fe8bcd1972309a31fc5b712e118b679381631dbd08569bb8215250518564b88959129225cc996867d1bd917ee568812d179917be7f68f9f0b863ff220dc1db083517ae3518c388b934a0c60c8fbe8b8f02fc05982fc8b7714dc49e8ff88b472fcc65c8bbc88fb2dc42dd85bd18110d0e23e83428b3b20dc1e9459389c22ea22bfcc2516c62e6c8808c148ae3176c2fd451d80f60a3a284c8b311121a141738c7489eb25ac5c684df17ed13769dc8972892f4f7c4b8447d88fa12142db8b9f13c912165d08be30a2a2f1223ec4770b6e2f4a23bcba117f1115e5ec906527ae14545e84451888634da21bc4db09c62d0221ad3910565109e75a8ede88370664983814e881b420c453802e881715ec2d7822b05be) (q (ReplayFast.packedGroup 6 0x22cc07c84c88227044c751801a8227008c0f8868902ae061c18281310cce4d7408983170e52173423383a326de475c3528dce83e3008c0988c8d02ae008c34681f1040e342c92f4207a05e24ba0f8c023021204c47eb4187804604c46468186834b18ec01f41878046061c116902f26ba042c2a88756832746e497484fa82af008c0988c8d02ae15448178022830f49a4011415782ae008c1828131062e08b408490b30fb2268c4ce825b133d05c62b685a4827f01440c341318692008e01283550036269429980228243006c9414023804600941aa801b25062ccc4d29379052608845448b25167619dc41085d90b5e085205cd3671639008e011802506aa14cc1254023804a0d5400d8b370046006c012835518320da494185fd040e02e42db90008173006c5964023804a0d5400d8b3b004a0d541a9813101720904011813f034a081c00d92832476048432e82ff0ca2196c80a9357231e095c2ec93010ace313c22f84490d7a0f04939881d103e0e4c3ae87e70e5a2ccc926891d064e2d1c0f88aa2824302e4120831b024204fc0d2850b004605c410983bd005a0e241c381931c1a49cc258852b03560bd46ca42138172090418d8131004a0d5491d801b25060f441e5827d081616bc37b85d90b761af41eb881d0fce2c949268b3282e300941aa80b904820c6c4528121027e0694285835300460da4098866704260ef48b38493005a00fc32f819302e20a14159934d03621ab4858417180363b1c285928306d20f4c22f821704d616a441e891d02e209842f742178b5e1c8c1454213914a0f441e5827d08be46fc20585a707221bda103c01b164906961208303104e11946bb82671c1e16ba09fc02506aa02e412083530046006c94183690262199c365892f1bf63fec7ae904b0c2a04fc7638213034a3bc209fc01b004a0d4c1aa831b1d760c240a98ef1040e05740ad8e8d1e6e01ec1429279002e11d4980813e842748ec497801b25060da40858ec70ce23bc41ca85a30afa128c544879b025a40e464f8bc88327088446d4171959a2e4c5e4819317cd04c605c82410d0a46a40988217063504c6342802506a61974184901505ce4d5a05cc01b004a0d540988369250605c41aa83530b2a0c54141827f04ea464474988b5017105c6012835500364a0c098828306d2084c0b8831104ea091c11b822d0dfa199c444840d0b5e12342b585d9217e0f4428983930d8245dc2c14217804a0d4c09081130a121bda0b8c01b167504c6012835500364a0c1b483531d2604c4133827d042e0c6c184817102a622d414a42178426199c08982ed02a6247414a83d107a624bc13082170aa904c6012835306aa3a4c00d928306d21bf480a831b0242044c444815302620a2c45a82c685db1a149d683d100aa22ca163c70d1ff63bc47d383c91a36081a14ac8e11de10986130816d02c639a2130ce7302ca3b1205ccf811d763e9c7468f9f006602e416342598ee2498a124c1611de9064e28d8192842f105c2eb42078bf625c20d2cbd112e604b456a411ba54e1d2a04dc36114ed009601286670236006c3648369040e026c752864b21324a0c10982810e79026e1038241004a046c4e982170a16091c364852708de21b404d81a504920c648ce8ab506124b842af84f707d9092608d82070136085c01285270d16199c189924b05021d14353848f0ef2490a04dc0250236006c2939283040e092412089d3042e1bb41b4809b0632405413b84271239026e08d802508de4bd42858207048e08dc189809b04b2069c130852b05d9098624884fa84b311bc97a8247046e142c2b284910a5614b422580c506ca147204dc113023600942378217040e09041b486c90a16199c12c855f07a6026c1408a5a84b3142c180856504b2319a10bc025023614d4012811b08de142c364855f0a5214bc28989d318be106c0ff820704922d34829801b0482085c18c86fd021626544e7847b091e4a0c116848b0996112c1e586690c560e4c2ec84a10f421e6c36f90391a1e1b0c6124217848e0904285865d0ca20c2418983d5233a061e0c38724840f009428586670236274c364831d062e4a4c089865d0cae1944183821718ce3a946bf909909f20984103848f052a4d8c0d3934f070e490a14ac01b06d24a0c23786c90a160c0437e89b522863b1c17f810b052a0e4c1c384a10abe1e6c04d844906422444481867b199d0a5614a837d07f6030c223827107e20fca103c46f0cce195c10b81130a164bd41038565060214ac29680c5089601ec148420788de4bd40ff820714fa4d5a180c50b0aca48d45d58dac84c3009408d831713a605c212fcfd71e5e058c775411b823600941b4801b0bfa149c2e441a594aa025c97883ce830f025c05981a482370094180801b2506046c18b8cc7063204941c78c1719961bb41b481870b5e247413b825e830f061c980826104d609dc2ce4261a5060da448e83e3116a150c35d8ef104c2155c7f38aae87c70da431683e2830f09cc098c5af0ace1d3208dc025071e142c098811b040a06ec668807d030d04c624781311b220084184865d004a142c9ab901505c64c049e090b524e60a540d283a3233904c69ab901505c642d414a93c1004a0c040cf830721860c4c0928309071e054c285813104f60e8c2af85610d5a06c49a683ed916a1b5a098c01b2506) (ReplayFast.packedGroup 6 0x22c0ac84010812053c3a78f6b06724b2410e889e8943038406e828e893f39f49c08f5089274fc47bc449187b23dda211c6e51ee50f8e9ca8f72879f12dc7b943959cfa00c40748f71085e3b221bac16d1ee503a67b980c701d2038c74c80ed1e3239f4018862527290d8e30c8eb086a7330465f86b6868b15bc04a8423089a0e521a1c02314610cce122814a865f213c1a240278a1e049401340918d5e1ab4048933126f90be693586b685cf008c535426387c64ffa0c3c4b5030d06be0118a12830f20e43c0869b09d50516022808d0aa5044627b8c76815311044f0409b84f209d4197809b05f20d641a7811100460d4c1b183c7028a2984534898313fe0d8451980a9056a06bc3568a1306ea029452141458046285401185b7141d048e4fe85b71401044617c834f078e008c13c827512fa25da04dc32f022209d4011809b030e095a04dc27d01360eb41e8409b84fa0ccc011832f06b20b9c1b18353069e0da428781450d8e339405d83d308be292c3278123089a0fd40d0839304c620dc41e8e0d0ac609842898b7b26ee026c9138a1321121b8452843338a1e19940528681090239c462d86a504460d9c6f2414580460cbc1ac82e706c60d4c1a78369078e143c13c827d04ea0ccc15a80590566221c35681a10bfa0c9c845802d0c9e12ac0d881ab04c2051491380b9068614dc26c902686c723cc47a85b711ed0cce011832f05ce0d4c1ac827d06650d4e5368a730b6e299a199c2e70cca17f419385d706c60ccc01281230342088c45e83d08667143c33286970d6d0cbe13a82f904f20d3c1e38f0105fd0be60888023142d095e1a98a6483e323d40fc8a58822304440b8c34d0035044601183cf14da095c346811114ce19b413a800f0d22203437181710bb209e413e835b11f60cbc19981f105f212448968a728923008c3818a6c85f31764336800f0d22203c38482f90e0629ca17cc8fb14be138c17c862a822309d408843cf801e19ac01182570d222034371801b18d64edc50941f183de0f3c0fc81f11dba345c748448f8d1a04241ad448d8bd20fa2245c88f0ba1121e39c90fb0e76449407b8751033a12cc242c4ed0a6d11f65ab8b5f215e2d8a23cc00f22e9094625a84bd1e11026e04d8a28847b094411e802e88d33e2c25b8ed4800f10e400341078cbe0874083889e88a343fc4e19168886b018c042843322bd109e3bc8052804b143c63e8cb11fe6121c01241e783ce186220fc01b04da23148d2441b82c6059473c4349869242ba20bc4d10a3211e4279440d8982130c10e42b1a6260ac42a9440b8812417c3d842c19856193c1f2400781a60b0400343fd80661baa1f9d0df21da12f421c936b1cfd085e3f1821683fb49e40fe90690c090fc67318a7b07e24afc0b48e6487e329ec72d8e5c87db256c1b0890484c3098467c43e3a7d2187a1edc547127d0f564a68e6102d6057c73443cf9dba0ddc0b08e84822346b4088424d8cca01dc126826509560d96327836484ab00a400e825487833db421c8f7487773c7c7a18f4f0c1e3c8a11bc23718210ede46582b2861b1a2418643ab8a0e15a21d3c7ef24fe20ea1d1c6730d7d06468f092db03210e563d384bf11590e4632e830b0f3a0682186c30d25f90e3e0d0836782464f121b2c6590cba36fa1aad05b27f90d4e53885b714d50d268bb93fc865329746e38a38864f4244509432184d2246a121c0bf0182181a02cc093048601dc1da812300b106468b1811d211e0ed40c8431da3d63e4218dcba709910c6607c91d4862f095c2d742f19fd216847c241898a0606220a2c50302890b9e1788c9a807f1a9435486a30a6e15a423291bf007e117c17343158a1622e2189c1d10d390c0e16885f685db03648f9423b8d462c1a114cddb10dd088628993ec841f0e944d941af94460e645194191840a064455a414b8036446c088c2ff02220ecc107411185fe4c340d782ff0ba60bb400d868d074e0edc4278873263615dc32c91db0222052c49741af85fe4c3417f868d05da0884365823b001e1a54403875d0ba6006c1c983b7263615dc181888f23b606bc0db93e70625088617f91a10ba6006c17b90ef1dc208a411082df26a104461a68111027a0f6c0d4818a85db061c176430986660a42176c01b062a0bfc176889306124c32176c2ff261a0bb418a801b1b0e0814011800f076e0c644478b7f07924a1c289831686334c6c17f43178cf21a444029039142a286440490af22fe1d941cd431585fe4c3417f82ed001e1a54403875d00360e4c1db83092636223c57d8313804617f4007902907363acc83f8a3c86130edc98d92ff111d0c1e1b3856884630eec1d582308443088498d857722724e8a181c66309fa194c35b43019752164c269892285ff008c4bb420f8a1e0ca41078e4885db172c3318c670ca64322173c1eb0a810b1e0f280c4852b1a2432f84cb066200fa135c6c90bd5096e05991c8848f091c32f424b88d20f4a123c22b1069081e1038f388483172c3a24237969e2f6c1ef8c0c842f434c8ce404f809e295210ac65b15e9084e87b8b86840f081c27184d711a9081e46c84db137507c678b8ed102c239ea09fc465209904c628890e2804b1c9409f91ba804704c401280230d0647ba011c131004a2df40114187876612b2089cb8709be2fca011c9a502262df40114157805e))))) (q (q (q (ReplayFast.packedGroup 6 0xfd2036c07f21863de404482d122b101260118128800701e40248f7500063c640748f710a9210bc063836308a61e4c8c1808e8007000c37f80b3016a02dc41f8e9901ca39f401880dd01d23dc406387ed00da022c7b58f6f08021c02001c0031d6202cc05a80b7107e3a640728e7d117e205407ec16b1ee5000e0248f75034e3c3c0e88003016602d405b883f1d3201fc0728e7d006203ac7b380e91ee201247ba842f07720b0c15f8f6905ba3d9206ec4ed01d23dc40248f75067203f478c80e501ba3a6402482ed1ee903f60748f7100923dd42178003018e02cc2a481cb02063da407e8ed3066a148436d873f03f6058c7b9433580920f3c7ba41378812482c3f6410380923dd408183771ece039c2118e7c820701247ba81cb01d23dc42a4842f0e6e1cfc3df86d50a4618bc35c86090ace3de206fc0631ed903760748f7100923dd42178003018e02cc07080df1ece3c642a480dd081603f608181cb151e0cd4259814f0a42056436d873f03f503760748f7100923dd406f8f190a9203740638ed327524bac39d88bf020d01ae07b8ed2809301247b580e91ee201ac73e84ad0d9e01e62508e9880d701247b584911e3203a47b880e701ba3d9c74c84090fda1c1436a85ed1ef24c0c20540499ee604dc0358e7d01ba3a64001807909223c6407e80e91ee21fac39f86d5094601241c38f6d1ede101440144a381d23dc409b84911e32000c03c80fd0a9601ac73e80dd0fe63a6207ec1c9038e3da45478ed28093037474c80030ca219746b88d73007600e47a88eb101fa012209bc4911e3201e4001865b0ca202cc6b88d7302b2058c2d98ed280d7124478c80e91ee201ac25684a31da6071c09b8f728947000c03c8a8f1ed212442518f18895b124403c80030cb619440598d711ae605642d993a8892301e4001865b0ca202cc6b88d7301ca39f424880b7016a02cc41f8e9901ca127640b8e7c892305642d983ea87c7069c78c421d8d324baa03cc21d00f23db214fcf7302c63b4a03cc0791ed6037474c803d01d23dc420484b326861df48c18490843b12cc03c8f6b01d23dc473e849d1ed901e60748f71001201e209bc54b053e041e9098e7c80f33dcc083800300f239f409b816d07d605ac78c833503323ac203cc0030ca2197426580030ca2197419a810300f2495a09bc107000639f409b821d1da504de1f18f19026e41dc37a9212826f0f8c78c84b321fa04da1f1c4b3016e02cc05a883f1d32205437790df07c63b4c3a891b91e1d0f8e001821d866a1fea083c4b30006196c328865d01d23dc405b80b51ae235cc7b4821d1d3212b478c80e5108639f47b382c31ee612fc0e78f0f1eda130c40a86ef21da01a43e6837d1ede0444083840107c5130e0b581a71d6112fe73e803100fe031c66f44ad9ed2128c73e80e706ee3d9a251c1c9043a3a640748f7100623dcc2a5849fa72a0a7e37a86991a49087607080df1ece0ddc78c4009885a3db2001cf73001239f414f8e9901be3c640b680e91ee2152c0708f6700ba031c7b6842d043a3de4162860f160233843c8800300661c6475881c503563c3a10ec29f1d323dcc0048e7d01be3c640b6921301d23dc47b6842d053e3a647b980091cfa037c78c80e11ece087437c86d51ad218248f3840b86ee3da214fcf7301d23dc414f8f6b081612366218f6c88170d8c0048d431cf90a7e1b180091cfa350c1b180b7043a02d414f8f191086002473e8f7301d23dc40598d711ae605641f5816b1d62186407c84c309821de402983e286c708740748f71080210142048f6f0be63daa14fc0091cfa00c47b9821d01d23dc42a5939502da1bc437a91830d3233f4787829f1ed61234200840506c50a7e0048e7d1ee600c49ca86f1230603a43f68f7080133db406e8e991ee608740748f7108163dac0048401080a17cc7b7400981d23dc421680e51e32037474c8f730166200c3ca879322b6460c14f8eb1092200241df84b309723b4c0ba86188923037474c848d818e022a205c0e51e32037474c80e91ee2031c204803d10061e4c8c1808a87c73d9c7a8849f23d61e321cacf0f06c745347b7421d81d23dc47ba821d067315147b9421d9eea3db42508e99043a3c6407282ed85da0e547b742ed81ca39f401880e91ee210bc3a980e91ee202dc200840923023daa10ec21d01d23dc421782ed1cfa039c7b383630f2a1e4c8ad92a923060ce47b78383080a1f3468183e7097a3c3c27690bb1da50ce60748f71018e023c200840906710d8e07484911ee10bb610e80e91ee210bc06382ed0f2a114c200840508123dbc19ccf6b070e4fc2176c031117e0f8a10ec06301d23dc421780c71ef208747b380eb01ce3c6473e82ed1ede0e0c20284530f121e543c9833925521232176cf79043a3d9c0738e7d01d63c6403180e91ee202cc176840b0c5e1e543c888bf06721efc40a85f10a4a05649d4816709660d8a205c21d1ece03ac78c81cb01ce39f40748f71085e031c05b85e10bca102c7b583390f2a1f0c2298523080213b438043398166456c45f843b225620542598ed302b2059c1b142ed9cfa00c478c807f01d23dc444e86ef07c5087603f806301d23dc421780c7016e02cc6b88d73058a183c58082ed0f2a1e4c3c88f19117e460c38c939f0eea039424f81d51ed23c3c73e83951da600c440a8f6f0202) (q (ReplayFast.packedGroup 6 0x30647bc415380321f3420287811d321a6c0d884e70a963c620a7c927125616e4494404b9016325c025413f827e4d2c4b1413f8b7218fa010c11d027e00847b7814f1922012a0a7cf6b0702125425989a9036e3a6401e8407073e1dcc87687cd1ed9012e00c8537127a3dd2010c04b087e04fc64883f7005a0084424413f93860f2473e804b00063db47b984a7094a12547b7813f1eea110423a814f096614dc4a592d6829f00646b88d730f9a1e1437c80750c463d9a09fc383003212d4101809d1e3206c474c412f9eee1dbc2d783b10203003c17340fd8ea23c3a066c4b9013b1c4440a40799a663b4a025c11d00963c641d68f73003235c46b98f6b0a1a32443278659090203fc1b281531da601e473e804709163ddc1f28f6d0b6212e44a18941129101e67b98401092a00dc9ca86ef0de2437c321839f002a1d0425b85371ee9012e405825d1da600647b98c97013a3dd425b802311d9006603c8f19003239f47b9816b1d62069c07e8f6700f23c6400c8e7d07d6076c0258f71025e117c001810110823d9415f85571eea150c7b9816b1d6209742598199019a3a64064805d02b235c46b98f0f194a0c4c7b785ff027d04060258f7100f23c64080812f8006056403c8f19003239f44e883ea81fb01e478c804b1ee203f422f874700963dc403c8f190203155c00c8e7d07d63dcc0b58eb104ba4a340cc40fd80f23c6400c8e7d07d6056443f40199ee6012c7b883c91ed60064758849901fa01e478c85571eea150c7bb8f6d096a20e43c0869b001e139200cc04b1ee201e478c80fd0aae3dd42ad8f7302b20f247b58047034e11940118f0f1eda074441c80190efa1b4486c90fb01e24a2c826814f033903f60258f7102b20f2403c8f1901fa3ac402380231eda006436880f902022264937410180963dc403c8f190202110483a41019eee3dcc03c8f1902b23dd42668b6520c61b1427f847703fa0ec200cc0791e32069c7878f6b06fe018c7b980cd1d3200f403f804b1ee206848be8c91041a027412e8f751da620e407b801881fb3dcc03c8f1902be40b476940cd819a01e478c81a903623ac40da81591ee6057c7ca8ed2819b01e478c81b11d6206d40d4804b1ee235c46b9855d025e15547b9821702d639f402282af051102ce2238f6e8097012c03c8f1903623ac407e804b00f23c640d88eb101663b4c0af8f728167012c03c8f19205a149c2a181db004606a47878f6d085a11347b980b3096632947bb83cb019a1e048ad869b0f2a0f647b3810109c2294c0e7915d07620b9a0e7c8750bea3dd40a7c4ef1edd04062a180c709c903367b687cd078a3dbc85c83b0818f003c7bb40b382b201e478c902d03b605540a8802b0096056403c8f19036a06c46b9824d1ee6149c0118f6d089a35c47bb83cb021201b42ac8f75096a291a036c1b50d6e237c20e90208097012c03683eb1cf901b603c8f1900da077c7ba804b1da603340638f6b1d3205641408f7300463d440af84b71eda3ac445e803b01824af45888f6f070e0ffa036c04b1da6033474c80791e3201b47b983eb1cfa3ddc059923d1ed102ce7b684b90166017c067807f03a604047ba88751ef20ec49cb915b087504067b680cf00fe151408085f51ede101499d41019ef20ec4305830280db01e478c831f1da63dcc0af8eb1034e3c3c7b684b91ba1012e025815900f23c640ed874f04ba000c3cb404b9d3201e478c804b019a02cc0678f6d00c601e478c81db02b21ea47588039174e3c3c0a780f1005204047b481cf0d3e01b47b2410185421d1a025c4b3019a031c7b58e9900f23c640ac8689061a040475880391eee04240f3874710fe414c7b6804b23522c441738f6f088e0ec20f3ce99018e3dac06681011d6200e418684b300f23c640ed81590ece0c2c025cf7700063db45888f6f10ce012c73e832d07620b64223833681fb03f473e41ad96223db2080c0c71ed6015418680cd00f23c640ac8d7301ba00b41c4838b2402068494d40dd80aa076c872832e819b3d9c06e828902023b4c03c8f19018e3dac7b9815f1d623db425c842d00c605647bb861100463a640d38f0f039a03347b2821b041e43640d6902108021d0c08141ad8b0e4c748c84101818e3dac06e800302b20a2403c8f190096008c6b88d7303b603a40d685890b0e08e498e8e750202079c105429f966a125a0f3c3af0a1646720d6ce991ae635c40ac80791e32031c7b5802301ba0a247bb80e91d6200e40ed8f6d085a3d9c3088103080206b40a88029041e028a0d6ce99018e3dac7b38f770c223db42168eb10072040c200828909662c447b783871cb24cca081c0cf08a903a6025825d01f204a445e84c7081a083a06ece99019e39f4018862526fd031e74c848d1ee502ce218842f1ef221d47ba407980f20a7a047c40920b901e67bb815900f22e9c084874f0d12078408083751cfa000c7b98d8d02d23ac40238023111204a417381ad09020ec41c884c50fde1d9a03cc0791d6205a47b9407986ea39f40ac8003008e03e401186d100f2206c9c1905122fa0e947bb810904520cbc17387ef076101e60ac83751cfa008c07c86d11eda07bc7ba84bb00f20f2445e8f711eee3dcc2b08549096a023c6d387af01723da2047c153173a41440849155180101e607c815906ea39f401186d10a1e45f40f38153203a) (ReplayFast.packedGroup 6 0x6401e8f6b009a3dc40d88f1903563c3c0e2854301b207ec39d88bf1a8a39f48ad8f6d268612cc025404d807a3dac0048e9903623c640d58f0f038a00142a18019009a39f401b80d10fb901360028f6d08ca00f47b5837f1ee6018c0048e9903623c640d58f0f038a020402680050032000c6b88d73012e020c04682ad1a5a154c7a88f651eea010c108883904061df424a859103a601aa041c543003235c46b98f6701ae07ec39d915b0e3a20e47ba82b10aa63d4415580431eca3ddc1088232807b002474c81b11e3206ac78781c5000a00f404180a1879239f2041c543003203440fd873b0d3222fc04191331ea1020e3bd84191ae235cc90182a905623d9c7b283c1010500f60048e9903623c640d58f0f038a00142a180191ee203640fd873b117e041c7b88f6d085a002474c81b11e3206ac78781c5000a150c00c80d903f61cec3908f730ac203f476981d302ea07a424a86190966139a004c009002339f400c8816801300247b58005003235c46b98f73007a02847b881371e3208140d38f0f1eee3db421680dd1da612e40e680f7002241ec9c682bd16220ec4059883c81bb008c0e9819904ba03a41d280dd051104de0508f71000a00247b5803d1ee60154043850b0a8600646b981ef0ac215a480786c9037a03ec0f28f6d085a03f476981d302ea18643d482311eee2224084813f05cd03f60e392eb097204cc39b40a1801201261e48f6a807b033c010c3c91ee1002600285430032002406780cb1ee23c642ab8f731eea3ddc7b6800f030d00267b98393000a142c6b88d7300123b4c010803d1cfa074c0ba93e114960d941fa403d9e1e00f400285430032054c3678715102a10047b88f6f0dea10fc34c8cfd1e32155c0cc825d0d124b24262402180123b4c1c98005034e3c647b6837f0042100420484071ee23dbc0248e7d27163dd427b91be8093074c0ba93e10e9d008601e801902a6417473e849503a500260a7800500421e040048f6c804300142a1801920ee1a643a892eb07c63c3a004c37f007a150c00c882910720efc7b88f750156155c3f98f18800b0064010800500123dac02481370802104474c803d02a639f40e98f731eda3b4c25c80a101161bfc37d912507e61d447ba835f1e1d02860028019026e100402484111d3200247b5803d02a639f47b68f730042074c76984b90142032c3ff8f190f02069c83b80fc82a72054064887a826f0014024843f004204dc78c81b302a605fc01190d907f1054e21f800308ea35cc6b88e18826f3dcc0048021000a012421f800308ea3db400c83d10ede074c76984b9038e04dc266835f1e1e1d4438f90fb231213b48e2413780420272097c1490651027603e892e80933dcc010804903a639f40048f6b1ede0e0400280191eda10cc0978e99102a101c04e86ef096612d43878f7507ce11040f48e94825f3dbc0028f6d086600247b58003004201240e98e7d006e017404281b103563c6478780d1272a4e2c0e286ef1eea1c6422081e902570af406240499ee63b4c0a78ed31ede00247b580191eda1f343be8781230641dc3a88f0f034e06ac78c8e99007a032c7274009800a00641e48f731cfa3db40048ed30972270c7b7809d0f9a3a643c09077035603f2004c0051386008400280091e323db41e48e7d1ee600647b7812f03c206ac0248e991eea0274220812a825f000c010800500123c6478781c51eda3dbc21983c91cfa03447b9801900923dd422081e9018a0af4552812b896614fa024c4b5230a1b92004c0f900aa05cc02440059ee63dc4004854b1e3200147ba81df000608341e94009800a3dd409b8f6b1ee200846b88d730256054c7698009025d054e02a80f902e6066412e81290d120c1446384c1084d04be7b9812f029f12e47b6412f82563db40a781cd025d053e7b98f71003241ec09986ef029e33dc73e414f800a3dd409581df00060832095c0051eea008478c812b03a607447694133a1da437c1df8015026504ae73e8f711e3200147ba81371ed6053c0958e98829f036400c8031102a1bc437a91830d32022c6828cfd08020e52095ce7d1ee63dc40d58f0f038a1f82002cf731ee200840028ed303a639f40a7812b1e31053e00180051da605cc4e8412b83961f82002cf711ee600640ea84b7025639f40a790df02d604cc78c8005220904ae7b984b702563dc42a2851300323db42668153127e05fc78c414f8032053a0b5c01921be34c4097414f81aa1dfa09bcf731ee200840e78f75029e3c6409b8ed303a64e2c73e413781b210bc2a281371e1e03dc3ed4137835604dc74c414f825e073c7ba8f731ee2053c76984b7003205ac7b6414f8042074c0a741cf8006073c78c81df03ce08360bf820a83cf073c78c8f71029f053c73e41cf872600840e78ed3079a074e07c804702ea01220e7c1cf1cfa074603e81c71ee63dc4010801900461b4407d87eb090e3c3a0e7cf711ee6152c06c80191a8a087437a41b78fde3de20b5cf592685054e06c854907e61cdc975414f803206c43678e98825f069c787404b8972053c0ba8ed280430474025812f1eee3dcc0108f7100323db40a78923127e113c4a3876f001e25220a7c4b509723dd44e58ed2825f04546c684b30042012c1e583a5076601547bb8f731ee2125400c88891eda053c0a98f6f07f23ddc223800f025e))) (q (ReplayFast.packedGroup 6 0x641c18f73096a01a43c086990fd5004e0058f6f00263dac1c08009000a3ac400c8f6d27ee3dca009cf730012072c0028eb10a8e0284019849e8013002c7b7800908663db2004c0091ef200e47b481c91ee63dd40058f6f010a00147588003002639f401980d1272a008437886f505860b248c186991ece30cc020803d03ca3a642a58f0f054e3dc4350877b1ed5004e0048f7900723da47b98f7500163dbc0028eb10006012406f801305860b247b38c33050207947a88f0f01ea012c1e48f771ed615f41c092d107421b4c38d404b9eea00247bc800300723da402480df00260b2461981e91da63dcc00c8f710a9603f47b640499eea11247b981ef000a3ac400c8d711ae6036406580d71ee23a647b380451136188404681e91eee0a040c583c9028a3d442548f6b1a6e15f41f784991261004e01c8f691ee607240058f6f010a47d48c187190e6e010474c915f0eee00641bb87eb1ece3dc41e48f7700263daa020c0050f1e3ac2010c05d0041002601c8f6905a207247b9800b1ede02140028eb1001239f402e803301a200868839394801300247b580391ed20b447b98f6d00c600840e4800b1ede021400c87ca8013037c7b980391ed2002406580d71d323d9c7bb80130ee643b47c68f6c8027002c7b78381000a3ac424c804107420e7c2be8401009e3d42004c00b1ede02140e482d1001239f41c080051d621264020801922be47d438b877722de0e7c20084071d3201141bb87d31ece004c696829b1ec9002602e80d1220e002201ccf75000606dc0248f7503d6000c01c84411082204c7b38f650596002c7b785c31ed63ddc3068f6d1f1a165c1954049807202840028eb100663dd401c8f73272a1bbc8c381eb000611044208f6500161fbc05487f9057a0a6201ccf731ee2000c7ba87ef1ef23db40058f6f07063ddc3058cdb22b61e54786400d93b214da005c00d1eea3dcc7b684b5078201240028eb100163c3c07a80391d3200640268f6b012e104c1e48f710a8a1f042768f771d4e0ec42d78943250e2eb2024c00d1eea002c78780391d323dcc1eb80031ae235cc73e808900f2034c0688f711ece3c6421f84111eda06d403586232691003601c8e991ee60014758804b001a1264024404b80723a640028eb1008201260408f6a801b0014758800b1e1e03d400c8e53001a13b40028eb100163c3c07a819a801b11140058f0f00723a647b980051d6200643998f6b008212640068f1903be41c45bb83fb00563db47b884010b6a1dcc36990ed0df220a49a18d451da612cc73e817902a1003607a8e53032d002e01c8e9900163dd40d48f1909ee11143998f6b00923dc47b9800d08024f440028eb1093201041be839f1eda1ddc3ca8802801b002c7ba84f72389002e0248f7100723a647b983d7000a3ac400c854503523c640e5804b01b207ec39d87370e7e449439086d510ca3b4c0f0800b1ed6104c31783f901be022a005c0d90a8a00640e581fb0e7e1b5439d87210e2e1cdc1eb80051d62000c968862f00160034045812b113901e673e80d50111012601c8e9900923dd4208843f1ee606a478c83f90097151c0028eb100320df41c38f6b1eda126425a9194809313dc5bb4039800a021c01c8f1900f23dd40248f0f156a0d7a024c0391e32001475880111ee603d40e280830e2e4b440248f6b0e7214ec87d87c68073006424e8f6d1ee60014758801900220f247b58f77093200e4769817900963dd425a88390efa1e041b5869b0f3213a47878109174d012e0bc889880733db41bf80051d621264031803900fe006400180f30972023c7ba81df00961ffc1e180ab07624b3c3f28c330e3e1c9c7b286430db208441d0912909d1023e4329079107101e61eb808f1ee6006406581cb0a8e00440fd83c90e763dac8ad8078811f39f4064808981123dba045c7bf21da10bc2a28f6f0032111c7b68f79096a182c21d859f0bbe01a427585e10d22147c1c287750f6902261e980051d6239f4019801900de1bbc87689c31ee63dac03cc8391ed90056162860d19b1004600880051d6201e407a8f0f01e63b4c00a8f71019e00e404486ff22b601f47b6874f096601a203cc019093a3dc40478f7301660014758803900323db4045840100f2043c38d86d90be63dd425a854509cd01e67b880cf0166023c1c38f6d085a022c20080791eee0374305849281bb3dc47b6842d019e00147588039003211643ca8717021901e62008f730032000c2a1854b0a8a134478c8f75116e077c08882bd04163c3c0bc807881173dc47b6842d1ee602cc06780051d6200e400c80030116040c37f870522b61c5c36a810f08a6200c2a284d11e323dd41e288b71eee18441d882d91ecd02ce7b880cf000a3ac401c80191ede101404586ff0e2e043c0028eb100723dc47b98f6f080a033c04587050daa10ac22984d10359023e7b88f6b003200147588f730fda1bfc38b80cf09321f4c00a808e812f001472c800300a2104c1c383bd1c26020448f85d324de08f444784fc8103104c2f94049800a3ac407a80191ee602043e980491cf9020e0028eb10e62065a040c0051d6207149698f7101a21a847b5853b09da21aa035c0051d6203d421c8019096a1f04276853b1ed6013641c804ba37a1f4a01ec01903d2077c76992eb1e31002601b9394800b3dcc00280091d32) (q (ReplayFast.packedGroup 6 0x87c1138225065e0ad476782d7029a0db205ec30b00d502d64d486af1a7d02661ce804f8836013a046ccad195e1ada045ccf11322158a027ce6f02da3b2a026c1b9056500e6026809900c2013c0c88099007209140464039809a026400d834b22c60e4c509866f0072283a027c04d0132006c1a5808b0cd6284c0278a41243a00e2027c04d0132006c1a58a1300c2003c02780b51489022e04c804d0116292204cc09909a6008c51a802300c20264269804d001e28ec05a8d0b146d02660118061009a003c50980990d92291405a890a8133284c04c8a4100c20134102850b0ac6144c5248d0b2442291204cc061009a279c027800f1426242c05a8a1480c30184011814880c3013408e802312ee01841f7833301310186011804d02b23fcc1c98061007902667038a568117047c6d9801a809b022c4498119009a224c2108a0f024a02f4012408b8046462a026c1af0132224c026808b001e033405e8a4909b6239a05ec1250179026604c808b132e136c46b926711c501363468207011615bc04c800f0ebe19ac87a85dd2442344c403880d127a1f9c373804d0b8a10da045c893001e031c3af90f5100e1f64045918a818f031c065c0231429031e44992450072107c33c409981321a34497835d0196031c1808501001e43d440387d9019a096402786c908de382c2af93390a2620242ec912d05ee2652066d0f5100a40e4335917506e6327a04ccc91076602645ef8e331481026664883a518fa031c0c480fb07260154241866501961a8c007801b1b72213c04c86df101a49b2065cb6b17be284a063c0c7192e0d74335868d001e43d440387d90fce032c705822f1169032e34687f51169031e64b8b6a816b07b487a40b380460072057c13f12d225742de82e6815712049d640a19426003c6b2409f804628ca04bc2e71832299470487d7207211f404b87e914dd025e5f5834917dd023e011835a811b31640a5408b8e5e21b43e8812506222fea044c6c70171021e2de8612810b15ec1374083a6f6044a040c09f0c7a488a03fcc5b0d5e029203cc359058101ce383847e80db425c32593c680d712041c7406980462832033c109142d018e01188e6809f172c027866304d5013e03186c9009e11bc6da4063809e172c36486e9048211bc236844905b2181c8d18573247209cc140827f1c86018c0f581e9074e006c941935502362472031d23522a620ea027c5cb0d92013c2ab88c2809f172c88b914108a2172c33186c90aaa013c9de92ef0c51013e33185cb04d61b2423584630ab60be2026c5dd0a2217541a2404b80462802024c02313ed01063fa8332807b284c01cc00f1a2500ae1938808804311ec033401d94ea095a00cce9104923cea009c023145d00461108e2b2049002e6118b5f09e22faa004c17b2395001605a82d911f1000e0048f1900163dbc0028eb100323db421980130006004400e817907923dac7b98ff309321ffc496877d1eee36341b589390fa6042407880ae803b39f40028eb10066000c0058f6f1eda0064039401180163dbc0018f6d0f9a1e0434d80110a8600647b980c709d500460048f191ee2004c00e80d5002100760058f6f00063db43e687850df2002478c8013000a3ac400c8ced002340b473e4003807239f425980091e32004c7b68f73096a3dd4001801d270608140048f190026076c7b6801125ae3a647b8805100423daa001c4b300723db47b984b51eea00ac0048f190026076c0058003020a334401e8505096100f67b984b51eea12cc29b400380123c6400981db000612cc01c8f6d1ee612d47ba802b041639f40028eb10066002c7b7838300c6021400c813d007a004474c81a91e1e03d496b8f71079a03541c4806f0ed600ba008c0091e32004c0ed8010807b3db47b984b51eea12cc0048f190026076c01e8e9900234b5c008403d80123c647b68f73096a3dd4259800b035206d425885368057002478c801303b600146b88d73040a142c2ab855902aa054400883cd06ca00ac74c84ab11be21c420e83bc807312cc0048f190026076c7b680051ae235cc0bc815502a20d9484e802b205a3e647b984b51eea156444c8039002201b474c40399ee6001475880191ed6126447540139eda3b4c42880131da6002c7b78f6d0f9a001475880f300163dbc1c184330032000c3be8781255241dc1f481351cfe1d449a3831f1eea3c3c7b487ef167e1fe2010c0091e32077c0058f6f086600646a280d50dde1be4559870f0daa4e141b88cf50bb613b429c8f7880273b4c0058f6f1eda004c7b584071d32001475880f300163dbc21980091e3200640d48f0f1ee6073425c87d302661c4a009ced300263dc47b680211d3202840058f6f003203347b940219da6004c7b8840100163dbc7b6843300123c640028eb1003235c46b981a91e1e07340108f67079239f401980d31ee612e403781330ddd00860da8051011a188c2aa91cb07920632009c401000a3ac4079800b1ede3db41c1806300123c640428019000610142018e991ed6384c0d48f0f039a004c06d8f67054e0ab47b98f651ea212e483d82110fc9004e0e680051d6203cc7b680091e32002c7b780130e3e449487d8435033a0af42778f7503be20fc2248f79058a0b2c7b382a71ec9004e0e680051d623db400c8851259d00267b6801300123dc40e5800b1ede) (ReplayFast.packedGroup 6 0x356618816318b9030e005800500c6007c06180d5018233240b28d3481ab1acc64e81bb02ba1d3c66440c380160014031801f0d6605840b380c303761d3c64c40c380160014031816d02c2007c67480c18d661994333874f063102b608487bc807300140058039015a018c6248d210d661aac33286b10cce03840b381e106320232056cde7003e1914320827b000637542cd85b10cc219941738e151bc100e6330800b1bce001400f80ad018200e413d81028183002c03140ad800a002c00f813700c600e669086b30d561ac462480e102ce186404640058c8a190407580391bce02b40078005018216546ea85b1226209cc13d8443088e352c6248ddd07ba3762060c0eb0072002c33080ad1bce003c002842901860b9c08e800304e609ec6a58c4902362dd41058ddd0a864e0406a91f9022900163228641089603149408005026502b600f86b30c82192432381dd03be076c0ec83411bc613ec0ff80ee8073002c3308279011e00e407586410c924ebc97180f103ba0d1a01cc2790c8a19042d8866100720b9c005827903fe150c047831f050a09fc0608119023e04ac0568c3f0b36314a056c0d527021bbc37c90f90daa02b208fcd850b36386a08cc46f023502b608a8429015a10c422590591c76364a08ac6610cc6199c22c86090039030608f8c65022a00d4304844b05e62dd42148e4101aa212a01cc01f007102de6328d431925002e00f807d0232048406080b701861acc33186610cca191c9858135211a092c44d88a1226212bc01c823705ce1e0c22b8115183216dc0054039807204f60078e4a826b1104846412188be0f4a08cc6410c9204641048883267e04842e389b9250244d400d4121a67e046403e86b30d560bd4100936903d205c40c7411982320bd433389768233007c35986410c92198432380bf02320d340a08de7068204240f5819308ae378a08cc01b267d03f69418dfc81df198400d845681cf198409040e181fa335a00fc1350036046409e85c7003e1654259864501de051417e80e701c2390c13c82731bba312463f8d4b1baa00ec19641458c8a1904061800481df171c322864101de226c95c82fc827b007c1778645026e43c40cf83d2826f1914320827b0b6104d6881801e82671904324866105ae0b6419f928318323812094c6b30d564d0443e41158cc217f408a411d8b36375207ecc4902c2348200fc01f01fa046e33386630cc2007207ecde7050a03f400f8661267a416408acc191cad03f600f8667001e17f472b811b022a003c2fe8e570cc603f40998c0281fb003c16982930cca17f472b839b05d21acc358801b018e201c3ec87e701fa36e499c8ba3072604741eb8425054e1db208dc01f001e17f472b82e90cce36a408d8a130cc604a4099c571180904a6332839b001e006c06388070fb24ce408e800f0b82006c06388070fb216041168db907261f9c34389ec823b2d6423c8b548237199c08ac0fd0bce176c53940fd8cce284a00fc0fd003e19841428de70207375400181018b36040207ec01f0c821924330811502360b9c0318129045a0a343de80fd1b1e319401a810301820534677834702c21d1c69d410398ca0bdc323844b085222347288e2518e216841988e571c02272416681d70206390207ec115003e198408d82e7025208b414687bd01fa30fc01a82f7096619243238d7d23a227246c280d5160a3604223811d089503f608a801f0cc2046c1738129045a0a343de82f70b361664099814d0662112c4468c53006a38a46f88e2113920b340eb80fd1c3504ce330811b05ce16642cd801f022a0bec094822d051a1ef43208649068e38a43f78ebc82530bdc08f812904fe04ae6a0859b1aa904a625986630cca199c14682551a0203a208dc11b001e047e6b1827f1bcd046e00f811505f60bcc3248647045a0a343de831f0212363c632811b1716189c08ec53124f9046e72586210b1e395c69d82cf01a205b44cc4115822a0bdc33086670036261a08cc2f70cce19844c34115803e1924850401f84f60b5413c82fb003e0464138401f8966007c08a933d0895007e014801f0cca199c09480e882331924323933d018a49f40a681eb18dd04569a092e68227008c5024111896a5002087c263021a041e083881081e349e419b400d81e20032086c0231485041e20a82f0820b3ffc2a38f3a818f042487a80c681af035c4e3410381ae4e2207ec0d7271d03de06b8cde81eb035c38c40e981d23782079c2a1274d03c64e18eb880a74664332805281d3050c65640df83b6221206ec00f0b7d02be057829f1caa020c2db82e681b7110416340d99c162ef206bc02310b1033e0118974819b008c4bf40c78046286205ec02313fd02d60118a06812f008c04b8a170056006a04bd08f005601ae2408681014a1abc3ea402b805608d4035406784fe0ada015d17d074a12041b38e59022a00bc13284811b4e1a2424084cb22fa12041b383a5029a02f4197802b05de1da414283d2805712040a680b50bf2202c72c922d22fa0e946ed8367022a00bc33286890be60694113851307260edc780929f00ce025c0158a18817b0cc419092e8816b120405a80bd0d12031c35286530d46162c06683a9012a22ac3d58ae6819b120433291670529031e287834f017a1a2433280b50ef21e2c62d84810f3a04542c5802f0d5a)))) (q (q (ReplayFast.packedGroup 6 0x110400286410d561ac43238055099607a406282e30c510156005846f000e11049d380e71bf2199402b4051801600e40038441000a1aac358826d04d2181c314404385ca2782003c00b0072191c32084c5000e013c237866100aa01441a6801b0086115c07e40438072191c32086450c9238c411d400780aa00e4005846700a2010c02e80050cc619943338e471b8237e470f80d30586075c21c80f50dde0f4472580a300ea001c03880d706ee05646c48033097a34d494d82eb19310186002800b0d561ac431440558072002c23084730086001435586b10c5207cc44a806119d2391c69a8e1f02c2015490b4061801600e432386650c82131423780578cc2199c097405587e61bba028c0390016378c0288d2108de37842a386671bc2378c32086471baa131425a8a3e80a3002c01c80511bc2076c0768de308de082c0b980e9096a3752028c6410c8e13246f18cd7008600e40058de102ca013c0c7818d036231fc40a86ef21be34c40d38cfe808700e4320864718c2010c6188c5d099212dc0a18c2d0016013c330846f1892060461b854702e22eca021c03900863174002800b0cc219943588667009e12cc0a18c2d01f2474c68082bb08de2752027c6610cca11bc4974043989231840bb8c5d185a050c25a8c528073002c0029326806b07d407a401f868e1ef2005c3d307a2007c01c8043009e002c02880351c5d01466ff840f00ad00d60058c5d000a370401c8d5d006a2b6437790ed1c3e010c00f83832596336c2ca80c31c99002e01c801f0086013c002805500a2002c143808d00c2034468e875b02063712046c0050d6200e405b877b056a007c07186630cca002c051828700a20154021804f0c8a190433080d3018200d456c808d0dea1a6405480c91c42253c3728d2b066e037c077845f0b5602ba077c00502f60a42064c44101b60c5423a40a981c606c469583770dca37c40548e208183034c071804f0cca199c6aa808d0066328494d81b102b2345403a83770dea353c34c80a90dca357a05bc00b050e014402a8039003e010c02780c900c202dc6aa8c730062023205bc0c9050e013c01a8ad90de2460c04680a7190d023600286630cc24b2c5828595170209c426a8139027d018601c801f0086013c0028db71a8e00d458286eb09721654669830904e1002e02880550072007c021804f000a198c33086650802119422d8419049603240e180611b6e351c01a8b050dd612cc81a85b70015018606480611aaa31cc219803101ee4b2c58282c50586165425a8d671a9e1ecc6af4061806a2b6437891830f1a321c96585950b2e180464a405180aa00e400280510802103c20c8d591b7603bc645405180aa00e400f8043009e0014331866500c2038c6ff80511c2e35646dd83bd006a2b641be86ef0dea43b434c8cdb1c72110c23a80c50a8620f40e18d251a5d018602a8039003e010c02780c9000a015c6ac8dbb19161f148f580a680af1acc3318665070e015a02ac039003e010c02786b30cc6199402a8c57070e37fc2078057818223048da88770381013e322864105c616ac027405580aa001462280570d661aac03080e308ea031441e8c370ac60ddc0f58c4c80c301541438c53007230ec0028c450086198433286b1057630a405386ff22b644dc3e68595096609c409c88b480ab314c1c18057007230ec0028c450086007c200841918521e3437f915b19b644dc63485950119013e3308663000a1ac416d82b5001e278a021c0390085007e7258c650072007c0028dc91ac60f4471280d3006a01c437790ed226e270c71a401f98ca00e400286b30d561ac46e48d6307a238940698035003e12cc0a18b0506a638d402a80c0803f00e42ca801f07a20014358879f05160f1c9b982e1056a00a4143824b0ef64e1c20081dd009e02da02bcc5318ba191432086490cc2191c21f844108b6117c62b8c61098a08ec03084b5168d007e01c8d6318ca389401a801f0b2a001432286411b9238042d8913101a60b0c02b82e300e2045407686ef1ca243b445b91371c6904560eb843901ed040e00280d3019236dc0d884b501e3050c654401f803e17f401c800518ca37246b18e011ca2395c06980350586075c21e80f681df0c743c640c9800a034c0648c7a80870014145401f888200e400280ef003e38446328dc91ac6034c02180ed0aae11d420080710de2460c321878d1926228c71a8381073e1acc35586b11c9612640d88352808734ec0028dc906ee380200fc01f18a2010c61d40ef807200146328dc91ac63804069803500ae1d6c2ab814700e2100420c86f11926460c3c64057800a37241bb8d3a807300e413a86610c8219142d8805705ce17f4075d1d126d9015e01c83d104ea190432280570b620304002800f0bfa389471a8c651b92363c72b8dcd0866034c80c40e18b360b9a06accb50b36328a060c6630cca0e1c20783bc807348fc62480c11bce375401c85950b2e37ac061c443011b0b8c30040399ba637540028daf01a61acc33186ab0cca1ac4333803926660e1c6ec83fd226e02343c290d90df2056403a4039800a36bc0698dd3081e00e45868dd88183001414740399ba6106463f401f806e00d46a9400b95f2084a002c00b000a00e41428063003e030c61b80c10e9e0352060c039050a030c0028c370016018c00f920f0182) (q (ReplayFast.packedGroup 6 0x3cf43ad8009215a098c08640058c120c7c00f825b028e0dbc3048a91063e1134011800514c20d84054800d01360ba410c40a9820e0d84002401d889a0f2423783b50766007405980a9015a008c67286690a4e298453385df06c2185c04d82e9051607dc4c040ad8b6e008c50840a988de032a00ec3b3015211bc0119051003902a62378023024627fa051c1a7008d02860ef8e9480cb10fc032409d89da1502046c4ed0a79001e27d8006810f12c400340838a0a001a03ec503000d01ee244800680eb1a8c003400d8ce6003200ac03b002901c67fd84b91de901b6038807500da18da03ac59704a101c60888637096e404a036c469096e166480840618b36043202cc1a3000d000600084e480af000427440558002291a028c001144d01060008a16807b00044c340279e263ffc2778fee8037120c0034001804600045078023008225da000c01b018e201c3ec8109007a0bfc013822d0002015c32e80550079000600d80c7100e1f9c01e80570906001c32e86590caa193c02882ff0ade353414980590001009e0138584800320d4132800080af006c01e8c4b0212031c40387d90726008c6dc8a1280ab08b46178a12804f0e4c01380a0807b00f400d405180a2044a01ec051016a044c06388070fb204246d886330732008c01e40518036031c40387d90046028411687e714260bfc2b7810904a636e2027c4af000d011e25d8006804b04943e8872f1962009442b8bb48073001c3518038808b1b140364043a4720432000c001048d00e6000904a806f000493d40338002088a018c0010d6d00a61b4810f244e02e45bd85151bdd007e00f8c97000d007e1d6802309da25dc0988059005a0682007cfc704a23f6a006c5df0c2d001e0118a0a800b008c53340018c8e1ac433286610d5619043598001000e003c03e9131001a00040039131000a1ac4355862900fa003c330866504b22444075827d1bd636bc3068de6801b12cc265814303a6330c65a835311020032007c007000a1aac3588629000e000433186450c8219847258de104fa16b4059400d8b2e0b9a005c5970219001e00080070506003c00f8143001a198433286670016018c26a8a38803f392c00680070002007c00380010c8a19049a98029001e000403e81430966198c330804f016500a600380050cc6191432086ab0cc21ac431880290b6202ca014c27d0001003e00680070002003c00fc27d1b12392c32286410cc2387c2d880e0801f001433086650d62002c00782bb006222d400086670cca01ec003827d0da203e401490d9008e190432481570fde007a018c6b1000a003c15d800b001a001c00086b30cc6191435586610cca0d4c4ea88b504fa1d1472189e2801f1984006800b00c6001c00080050cc6191433286b104fa003c0198037006232842be8b87010613543a280d91c8617f2018c001008a1acc32086ab0cc2199433390d903621b440e980290062055c2b1892e806f000435986ab0cca1ac41a981b103a634ec0b18cee801f000435986410d56198433286b10cce0f24007835303621b440e988b10ae900ce0008665196606c40e98d2702c63372007c001000e09f400680050d66198c32286410d56198433286b1079218c42d880af05ce15a40d880d4801b001c000800d030a02b40008007001a0614019800f0cca19043238e4b098a0d72019c007006e003c0038001001a06142ec80ad21ea20343738039001e001c000800d030a00ca01cc6630c82198433286471e9a113423784c504b2021c705400f8bb2144c01c800f101100e600286b1000e0004006828301ca077c61982b5030a199401c88e309c226da01cc007006f000400681850cce123c725400d8d66003401b810b0072002c0dd80310e9e12cc0a18e4a8073001c000810900fa1ef201bc007000200dc0be81831ced00de0068001000e1acc35586650d6200c43de810903a60d4a018c00700021904324930327ba1ef2006c00d006100ce32086610cca191c262892e806304f433280010c82198432384c50139003635986ab0ac5001e00380010c82198433286670c8e3784005892f0966132c07480f90da1002e03e8000800f379c0028daf000e377430888830cc2003c59b40078002191432086611bce37846ea8007000616c42cd82e700fa2202003c0011bce0f246e98de10cc61984332866704ee0b8c6a588370afa04a403e8e0b14c9000600080070016001435586b1264e449c22080430c510006322864100a216c433080011be235d40808e008003000400580050d661aac35886470c62003471884b0801b002c35880050e8a1aac314864900a2001c73680e68003001c000800b001a11bc1af400d800200346ff83cc801b001c00084f7088a002c589835e80030004003800b000a1aac35886310c5211cc16f80da8003191432080510b6219840008c53187e040463240018016191432080510b62001c35880610892182400286b30cc61aac33286670c8e00c401c847308de119c06d82bd001a12cc1458e3d056e06ac01b86f30066328c1a980d5000100de00280f11b8100c60058005264e001c0f286450c8201442d88031000a198401b8db71b9204046b64037801611bc00392d70966014406980551afa35e44898d80806300cc01b8031196606ac642405580161824187405180a2002c01c8473000e) (ReplayFast.packedGroup 6 0x4944bb400f80fa023400986af003e003a01ec08700d1004e011897900fa0234043801124f200ec00a80330046004c0f7898912ea05bc4bd4015810e1abc069401380fa023404380cc80230184001400f9fe646ec0d48cba80171abc18c9274800b25ec04180bc800700ec1b48003009e3cb4054803b002a3ee405c81f911f9000e0548003002a031c0118063092a011c26f8a3e800701bc327808f0d5e0054063800b0006032405b80c5004600f47eb8005001e004c04f80510a320042002ca2b000a0fd201ec06f0c9e023c357803b002a031c0058003009e02dc0628023007a28ac00f84ab07ea001412d8cd50ffa0f247978fdb1bee1d2c1ed403d80760054063800b009e032405b80c50046003c009803d013e01447ed80f310a63ef2028c011146e4224518403d8a8e14647978b8f00232e642db8342801f01bc327808f0d5e00ec00a80c70016000c062801f09560fd412d8cd50ffa0074007400b818e0054034803b089a002c008804f06d23cd2008c03b089a42344c880c5016e005401e80f30016013c7dc8f27253a3ef476f8fbf02c6182c4ab400b811e00ec226908d018a002c028808900222c0c47e8b3909b20d42008c44d0076013c06480110b6e4dda028c03b016e2dea005c0c5002a02dc01e800b1f863f5c7ec85970c160142005c03b089a42344c880c5016e005401e808f009e0354044854b1e523cc476184b900150356797825f0a960fb2020c2a1008100f601e8c8e806701fc26584cd006601ea069c1991881033e3fd89cc809f02dc0628023011e01bc00a80c700761abc32782ff015207f467892e324f249dc02780cf01da472c5f6801f012a06fc8ee82710051033e05b8015018e023c357806f0c9e02a493c9277009e00ec67880c503fa1ab417f83d3005209dc13d813a809f4b8c027800703b221dc065c01707a502a6054806e819301bc326931d05fd01161b4804480db3d1450c4045821e2dec913806d1bdd00b6022802c8113022401640c79b1a00b2062c76f005902ee05d802c8187093c01640c1a79e00b205fc823005902f6641802c816f13fc01640b599ca00b2059cce7005902be75f802c815b48e401640aba3e200b2054c35700590296052802c814f1634016409b87c200b204bd0970059023e831802c811b422c01640878d8e00b2042c69700590206341802c80ff1a04016407d8cfe00b203cc6c5005901be1f2802c808700b4673804280c30d64016405f804601a401686c700060d3c02f80610b1a02941b0802d00060d64473834f13fe012426a901f01363e4c2cd900c80c30d844fa405f805a1b1c052802d00be000c1ac88e7069e1b1c2c683d304fa0da47f88ff51efe1354086859b1fc5017e285802d0d8e000c1ac88e7069e27d4515812d0abe022c1e98f031dde0a143e4912d1db63c143068a3680af01bc6838056800742340018062807741440164003805a000c74481591b1a00ec02f8ee502ca3f3202fc02d20a233c201dc0031d1201e47954003805a008c0018f2b02b23f340b181691dca3adc07c86d1005641447634003805a000c0ac80231b7a005400b902d03be07747e7833d04da07f494a8a18802b149c0164003805a149c8168ee5000606c475b815f1f99000e0168159002e077c7e7902d1dca3a7c00a803b1eae363413b8fd11f9a13fc7e08003096e018200ace9f205a3b9402f8159002e07747db81df1f9e49e407292e317da3c440e1807d000609dc13d8fd11eae3e8c74d80a7002a0b0c0ca8cd90df63f4c7ce860901ea383c4e2407d805a056400b81dd1f6e077c7e7902d1dca0c8c3b78fcd09fe12dc0fe92951b1a2ac203cc16d1f9901ae2388df280bb1b7406e4055948a29cc0048a0080a3008c534404b8a1e3b1c8e684aa808f136426a8012808307ac04e403d817e426a01ac0872356001a015c0230056025c01e402b805601fa019c1df011900ae34091ed0d0202ac0119051005600f2016c0230081007600e83b5006a143c002802d088638fc855402d876a00d428780051c7e00741da8035000a19fc1e485ab0b6237a4016803324821b3414b4035800a007433f845c803b0ed401a83a5003a0f24002885d0322021413385af011e1cd201ac005074a0f2442e8085099e08d41338c2b011e0a3200ec00504520ed400284cf003a008c02a401d803a012c00f8d37074a0f24002839300a201f4255801f19aa00d402380fb024e008c133828b119600f2028c44d035e007c02e802300a10176370851500d1012e00284430b5e0ed413381a0806b01f4027401d800a0ed40d091a904ce192c2d7861d0c3626fa002c0230082001436290970c96008c9e389768013136428c83610101001600e8009000a0f2400f831f04b6051c1b78023006a01e496b81552396012c1b08a728097098c130894680130014828804b1b7a1b1484b864b278e033a002c005001216dc82880bc806b4eac0354009800a18241d9800920a2008c0914009a0a22afa002c01d07920ecc00285b70012008c536400d803601f425540098b6e182418f801f04b6051c1b780090bc618342f2831f06c2003458b88250e1602a4056837b00ba03440b6920d0dde00d403440ad9f4e1da47fc40a99d1e1da4741400d8a2642b408682630a3601f49e140098cee16dc304831f04b6051c1b78a91089a0d8430b83791f7e))) (q (ReplayFast.packedGroup 6 0xc7c1b48014803300045398065146d00560008013016a192c2a18159000e000c18f800d19e2002c08583d51ff63bc4026812d1f4e292452280430c2216dc02f897b01622902009c159000e000c18f800d001e01a400c80cf03fa01547fd80131ff90036003815900060c7c05980a524f20054019400782b2000c18f800b0216001c05980a50d5e00340b4815f18820da4762400d800e029435780b300d20564001831f0016042c93a8c4107e201446eb800d14e607e47a48f370026078c7a5400d82b2042c18f86af188249d4006815b03e23bc402e81e31e1500361b48f36800f000c003800d00d100660008041008e28aa006ca0900122862003c003063e002c0858159010e142c003808b07e1001e001831f00ee014401680b50c9a194403580870016042c28585630ad206ec18390b1022e079406d809d072e0da402c802f04560a7416f81070019000e005800700760004034810b02b2280c4fa81f909be32f44ba89f700061afc2a783a30c6a1f3c4ff875d001e4e8424d8b0b047e27f2001c0690a26145c0014007800e02cc00d8019007627da00dc03b140500660008019007627d200cca130cea006464f803b1401006626a881d0eba006401d8a0113e645b48798075018627f200cc81d010e1edc3ae80210071002e000803b0046284c00580b300da28648f48019140227d44fb91ff193d00660008023140e002c05980230076284c0368a1923d200640968d510f3640e43b086bd064a176418b90908033002c05980231411002e0058023002f00ec036400b801600ec1b440138c1a182c02d400b80020564011801323ba00ec17f800b00c2005c00792e324f207f41389277021d005e000803b00260bfc011800b00c201a402a815921b24774130804d005a01443688c8901fe03ec00b80a70bfa01e466a8044802f1abc78380350546051c01e400b8002008c01d8159014a1ab400b8019174e002a00cc00100fe008c0ac826111621b4200bc0010046477497181b123b60a8c01b82b68027008c0348ebb0002137c503400d815a260a003c03b12e9000e03d80a50d5e01fc18d8006800300ec00085430006004493c801f005201bc19d83ca8007007c01280030002143c0098513005600fc2a1848500360fd41c9800d071a4ddc0538b7b14320d24018802312ee173c50a400d802e00ac000854300261214006806106d201c4008802700c5005e01580010a86004c242800d00c2000c0538369244e043400b801100c5005e13081f900a23cec799859b1e35004e00083690026005c00f80010056489c28c80251431005e00083690026005c1b480010056004c91384d903f23d1a009cf350a1e000c04680130c9e00741fa4013820a3fea000c0010172004c02580030056023405d864f00c232ac00e83c90132005a009c0010172141c0094017802223f2000c001002d004e0018029009e0fd2000c05306d2143c001802b092a023432784ab07ea0184009801d079200647fd8ef51d223cec00080d1038e1eb402b90df054901c62878003011a193c1fa801d00e1014e00b805300d101c60388fe880a70da4029801d005602ec7f4806100e1014e0018cab009f193c0464017809e01a400b83ca809f01a4025c0030755009e13084d9005a01340288052800700ec025801100e6009c0158023000600f60438485007a0da40368f348007007c03983a5076a004401186af0d4a013c356801b001a00d407d81ab10ba000c69e82b912ed01e60fc83ba809701cc0088027005600ec025801f010e01e412d8cd5028e0f2400e836f013223f41318fff1e760f6c7fd40738056021c35783f50036121432c803b0022012c00f804f00f20f441e58051028e16c4548804480b707e402d8c3c80df025c287925080cf176405f897480cb0c7c473805500d2021c522812d06c21354285808b06d23bc202ec5e7035d014e7c08ff11ff63d747d38fe50b364ca4308805c8083137c03440298022009e28780130956193c04b800f002e07f4015800d24f2007c28784ab0c9e025c8e5802703b60284007803b07a6014401440278a1e12ac3278097003e472c06540178176004e1d2802b04ba009c252800f00260f2402680510076008c0d380530082030400b82430051010600f802b001e144c0ef8041013a1124315806500da041a032cb29021a2cac56f8b2f07be01ca029c50f003e00d2001c0530005018677d800280a309f4001404f810a000a026c285000500de13f8002805b0a0c00140278302000a009c0030302004c1e988990145004e1d2801f002601941e940138006007c015801304f2000c0c0825d001e0f4c44c8037152a020402240138006007c009818107a6007444c81a7006e0204026846f019e00b48cd8026809b000c0c0801f006e020444c838d0056472c001800f0bfa06c412e80af0bae013413a8044806f025c05a91ca80271a94325808c801f000c030807d011a021c0079279118a013a007c003001e008c03e808d010e4b8c356801303624774151806723b5004e03e808d010e4b8c93c800f00760054009803701222fb435781bf0126085403e808d010e49e4027c09b231d00de92d8002802701f4046808724f24b8c00786af0d4a026c8e580ed003e02545f681bf0046477486c80130546209a009c00300fa09fc4658d9b276a00da007c013001e) (q (ReplayFast.packedGroup 2 0x137c35f851700ea0012004c0010022239c034803b001227d40338416800f000c5ea89768007004401188e70046005c00581590006001c007800d0026006400a85fd0036057c05a864b02b20c7c678801d09aa1264021835512f6030c520401d8002003c519805d06d23bda00dc0011476135452440158006) (ReplayFast.packedGroup 0 0x8c00180ab000e2864000801111ce01a40fc803b23d200240248a2b06c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42954 : (runProg 6 (evenMask 217) (s42954,get4 s42954 0) p42954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h93 h96 h99 h100 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have good : Claims4 f s42954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R Z7796 u116 116),(R u1 Z3 1)⟩,⟨Z791,(R Z5324 u26 26),Z791,Z791⟩,⟨Z1924,(R Z5852 u127 127),Z1924,Z1924⟩,⟨(R Z2874 u117 117),(R Z6594 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4414 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5425 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2112 121),(R Z6064 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z6815,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2377 126),(R Z6256 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,Z7284,Z3376,Z3376⟩⟩,⟨⟨Z584,(R (R Z5202 u22 22) u26 26),Z584,Z584⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6426,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3647,(R Z7601 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3884,(R Z7845 u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5367 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1972,(R Z5868 u127 127),Z1972,Z1972⟩,⟨Z2914,(R Z6642 u99 99),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z306 7),Z4614,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5470,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6114,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7005 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z483 78),Z4849,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1355,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1355,Z1355⟩,⟨Z2423,(R Z6310 u28 28),Z2423,Z2423⟩,⟨Z3425,(R Z7440 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1736 u36 36),Z5791,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2632,Z6472,Z2632,Z2632⟩,⟨Z3712,(R Z7658 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4034 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R Z5384 u26 26),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2012 71),Z5980,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),(R Z6682 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4698,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5495 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2228,(R Z6164 u116 116),Z2228,Z2228⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7168 u108 108) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z525,Z4870,Z525,Z525⟩,⟨Z1390,Z5718,Z1390,Z1390⟩,⟨(R Z2453 u127 127),Z6350,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3489,(R Z7475 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5281 u22 22) u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1788 u36 36),(R Z5807 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2732,(R Z6518 u108 108),Z2732,Z2732⟩,⟨Z3752,(R (R Z7749 u28 28) u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4278 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z5403 u26 26),Z943,Z943⟩,⟨(R u100 Z2062 100),Z6018,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6739,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4782 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,(R Z6206 u99 99),Z2258,Z2258⟩,⟨Z3327,(R (R Z7250 u28 28) u99 99),Z3327,Z3327⟩⟩,⟨⟨Z551,Z4891,Z551,Z551⟩,⟨(R u32 Z1560 32),(R Z5751 u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2502 u108 108),Z6392,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3572,Z7538,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),(R Z5304 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1883,Z5829,Z1883,Z1883⟩,⟨Z2832,(R (R Z6554 u28 28) u108 108),Z2832,Z2832⟩,⟨Z3789,Z7775,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R (R Z7821 u99 99) u116 116),(R u1 Z7 1)⟩,⟨Z802,(R (R (R Z5331 u26 26) u29 29) u93 93),Z802,Z802⟩,⟨Z1937,(R Z5856 u127 127),Z1937,Z1937⟩,⟨Z2878,(R Z6604 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4562,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5429 u29 29) u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2121 121),(R Z6076 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),(R Z6843 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z436,(R Z4809 u117 117),Z436,Z436⟩,⟨(R u121 Z1271 121),(R (R Z5560 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2388 126),Z6272,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,(R (R Z7288 u108 108) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5207 u22 22) u26 26) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1694 65),(R Z5779 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z6434 u108 108),Z2605,Z2605⟩,⟨Z3663,(R Z7612 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3967,(R (R Z7851 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z5372 u26 26) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨(R Z2926 u116 116),(R Z6650 u99 99),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4642,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5475,Z1108,Z1108⟩,⟨(R Z2183 u108 108),Z6126,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3198 126),(R Z7049 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z490,Z4854,Z490,Z490⟩,⟨(R Z1364 u28 28),(R (R (R Z5577 u29 29) u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2428,Z6320,Z2428,Z2428⟩,⟨Z3433,(R (R Z7446 u28 28) u99 99),Z3433,Z3433⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5267 u22 22) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1743,(R Z5795 u127 127),Z1743,Z1743⟩,⟨Z2657,(R Z6486 u116 116),Z2657,Z2657⟩,⟨Z3719,Z7702,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4190 u22 22) u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R (R Z5389 u26 26) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2023 71),(R Z5990 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z6692 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4722,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5502 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2238 u108 108),Z6174,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3304 126),Z7199,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z532,Z4874,Z532,Z532⟩,⟨(R u84 Z1422 84),(R Z5737 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2463,Z6360,Z2463,Z2463⟩,⟨Z3500,(R (R Z7484 u108 108) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R Z5286 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1857 100),(R Z5812 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6526 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3756,(R (R Z7753 u28 28) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4306 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),(R Z5409 u26 26),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z2069 100),Z6026,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3018,Z6755,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),(R Z4788 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R (R Z5542 u29 29) u93 93),Z1182,Z1182⟩,⟨(R Z2266 u36 36),(R Z6218 u108 108),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3337,(R Z7254 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z559,Z4895,Z559,Z559⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5756,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2506 u108 108),Z6400,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3610,(R Z7588 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5309 u22 22) u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,(R (R Z5834 u117 117) u127 127),Z1894,Z1894⟩,⟨Z2838,(R (R Z6564 u28 28) u116 116),Z2838,Z2838⟩,⟨Z3805,(R (R Z7780 u99 99) u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R (R (R Z7828 u99 99) u108 108) u116 116),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5335 u26 26) u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1954,Z5860,Z1954,Z1954⟩,⟨Z2897,(R Z6622 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z287 78),Z4582,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5459,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2128 121),Z6092,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6854 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4817 u29 29) u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1316,(R (R Z5564 u29 29) u93 93),Z1316,Z1316⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6288 u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3390,(R Z7357 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z598 u108 108),(R Z5220 u22 22),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1706 u99 99),(R Z5783 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2611,(R Z6444 u116 116),Z2611,Z2611⟩,⟨Z3689,Z7622,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3994 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5376 u26 26),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u7 Z1987 7),Z5962,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2930 u116 116),(R Z6660 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4662,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R Z5480 u127 127),Z1121,Z1121⟩,⟨(R Z2188 u108 108),Z6136,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3204 126),(R Z7097 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z514,Z4862,Z514,Z514⟩,⟨Z1373,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1373,Z1373⟩,⟨Z2434,Z6328,Z2434,Z2434⟩,⟨Z3445,(R Z7452 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5273 u22 22) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u100 Z1751 100),Z5799,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6496 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3729,(R Z7729 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4226 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z5394 u26 26),Z909,Z909⟩,⟨(R Z2051 u36 36),Z5998,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u121 Z2957 121),(R Z6702 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4770 u22 22) u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5506,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z6188,Z2243,Z2243⟩,⟨Z3319,(R Z7213 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z541,Z4883,Z541,Z541⟩,⟨Z1430,(R Z5742 u127 127),Z1430,Z1430⟩,⟨(R (R Z2480 u46 46) u64 64),Z6368,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3506,(R Z7491 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5291 u22 22) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),(R Z5816 u127 127),(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116)⟩,⟨(R u126 Z2815 126),(R Z6536 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3760,(R (R Z7761 u28 28) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4342,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z969,(R Z5415 u26 26),Z969,Z969⟩,⟨(R u100 Z2074 100),Z6044,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3022 57),(R Z6783 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z4792 u26 26),Z387,Z387⟩,⟨Z1212,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1212,Z1212⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6228 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R Z7261 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z572 u28 28),Z4901,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5760 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6410 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z7592 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u32 Z764 32),(R (R (R Z5313 u26 26) u29 29) u93 93),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1902,(R Z5839 u117 117),Z1902,Z1902⟩,⟨Z2843,(R Z6574 u99 99),Z2843,Z2843⟩,⟨Z3823,(R Z7787 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7834,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5339 u26 26) u29 29) u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1963,(R Z5864 u117 117),Z1963,Z1963⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6632 u99 99),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4595,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1047 u22 22) u29 29),Z5466,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2151,Z6102,Z2151,Z2151⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6961 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1337 u94 94),(R (R (R Z5568 u29 29) u93 93) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2407,Z6300,Z2407,Z2407⟩,⟨Z3417,(R Z7413 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z5227 u22 22) u29 29) u93 93),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1729,(R Z5787 u127 127),Z1729,Z1729⟩,⟨Z2620,(R Z6456 u28 28),Z2620,Z2620⟩,⟨Z3696,(R Z7630 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4018,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R Z5380 u26 26),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1995 7),Z5972,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6670,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4682,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),Z5489,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨Z3231,(R (R Z7133 u28 28) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z519,Z4866,Z519,Z519⟩,⟨Z1386,(R (R (R Z5585 u29 29) u93 93) u127 127),Z1386,Z1386⟩,⟨Z2449,Z6340,Z2449,Z2449⟩,⟨Z3470,Z7458,Z3470,Z3470⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5277 u22 22),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1755,(R Z5803 u117 117),Z1755,Z1755⟩,⟨Z2668,(R Z6508 u99 99),Z2668,Z2668⟩,⟨Z3737,(R (R Z7737 u28 28) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4259 u26 26) u29 29) u93 93),Z87,Z87⟩,⟨(R Z938 u20 20),(R Z5398 u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2055 u36 36),Z6008,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2961 121),(R Z6712 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4777 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R (R Z5534 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2249,(R Z6196 u28 28),Z2249,Z2249⟩,⟨Z3323,Z7224,Z3323,Z3323⟩⟩,⟨⟨Z546,Z4887,Z546,Z546⟩,⟨(R u84 Z1440 84),(R Z5746 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2490,Z6378,Z2490,Z2490⟩,⟨Z3524,(R (R Z7527 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),(R Z5298 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1873,Z5821,Z1873,Z1873⟩,⟨Z2825,(R Z6546 u28 28),Z2825,Z2825⟩,⟨Z3776,(R (R Z7765 u28 28) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4386 u29 29) u93 93),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1001 84),(R (R Z5421 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2086 57),Z6056,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6791 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4797 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R (R Z5551 u29 29) u93 93),Z1224,Z1224⟩,⟨Z2342,Z6244,Z2342,Z2342⟩,⟨Z3359,(R (R Z7274 u99 99) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z577,(R (R Z5198 u22 22) u26 26),Z577,Z577⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5770 u117 117),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u121 Z2547 121),Z6418,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z7596 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u32 Z777 32),(R Z5319 u26 26),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5846 u127 127),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2857,(R Z6586 u108 108),Z2857,Z2857⟩,⟨Z3828,(R Z7791 u108 108),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R (R Z7813 u108 108) u116 116),(R u1 Z4 1)⟩,⟨(R u78 Z795 78),(R (R Z5326 u26 26) u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1925,(R Z5853 u117 117),Z1925,Z1925⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6596 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4418 u29 29) u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5426 u29 29) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2115 121),Z6068,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6830,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4804,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),(R (R Z5556 u29 29) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2380 126),Z6260,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,(R Z7285 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z586,(R (R Z5203 u22 22) u26 26),Z586,Z586⟩,⟨(R u1 Z1672 1),(R Z5775 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6428,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,Z7602,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3885,(R Z7846 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5368 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1974,(R Z5869 u117 117),Z1974,Z1974⟩,⟨Z2920,(R Z6644 u99 99),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z309 7),(R Z4618 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z5471,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6118,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7038,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4850,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1358,(R (R Z5574 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2425,(R Z6312 u28 28),Z2425,Z2425⟩,⟨Z3427,(R Z7442 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5232 u22 22) u29 29) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u100 Z1739 100),(R Z5792 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2634,Z6476,Z2634,Z2634⟩,⟨Z3713,(R Z7692 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5385 u26 26),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2013 71),Z5984,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2950 121),(R Z6684 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4702,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5496,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2234,Z6166,Z2234,Z2234⟩,⟨(R Z3237 u61 61),(R Z7192 u28 28),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z526,Z4871,Z526,Z526⟩,⟨Z1391,Z5720,Z1391,Z1391⟩,⟨Z2454,Z6352,Z2454,Z2454⟩,⟨Z3491,(R Z7481 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z705,(R Z5283 u22 22),Z705,Z705⟩,⟨(R Z1789 u36 36),Z5809,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2735,(R Z6520 u108 108),Z2735,Z2735⟩,⟨Z3753,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4279 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),(R Z5405 u26 26),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2064,Z6020,Z2064,Z2064⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6744 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4783 u22 22) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5539 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,(R Z6208 u99 99),Z2261,Z2261⟩,⟨Z3328,(R Z7251 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z553,Z4892,Z553,Z553⟩,⟨Z1571,(R Z5752 u127 127),Z1571,Z1571⟩,⟨(R Z2503 u108 108),(R Z6394 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3575,(R (R Z7562 u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),(R Z5305 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1885,(R Z5831 u127 127),Z1885,Z1885⟩,⟨Z2833,(R Z6558 u28 28),Z2833,Z2833⟩,⟨Z3799,(R Z7777 u99 99),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R Z7822 u99 99),(R u1 Z9 1)⟩,⟨(R Z809 u96 96),(R (R (R Z5332 u26 26) u29 29) u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5857 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2884,Z6612,Z2884,Z2884⟩⟩,⟨⟨(R Z269 u14 14),Z4566,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5430 u29 29) u93 93) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2123 121),Z6078,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),(R (R Z6844 u28 28) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z440,Z4811,Z440,Z440⟩,⟨(R u121 Z1276 121),(R (R Z5561 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6276,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3385,(R Z7289 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5208 u22 22) u29 29) u93 93),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1695 65),Z5780,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),(R Z6436 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3665,(R (R Z7614 u99 99) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u22 22),(R Z7852 u116 116),(R u65 Z32 65)⟩,⟨Z859,(R Z5373 u26 26),Z859,Z859⟩,⟨(R u7 Z1981 7),Z5956,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2927 u116 116),(R Z6652 u99 99),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4646 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,Z5476,Z1112,Z1112⟩,⟨(R Z2185 u108 108),Z6128,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3200 126),Z7050,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z493,Z4857,Z493,Z493⟩,⟨(R Z1365 u28 28),(R (R Z5578 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2429,(R Z6322 u99 99),Z2429,Z2429⟩,⟨Z3437,(R Z7448 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z683 78),(R Z5268 u22 22),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1746,Z5796,Z1746,Z1746⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6488 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3722,Z7704,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4197 u22 22) u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),(R Z5390 u26 26),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2024 u99 99),(R Z5992 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2954 121),(R (R Z6694 u108 108) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4730 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5503 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6176,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7200 u116 116),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z535,(R Z4875 u127 127),Z535,Z535⟩,⟨Z1423,Z5738,Z1423,Z1423⟩,⟨Z2472,(R Z6362 u28 28),Z2472,Z2472⟩,⟨Z3501,(R Z7485 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R Z5287 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116),(R (R Z5813 u117 117) u127 127),(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116)⟩,⟨(R u126 Z2809 126),(R Z6528 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3757,(R (R Z7755 u28 28) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4310 u26 26) u127 127),Z141,Z141⟩,⟨(R u84 Z950 84),(R Z5410 u26 26),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2070,Z6028,Z2070,Z2070⟩,⟨(R u57 Z3019 57),(R Z6760 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4789 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1202 32),(R (R Z5544 u29 29) u93 93),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2267 u36 36),(R Z6220 u108 108),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3339,(R (R Z7255 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z561,Z4896,Z561,Z561⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5757 u117 117),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2507,Z6404,Z2507,Z2507⟩,⟨Z3613,(R Z7589 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R Z5310 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1897,Z5835,Z1897,Z1897⟩,⟨Z2839,(R Z6566 u28 28),Z2839,Z2839⟩,⟨Z3806,(R Z7781 u99 99),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R (R Z7829 u99 99) u108 108),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5336 u26 26) u29 29) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,(R Z5861 u127 127),Z1957,Z1957⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6624 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4586 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1023,(R Z5460 u117 117),Z1023,Z1023⟩,⟨Z2131,(R Z6094 u116 116),Z2131,Z2131⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6866 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4819 u29 29) u93 93),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1322,Z1322⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3412,(R Z7368 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z599,(R (R (R Z5224 u22 22) u29 29) u93 93),Z599,Z599⟩,⟨Z1712,(R Z5784 u117 117),Z1712,Z1712⟩,⟨(R Z2612 u116 116),Z6446,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3690,(R Z7623 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4005,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5377 u26 26),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u7 Z1990 7),Z5964,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6664,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z5483,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R u126 Z3205 126),(R Z7103 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z515,Z4863,Z515,Z515⟩,⟨Z1375,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1375,Z1375⟩,⟨Z2438,Z6332,Z2438,Z2438⟩,⟨Z3446,(R Z7454 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z691 78),(R Z5274 u22 22),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u100 Z1752 100),Z5800,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6500,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3732,(R (R Z7734 u28 28) u99 99),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4246 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R Z5395 u26 26),Z910,Z910⟩,⟨(R Z2052 u36 36),(R Z6002 u99 99),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2958 121),(R Z6704 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4774 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5507 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z6190,Z2245,Z2245⟩,⟨Z3320,(R Z7217 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z543,Z4884,Z543,Z543⟩,⟨(R u84 Z1434 84),(R Z5743 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2482,Z6370,Z2482,Z2482⟩,⟨Z3517,Z7492,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),(R Z5293 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116),Z5817,(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116)⟩,⟨(R u126 Z2816 126),(R Z6538 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3762,(R Z7762 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4350,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z997 84),(R (R Z5416 u26 26) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z2075 100),Z6046,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3029 57),Z6784,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4793 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R (R Z5548 u29 29) u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6232,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z7262,Z3353,Z3353⟩⟩,⟨⟨Z573,(R Z4903 u127 127),Z573,Z573⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5766,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u121 Z2535 121),(R Z6412 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R (R Z7593 u28 28) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z765,(R Z5316 u26 26),Z765,Z765⟩,⟨Z1908,Z5841,Z1908,Z1908⟩,⟨Z2848,(R Z6576 u99 99),Z2848,Z2848⟩,⟨Z3824,Z7788,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R Z7839 u108 108),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z5363 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,(R (R Z5865 u117 117) u127 127),Z1966,Z1966⟩,⟨Z2907,(R Z6634 u99 99),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z303 7),Z4602,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1049 u29 29),Z5467,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6104,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3119 u116 116),(R Z6982 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4823 u29 29) u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1339 u94 94),(R (R Z5569 u29 29) u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2413,Z6304,Z2413,Z2413⟩,⟨Z3420,Z7414,Z3420,Z3420⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R (R (R Z5228 u22 22) u29 29) u93 93),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1731,(R Z5788 u127 127),Z1731,Z1731⟩,⟨Z2623,Z6460,Z2623,Z2623⟩,⟨Z3707,Z7631,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4022,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,(R (R Z5381 u26 26) u127 127),Z895,Z895⟩,⟨(R u7 Z1996 7),Z5974,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6672,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4686,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),(R Z5490 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2204,Z6152,Z2204,Z2204⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7141 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z520,(R Z4867 u127 127),Z520,Z520⟩,⟨Z1387,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1387,Z1387⟩,⟨(R Z2450 u127 127),(R Z6342 u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3471,(R Z7459 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5278 u22 22),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1758,Z5804,Z1758,Z1758⟩,⟨Z2671,Z6510,Z2671,Z2671⟩,⟨Z3738,(R Z7738 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R Z4269 u26 26),Z88,Z88⟩,⟨(R Z940 u20 20),(R Z5400 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z2057 100),Z6012,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2962 121),Z6731,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4779 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5535 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2252,Z6200,Z2252,Z2252⟩,⟨Z3324,Z7243,Z3324,Z3324⟩⟩,⟨⟨Z547,(R Z4888 u127 127),Z547,Z547⟩,⟨(R Z1443 u96 96),(R Z5747 u117 117),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2495,Z6380,Z2495,Z2495⟩,⟨Z3545,(R Z7532 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z736 71),(R Z5300 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1874,Z5826,Z1874,Z1874⟩,⟨Z2826,(R Z6548 u28 28),Z2826,Z2826⟩,⟨Z3778,(R (R Z7766 u28 28) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4390 u29 29) u93 93),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1002 84),(R (R Z5422 u29 29) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2089 57),Z6058,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6804 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4798 u26 26) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),(R (R Z5552 u29 29) u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨Z3372,(R Z7275 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z578,(R (R Z5199 u22 22) u26 26),Z578,Z578⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5771,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u121 Z2548 121),Z6420,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7597,Z3642,Z3642⟩⟩,⟨⟨(R Z780 u14 14),(R Z5320 u26 26),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z5849 u117 117) u127 127),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2858,(R Z6588 u108 108),Z2858,Z2858⟩,⟨Z3829,(R (R Z7792 u108 108) u116 116),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R Z7818 u99 99),(R u1 Z5 1)⟩,⟨(R u78 Z797 78),(R (R (R Z5329 u26 26) u29 29) u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1928,Z5854,Z1928,Z1928⟩,⟨(R Z2876 u127 127),Z6598,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4534,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2117 121),Z6070,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z6837 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4806,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5558 u29 29) u93 93) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6264,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3380,Z7286,Z3380,Z3380⟩⟩,⟨⟨Z589,(R (R Z5205 u22 22) u26 26),Z589,Z589⟩,⟨(R u1 Z1674 1),Z5776,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6430,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3651,(R Z7603 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R (R Z7849 u108 108) u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5370 u26 26),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1975,(R (R Z5871 u117 117) u127 127),Z1975,Z1975⟩,⟨Z2924,(R (R Z6646 u99 99) u116 116),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z310 7),Z4630,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,Z5473,Z1103,Z1103⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,⟨(R u126 Z3195 126),(R Z7043 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z485 78),Z4852,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1362 u28 28),(R (R Z5575 u29 29) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2426,Z6316,Z2426,Z2426⟩,⟨Z3428,Z7443,Z3428,Z3428⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R (R Z5233 u22 22) u29 29) u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u100 Z1740 100),Z5793,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2635,(R Z6480 u108 108),Z2635,Z2635⟩,⟨Z3716,(R (R Z7693 u28 28) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4042,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R Z5387 u26 26),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2018 71),Z5986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6688,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4706 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),(R Z5499 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6168,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3301 126),Z7193,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z529,(R Z4872 u117 117),Z529,Z529⟩,⟨Z1392,Z5722,Z1392,Z1392⟩,⟨Z2459,Z6356,Z2459,Z2459⟩,⟨Z3495,Z7482,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5284 u22 22) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1790 u36 36),(R Z5810 u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6522,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3754,(R (R Z7751 u28 28) u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4286 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R Z5406 u26 26),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z2067 100),(R Z6022 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6749,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4784 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z5540 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2263 u36 36),Z6212,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3333,(R Z7252 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z555,(R Z4893 u127 127),Z555,Z555⟩,⟨(R Z1579 u29 29),Z5754,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2504,(R Z6396 u116 116),Z2504,Z2504⟩,⟨Z3579,(R Z7568 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5306 u22 22) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,(R Z5832 u117 117),Z1888,Z1888⟩,⟨Z2834,(R Z6560 u28 28),Z2834,Z2834⟩,⟨Z3800,(R (R Z7778 u99 99) u108 108),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R (R Z7823 u99 99) u108 108),(R u1 Z12 1)⟩,⟨Z811,(R (R (R Z5333 u26 26) u29 29) u93 93),Z811,Z811⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5858 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2885,(R Z6616 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R Z270 u22 22),Z4570,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5454,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2125 121),Z6080,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z6852 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4812 u127 127),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u121 Z1277 121),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),(R Z6280 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,(R Z7290 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z596 u108 108),(R Z5212 u22 22),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1703 65),Z5781,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u116 116),Z6440,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3672,(R Z7615 u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3986 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z5374 u26 26),Z864,Z864⟩,⟨(R u7 Z1984 7),Z5958,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2928,Z6656,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z316 7),Z4650,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5477 u117 117),Z1114,Z1114⟩,⟨(R Z2186 u108 108),(R Z6130 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3201 126),(R Z7072 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z503,Z4859,Z503,Z503⟩,⟨(R Z1366 u28 28),(R (R Z5579 u29 29) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2431,(R Z6324 u99 99),Z2431,Z2431⟩,⟨Z3441,(R (R Z7449 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z685 78),(R Z5270 u22 22),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u100 Z1749 100),Z5797,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2661 u116 116),Z6492,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3725,(R Z7723 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4214 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R Z5391 u26 26),Z907,Z907⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z6698 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4768 u22 22) u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5504 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6180,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3317,(R Z7205 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z538,Z4876,Z538,Z538⟩,⟨(R u84 Z1428 84),Z5740,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6364 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3503,(R Z7486 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5288 u22 22) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u108 108),Z5814,(R (R u100 (R Z1866 u99 99) 100) u108 108),(R (R u100 (R Z1866 u99 99) 100) u108 108)⟩,⟨(R u126 Z2812 126),Z6530,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3758,(R (R Z7759 u28 28) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4330,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),(R (R Z5411 u26 26) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2072,Z6036,Z2072,Z2072⟩,⟨(R u57 Z3020 57),Z6761,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4790 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5545 u29 29) u93 93),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2295,Z6224,Z2295,Z2295⟩,⟨Z3341,(R Z7258 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z564,(R Z4898 u117 117),Z564,Z564⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5758,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6406,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R (R Z7590 u28 28) u99 99),Z3618,Z3618⟩⟩,⟨⟨Z754,(R (R Z5311 u22 22) u127 127),Z754,Z754⟩,⟨Z1898,(R Z5836 u127 127),Z1898,Z1898⟩,⟨Z2840,(R Z6568 u28 28),Z2840,Z2840⟩,⟨Z3820,(R Z7783 u108 108),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R (R Z7830 u99 99) u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5337 u26 26) u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1960,(R Z5862 u127 127),Z1960,Z1960⟩,⟨(R (R Z2900 u54 54) u64 64),Z6628,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4590,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5463 u127 127),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2136,Z6098,Z2136,Z2136⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6878 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4820 u29 29) u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1328,(R (R Z5566 u29 29) u93 93),Z1328,Z1328⟩,⟨Z2402,Z6294,Z2402,Z2402⟩,⟨Z3413,(R (R Z7393 u108 108) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z5225 u22 22) u29 29) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1718,(R (R Z5785 u117 117) u127 127),Z1718,Z1718⟩,⟨Z2613,Z6448,Z2613,Z2613⟩,⟨Z3691,(R Z7627 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),(R (R Z5378 u26 26) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1992 7),Z5968,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6666 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4670 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),(R Z5487 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,(R Z6142 u99 99),Z2194,Z2194⟩,⟨(R u126 Z3207 126),(R Z7128 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z517,(R Z4864 u117 117),Z517,Z517⟩,⟨Z1379,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1379,Z1379⟩,⟨Z2440,(R Z6334 u108 108),Z2440,Z2440⟩,⟨Z3447,Z7456,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z693 78),(R Z5275 u22 22),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1753 100),(R Z5801 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2665 u99 99),Z6504,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3733,(R Z7735 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4254 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,(R (R Z5396 u26 26) u127 127),Z915,Z915⟩,⟨(R Z2053 u36 36),(R Z6004 u99 99),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2959 121),Z6708,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4775 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5508 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2246,Z6192,Z2246,Z2246⟩,⟨Z3321,(R Z7220 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z544,(R Z4885 u117 117),Z544,Z544⟩,⟨(R u84 Z1435 84),Z5744,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2488,(R Z6374 u99 99),Z2488,Z2488⟩,⟨Z3519,(R Z7522 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),(R Z5296 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z5818,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u126 Z2818 126),(R (R Z6542 u28 28) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3763,(R (R Z7763 u28 28) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4362,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z998 84),(R (R Z5417 u26 26) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2080,Z6048,Z2080,Z2080⟩,⟨(R u57 Z3030 57),(R Z6789 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4794 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),(R (R Z5549 u29 29) u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6236,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,(R Z7263 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z574,(R (R Z5193 u22 22) u26 26),Z574,Z574⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5768,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u121 Z2541 121),Z6414,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z7594 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u32 Z768 32),(R Z5317 u26 26),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1918 u117 117),(R Z5842 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2849,Z6580,Z2849,Z2849⟩,⟨Z3826,(R Z7789 u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R Z7842 u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5364 u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1969,Z5866,Z1969,Z1969⟩,⟨Z2912,(R Z6636 u99 99),Z2912,Z2912⟩⟩,⟨⟨(R u7 Z304 7),Z4603,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1050,Z5468,Z1050,Z1050⟩,⟨(R (R Z2159 u46 46) u58 58),Z6110,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u108 108),(R Z6992 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4824 u29 29) u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1340 u94 94),(R (R (R Z5571 u29 29) u93 93) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2415,Z6306,Z2415,Z2415⟩,⟨Z3422,(R Z7419 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5229 u22 22) u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1732,Z5789,Z1732,Z1732⟩,⟨Z2629,Z6464,Z2629,Z2629⟩,⟨Z3708,(R Z7647 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4026,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z5382 u26 26),Z897,Z897⟩,⟨(R u7 Z1997 7),Z5976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z6676 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4690 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5493 u127 127),Z1129,Z1129⟩,⟨Z2207,Z6160,Z2207,Z2207⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7155 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4868,Z522,Z522⟩,⟨Z1388,Z5708,Z1388,Z1388⟩,⟨(R Z2451 u127 127),(R Z6344 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,Z7460,Z3472,Z3472⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5279 u22 22),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1763,Z5805,Z1763,Z1763⟩,⟨Z2677,Z6512,Z2677,Z2677⟩,⟨Z3739,(R (R Z7739 u28 28) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4274 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R Z5401 u26 26),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2059,(R Z6014 u108 108),Z2059,Z2059⟩,⟨(R u121 Z2963 121),Z6733,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4780 u22 22) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R Z5536 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6202,Z2254,Z2254⟩,⟨Z3325,(R Z7246 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z548,Z4889,Z548,Z548⟩,⟨Z1553,(R (R Z5749 u117 117) u127 127),Z1553,Z1553⟩,⟨Z2500,(R Z6386 u108 108),Z2500,Z2500⟩,⟨Z3546,(R Z7535 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z739 71),(R Z5301 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1876,(R Z5827 u127 127),Z1876,Z1876⟩,⟨Z2827,(R Z6550 u28 28),Z2827,Z2827⟩,⟨Z3780,(R Z7769 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4402 u29 29) u93 93),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1004 84),(R (R Z5423 u29 29) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2093 57),Z6060,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),(R Z6808 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4799 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),(R (R Z5553 u29 29) u93 93),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2345,Z6252,Z2345,Z2345⟩,⟨Z3373,(R (R Z7276 u99 99) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z580,(R (R Z5200 u22 22) u26 26),Z580,Z580⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨Z2576,(R Z6422 u99 99),Z2576,Z2576⟩,⟨Z3644,(R Z7598 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u78 Z785 78),(R Z5321 u26 26),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5850,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6590,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3830,(R Z7793 u108 108),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R Z7820 u99 99),(R u1 Z6 1)⟩,⟨(R u78 Z799 78),(R (R (R Z5330 u26 26) u29 29) u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),Z6600,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z247,Z4554,Z247,Z247⟩,⟨(R u84 Z1017 84),(R (R Z5428 u29 29) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2119 121),(R Z6074 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z6839 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4807,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R (R Z5559 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2386 126),(R Z6268 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R Z7287 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z593,(R (R Z5206 u22 22) u26 26),Z593,Z593⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6432,Z2596,Z2596⟩,⟨Z3661,Z7604,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3895,(R Z7850 u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5371 u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1976,(R Z5872 u127 127),Z1976,Z1976⟩,⟨(R Z2925 u116 116),(R (R Z6648 u99 99) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z311 7),Z4638,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1105,Z5474,Z1105,Z1105⟩,⟨Z2180,Z6124,Z2180,Z2180⟩,⟨(R u126 Z3197 126),Z7044,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z486,Z4853,Z486,Z486⟩,⟨(R Z1363 u28 28),(R (R (R Z5576 u29 29) u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2427,Z6318,Z2427,Z2427⟩,⟨Z3430,(R Z7444 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R (R Z5234 u22 22) u29 29) u93 93) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u100 Z1741 100),Z5794,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2652,Z6484,Z2652,Z2652⟩,⟨Z3718,(R Z7701 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4046 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R Z5388 u26 26),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2019 71),Z5988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z6690 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4707 u127 127),Z334,Z334⟩,⟨(R u7 Z1141 7),Z5500,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6172,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 Z3302 126),(R Z7198 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z531,Z4873,Z531,Z531⟩,⟨Z1393,Z5723,Z1393,Z1393⟩,⟨Z2461,Z6358,Z2461,Z2461⟩,⟨Z3498,(R Z7483 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R Z5285 u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5811 u117 117),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z6524,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3755,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4294 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5407 u26 26) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z2068 100),(R Z6024 u116 116),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4785 u26 26) u29 29) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,(R (R (R Z5541 u29 29) u93 93) u127 127),Z1177,Z1177⟩,⟨(R Z2264 u36 36),Z6216,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3335,(R (R Z7253 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z557,(R Z4894 u117 117),Z557,Z557⟩,⟨(R (R Z1600 u93 93) u96 96),Z5755,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2505 u108 108),Z6398,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3609,(R Z7578 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5307 u22 22) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1893,(R Z5833 u117 117),Z1893,Z1893⟩,⟨Z2836,(R (R Z6562 u28 28) u116 116),Z2836,Z2836⟩,⟨Z3803,(R Z7779 u99 99),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R (R Z7827 u99 99) u108 108),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5334 u26 26) u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,(R (R Z5859 u117 117) u127 127),Z1951,Z1951⟩,⟨Z2888,Z6620,Z2888,Z2888⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4578,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5455,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2126 121),Z6084,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6853,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4816 u29 29) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1282 u93 93),(R (R Z5563 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6284,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z5218 u22 22) u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1704 65),(R Z5782 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u116 116),(R Z6442 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3675,(R Z7621 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5375 u26 26),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u7 Z1986 7),Z5960,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2929 u116 116),(R Z6658 u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4654,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,Z5479,Z1118,Z1118⟩,⟨Z2187,(R Z6132 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3202 126),(R Z7078 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z509,Z4861,Z509,Z509⟩,⟨Z1372,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1372,Z1372⟩,⟨Z2432,Z6326,Z2432,Z2432⟩,⟨Z3443,(R (R Z7451 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z687 78),(R Z5272 u22 22),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u100 Z1750 100),(R Z5798 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6494 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3727,(R (R Z7728 u108 108) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4218 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R Z5392 u26 26),Z908,Z908⟩,⟨Z2044,Z5996,Z2044,Z2044⟩,⟨(R u121 Z2956 121),(R Z6700 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4769 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2241 u99 99),Z6184,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3318,(R Z7211 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z540,(R Z4882 u127 127),Z540,Z540⟩,⟨(R u84 Z1429 84),Z5741,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6366,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3505,(R Z7488 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z5290 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u116 116),(R Z5815 u127 127),(R (R u100 (R Z1867 u99 99) 100) u116 116),(R (R u100 (R Z1867 u99 99) 100) u116 116)⟩,⟨(R u126 Z2813 126),Z6532,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3759,(R Z7760 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4334,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z958,(R (R Z5413 u26 26) u117 117),Z958,Z958⟩,⟨(R u100 Z2073 100),Z6040,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3021 57),(R Z6762 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4791 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R (R Z5546 u29 29) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2310,(R Z6226 u116 116),Z2310,Z2310⟩,⟨Z3351,Z7260,Z3351,Z3351⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4900 u117 117) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5759,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z6408,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R Z7591 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z758,(R (R Z5312 u22 22) u127 127),Z758,Z758⟩,⟨Z1899,(R Z5837 u127 127),Z1899,Z1899⟩,⟨Z2842,Z6572,Z2842,Z2842⟩,⟨Z3821,(R Z7785 u116 116),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R Z7831 u99 99),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5338 u26 26) u29 29) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1962,(R Z5863 u117 117),Z1962,Z1962⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6630 u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z296 u69 69),Z4594,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1046 u22 22),Z5464,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2138,Z6100,Z2138,Z2138⟩,⟨Z3104,(R (R Z6879 u108 108) u116 116),Z3104,Z3104⟩⟩,⟨⟨Z476,(R (R Z4821 u29 29) u93 93),Z476,Z476⟩,⟨(R Z1336 u94 94),(R (R Z5567 u29 29) u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2404,Z6296,Z2404,Z2404⟩,⟨Z3415,(R Z7409 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5226 u22 22) u29 29) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1720,Z5786,Z1720,Z1720⟩,⟨Z2619,Z6452,Z2619,Z2619⟩,⟨Z3694,(R (R Z7628 u108 108) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R Z5379 u26 26),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1993 7),Z5970,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6668 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4674,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),Z5488,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,(R Z6144 u99 99),Z2196,Z2196⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7132 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z518,Z4865,Z518,Z518⟩,⟨Z1384,(R (R Z5584 u29 29) u93 93),Z1384,Z1384⟩,⟨(R Z2448 u127 127),(R Z6336 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3469,(R Z7457 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5276 u22 22) u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1754 100),Z5802,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2667,(R Z6506 u99 99),Z2667,Z2667⟩,⟨Z3735,(R Z7736 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4258 u26 26) u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z5397 u26 26),Z917,Z917⟩,⟨Z2054,Z6006,Z2054,Z2054⟩,⟨(R u121 Z2960 121),(R Z6710 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4776 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R Z5533 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,(R Z6194 u28 28),Z2248,Z2248⟩,⟨Z3322,(R Z7223 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z545,Z4886,Z545,Z545⟩,⟨Z1436,Z5745,Z1436,Z1436⟩,⟨Z2489,(R Z6376 u99 99),Z2489,Z2489⟩,⟨Z3521,(R Z7526 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5297 u22 22) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z5820,Z1871,Z1871⟩,⟨(R Z2821 u117 117),(R (R Z6544 u28 28) u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3775,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4366 u127 127),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z999 84),(R (R Z5420 u29 29) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6790,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4796 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1221 84),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,Z6240,Z2336,Z2336⟩,⟨Z3357,Z7264,Z3357,Z3357⟩⟩,⟨⟨Z575,(R (R (R (R Z5194 u22 22) u26 26) u29 29) u93 93),Z575,Z575⟩,⟨(R u32 Z1614 32),Z5769,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2542 121),Z6416,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R (R Z7595 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u32 Z775 32),(R Z5318 u26 26),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R Z1919 u69 69),Z5845,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2850,Z6584,Z2850,Z2850⟩,⟨Z3827,Z7790,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R (R Z7844 u108 108) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5366 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1971,(R Z5867 u127 127),Z1971,Z1971⟩,⟨Z2913,(R (R Z6638 u99 99) u108 108),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z305 7),Z4610,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5469 u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R Z2160 u58 58),Z6112,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6996 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z482,(R (R (R Z4825 u29 29) u93 93) u127 127),Z482,Z482⟩,⟨Z1341,(R (R Z5572 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2422,Z6308,Z2422,Z2422⟩,⟨Z3424,Z7439,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z5230 u22 22) u29 29) u93 93),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1734 u36 36),Z5790,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2630,(R Z6468 u99 99),Z2630,Z2630⟩,⟨Z3710,(R Z7656 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4030,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,(R Z5383 u26 26),Z899,Z899⟩,⟨(R u71 Z2007 71),Z5978,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6680,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4695 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z5494,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R Z6162 u116 116),Z2212,Z2212⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7167 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z523,Z4869,Z523,Z523⟩,⟨Z1389,Z5717,Z1389,Z1389⟩,⟨(R Z2452 u127 127),Z6348,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3475,(R (R Z7470 u99 99) u108 108),Z3475,Z3475⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5280 u22 22),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1787 u36 36),(R Z5806 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6516,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3750,(R Z7740 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4277 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5402 u26 26) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z2061 100),(R Z6016 u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2964 121),(R Z6738 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4781 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R Z5537 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,Z6204,Z2255,Z2255⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z550,(R Z4890 u117 117),Z550,Z550⟩,⟨(R u32 Z1558 32),Z5750,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2501 u108 108),Z6390,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3547,(R Z7537 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5303 u22 22) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1879,(R Z5828 u117 117),Z1879,Z1879⟩,⟨Z2830,(R Z6552 u28 28),Z2830,Z2830⟩,⟨Z3782,(R Z7772 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5424 u29 29) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2095 57),(R Z6062 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),(R Z6814 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4802,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5554 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2346,(R Z6254 u28 28),Z2346,Z2346⟩,⟨Z3375,(R Z7277 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z583,(R (R Z5201 u22 22) u26 26),Z583,Z583⟩,⟨(R u1 Z1663 1),(R Z5773 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6424 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3645,Z7600,Z3645,Z3645⟩⟩,⟨⟨(R u78 Z788 78),(R Z5322 u26 26),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5851 u127 127),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6592,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3833,(R Z7794 u116 116),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42954 ok42954)
