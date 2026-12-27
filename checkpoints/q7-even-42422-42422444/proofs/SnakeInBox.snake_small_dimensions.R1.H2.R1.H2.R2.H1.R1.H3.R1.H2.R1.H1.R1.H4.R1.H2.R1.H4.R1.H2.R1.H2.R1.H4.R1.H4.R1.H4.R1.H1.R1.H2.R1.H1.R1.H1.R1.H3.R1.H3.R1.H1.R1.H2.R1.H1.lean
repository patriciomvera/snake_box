import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s25626 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822230229749414133804) (lf 155653) (lf 155653)) (node (lf 15637815461) (lf 1130512368053829652) (lf 15637815461) (lf 15637815461)) (lf 1712209) (lf 1859763)) (node (node (lf 1433745) (lf 123157382692916) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 1130531061630828592) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 53332287348761) (lf 3244315)) (node (node (lf 100615582834835) (lf 126456320278586) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623129) (lf 7969759133148945661972) (lf 8120623129) (lf 8120623129)) (lf 15101305049) (lf 3514795)) (node (node (lf 12953297049) (lf 126458065109076) (lf 12953297049) (lf 12953297049)) (lf 15235342531) (lf 7449894987) (lf 116558433779736))) (node (node (node (lf 1409359877) (lf 102266124582956) (lf 1409359877) (lf 1409359877)) (node (lf 102266259726498) (lf 1130534358420930582) (lf 102266259726498) (lf 102266259726498)) (lf 6107619411) (lf 16577650871)) (node (node (lf 1450129) (lf 119858847760436) (lf 1450129) (lf 1450129)) (node (lf 8855301943827497320592) (lf 1130534361642156102) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1117015867454570708) (lf 3260715)) (node (node (lf 5972893717) (lf 9150566950839874437184) (lf 5972893717) (lf 5972893717)) (node (lf 105015911211163) (lf 8560054952304818077732) (lf 105015911211163) (lf 105015911211163)) (lf 127558517031076) (lf 3391859)) (node (node (lf 2885984291) (lf 131956831289446) (lf 2885984291) (lf 2885984291)) (lf 12027736550504854511682) (lf 16175177901) (lf 119856968712216))) (node (node (node (lf 13221798021) (lf 8855419034664868462636) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 1130507971080994852) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 119311307530437) (lf 3187075)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 8560262102494514708488) (lf 3557072917) (lf 3557072917)) (lf 122610245001371) (lf 3277119)) (node (node (lf 50031738740763) (lf 1736788) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 8781623064364780814404) (lf 35738356244511) (lf 35738356244511)) (lf 135805324288199) (lf 3383707)) (node (node (lf 12148056227) (lf 1130494775062216712) (lf 12148056227) (lf 12148056227)) (lf 14631403723) (lf 62129856946225) (lf 7084360458003596869660))) (node (node (node (lf 9887797121271134814221) (lf 7527109350565335220276) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 12819243183) (lf 1130500274902138922) (lf 12819243183) (lf 12819243183)) (lf 122609976631495) (lf 3178765)) (node (node (lf 117108525670533) (lf 131953610063926) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 8781316788803793485836) (lf 105015642841239) (lf 105015642841239)) (lf 12913153249393488019486) (lf 3490125)) (node (node (lf 1279055281468424212) (lf 136355548954736) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 4362575921) (lf 66528037642343) (lf 7896017195049270280216)) (node (node (lf 1324114369164197927) (lf 1130494775330652172) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 121510062301381) (lf 1085498367919390896) (lf 126454307012636)))) (node (node (node (node (lf 548883) (lf 8855247897879028072492) (lf 548883) (lf 548883)) (node (lf 127555161342116) (lf 1130534358286712852) (lf 127555161342116) (lf 127555161342116)) (lf 101553901350691461298487312) (lf 958549)) (node (node (lf 3288473613) (lf 1474612) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 1130517868430622782) (lf 16174686383) (lf 16174686383)) (lf 66526426865689) (lf 3522845)) (node (node (lf 117657945956498) (lf 123158187999296) (lf 117657945956498) (lf 117657945956498)) (node (lf 8120705049) (lf 7969885233938512265236) (lf 8120705049) (lf 8120705049)) (lf 843875) (lf 3342697)) (node (node (lf 15101075613) (lf 126458199326806) (lf 15101075613) (lf 15101075613)) (lf 117111747289283) (lf 1630363545496207434) (lf 126454038577176))) (node (node (node (lf 2483134469) (lf 105564659515436) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1130500273828397082) (lf 26941055131661) (lf 26941055131661)) (lf 14295916691) (lf 136905708339416)) (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 1130531063375659082) (lf 12282405043) (lf 12282405043)) (lf 1117015867454570648) (lf 3211569)) (node (node (lf 10268893321) (lf 131954281152576) (lf 10268893321) (lf 10268893321)) (node (lf 4362575931) (lf 7969759143044550311974) (lf 4362575931) (lf 4362575931)) (lf 61029942616135) (lf 3424633)) (node (node (lf 11208532131) (lf 137998776573974) (lf 11208532131) (lf 11208532131)) (lf 15436792007) (lf 1957999) (lf 131951596797976))) (node (node (node (lf 145136608681988) (lf 126455380754476) (lf 145136608681988) (lf 145136608681988)) (node (lf 3288719403) (lf 1130525563267301412) (lf 3288719403) (lf 3288719403)) (lf 990909030104334484) (lf 3252619)) (node (node (lf 46732801187861) (lf 136351656640566) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148162708) (lf 6051198665889813790732) (lf 12148162708) (lf 12148162708)) (lf 15101305051) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 1753174) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11732412989545260630046) (lf 127008828350631) (lf 9150287705672744402968)) (node (node (lf 12148121765) (lf 1130512367248523272) (lf 12148121765) (lf 12148121765)) (lf 44535388921925) (lf 62129454063665) (lf 9150395794262824747036))) (node (node (node (lf 774704907479523460) (lf 8855274923874838855732) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452267) (lf 1130514568553513002) (lf 16040452267) (lf 16040452267)) (lf 122609976533143) (lf 3162383)) (node (node (lf 7822122132367603810436) (lf 9150449853951027707962) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 7231889365801174908940) (lf 135801968320663) (lf 135801968320663)) (lf 123160269373654) (lf 3391829)) (node (node (lf 14832345243) (lf 116561923440716) (lf 14832345243) (lf 14832345243)) (lf 1597507) (lf 16175145191) (lf 9150395792063801491480)) (node (node (lf 15503581351) (lf 1130512367516958732) (lf 15503581351) (lf 15503581351)) (lf 8707854107422429315212) (lf 958547) (lf 8855392004271011168284)))) (node (node (node (node (lf 1335429) (lf 100067101294636) (lf 1335429) (lf 1335429)) (node (lf 127555161325704) (lf 1130496975025029142) (lf 127555161325704) (lf 127555161325704)) (lf 132506252353681) (lf 8121147447)) (node (node (lf 5436219409) (lf 8855392017465150701620) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 1130534361105285182) (lf 16174686381) (lf 16174686381)) (lf 136903762043093) (lf 3211559)) (node (node (lf 1253401) (lf 112163071557696) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8191291198819703324692) (lf 1531963) (lf 1531963)) (lf 15504007363) (lf 3244399)) (node (node (lf 15101075601) (lf 8855473103149164445786) (lf 15101075601) (lf 15101075601)) (lf 13758931077) (lf 925805) (lf 8855355973274968883224))) (node (node (node (lf 10000343173) (lf 1409068) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 1130514567479771162) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14698569923) (lf 16712007896)) (node (node (lf 12013707411) (lf 8486340043499488362550) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 1130534362313244752) (lf 12550856883) (lf 12550856883)) (lf 52232909905947) (lf 3522869)) (node (node (lf 119307280490633) (lf 131955086458956) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575925) (lf 7453367404769078444074) (lf 4362575925) (lf 4362575925)) (lf 61029808365607) (lf 3219847)) (node (node (lf 11476983971) (lf 138001460928574) (lf 11476983971) (lf 11476983971)) (lf 6107537483) (lf 13503521126143398363182) (lf 7084324429206577840156))) (node (node (node (lf 10268844169) (lf 6863008549512073887796) (lf 10268844169) (lf 10268844169)) (node (lf 3154468903) (lf 1130507971215212582) (lf 3154468903) (lf 3154468903)) (lf 52232775720983) (lf 3350935)) (node (node (lf 117108525670547) (lf 8486484158687564480566) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405335) (lf 7010429357724455305228) (lf 3691405335) (lf 3691405335)) (lf 15101305045) (lf 3211591)) (node (node (lf 120409073885339) (lf 1785946) (lf 120409073885339) (lf 120409073885339)) (lf 105565935583414) (lf 135805189808295) (lf 7527046284777389129752)) (node (node (lf 1351813) (lf 1130525561388253192) (lf 1351813) (lf 1351813)) (lf 12249124497688531386436) (lf 132507192107241) (lf 8486322014807327686684))) (node (node (node (lf 918828892453707908) (lf 8043645206227906461748) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8781505959783715651750) (lf 1130531061228175402) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798002144061571222) (lf 3293455)) (node (node (lf 7822230220957885309060) (lf 1523770) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107986125593821334) (lf 8560081960708442816524) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1843297) (lf 3277145)) (node (node (lf 990878240020267148) (lf 126457528238156) (lf 990878240020267148) (lf 990878240020267148)) (lf 5570617411) (lf 16712016103) (lf 8043600154838469885976)) (node (node (lf 1035927981531652258) (lf 1130525561656688652) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6376005711) (lf 2056439) (lf 8855473069064303984668)))) (node (node (node (node (lf 1597603) (lf 8264979109117012951084) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 1130514567211335702) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 131956429430928) (lf 16712130775)) (node (node (lf 14026940557) (lf 8486466143189543338036) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 1130534361507938372) (lf 12953460881) (lf 12953460881)) (lf 136903762043033) (lf 3326247)) (node (node (lf 48929945346057) (lf 8486466149786613104704) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576115739) (lf 8191291199919214952470) (lf 34638576115739) (lf 34638576115739)) (lf 15906709669) (lf 3408241)) (node (node (lf 123158188490896) (lf 136354072559706) (lf 123158188490896) (lf 123158188490896)) (lf 1468220762757849154) (lf 7584194605) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 112161729380396) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1130531060154433562) (lf 97318390243469) (lf 97318390243469)) (lf 12544308436063486623812) (lf 2056429)) (node (node (lf 14161207443) (lf 8265006136212335362102) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 5460866824533992112136) (lf 12550824083) (lf 12550824083)) (lf 1558297154224275482) (lf 3522875)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 8781623053369664536624) (lf 4094074909) (lf 4094074909)) (lf 128108608643271) (lf 3441021)) (node (node (lf 1351717) (lf 1130484879457419272) (lf 1351717) (lf 1351717)) (lf 120410282221763) (lf 16108085422) (lf 8486276978811053899804))) (node (node (node (lf 42334217805837) (lf 9150404814656219037748) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 1130517866820010022) (lf 7449468967) (lf 7449468967)) (lf 122610110881991) (lf 3227913)) (node (node (lf 99516071190661) (lf 9150593966940080570422) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307680295) (lf 7674512144379207122956) (lf 34638307680295) (lf 34638307680295)) (lf 14832803997) (lf 3342663)) (node (node (lf 119859250954395) (lf 1835104) (lf 119859250954395) (lf 119859250954395)) (lf 1581121) (lf 9076843046387410583718) (lf 94568200896536)) (node (node (lf 1368103) (lf 1130484879725854732) (lf 1368103) (lf 1368103)) (lf 114912724082885) (lf 132507057856721) (lf 102265050841116))) (node (node (node (lf 385055) (lf 112162266251316) (lf 385055) (lf 385055)) (node (lf 62126769446929) (lf 1130514568956166192) (lf 62126769446929) (lf 62126769446929)) (lf 53332287348821) (lf 3227927)) (node (node (lf 10256777031044749778962) (lf 9150566947541339553850) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3691421721) (lf 7969669061156398088212) (lf 3691421721) (lf 3691421721)) (lf 193520556769360) (lf 3277151)) (node (node (lf 4228112407) (lf 9150548947436481200212) (lf 4228112407) (lf 4228112407)) (lf 14161584323) (lf 16712081641) (lf 105563317338136)) (node (node (lf 11879637129) (lf 1130494775867523092) (lf 11879637129) (lf 11879637129)) (lf 7449731147) (lf 2056419) (lf 6862999537914772619308))))) (node (node (node (node (node (lf 286725) (lf 8043591158634331406380) (lf 286725) (lf 286725)) (node (lf 15637717129) (lf 1130514567077117972) (lf 15637717129) (lf 15637717129)) (lf 62128917192781) (lf 1728691)) (node (node (lf 1425552) (lf 126455917625396) (lf 1425552) (lf 1425552)) (node (lf 11216124835161333678096) (lf 1130534360165761072) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 66526426882073) (lf 3277083)) (node (node (lf 118209782161559) (lf 131953878499386) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362510361) (lf 7969786154746709934100) (lf 4362510361) (lf 4362510361)) (lf 15101305041) (lf 3178857)) (node (node (lf 15100780697) (lf 131955623329876) (lf 15100780697) (lf 15100780697)) (lf 15235375299) (lf 7449894955) (lf 117657945423896))) (node (node (node (lf 2483101701) (lf 105564659515436) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 1130493676758532122) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 2039929)) (node (node (lf 1712273) (lf 123157382692916) (lf 1712273) (lf 1712273)) (node (lf 3691421747) (lf 1130517869235929162) (lf 3691421747) (lf 3691421747)) (lf 1008925627905638552) (lf 3309867)) (node (node (lf 5972893705) (lf 119859653066816) (lf 5972893705) (lf 5972893705)) (node (lf 1126004372998078634) (lf 7969786163542802956324) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 129757540286628) (lf 3473779)) (node (node (lf 2886000675) (lf 136354877866086) (lf 2886000675) (lf 2886000675)) (lf 127008023044291) (lf 1941709) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 9150566939844758159404) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 1130512369127571492) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 119311307415701) (lf 3195139)) (node (node (lf 29139004497941) (lf 123157516910646) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025196665124454420) (lf 8781623031379431981064) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 9224371956933029675210) (lf 3309887)) (node (node (lf 50031738707987) (lf 123159664394326) (lf 50031738707987) (lf 50031738707987)) (node (lf 96111964126363120197550110) (lf 7969930299621600002122) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 128108608413863) (lf 6346382606463792283672)) (node (node (lf 1351843) (lf 1130496974085505032) (lf 1351843) (lf 1351843)) (lf 119860459299010) (lf 62129856913489) (lf 98966515908636))) (node (node (node (lf 95118293082253) (lf 8043618184630142189620) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1130507971483648042) (lf 16040468655) (lf 16040468655)) (lf 122609976631447) (lf 3195149)) (node (node (lf 117110136348821) (lf 136351656640566) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 7969732107153134878732) (lf 100617327796375) (lf 100617327796375)) (lf 12913148743045081579550) (lf 3178833)) (node (node (lf 1279055281468375052) (lf 1966192) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 1441187619047702576) (lf 197919610052710) (lf 8043591147639215128600)) (node (node (lf 10847144912193109418018) (lf 1130496974353940492) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 114912724033677) (lf 1085498367650955440) (lf 131951865233436)))) (node (node (node (node (lf 548899) (lf 98967589650476) (lf 548899) (lf 548899)) (node (lf 1044931881714614408) (lf 1130488178931875862) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 12396716473473078771728) (lf 958517)) (node (node (lf 5435957261) (lf 7896125296833490157620) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 1130522266477199422) (lf 132504104607919) (lf 132504104607919)) (lf 66526963769369) (lf 3195173)) (node (node (lf 963870386017198226) (lf 126456722931776) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1405158271735988248) (lf 7674755343157132083220) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 1892579) (lf 3359083)) (node (node (lf 12953264273) (lf 131955757547606) (lf 12953264273) (lf 12953264273)) (lf 13758931139) (lf 1630363545496207402) (lf 131951596797976))) (node (node (node (lf 4630618117) (lf 117659287601196) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1130507970409906202) (lf 24741897609229) (lf 24741897609229)) (lf 14698602707) (lf 16712122600)) (node (node (lf 1812127763) (lf 7084387493895012302902) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 1130534361910591562) (lf 12550840499) (lf 12550840499)) (lf 1117015867454554264) (lf 3244337)) (node (node (lf 14563877015) (lf 136352327729216) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 8560262118987189125158) (lf 4094124085) (lf 4094124085)) (lf 61029942616103) (lf 3449251)) (node (node (lf 11476967587) (lf 137999045009434) (lf 11476967587) (lf 11476967587)) (lf 126458200121538) (lf 7584211047) (lf 136349643374616))) (node (node (node (lf 145137145552900) (lf 9150666019036560490540) (lf 145137145552900) (lf 145137145552900)) (node (lf 3288719399) (lf 1130534359360454692) (lf 3288719399) (lf 3288719399)) (lf 990910679573102740) (lf 3260675)) (node (node (lf 99516071190675) (lf 1490998) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517749035156) (lf 6124985642184786214924) (lf 99517749035156) (lf 99517749035156)) (lf 14832853205) (lf 3178821)) (node (node (lf 10404369013426501148690) (lf 126458467762266) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691405495) (lf 135805726941383) (lf 85772107743256)) (node (node (lf 1417381) (lf 1130514566271811592) (lf 1417381) (lf 1417381)) (lf 44535388921869) (lf 13577312605488510992464) (lf 98966515908636))) (node (node (node (lf 918820095555379332) (lf 102266661453876) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226791) (lf 1130517867088445482) (lf 12819226791) (lf 12819226791)) (lf 135804653068439) (lf 3211535)) (node (node (lf 7822230220957885309074) (lf 105565599039546) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855784546461073558) (lf 7969759128750899150860) (lf 855784546461073558) (lf 855784546461073558)) (lf 15034212570) (lf 3424597)) (node (node (lf 86322065875085) (lf 117661435084876) (lf 86322065875085) (lf 86322065875085)) (lf 4765294659) (lf 1908967) (lf 98966247473176)) (node (node (lf 15503646887) (lf 1130514566540247052) (lf 15503646887) (lf 15503646887)) (lf 8707854109071898083468) (lf 811091) (lf 9150539909450900865052)))) (node (node (node (node (lf 1597573) (lf 7084387488397454164012) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1130500273559961622) (lf 1400875) (lf 1400875)) (lf 131956429430988) (lf 7986798679)) (node (node (lf 9731940489) (lf 9150539922645040398388) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1130512371275055172) (lf 106114751766673) (lf 106114751766673)) (lf 119311441764505) (lf 3227943)) (node (node (lf 13745439023113) (lf 8855392024062220468288) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399019) (lf 8191327227616722354196) (lf 34638710399019) (lf 34638710399019)) (lf 15504007331) (lf 3260783)) (node (node (lf 105563586494608) (lf 126458467762266) (lf 105563586494608) (lf 105563586494608)) (lf 14295801989) (lf 893005) (lf 112160387203096))) (node (node (node (lf 11074084997) (lf 7822338316140471222316) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 1130517866014703642) (lf 97318390292645) (lf 97318390292645)) (lf 14698569875) (lf 2056411)) (node (node (lf 14161191059) (lf 102266795671606) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1130534362850115672) (lf 12282388643) (lf 12282388643)) (lf 52232909840411) (lf 3178809)) (node (node (lf 14563877001) (lf 136353133035596) (lf 14563877001) (lf 14563877001)) (node (lf 4362575917) (lf 8560226092389193351210) (lf 4362575917) (lf 4362575917)) (lf 65428391780423) (lf 3375485)) (node (node (lf 12013854883) (lf 138002266234954) (lf 12013854883) (lf 12013854883)) (lf 6107553867) (lf 132507192058031) (lf 94568469331996))) (node (node (node (lf 83572548509828) (lf 7084369478396991160372) (lf 83572548509828) (lf 83572548509828)) (node (lf 4228243499) (lf 1130511269750145062) (lf 4228243499) (lf 4228243499)) (lf 48934106488855) (lf 3482023)) (node (node (lf 117110136283283) (lf 8855419040162426601526) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309031) (lf 7231790286609372577804) (lf 4228309031) (lf 4228309031)) (lf 15101305037) (lf 3227975)) (node (node (lf 120409073868947) (lf 126458870415456) (lf 120409073868947) (lf 120409073868947)) (lf 105565935583406) (lf 9076870068535266394310) (lf 7822194189957278826520)) (node (node (lf 12148121765) (lf 1130531058946473992) (lf 12148121765) (lf 12148121765)) (lf 12249124497688531386380) (lf 132507192074449) (lf 100066027552796))) (node (node (node (lf 253969) (lf 8265006135112823734324) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1130534359763107882) (lf 1450033) (lf 1450033)) (lf 9076770979996205891734) (lf 3326223)) (node (node (lf 1237015) (lf 8043699252721969889338) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 8560199054298754662412) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332690018385) (lf 3359067)) (node (node (lf 2080595991) (lf 9150666036628746534988) (lf 2080595991) (lf 2080595991)) (lf 6644359235) (lf 16712081641) (lf 9150404799263056248856)) (node (node (lf 11879637157) (lf 1130534357749841932) (lf 11879637157) (lf 11879637157)) (lf 7449747535) (lf 2023651) (lf 126454307012636)))) (node (node (node (node (lf 106663500726404) (lf 8486340038001930223660) (lf 106663500726404) (lf 106663500726404)) (node (lf 95669055742114) (lf 1130517865746268182) (lf 95669055742114) (lf 95669055742114)) (lf 1728595) (lf 16712130743)) (node (node (lf 1187977) (lf 8855401024664405458996) (lf 1187977) (lf 1187977)) (node (lf 16174817457) (lf 1130514570432561222) (lf 16174817457) (lf 16174817457)) (lf 123709622493337) (lf 3162411)) (node (node (lf 5972893719) (lf 8855401031261475225664) (lf 5972893719) (lf 5972893719)) (node (lf 34638576050203) (lf 8560262110191096102934) (lf 34638576050203) (lf 34638576050203)) (lf 15637979301) (lf 3457393)) (node (node (lf 123158188458128) (lf 126458870415456) (lf 123158188458128) (lf 123158188458128)) (lf 1468229558850871362) (lf 7315497005) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 8855392013067104190508) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1130534358689366042) (lf 130304007577741) (lf 130304007577741)) (lf 12544308436063486623764) (lf 2056413)) (node (node (lf 12013756563) (lf 9150449851752004452406) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 5534689829625983565832) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1558295504352788506) (lf 3162431)) (node (node (lf 32437539397651) (lf 126458065109076) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094009373) (lf 8560262132181328658494) (lf 4094009373) (lf 4094009373)) (lf 128108608643239) (lf 3473789)) (node (node (lf 1315075282931302404) (lf 1130485978969063432) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 119860459299010) (lf 131957436235950) (lf 8855211860285916020764))) (node (node (node (lf 9887652997286160605188) (lf 100067638165556) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7449600047) (lf 1130522264866586662) (lf 7449600047) (lf 7449600047)) (lf 135804653084887) (lf 3260681)) (node (node (lf 117108257235077) (lf 123157516910646) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 7969660049559096819724) (lf 34638307581975) (lf 34638307581975)) (lf 14832738461) (lf 3195211)) (node (node (lf 981886983818403986) (lf 131956831289446) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362592317) (lf 9076870068535266164902) (lf 6715425574329711493144)) (node (node (lf 1324087980348203042) (lf 1130485979237498892) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 114912724082829) (lf 132506789224625) (lf 8855301932278463594524))) (node (node (node (lf 647199) (lf 116560312827956) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 1130517867491098672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 66526426882133) (lf 3277079)) (node (node (lf 10256777044238889312274) (lf 119859250413626) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 8120623157) (lf 7969687075554907602964) (lf 8120623157) (lf 8120623157)) (lf 123710025179345) (lf 3318163)) (node (node (lf 6375596055) (lf 119860995244116) (lf 6375596055) (lf 6375596055)) (lf 15235326147) (lf 7449976907) (lf 9150449835259330035736)) (node (node (lf 15637815463) (lf 1130496974890811412) (lf 15637815463) (lf 15637815463)) (lf 6375989319) (lf 2056403) (lf 7084360466799689891884))))) (node (node (node (node (node (lf 548869) (lf 8264952087519248678956) (lf 548869) (lf 548869)) (node (lf 15637815433) (lf 1130517865612050452) (lf 15637815433) (lf 15637815433)) (lf 12396644407632502292496) (lf 1126035161941164210)) (node (node (lf 1187857) (lf 131953475846196) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 1130512370872401982) (lf 132503030849709) (lf 132503030849709)) (lf 66526963769429) (lf 3293467)) (node (node (lf 118209782145171) (lf 116561118134336) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120705077) (lf 7453367392674450538516) (lf 8120705077) (lf 8120705077)) (lf 15101272273) (lf 3228009)) (node (node (lf 12953297041) (lf 119861129461846) (lf 12953297041) (lf 12953297041)) (lf 1613893) (lf 7449698347) (lf 119856968712216))) (node (node (node (lf 4630585349) (lf 7527136367765052981292) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1130494776270176282) (lf 26941055131685) (lf 26941055131685)) (lf 14698586323) (lf 8121032793)) (node (node (lf 14027202705) (lf 126455917625396) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 1130522267282505802) (lf 3959857203) (lf 3959857203)) (lf 9150593986187843240088) (lf 3457325)) (node (node (lf 10268893333) (lf 9150593972437638709312) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078618) (lf 8560081973902582349860) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 129757942939812) (lf 3252619)) (node (node (lf 3422871587) (lf 136355548954736) (lf 3422871587) (lf 3422871587)) (lf 14362927298) (lf 1941677) (lf 9150620972045170425880))) (node (node (node (lf 1188963496839159812) (lf 119858310889516) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1062946280693858444) (lf 1130514568150859812) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 990910679573217476) (lf 3219847)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 5534689831825006821388) (lf 99517816152213) (lf 99517816152213)) (lf 9224371956933029675162) (lf 3350935)) (node (node (lf 10404224882845128286226) (lf 131955757547606) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11732417495893935505438) (lf 8191327260602071187536) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 131407143526599) (lf 85772107743256)) (node (node (lf 11611185315) (lf 1130500272620437512) (lf 11611185315) (lf 11611185315)) (lf 14631395522) (lf 62129856913457) (lf 8486313007608072929308))) (node (node (node (lf 112711552835717) (lf 8264979113515059462196) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 1130511270018580522) (lf 11745452199) (lf 11745452199)) (lf 118211661586583) (lf 3244301)) (node (node (lf 117110136283269) (lf 105565599039546) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 8560027917512914272268) (lf 105015642742935) (lf 105015642742935)) (lf 123710025195735) (lf 3244369)) (node (node (lf 10537361557) (lf 2031736) (lf 10537361557) (lf 10537361557)) (lf 12953575601) (lf 197920146923622) (lf 8264952076524132401176)) (node (node (lf 12282290339) (lf 1130500272888872972) (lf 12282290339) (lf 12282290339)) (lf 8707854109071898132676) (lf 1085497268139327664) (lf 136349911810076)))) (node (node (node (node (lf 1161964990027153412) (lf 6863008545114027376684) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 127554490237064) (lf 1130493676490096662) (lf 127554490237064) (lf 127554490237064)) (lf 132506252353741) (lf 8121147495)) (node (node (lf 3288473609) (lf 8855355988668131672116) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 1130525565012131902) (lf 12953460909) (lf 12953460909)) (lf 12691792317210438565912) (lf 3227941)) (node (node (lf 117659959230615) (lf 136352327729216) (lf 117659959230615) (lf 117659959230615)) (node (lf 1405189058732671000) (lf 7969903248337021779988) (lf 1405189058732671000) (lf 1405189058732671000)) (lf 1859779) (lf 3441003)) (node (node (lf 15100747921) (lf 136353804124246) (lf 15100747921) (lf 15100747921)) (lf 14295802051) (lf 1630362445313294378) (lf 136349643374616))) (node (node (node (lf 4630814725) (lf 126455380754476) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 1130511268944838682) (lf 26941055082509) (lf 26941055082509)) (lf 14430134467) (lf 16712122584)) (node (node (lf 10134659219) (lf 7822257256844736544822) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1130525566220091472) (lf 12148170915) (lf 12148170915)) (lf 1794139) (lf 3309873)) (node (node (lf 10268876937) (lf 117661435084876) (lf 10268876937) (lf 10268876937)) (node (lf 4094124077) (lf 7969786166841337839658) (lf 4094124077) (lf 4094124077)) (lf 57731273252903) (lf 3473785)) (node (node (lf 12013838499) (lf 138000118751274) (lf 12013838499) (lf 12013838499)) (lf 1663051) (lf 7584211023) (lf 6641602571436743295004))) (node (node (node (lf 145137145610249) (lf 131952938975276) (lf 145137145610249) (lf 145137145610249)) (node (lf 4228259887) (lf 1130496976098770982) (lf 4228259887) (lf 4228259887)) (lf 1761367) (lf 3285391)) (node (node (lf 117108257235091) (lf 112162400469046) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148048020) (lf 6272559594774731063308) (lf 12148048020) (lf 12148048020)) (lf 14832853197) (lf 3195205)) (node (node (lf 102814874558611) (lf 131956025983066) (lf 102814874558611) (lf 102814874558611)) (lf 106115691372719) (lf 135805726941351) (lf 6641602569237720039448)) (node (node (lf 12148056197) (lf 1130517864806744072) (lf 12148056197) (lf 12148056197)) (lf 42336231399437) (lf 13577312605488510992432) (lf 6863008536317934354460))) (node (node (node (lf 918828891648401540) (lf 105565196386356) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452263) (lf 1130522265135022122) (lf 16040452263) (lf 16040452263)) (lf 135804116066455) (lf 3244303)) (node (node (lf 7822230218758660702340) (lf 126456320278586) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161190) (lf 8560054939110678544396) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15034212566) (lf 3490133)) (node (node (lf 10537312397) (lf 119860458373196) (lf 10537312397) (lf 10537312397)) (lf 5033730115) (lf 136905372803303) (lf 7084369463003828371480)) (node (node (lf 127005875298467) (lf 1130517865075179532) (lf 127005875298467) (lf 127005875298467)) (lf 5436465227) (lf 679987) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 7527109346167288709164) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 1130507970141470742) (lf 3959791659) (lf 3959791659)) (lf 123159329734800) (lf 7986798647)) (node (node (lf 1187981) (lf 116560312827956) (lf 1187981) (lf 1187981)) (node (lf 132504104607917) (lf 1130514570298343492) (lf 132504104607917) (lf 132504104607917)) (lf 136904298930391) (lf 3260711)) (node (node (lf 1677910037) (lf 116561118134336) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 8560262109091584475156) (lf 34638710399003) (lf 34638710399003)) (lf 15906660549) (lf 3285391)) (node (node (lf 123155772539024) (lf 9150666044325327929434) (lf 123155772539024) (lf 123155772539024)) (lf 954875284410613892) (lf 892973) (lf 8855392002071987912728))) (node (node (node (lf 13221568645) (lf 8043699245025388494892) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 1130522264061280282) (lf 97318390292621) (lf 97318390292621)) (lf 8043744303020015894674) (lf 2056379)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1130534363252768862) (lf 12282388627) (lf 12282388627)) (lf 50033349713947) (lf 3211577)) (node (node (lf 972861642219094152) (lf 1671244) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575901) (lf 8560262121186212380714) (lf 4362575901) (lf 4362575901)) (lf 65428391780391) (lf 3391869)) (node (node (lf 15235080355) (lf 138003608412254) (lf 15235080355) (lf 15235080355)) (lf 6107521091) (lf 16108085478) (lf 7527046286976412385308))) (node (node (node (lf 1155085) (lf 8043600170231632674868) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1130512369261789222) (lf 7449468971) (lf 7449468971)) (lf 65427317907527) (lf 3178761)) (node (node (lf 99516339658901) (lf 9150566945342316298294) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309015) (lf 7305577262904345001996) (lf 4228309015) (lf 4228309015)) (lf 15101304989) (lf 3260743)) (node (node (lf 102265051635858) (lf 131956428636256) (lf 102265051635858) (lf 102265051635858)) (lf 105565935550638) (lf 9076870068535266394278) (lf 8043555118842196099096)) (node (node (lf 11611185285) (lf 1130534357481406472) (lf 11611185285) (lf 11611185285)) (lf 12249124496039062568972) (lf 132507192074417) (lf 8486340029205837201436))) (node (node (node (lf 385041) (lf 9150449850652492824628) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 1130507971886301232) (lf 62126769446957) (lf 62126769446957)) (lf 9076798001593970114710) (lf 3162391)) (node (node (lf 30238650343447) (lf 112162668904506) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 8560226075896518934540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457315920) (lf 3391835)) (node (node (lf 4228112411) (lf 131955086458956) (lf 4228112411) (lf 4228112411)) (lf 13356277955) (lf 1974505) (lf 7084387477402337886232)) (node (node (lf 11208532105) (lf 1130485979774369812) (lf 11208532105) (lf 11208532105)) (lf 5302214727) (lf 2023635) (lf 131951865233436)))) (node (node (node (node (lf 1089541) (lf 8855274919476792344620) (lf 1089541) (lf 1089541)) (node (lf 102266259734699) (lf 1130522263792844822) (lf 102266259734699) (lf 102266259734699)) (lf 5839167571) (lf 16577781975)) (node (node (lf 11879456905) (lf 117659824472116) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 1130517868967493702) (lf 16174686353) (lf 16174686353)) (lf 136903762026649) (lf 3195179)) (node (node (lf 1677893641) (lf 117660629778496) (lf 1677893641) (lf 1677893641)) (node (lf 32439015923739) (lf 8781623039076013375510) (lf 32439015923739) (lf 32439015923739)) (lf 129757943185604) (lf 3482023)) (node (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (lf 1468229559387742274) (lf 1974509) (lf 8855419023669752184856))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 1130496975964553252) (lf 792728653582860428) (lf 792728653582860428)) (lf 12544308434414017740820) (lf 1941725)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 7969660047360073564168) (lf 1482805) (lf 1482805)) (lf 122610379350219) (lf 3211583)) (node (node (lf 50029725442067) (lf 131955623329876) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 8781623061066245931070) (lf 1564735) (lf 1564735)) (lf 131407277777095) (lf 3506557)) (node (node (lf 1315079680977813508) (lf 1130488177992351752) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 119860459299010) (lf 16040902830) (lf 94568469331996))) (node (node (node (lf 9887797112474236461060) (lf 7084387492795500675124) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879702699) (lf 1130525563401519142) (lf 11879702699) (lf 11879702699)) (lf 122610110881943) (lf 3293449)) (node (node (lf 117110136316053) (lf 8855473083357955145782) (lf 117110136316053) (lf 117110136316053)) (node (lf 65425170161703) (lf 8191020978444014092300) (lf 65425170161703) (lf 65425170161703)) (lf 1826911) (lf 3260747)) (node (node (lf 119859250946194) (lf 136354877866086) (lf 119859250946194) (lf 119859250946194)) (lf 35738356260913) (lf 9076870067985174806694) (lf 7084360455804573614104)) (node (node (lf 1324114368627269666) (lf 1130488178260787212) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 121509793849541) (lf 1085498367919587536) (lf 105563585773596))) (node (node (node (lf 647215) (lf 117659824472116) (lf 647215) (lf 647215)) (node (lf 11216124835161333678124) (lf 1130522265537675312) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 48934106603545) (lf 3293463)) (node (node (lf 10256777044239291973655) (lf 123157785346106) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 4362526745) (lf 7969732111551181389844) (lf 4362526745) (lf 4362526745)) (lf 15101321433) (lf 3408225)) (node (node (lf 6375858207) (lf 9150593983432754987092) (lf 6375858207) (lf 6375858207)) (lf 13624729795) (lf 7449976875) (lf 105563317338136)) (node (node (lf 15637733513) (lf 1130500273425743892) (lf 15637733513) (lf 15637733513)) (lf 7449731143) (lf 2056371) (lf 98967589650476))))) (node (node (node (node (node (lf 286739) (lf 8486313016404165951532) (lf 286739) (lf 286739)) (node (lf 96768164659336) (lf 1130525562193559572) (lf 96768164659336) (lf 96768164659336)) (lf 12396716465226540220432) (lf 991349)) (node (node (lf 1140957193) (lf 136351522422836) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 1130514569895690302) (lf 12953460911) (lf 12953460911)) (lf 53332287332377) (lf 3440925)) (node (node (lf 100065759912082) (lf 117660629778496) (lf 100065759912082) (lf 100065759912082)) (node (lf 8120606745) (lf 7674728321559367811092) (lf 8120606745) (lf 8120606745)) (lf 1013431976714764496) (lf 3309929)) (node (node (lf 15100780689) (lf 9150621006130030886998) (lf 15100780689) (lf 15100780689)) (lf 1459208065340948484) (lf 6644391979) (lf 123155503644696))) (node (node (node (lf 1409392645) (lf 8043645201829859950636) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350187) (lf 1130496975293464602) (lf 33538393350187) (lf 33538393350187)) (lf 14295916739) (lf 13872496543863466164312)) (node (node (lf 1204243) (lf 131953475846196) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 1130525565817438282) (lf 3959873587) (lf 3959873587)) (lf 1117012018962530456) (lf 3178801)) (node (node (lf 84122774184073) (lf 123158187999296) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126002723126591642) (lf 8781623046772594769956) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1892455) (lf 3408249)) (node (node (lf 6644097059) (lf 137998105485324) (lf 6644097059) (lf 6644097059)) (lf 15436669122) (lf 15906480301) (lf 126454038577176))) (node (node (node (lf 1188963496839159812) (lf 123156845821996) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1433647) (lf 1130517866685792292) (lf 1433647) (lf 1433647)) (lf 990910679573217428) (lf 3227907)) (node (node (lf 46732801155093) (lf 131953610063926) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148162724) (lf 5682263784414951669772) (lf 12148162724) (lf 12148162724)) (lf 9224362949183415074970) (lf 3408193)) (node (node (lf 10404368998033204142098) (lf 136353804124246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11732417495893667069982) (lf 8781623070961850581072) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 131407143526567) (lf 8855139800492854706200)) (node (node (lf 12148056227) (lf 1130507969201946632) (lf 12148056227) (lf 12148056227)) (lf 1679437) (lf 62129856716849) (lf 8855247889082935050268))) (node (node (node (lf 112711552966797) (lf 8486340042399976734772) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 1130512369530224682) (lf 12819226795) (lf 12819226795)) (lf 135804653068487) (lf 3293453)) (node (node (lf 6641530511650192507012) (lf 8043645209526441345082) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 8781388846397831544844) (lf 135802505322663) (lf 135802505322663)) (lf 123160269373654) (lf 3342673)) (node (node (lf 10537361549) (lf 8855392030659290234956) (lf 10537361549) (lf 10537361549)) (lf 12953567408) (lf 1621361844068098150) (lf 8855247886883911794712)) (node (node (lf 12282355879) (lf 1130507969470382092) (lf 12282355879) (lf 12282355879)) (lf 8707854109071898132620) (lf 958563) (lf 1277980)))) (node (node (node (node (lf 1204357) (lf 8486322023603420708908) (lf 1204357) (lf 1204357)) (node (lf 127555161342088) (lf 1130494776001740822) (lf 127555161342088) (lf 127555161342088)) (lf 132505178579089) (lf 8121147479)) (node (node (lf 5435957257) (lf 112162266251316) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 1130531062570352702) (lf 11879686289) (lf 11879686289)) (lf 123709622509781) (lf 3162407)) (node (node (lf 117659959222418) (lf 1572928) (lf 117659959222418) (lf 117659959222418)) (node (lf 1405189058732654616) (lf 7969930269934786052116) (lf 1405189058732654616) (lf 1405189058732654616)) (lf 1859747) (lf 3457387)) (node (node (lf 15101075609) (lf 123159932829786) (lf 15101075609) (lf 15101075609)) (lf 14295867589) (lf 1941613) (lf 1245208))) (node (node (node (lf 9463472261) (lf 131952938975276) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 1130512368456482842) (lf 59926672416805) (lf 59926672416805)) (lf 14430134419) (lf 136905708339416)) (node (node (lf 10403094675) (lf 8043618185729653817398) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1130531063778312272) (lf 12148170899) (lf 12148170899)) (lf 52232909905995) (lf 3391797)) (node (node (lf 14563877013) (lf 126457528238156) (lf 14563877013) (lf 14563877013)) (node (lf 4094124061) (lf 8560081977201117233194) (lf 4094124061) (lf 4094124061)) (lf 61029808365639) (lf 3187075)) (node (node (lf 15235063971) (lf 138000521404464) (lf 15235063971) (lf 15235063971)) (lf 50032947060803) (lf 7449927759) (lf 6715389547731715719196))) (node (node (node (lf 10268778629) (lf 136350985551916) (lf 10268778629) (lf 10268778629)) (node (lf 7449485359) (lf 1130500274633703462) (lf 7449485359) (lf 7449485359)) (lf 52232775721031) (lf 3318163)) (node (node (lf 99516339626131) (lf 9150548930943806783542) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 6493920523659648335884) (lf 1499191) (lf 1499191)) (lf 14832853149) (lf 3162439)) (node (node (lf 120407060603027) (lf 136354072559706) (lf 120407060603027) (lf 120407060603027)) (lf 864796144299327662) (lf 131407143297191) (lf 94568200896536)) (node (node (lf 1482917) (lf 1130522262853320712) (lf 1482917) (lf 1482917)) (lf 44535388872717) (lf 13577312604388730732592) (lf 7896026204447548293148))) (node (node (node (lf 918828892453732493) (lf 7527136372163099492404) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040583343) (lf 1130525563669954602) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061571270) (lf 3260687)) (node (node (lf 7822230220957683957892) (lf 131953878499386) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 7969786150348663422988) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14967062742) (lf 3539285)) (node (node (lf 14832345237) (lf 123158993305676) (lf 14832345237) (lf 14832345237)) (lf 5033746499) (lf 16175145191) (lf 7527091320773662916632)) (node (node (lf 127005875364007) (lf 1130522263121756172) (lf 127005875364007) (lf 127005875364007)) (lf 5436465223) (lf 13651122103079349665842) (lf 8265105201110486532124)))) (node (node (node (node (lf 1597587) (lf 8043618180232095678508) (lf 1597587) (lf 1597587)) (node (lf 32438747488291) (lf 1130512368188047382) (lf 32438747488291) (lf 32438747488291)) (lf 131955422757008) (lf 16712130791)) (node (node (lf 11879456909) (lf 8265105214304626065460) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 1130517868833275972) (lf 132503030833297) (lf 132503030833297)) (lf 123709622509721) (lf 3309863)) (node (node (lf 1677910025) (lf 8265105220901695832128) (lf 1677910025) (lf 1677910025)) (node (lf 33539064422427) (lf 8781623037976501747732) (lf 33539064422427) (lf 33539064422427)) (lf 15906709701) (lf 3309935)) (node (node (lf 123158188490904) (lf 131956025983066) (lf 123158188490904) (lf 123158188490904)) (lf 1630279) (lf 7584194637) (lf 9150539907251877609496))) (node (node (node (lf 10000375941) (lf 8855355984270085161004) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1130525562596212762) (lf 95119232770189) (lf 95119232770189)) (lf 1744981) (lf 208914994790460)) (node (node (lf 12013723795) (lf 8043645207327418089526) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1130534363923857512) (lf 12550824099) (lf 12550824099)) (lf 1558297154224275530) (lf 3277113)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 8560226095687728234544) (lf 4094074925) (lf 4094074925)) (lf 61029808136231) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 1130480481410842632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12175256455500821782594) (lf 131957436235950) (lf 7822194192156302082076))) (node (node (node (lf 24740152582149) (lf 8264961099116549947444) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243495) (lf 1130514568285077542) (lf 4228243495) (lf 4228243495)) (lf 52232641372183) (lf 3211529)) (node (node (lf 117108525703317) (lf 119858981978166) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691307031) (lf 7453151215494289850380) (lf 3691307031) (lf 3691307031)) (lf 14832804045) (lf 3293511)) (node (node (lf 119857237680274) (lf 136354475212896) (lf 119857237680274) (lf 119857237680274)) (lf 105015844192430) (lf 8781695141208057757862) (lf 8486276976612030644248)) (node (node (lf 12148056197) (lf 666609718516678668) (lf 12148056197) (lf 12148056197)) (lf 12249124497688531337228) (lf 132507191877809) (lf 8855274910680699322396))) (node (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (node (lf 62125695672337) (lf 1130512369932877872) (lf 62125695672337) (lf 62125695672337)) (lf 1777753) (lf 3211543)) (node (node (lf 10256632915856673923090) (lf 117660227125306) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4362526773) (lf 8781623033578455236620) (lf 4362526773) (lf 4362526773)) (lf 193520556818520) (lf 3473755)) (node (node (lf 6375596059) (lf 136353133035596) (lf 6375596059) (lf 6375596059)) (lf 13624713411) (lf 2040041) (lf 8043618169236979400728)) (node (node (lf 15637733541) (lf 1130488178797658132) (lf 15637733541) (lf 15637733541)) (lf 6375989323) (lf 2023603) (lf 6715425585324827770924)))) (node (node (node (node (lf 872488965) (lf 9150422824656682041388) (lf 872488965) (lf 872488965)) (node (lf 102266125508770) (lf 1130525562327777302) (lf 102266125508770) (lf 102266125508770)) (lf 6107603027) (lf 16577781943)) (node (node (lf 14026940553) (lf 9150566944242804670516) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607889) (lf 1130525565549002822) (lf 132504104607889) (lf 132504104607889)) (lf 136904298930329) (lf 3244331)) (node (node (lf 48929945329673) (lf 8855419045659984740416) (lf 48929945329673) (lf 48929945329673)) (node (lf 11584834534455804051498) (lf 7969759141945038684196) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 129757943185572) (lf 3359091)) (node (node (lf 2617548835) (lf 136354475212896) (lf 2617548835) (lf 2617548835)) (lf 1468229559387799623) (lf 16175177933) (lf 9150566928849641881624))) (node (node (node (lf 13221666949) (lf 8486484153190006341676) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907620) (lf 1130500274499485732) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 12544308436063486509076) (lf 16779149532)) (node (node (lf 7748434236364146507923) (lf 116560447045686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074901) (lf 7969669054559328321544) (lf 4094074901) (lf 4094074901)) (lf 122610245066907) (lf 3244351)) (node (node (lf 50031738724379) (lf 136353669906516) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 8560262135479863541828) (lf 35738356244535) (lf 35738356244535)) (lf 131407277777063) (lf 3539325)) (node (node (lf 11611185315) (lf 1130493675550572552) (lf 11611185315) (lf 11611185315)) (lf 13691871426) (lf 1974385) (lf 6862999529118679597084))) (node (node (node (lf 9887797121270329483268) (lf 102266661453876) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702695) (lf 1130534359494672422) (lf 11879702695) (lf 11879702695)) (lf 119311441649815) (lf 3326217)) (node (node (lf 99516339626117) (lf 126456051843126) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841255) (lf 8559955859918876213260) (lf 105015642841255) (lf 105015642841255)) (lf 53332690034775) (lf 3457357)) (node (node (lf 1286173) (lf 1884262) (lf 1286173) (lf 1286173)) (lf 4362592305) (lf 1908841) (lf 98966247473176)) (node (node (lf 1324114369164140578) (lf 1130493675819008012) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 112713566560397) (lf 1085498367919587504) (lf 117658213859356))) (node (node (node (lf 1216014783430770704) (lf 119858847760436) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11216124826914795126800) (lf 1130525564072607792) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526963769431) (lf 3195163)) (node (node (lf 10256777044239291965458) (lf 8855473085556978401338) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8120705079) (lf 8781397857995132813332) (lf 8120705079) (lf 8120705079)) (lf 15101321425) (lf 3490145)) (node (node (lf 10537345169) (lf 9150621005030519259220) (lf 10537345169) (lf 10537345169)) (lf 14161600707) (lf 7315480619) (lf 112160387203096)) (node (node (lf 11879620745) (lf 1130507970007253012) (lf 11879620745) (lf 11879620745)) (lf 7449862223) (lf 1859795) (lf 7527082324569524437036))))))
set_option maxRecDepth 524288 in
private def p25626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3c17881db183a3026604868e97bb18cc5ee4c0f811a057c0ac8a3b049218cc0c98c1f06b2190434d821902722f765ee8be315622f645f84bd396ee052411b8a7314be068c3e7815f02b228ec01c879d04722a0c1248053022204a45108bd305ae05cc60747cf984a04445bb8c2314763084167814904722a0c11b8a7304921f3c32086750d1e2fbc52f82e514422f4c5fcc17301ed1f3e6128c2116ee052411c8a830f9e2754046823714e6092411186350bfa17c432a86a7183a09ec1ac8bf8984b30841678b77029208e454187cf13aa08dc53982490f3a088c31a8c2506a609ac52f8bef0d1e190460f4c2598421e7460d4c2382ce056260fc08d0caa1a9c13d8359032605b460f4c2196ee052411c8a830f9e2754046823714e60924111863506a20d5c1ac826b14be068c13d86a70d561904324868f0cb2076c16b8a21183a041c0568c1f9412008408e8044983b04440928045004228223e7cb7700721e7431a86330bf617c40fa8a5f183a0d440298129030204cc0c78a21156613ac16b8ab508e211443e74c1d96ee00e40fa879d0bfa17c460282f0982b09ec5cf81da97d71cbc3474b9d8e6219fa5bbc1490cee098431a835302920a3433bc6390c6a090412282670ced1e760a486390c6a02041a98293012a09041228677835608820a4cbf314e620c460c8a83045227cc04a8bf314e630645418831045227cc1128a4b007201a40b68a0902ce28ec33b815f029119de01c8111023a014c4ea414990622fcc5398c19150608a44f98225149600e4034816d141201b4124863301521e740a48a2102e6305407b86770cf21914324867f0cda051c03f83df17b22aac55bcab50f0b0fb45ff41498f3a20c45f98a7318322a0c11489f3044a292c01c806900da0f1c124863302920f7c55584b3156a2d9c5588785089a2adc2348aa0956f0fb41b783990d9e190432a86e3080e17240268ab7040627523c2c63309dd0f7e1e3863317460f7c1ed8aa115322ac41f7836b06da2ad427584ef09e211345bb47778e5e1b3a1b6c3ef02ee01fc334866d0c82192437186d3080a137c1cc4149950608a44f9816d141202a4124863302922aac5d183db15422ac41f7836d156a05dc60e46dd8e6219aa1b6c63309d6060c3c24149950608a44f9816d141202a41e3824906da2ac41f68c1d17d62ad43bb86dd0c9a1a0c10a81488eef18d431983b7042a0dbc3bb8aa103062e7260ec147182f19fc3228c018cd601fa1b6c3c70c662d9c1f18ab515322f640bb836c8f3b3064541883117e629cc3198c01155602445588b67156a305c259879d1441306631a826106ca0d4a3cec6390c662a0c1128277011a292c4ea82030252177c3ce4c0190622fcc53986350c6630641a982611801306660c8c1b869a020a60cc83117e629cc31a863306a20d94600ca83078208a40488c00982f01cc4188bf314e62f4c60a80f70cee191433f82150289305631a82cf05ae0d5c1358a5e86db0db40a383b70d061c5436e4bfd80fe2ff433841598c6a18cc0ac4c138c8219540224c11815a041a607c0f703b6303633d87150d29302e07b80450cea3026397865497e718d45f94c07805e3016094805298070f6c1e04c0195620f6c4f94bd3814e02ac5e94bff96ce2ac25fec1db17f7193c34b4bf986a62fde13582f097eb1a5c03f864f0ce12fa631a863317d12fce133821c97e32d9c55a4bef8346076a5f6cbeb09d62ad25f5c6350c6605ec0bb8a2114762fa605a815c97cf01a45f2c18100a52f8e13d8be180fe1a9c5efc72f0cd12f76319809104f61a9c320866900fe0fb41f78bd697b700dc0344bd98c660fec1fb8bd795422e8c5554bd58c6a02041ab471b8b9a194e329871a97a72f3451d4bd188020f925e7c1cf058d2f3631a863302b92f2e2fe85f105e12f2631a826f06a506d626b8444836706cc0da8604978f040c1784161827e0582357c7370d5d2f1615482c89787186c3164bc1835a006a24cc619093218b25dfc0d5177b0aac1644bbb8846124c26c80d7088d1bce266863e8d0f1a1c375c72b0dd518a630b862a8adb1d04379429f8ada18a2145c29f0516020a5dcc5f916b52ede132821a976b135c2d1838f07c92ece28e863d08892ec6007801707292ebe1928327175b06ac5d5c26704352ea62348461017d2e9e2688194974b0df41de4ba386fa0f125d0c27f173f1a3c39786a6864f18d41934b9d88d2139a35dc72f0d752e6e1d3861d07492e6604d812d00a52e5e36a8b958e2a19ea5c9c3a70a8314e42a08604835f0aac16341ad835a06bc3024b8381462e0a5c8c09b0252064a5c7c5dd0bca2e3613180829717185c3174b8987da10225c3c01706f20dec07782c50c092e1604d8b838266014a5c0c4ad16ce2db25bfc12f09552df605680e896f7134c1f54b7989fe10625bbc399080a2dd63678b738e5e1b8a5b8c2630b752dbe281863e96db272c25989d096d7073c2924b6386ee2d8a5b4c375074d2d9e27f84ea96cb027c0294b6387b20ef25b0c42d085e180c5afc2c716bb075c0e3801a96b7136c31f4b598762164c5abc4b70c6e1bcc5aac7410e652d4e134821c96a30ec425d4b4f8a9e2d2a5a6c0bd02ad0c7e213842900350a9e153833f06520c7a5a5c1b104ca07c25a4c4df084212da1e8c59707a1230646088c388fe230a313c6070c4d) (q (ReplayFast.packedGroup 6 0x524326824f04ee26445268a6713860ff40468c2b18ce278a635c6690e5e1982615c277185531760e5823e932318d4133821d18ba19da13bc63504ee099c10e82210cee00443f8c093180909de14085f10bf215745f481490c9a093c31c8a4d144e299c1fe8c6b013e31bc13b87f10bbe080c11f8a3d033e077434786410d4e20fc4f18089045a09fa41fc02f00d109de12786390c6617145388203047e28f40cf81dd0d26192433688ff0fe604e409f807f04ee20fa47fc63512011fc631a8633132223fc09f87f098df3014636c63b005e00c40b84c6b82920a042f885f90aba193431c85e114d631a62e3895a98cf007c618804903ba195400586410d9e0e6a632c3f907fa2a6a328c6d900fe19443394c318d1e1a5c320864f0caa1b5c6184c2b850231742f885f90aba2fa40a4864d049e293453389c307fa02346158c0314d20dbc1cd86cf0dae190432786550d2e0124631c00303b931863248c5f8cda01fa615c6390bc230aa62ec63504ce087411b8206985730ac12786350c66289c5338a6b13860ff42e3899111fe0504628c07f0cd219b432086490caa1b4c618cc310091310e39286d2983f29c43128a6c901f1a5c37d86d68eaf068c0ee464d850205243ab880f010a19346038c1e984b0dbc1d04c1f98a229844e2808f14f6310c601c6331805193640780730eae05241408a4f04b2284c6288a610346307c4e28c2305ae28a40ed80ab0d2a193433d811701ed307e1408a4f02921d5c6288a610346284c407808500e6096401782d71846076c51486950156193433d80f70222014a557c36f08ae0e82407c7570502293c0a48c5114c2203c5578c24901f068c12c8633183e203a62cc63318b9307e5f48a2918b2096431986930d2e1924327866d0dae01fc0bb8a7f16ce307c53d4c518c6a17f42f88267043a08dc1ab8221002202541788c05040d30a600a8220984b284c62c825900fe19b4324869305ae18d40ed8bef033a29845e5c26704412abe6118c248eaf052462c8281149e096431a86330cee2fcc5308bcb06a21d5c628807f155e068c12c863317d2317c5148a7702ee14dc53f81dd16ce30a453d4c5f8c662fa4514817714fe317623484ee98a3068c12c86330cda1924349880f83ba14dc6288a768eaf2f2c5ea863506a219dc5f98a6113ca0a0452781490be2022c0438a7b138a31743ab8203006618ac5408b830a5629f431289a28eaf27942fe82c7147e08ac62f8a770a6e203c40382d705f2284c094875698bf18cc6284c5d8c7618e431985f90be215542ae856f1746106420b818f07d2316e01a805297970a045e5814898a32e8c621c58514f12f2e6218a7b149e19dc5f98a610346096416781db0d26192433685fd0be22f2c62882f098b318cc1fc83fd18ab29e45d18a7698a327943198b67014629fc1ff807f010e271460d8be90c762e445cc8170979718cc5e58be9145205dc5b38a7e9887293c33b8bf314c2068c12c82cf03b61a4c324866d13ca022c1f9807f17962fa4514817714fe30a634b864f0dae307e1f9863309de11342348a77148f14dc1cf4281829218d4319826b185219dc628828106a60d5c1728a47155f284c612817b02b2313c53f4a4786b2095460f822918ae18e42f0884d0b8e171450d8aaf02e607dc5198a4702b2057c6214c1f8c7218cc4ed817302f627744f8815902ca2d9c0c089d90bc227b408a85c70f510a060a48c5104aa30a433b826b0c6a18cc1a9835706b20b3c1728c1f18aa276c140822513be07d44db8c4707e60ffc4f68b6713e10a0612a828113da315e051808298ab0d643198c2f07e60ffc04180a3032213ac5564c1f84aa18e431989e51426307c5b385e114f60fcc62a89c503ea07f451f8a810456170c4264c1f9426095453f83ff18aa27140fa8c1f147e2f340ac8165014e30744fe4c55803e021c629c11717d9307e0fa8c1f173300c45cc4c2f845202246174c51985219dc5f9814914c2278c6288089049e09ac31a8c4d06a60d5c1ac82cf05ca28446178c47045a270c0fa8a3c98a330a433b8bf304d618d4319835306ae0b945088c2102f605645378c4f831213aa626c63307e60ffc5358b6714dd312e05380ab179a289a624ca2f174628c2623c08d022e01fc334866d0c82192432a8679188b011400080f6850302441f98280988702240148c4180b609ec61fc6630d531cc43544c37986e01fa61ec7250cf130ee33c8c398e4a19b261bc66f172a03da140c07f0b8e19c41408c358c9e1ab2619cc33146e05ec5054c3382e605dc50f4c31800a0e6a617c24f17c530b62c28a189857024404689cc985309ac613c0950105309651481731425308651381731421307e5148a3f142627f40558c1c97b705b45ed4c1d8582045418580f7181e1aca60ac1150ed5303e397867497db01145efc07f17be19523e7c45701fd1a0e38a86828f3b0b3c1ac8c14829305243ce8a8304c218d414683528f3b1f3c3ce81490c7209cc11f8bd384ce020a5bbc24b0c6a01fc5f1866d06b219241a88693059e076a3e7cb77029208e4541823714e6092411186350f9e057c0ac8a3b17a609ac1ab835305ca0d6451081f502e627540468bdc97a72ddc0a4823915062f4c4ea808d046e29cc52f81a30f9e09243ce82230c6a18cc6078c1d06a20d640c78bed17b9307652f85fd0be2) (ReplayFast.packedGroup 6 0x8ca65dc6d3073132e622e8108996f0c6c53946d98d8a1b6211ac635046a0872342c6fb0d0931ae635807e996b098c2ee42338c6a08cc10f4cb3810e016c0238cb18cb21992657c0ab01ed32b618d82188973108426f84b8995718d413083529953047c08c89f4994f18e431a82450486329612e8220994718d464f4c2b8bfa17c417646678df6199a11cc097047230aa650cc191451327e0d882650441327631b87270e6e1cd2395c5d70b711bd639b86f48e531cac3944c9b8ce201fa64cca2b17d22852374c7370dd1325e1e28a86992b15bc2f24c938e4a32463498bee991f2a1c1fc8a90991b18d410f80151799322e0ce821e991300940244c8783f6147a642c22b045229040ff8a74990318cc31a8c80990718cc31a801f0042279c4ff8c81815e05ac0ad4c7f84de09840154bdb812a2f6a399c7330c6d31f613785d30b7131ee513858514612db65b689bc989b18cc31c8b670bca16e24efc2730c6a00ac137835713be09cc015826f0bfa17c41788c1d0b7a14f41078209013630be0948c218066014a60ec5f90be216f42dc856f0ab1277e139802b04de18d41ab81eb0b791f3e0bd87ce8c9b0fec1fb864c8d371cbc34d46778cee277c4f14be789f611ca5f2c63314d22e8c5334bd584ce18d410e8221044606745bb4aa98c660f041ed83c7003e01724f5c1a30a6e078a46ec07f18722fba468c7250d251fc608980f68fa3023404489b68cef08b41148a3c8cb31c9432c464d94ae2e8c52a464180fe30ec07f45af8c6619da015c281029219340158c1d0b5e190452b4677889a115c2778a5c8c8318cc5d18a5507fa283c33b824f0c6a17f42f882f106a20edc1ac82670fe2293461789e100fe300c3348a590c82171c35382828b5f00ac0a4864d049e0a0431a86330bfa17e42f882f106a22f541db82670b5e2e8c1e2855d0026005c1b48bcd0fa2285c50883fd0a6e1d5c327c6970c9e1b5c1cd48b1812201fa3e8c63317460d64127863505ae23745338c21144e313429b8c4711a222c44e1813f17ca1f4246ec24f17de1a3c32086a71552024404483db0a6e237a2d7c28100560edc13386350be217f4178835106b22f5460e81490c9a093c31c8a190b5e0b5c0d181db0d1e190435388dd1552023404489cb13d6080c11f8be69553093c31a827b042a22ca46ec6390bf217c42ef855511ba2aa24f4c505033516be2d78a6887b718cc5d183c113d20f6c54e4c79833e077260ec14900560a041db8267183a31d62c28a10983b0a0401583b704ce18d42f885fd05e20d440a48c1d02f631d42c28c2098eb18cc0ac818909d6313e2c28a6e983b0a0401583b704ce17c42fe82f1189e05241fc864d049e0b5c6238c75183a312e2c289c2983b0edc13386350be217f4178835106b2080c5cc85851839277e11289de983b312c51e8c1d13f52f9e0178be698eb18e42fc85f10bbe15542c28a7111bb171429588dc989f052401582810b5e16145264991804201123f8c63302e605ec5128a5d189e05622d7c267076f18d42fe85f105e20d5a015c2810c6a1fc4015427794ae14dc54d402b84ee2fa40a4864d049e0a0431c8633076e26445aa85af14ae2e8c52a83fd0cee16ac63385e118062d8c4f083c114a608a401583c704fe30fe61f805e98cf18d43198997120608540a08be197c209fa33bc0910112192652c8c0313c116be0a4828117d209dc4c88b55076e193412786350c6614ac2d78ba318b2319c5548aa7044a0ffc0bb8a450406272c046807f0cd219b432086490d4e1a4c63a8bee8b5f052429b81a3153631e40a485370c9a18d431985af0b5631f4601867713d22114410808918f531f632686390c6a18cc2f08a9d132e240c0488c7b82822dda63cc1490a6e193431c8635045227a460185e1153a171c63bc2151205301e1678bee96ab18cc5128a310a6e2e8c5174991876e16140a4471f8bde18dc5aa871e8e732a7462c8aac8db727a462c89f08c8b1ce431b43b797d209dc0a4864d049e0a0431a8633149a289c29b8a67174631646038a6914de0fe40bb84b300fe19a4335866d0c82191432486a70cfe1b6c3498991076e076c63ac2cf06a20d642d58282876f088c319853714ce2e8c53483f90c72001c005819f028e0edc51e815f0b5601644cb89e30bc20264615c03900d126461fc824f00fe19a432086a70b5609fa13bcbe90292193412782810c6609dc5d18c59185626445268a6f144e29a41ff8c0718b229bc31a817718ea01fc5f1866d06b219241a88693059e0782603c085011a02244e18c0713c531d662c8a6f096605dc5f4822318ea01fc042808d0112270c4f18c6f107d31d6111866b0cda1914324867f0db61a4c0f081dd059e001c0058bd5028e0edc0af83c700b201bc4f149918c6a1fc6133821d132219dc01787f0985709dc0a4864d050230ac2c28c6698e71cc434e4c6798b218cc5d18be91462295c553817703460ffc5bb8085011a02244e58c0713d530e661c8692985716141148225044631643198ba317d2093c4f58a3114ae2914553875700720ffc0bb86910d261914324867f0cda01fc0488215154618cc5d18be9146202640348c5902be2a9c0bb814501522f6c5014277850217e42f8855d04ee319c6154c718aea177a633c21511fd30ae31c82770426317414085f10bf2157442442778502))) (q (ReplayFast.packedGroup 6 0x19b4392869317ea07842d881a705ba170438f458398ae050c25984b117b205dc551808f0b06091c03f866f0e2a1b046918a6919c2348663f8a8699c312cc5518aab0c7218d418d8d2104be3382690c4b31a422aaa691cbd902ee2a8c047824700fe19c437d8717155626cc31c863504ce328c12e8a8714ae178453c85c7120616c45f08319062a14d429885950e3d160e2598aa3011e050c55584b117b205dc6918a6904aa01fc335866d0cde1cc439287150d3a1a4c36085831a522a1c695cc19050134a65518aab0c7218d418d8083014233862f08a790b8e240a2c1c2550c6a295c2c18a87180f301c1ab458394ae068c12a89b302ee0c6c10c834506921654199858319c1348e31a8ca30442295c00c819d04b22fd429383a704ed348618d817704aa0d242598d1b85a6295a675c6650b71336604683f518a132561f6836f073531ae60c8a7e8287050c3564c6187f631846354c7d811a021c4f24c6b8da60e6a5bbc4b302ee34445f28087003e0fec68148f1811a0fec2968c508d5b18d447846658c6619922ebc6390c6a08741108083035634a210bc399008e11340888108828705040a185d70d5a09bc10b8a8c8d5b287c31a8217151a0d5c1a982cf06b2336460c8ca314fe29bc04681170492311437d86ad11bb16e4323c5bf0505175e09f81411a36191c20085d7048e098c137826919e2298c6758a75010e007c1148c6b00b5175e32386330b72175c332cd2d0781175e32385bd0a4e16e42eb8d1b0966050c0a08a8714f202341db8ca3199629a454d824907f63142323cd1b0c7618cc31c864707820f141e3836906ee0fac02a8665048e09bc678836d1a0d199631c86470c660f0431d83c506ee0fac2dc85bd0106025c64a46479a3612cc0a181410c6a342c5438aa304de0d5c1f882cf076e30646518a7914d209246234143828218d40a18217151a09bc1ab8353059e0b941ac8a5d0cca16e42de85bf0bae149c3238a7e8ccb09bc31a8357059e0d4c31d86330c722ab404788dd0cca2a9a46ecaad07da2ddc46e8a6e96ef2ab41f68635043a2f541468a7e842f18e431a831b14de328c134821d1a4e088452e8aa7033a06ac12b82171a562ab210bc08f07da34820a1c6330c6a12cc68d81431a0e09bc1ab8353059e0b941ac821718fa16e42de8ba30b7e175c2938a5714f2191e046824b19b5085e68d81431a0e09bc25981410c7618cc31c82170c8e199669183c08c8f2a8c1f88d30842f050c68d84b302822ddc68283f11a4e2a8a0a1cd1b0966050c09f81410c660e5c1fd8d2f1a66100463e8cf1150e021c00f83c1078a0f1c1b4805d0cca198c39287310c8e19ac006821700fd31f62fc85f10c6a09bc63e83570b7a0b942ac4d33828212cc68d839707f634bc31d86330c7234c41e083c5078e0da41bb83eb00aa34cc123826f06da33c2699c639028212cc1fd8d310c660f0431d8d23878a0ddc6914d318c6a2a1c551826f011e0d5c16782e514ae237612888dc9a5f18cc5bb8d1d14d2298c1e0826f0b7234b6207808296ef18ec319863916ee0f0469383c514c60ddc1378d23984e0faa5bbc63514d22a1c5518267194608741a9808f0442295c111819d16ee0a3453c4d1b8966050431c86350636346c6828ca304d20874110819d0356349c6918d2b8b72020c2eb8d2981320912693c63504d2088400c8d258c660f12691caa314ae023c1f882571a4316f468fc52717e9346e18d84b3027e0504319839707f6346c20080a31a3a29a468883c1010e007c04183c700ba091c6354d1b87f612cc31d86330c7234641e083c5078e00641b4837707d6346c04a836d010609a45354d198c6a29a45518ca304d2023c68c4d1d8bf217c465182690b7216f42e9855886db023c1b64d1b8c6a091c12680830442025c5304d198442295c0d58257148a340603f80231a01345e2dc8ccb14ee175c54e4d15956a115c5104d1393e6300c5584cf1951a2a244f384b319e1344653789e314d612cc6018a689a1f29842eb8a6a9a1b19cc03f4d0b943e12cc50c4d099a12094c12a8a8519962a42684cca314c6299c6658cc897af18cc5eb4d078c662a145468ba309662a1a682cbe5096629ba681c07f1a0319a43978655009133fe1e383c099fb0f1c2024cfb822603e222ac4550e3d31ee63d8a3a9993094c6644cf98cd21cbc32a8c8899ef0c6c00483b5029531966328aa107ea2aaa67ac22514c533ce334807e99e3300c5434cef999a09345314ced83462fd2624c63307ee0fec6244a81950214f453b4ceb8c660fdc1fd8a8717462a12674cce904b2096c5284ce994be095c5484ce7844206740ee4ce58a6e1d5a671c5370735338616e82d90e3d2fd65fa81dc99bf1bec34b81dc99bb045c6054cdb83c22e7c14147218e6e1c842f74cd9876e2a32333c05b0cce1a5a662c6330c6a331419f88fa99af18cc4914cd586360d0a669c6590d552f7e5ef804c99a3008c0224ccf8a4e16f2666c253049229d2665c54f0b79320600f802113c232044fc464d8c661932664c25b14e5331e16a8a869817311437d869703b6001c0018c0a988b197433e8c4497b30ffc5ec4c3998720782662c63311ad330e38a86c09827304c3344cc194ea0b6c5094cbf8c6a09841ab46dd801a01fc36e86428d4719c410c86fb0d4532f613185bc996f32dc51d42338356) (q (ReplayFast.packedGroup 6 0x14c61cb83f507de29a468e8aa28963093412b8a4e87870d140ba807f0cda1c94369869306e60fac53383c304d2333a1f5c63309de11340ba8c5907be29341178a1087bf18e413485b90b7a14f42eb85e4878718d452a8a6704d2339a1b9c63309de11341b983af86de0e621b9c39714d2347468c434584c60c660508082845f02ac0a1c2db0c8101860a18061045e12c418a8a8c862f18e431a84010b8e178448142dd82220432117c14300c22ad4319822f17462a7c1fe8a6f1946297412c853706320b745468175062d0c660308a6f011a348412e8a7e862f18cc5d18c51153d08be0a18061156a2a9c117808d010e29fc4f88c4f046b097411a422f80c22a9c1178a8d02860c5660c802a85bb18d4651826717e62974110835706a6088c12c819d059e0d640ed868f0e5e1a9c13d8c6a845f050c0308ab5045e328c627422f8286018455a8c4f00c229740a18ab507f205d412d807f0cde1c5436084b5136a0c5c53f822f0b820c541a4834505ba0b641ae85810e3d0c562e0817504b60c6418a81a70a6a14c438f422f84b601fc33687250d2619a439786a7136a18d41418be106ba088c10f819d03562fd40ed8a490a6a14c416c822f0e3d0c5e33587310c8619a4397866100c218d412e8235043a08844f88223033a007c525805b075e04f400640618286018418b84b106e6021c0478d2b19e10dce03081430b060c5c258814904aa2f640bb863300fe19a4336872f0e4a198437186d307be0a0453a8d0707860dcc67843df82862f640308583062e12c41f58148878718cc1e1863307bd0fae12f836d02ee09541f5853398322a221f5c63317460fac03f86690e5e1b8c33687250da618cc62883c38b56102c20384df078e0e641b483c289630c6c35643df87360e7c1b484df19fa0f0a1b9c22919fe292a18bc0610b06050c18b83df06e60234043808f19e2098429943738286160c030831707be052431983c506ee0da41238ba317b205dc03f86690cda1cbc39286550da612c4130837318c214dc6448a528963050c0a48d0719c629421efc633048e17c45d185f90aba084c5ec81770c6a0cf418d827107be01fc043808f07b6344c48085370c910f7e12385f10bf215740bb863507be24042d5828912050f7e33787150d82338452f43178b060f7c18b808d010e023c6788c190a650c5e030814307be052412a86330b062e8c5ec817700fe19b43928693062e0dcc2588c570bdd12c65ec81770292095403f866d0e4a1a4c6728639080217840a48255149e171c633437380562a1218bc14317b201841ef81490be218cc2c18ba30bf2157431a831712020fac18ec5370cc90c5e0bb825500fe12c418e83170cca0dcc1f54665983229421b9c6710df61c5c33687250d261b4c12a8635034614dc1b981e313620b3c1ab45ef84aa18d452c8a89034614dc1ab82cf03c50fae60c8a8487bf050c2c1806102ee0c6c1ef86350be218cc5d185f90aba24042d589030c7219942f086350be218cc5d185f90aba24042d589030c7618e41e083c5010619941bb809707d50f7e1ef8087011e344a1efca5f04a62f6403f866f0e2a1b04670436d814a020a030c14300c20db46518d2b14c50db60a1806102922f640bb836d07be091c133825d1a0e294453a8537011a31421efc36d0b0618cc31a8a9482930524548436d828629cc52682591a0a160c31983c1078a0f1c1b4836d16ed01862c1814317b205dc31983df048e0f041e283c706d20ddc0308ca304be29945308025011a01fc33484558e5e1b2c1c340618b0618cc1ef83c50032091c31a845504ba087c030808d011e14ce63e8c0314f5018611181430be218cc2c18ba30bf215741e28377002e0f042588bd902ee18d42fd807f0cd219bc39787150caa1b0429785330802300c030834912020b3c2d58903081a23f426f88f708ea11bc095810680c301fc334872f0cc218cc1e083c7027e0c6418a8061155227844d389e50a6e069a299c63b0c7218d41f585e100ce1fd409f89010b56240a297cc89153111562c1863307be0f141b483c1078e091c0a18d0514e60db422a80871a210f7e2c1814317b205dc3198d2107be328c6828cc900fe14bc5b18cf914c914be25884b30d5a328c5358bd902ee332403f86710df61c5c33687250da619a439786e314e626b418c831506e614bc29985290bde29c4391871d0e1e07ec53085c7080e164c2c6437386e616c2690c08501050f7e0a1833d19d218cc2c18bd902ee18d403f86690e5e19841ef8455152b088400c83c49497007c02f47f58fea16ac3f9445582862f640bb833d19d201fc33886fb0e2e19b439286d30be218cc2c18ba30bf2157425886351a0a26b45268537120216c418c831506e716441cd839f06e611521efc6330c6a29cc10e8221044600640d583c314960f1c1ef802300be27ca2c1c4b30b0634842598a9514d2160c123814317b205dc18d8d2304be29e4046807f0cde1c54360835f068934a627884e09a4712cc54a8a690636295c169833d0bfa17c431a82ed11652a562c18247028612cc5ec817704ce328c12e8a8714ae29e4046807f0cde1c543608a9519c30b4c1a44a9582862f640bb8583048e12cc12e8a79011a01fc334872f0caa328c52b8aab04ce2a1c4d984b106320c540d3852704ee2da46448a94834f01fc33886fb0e2e) (ReplayFast.packedGroup 6 0x1b5c39786fb0dc61a5c20581dd0b7e149c2da431d80c204f4297831d0c6601842758373027a14c460c8a868a63018431984ef089a13ac27883ef0a6114ce1f785b90b7a16fc29385ee863b04f4030831d0a5f18cc5b38532863b04f41cb81a502920c74030863309de113427584f1027a0e5c0d281490afa0eec1fe85f10bf2157429788fe8bdf0e7c5ba840a87770ff41cb86330cd219b439787250dc61b4c2028399073e0f1c1b483bb04ed15f609e8397034a05241fe863300c213ac27884ef089a14c61b783990d9e1cbc37183b1080914be0a0807f04b219921edc66d0e4a1b4c334872f0dc618cc1b78c95073214dc2268a4f09d2171c29743c391fe14dc18b8a4e846b093c12c8a4e827b0184319813d011a021c047835d046a14c41ed8b6715460d141e1453180c204f4043808f0afa02341ae8235063602142fc85f10c6a0e5c2e081a50a62344c2ae8c0314b214dc47645c184be020a2bec63316ce27b2298c3970c6606945b38aa307871614558435d8c662d9c53d42358c662d9c4f6823514d506962fc85f1078504f61ae813d03490e1e31c840107e62f5c0d3c26d0af9069631983c506ee2e8c549836907820f1c01280490cae1cc43668386827b04f4319806106ba13ac0d2863907fa0fbc0d3853104da0dcc675857d8b8216e2298c633078a0ddc5b3825314b22a5c01280490caa1cbc3478530834f18cc5ff8060827b18cc030835d09d613c4277844d078a0ddc1b483c1078e2e8c0d2825302ea01fc334866d0e5e1c9433086e30da619e41cc8a93004a04f40d3837314ee10141ed822900bd0dce31983c506ee0f0431c825f06da020c04b8b7a827b0d743198061078a0ddc5d184eb07820f1c1b484ef089a0694129817500fe19a439786e30cda1c9436983991526009433587310c86198427881a3001a04f42028aa886bb06940ba80610c660dcc277857d0bde2a6c62c845914322a9408c86710d962aac1f9835c8d9709b466546719432094c29a8a568bdf0ecc1b9457d8c660fd41f7835c86e70694129817500c218cc03f866d0e4a19e41b9857d0b0a2a6c62c8a1909de02ac226845901f20464552457d86e60694129817500fe19b439286790cd21cbc37180610c6613bc226857d0ce2069c2f7822f1536316450c46718c6613ac278826d0b7a19c4356c53f189915f631984ef089a2a842be8459015603e408c8ab28ce3097c1398d170b7216fc20545ef8c66018427584f109de11340d2825302ea01fc33687250cf219a439786e30636137431a81a703460ec4117857d1a3e16d42df8b890bde103447a45ef8e72286a2becaa118b22882117c175045d0dce0d2825302ea01fc33687250da619ac398831b00c2137431983730b0a26cc277844d07321a7433f800900160dc40a28219067615f45ab4583800a012225ac27719d90dce31c84b50b060dcc555826d0b72315c2e0c5bd0a7e17922c1c1a504a605d403f866d0e4a1a4c1b98a570a630b4c5f744b5834a094c0ba807f0cd21cbc37180610c6612d412f8373155616e462b84eb0b7e2a8c297c4f1081512d61cb85f90be20dcc55583c384c616e42de85d50ab10dce0d2825302ea01fc33687250da619ac398867f00c233dc29841a582ea01843198635034a0eb45d183c1078a0f1c00c837706e60f0c6938221043e097411184b517ae29dc54983f3004a0f6c61f8670896b0ff41f78a991a2614bc0128cb100bd0f0e31983ad17ca0fbc5b38a6a86e718cc277844d078a0ddc1b4801917460cf431a83731946349c1108ce904ba01fc334866d0e5e1c9432a86d30a5e0e643568a5486e718cc27584f1078a0da41e083c7075a2f9429886cf0da61cbc39286e30cda101403f8a6b048e33ac66441a580c218cc1b981a507e60fe41aecb67154506961b9825b02ea0184319807f0cda1c943698679034a328c534858314ce316450884ef0156113422c80f9023229b20d2c37304b605d403f866d0e4a19e403086330786175c2f781a7034a2a6c62c85c114310696030817504b601fc33687250cf2069c25a81a4834f18cc52a8c59141e13bc055844d08b203e408c8a5a834b096c03f866d0e4a1a4c33c86690e5e1a9c19e86330c6a13bc22686ad18b211643658723043e088c13d827f06ba16ac5fa81e1034a0b6c4d481a68e4719b43928693003206740ee87178a4e0e9a365ccc114fa284c360c11901f91ab633687250d2619a439786a70caa096c31a8a770ce2088c10f8015033a06ac0ed8a43059e0b6c6688a170222041a338c25b0c6609fc2e38b671539192610e82210356309c12245ef84b605d403f866d0e4a1a4c36986690e5e19541cb85ef14ae09dc0ee81e10016000c16782db0742011450c82dd889a0b722f7c07f0cda1c9436985828baf097418c43c384b605d403f866d0e4a1b4c3198a69149a0f0c5338c590b8228421e1c63306de14dc1e183a086e701841b9863315561e145398ca314be0cf467481750c6601fc33687250da6160c5508c591442170627780ab05b61134320458386de14c6319839907871134277437382ea18cc27584f10786328c1368ccb0b72299c29885bf06e61b3c369872f0e4a1b8c336840b00fe093468743c38c6613bc0ba834509620f0c2988c5908b20f7c5268a6d1422160608c853585b6302a298c5311536299c1f68d1d1539)))) (q (q (ReplayFast.packedGroup 6 0x18cc31a89b1146e31245fa807f1a3e19b42da87250b7e1a4c5f08bef044e085430a82d911f612bc38f48f1827a23c4480c901034d23c61cb88f117d22a6c09e8a050c6618d40ae80af096226cc13486431553295c550ca1914062a7e16d811318152a6e03086330be217ec4d88a9789de09dc2754a05984631f2321c36f07ea12c4319863502ba02bc0538be900fe19a4335866d0e5e1cc439286550c8619e43498a05152e16be50789f90b5e33ea54bc6330c6a057405780a717d2068c006802113ea296e16d8bee940b18cc31a815d015e2fa44fd8a53142123c609e80610c6628a4518824d11e2069c13685bd0a4e33645b389b091e30dbc1fa813d00c228a4126808d144a26cc1348a27034623c431984eb09e213bc226806107320dcc5b38a3291e3018451289b304d2289c0d183f5049a02343198635136228dc03f88f117ea19a451c85270e5e16d435386e30b7e174c13f8a33042a101c1d888fa93670e5c60e49ad999a33bc530428f94b6286c5298a04827b01843198635068a04f4515814902ba005c1478585192d0a3e09e89b304ba298a09ec67100c218cc31a813d051e2e8c22ac3c5145e005c0ae428f827a0d1467486330bfa17c431a828f17d2057418c82f5002e029c057825d08aa13bc22689dd152e161452b8a9b1432280c0d182db022626b407d4a9797d229a45088179010d27765108a7314be2a840bc82db03462a744d6c67b0e2a1a5438b81e288ab0974319863502ba02bc0538be900c226c41dd808717ca295c50c8a0303460b6c08988b301ee085433d88110e2a0a1434a88e10b56078a043c6330c6a057405780a717d20fe42c28a4d13f6284408982db01ee19ec38a866f00fe021c61189e2877701844d886330c6a057405780a717d22ad454e8bd90cf61c5433789ad00fd0a3e31a8aa504ba0874119c28f010504f61a280610c6604f4277844d04660eb41e083c5078e005c1b48377179a28b451d8b55004a0ff41d084550d9d08ce319813d09de11342758397068a33a42f885fb04662fa413bc4fd08e508ce1cb8c6500c228ec5128a31154a14dc1b782330742288c36b819f19bd04f61a28ce900c218cc4d8813d075a0f1400b8369179a28ec5aa83fd07361b4c392866d00fe021c52d8c0313b904f62f883450bf20e5c2ae8ce90bfa17ec632813d07762fa418c82f508ea09745488a810b0a09dc5538a9f14312a06319863502ba029c5f480611362288468a8a5f05b619044d6c087152d0eee0308a3307762a9209ec345072e319403089b119d218cc2fe85f10c6a023c4d68be902ba0c6417a80a7015e09745488a8100fe19b439286d30cf204f454e8457185926b6047839718ca018451d8a25146214dc4d64aa580c231ea54fc45713112a462f885f9072e15745498a90953b288450487f114bd2a660bc8a2118ea28623f8c2db0fe12a5e61189f295030e5c2f885f90aba2ad452e8a1f0a6e2a02549ca730a6e2932548ca4d14222a0616d88de94ef098c2dc8a71853a1702536c45719f5299612b8a4c94b70184043808f13da308c5194a538042292e089804494870e644dac7770ca926ce03086330c6a28ac5318c2902b926c60bc817d143e2fa451b49ad8ca232524d4c26f0105269e2fe85f101060a1c17688f692072e74368490184da315a47ecc2b06ce23de6628cd691eb18cc5f848dd8c6a1fd61378357059e0d4c1ac8bef0d1e1cbc35388dc8f0b087c1118be08e7318cc62a472b8446322a391c5c70ce5069e31c81a68d9b29fc22b8a128d5b1b641cc46738c66265a338c25f0631199632a804c8bdf05d40bb8a8c8afb30e403f452f84a22fba1edc2630e550eee052835d84ba020a18ec2d303c50a5e03f86690e5e1954024800317e908d614b8082827b0e5c1cc839f06d20dbc692827715550186030863312a10186030813d046a0214046808f062e0d7418ac261010508d60308235062a0c7413583db050108d61dd8235062a16a40154315862a018409e852e846b0eec2d48235027a18cc542857d1746323a1ddc315046a018409e81490a5e0c742988a5914f6092c1dd45318c662d9a18ec061027a0c5c18ac235027a0c54298814907e617bc1408a75049e0c722f7c31504be306409e8235062a14c40a483f31a120c72298c4010c7218d413686cb0b7216f4542853f06a60a6c2f24315827a14c40a483f3062a15f6674831c8a6701fc61d80f88a63100411a8639068a14c412385b90b7a17942af853d1502092c52a4531827a0d1420082350c660eec542831d17460fb454343bb8c7218d4137835306ae16e42de8359059e16fc2f285270abe14f45408cdb14a90c7611a80610c6613bc09e8a8518b2116450a8a8b02e604645ef423580c204f418e8235077614c414083168a63018413683db8d5a16f21ddc235063a04f403083bb00560c5e3198316877708d41cb83ba878701fc334866d0e5e1c9432a86d30b060e621ddc13d00c218cc60e826f062f2d9c5444235863a18cc03084eb09e213bc226813d07de08d465183bb02920a045318a7504aa171c20586e70d8a19cc03f8141062d0eee1368532846b0fbc18e863300c213ac27884ef089a04f42988149046a0f0c0a0807f07b60eea1e1c5f1072e17e42ae83c28a630fbc299824704de09a45318a5103460dcc1cc836906de349454343738d9e) (q (ReplayFast.packedGroup 6 0x2a94513824914520a2c2dc413d8042044c31a826b06a604f40ac8387830a020a10bc02104d60c6209ec021022618d4135835705ca0b3c651806114622a9450580871452311c1fa86cb145d044e01085fd0be2044c09e8be9140a0bc465f413d811a00840308ca0822700842fe85f10c6a044c1238357027a2fa4178413d80420184512824b1941044e010811318fe2fa41db80208227021c0308a291462289408983f707da28dc2988a3282270184010863500fe2f543368aa5144e1c941378693180d021e60c802180c218cc31a80211456057400b8c9700c2008464c8a2b0c6618d40ae80af13fe044c09e8a051906021c5288ca314c626b42c28149042e2fb40bd8a8d046f2d9c0d3421787ea1b2c542408780c2008464c8a2b0c6618d40ae80af13fe044c0ac815f027a281464189910cae1cc4331808702f62a3418b8c2313ce0f2c02e4087827a008453a8061193228ac319863502ba02bc4ff8113140a264432a872f0cea19a412580a700fe03e41fb844d09de2a32010c13d00c218cc0108ba3010e328c4d68227042e01cc03d89b109de13ac69283c1153611341b483c717d228a45178a3b09fe0e6451986cf16e60b6210bc6331746018431a84550c6618d410b811f046d0b662e38406846f01843198a29141628ec04683fd00fe19b439286d31a4a0da41cc844d08ae13bc51b421780c22fa45148a3b011a0ff403f86690cda1cbc39286550da6349400b836906ee28b40128216844f09b467581a6810f18cc0108ba300c2021c039807b136213bc6928a9b089a0da41bb8be9145a28bc0128a430091021e09e84b10c6600845d183ad00c218d40438739145e29540468be902ba02bc1ef4087827a00843198635010e047e0ae80170789021e258805f075a018451d8a29144a2d541fe808d052d017e3198ba300c2349c692801706ee2f345168a29145e28945138025011a012432a872f0cd21a3c03f875707de149c2968a330b6a174c51c4021844e017c6518aa517d22a64113805f19462a94319863502ba02bc09e8a0517d2332416c80871432280c0108113182601fc1c38bd915462d9c5534087844e017c6518aa50c6618d40ae80af027a28145f48cc9010e01fc1fb83f9156d021e65184af0cd21cbc32a80870b0a294c4fd40878cd21cbc32a8a531411017e16c8227027a018431d86330c7218d4674811f17d205640ae80af00be05e44d88a131442285c50c84ef09d62d9c61184590306178450d83e713b628742e383cb19521e4202fc13d044e0b64674811f0c6618d40ae80af140a2fa4554822719d204f416c811f17d217f42f882f5010e017c1fb83f907da23d4558405f991a18cc31a815d015e029c5028be900fe19a4336872f0e4a195433c8a9d0776017c6408a0f149627e202fc07f0cda1c9434986690e5e1a9c330822304fe2f8c2d58cc517ea07841d88003033e0b6c02f8a0d046e276a1ddca1313fa1fc452740878c6618d40ae80af014e005c5f4808713b9047e0308a3b154a28a45188a2f144a0fe408f817913623164505411f811a018431a807f0cd219b439787250caa1a9c349811f14160b6c2be81db0b5606743c2411f811a018431a83bb002a02b410f822113ee088c040899104fe09ec088811f0b8e0d6451a89e914650eee03083bb19a20114511801d004a06ac00d837514590eee0888107059e076c001804885b3089c09e82d919462a945f48a0515322a9466483bb0c662fa41cb85f10bf62a5a1ddcaa50c6618d40ae80af014e2fa41cb8c65077601fc33687250cf212bc25a85851a2a33ec50444b593f629b453744af98ea28821ddca1914062a9c08984570a650cfe53c8a610b0a2a0a16cc397044e04f467482d917d22a6c09e822719d20b6431985f117d20e5c2fd8a97044e33a409e82d917d22814319863502ba029c057839718ca01fc33687250cf216bc113813d19d20b645f486330c6a057405385fd0be20bd4502839718ca0eec2578c8d04460e5c2f885f90aba2a045f1853711fe0cfc2be44af9982284c366864087770b645f48a05072e31943218a91096a0eea16cc3970be217e42ae8c6500c218cc31c8a3b1452289429b82d913622d9c2f08c6914650b6629b806114520234147c2d30af9089e09e890111e204f403086330c6a089c5f4815902ba28140af80af095e09a4147817913622a6c50989f5142213bc22c8021184628744ed8ca9045232ca147c13d11e2089c5f48a050c6618d40ae80af014e12c42bf84ef089a0b6450789f914ae044c07c86750cf61cbc38a86550cde0a3c03f42d98c6604f4478822717d2281431a815d015e005c25882d9074e0f7a16cc6330afe13bc226813d11e2089c5f48a050c6a057405784af04d2029c258852705b21d5c0d186971a3e1bec32e867d051e286416d80fe851f18cc1f68b67051d15fe09e88f1044e2fa450286330c6a057405784b10afe320450789f914ba044c3268bec8aff04f4478822717d22814319863502ba02bc2578269002e12c416c83df074e2a840d185271a3e1d5c1fb8697143e281c37d82db02263112257c4b10c7216f42dc80830146179429e8a5515360f7e50b8a9f14010b664fd8a9f1421089e25880610c6628a45188a2f144a023411384ef08d211645058a3502f21602113c061145e0f7c51381a30afe161c514808d1356) (ReplayFast.packedGroup 6 0x189446a892105ae0bf450a81290f3d0696469891f05fe26520a3c1a309660fdc12586330bfa17c403f81a517ea2f843368527044608a439285b513ce1a4c2e98bdb17de18ac16482f705fe227a08fca51049600844e386330b7e16d42938bf5011209e44f388b7005e0b5c03081291429017e54685ef0042271c04d824b1512017c335866d0e621c9433f8679023e285405582d7028e03dc0af81110325047e04d811e846f00d45b24231829229d431c85df151e171433941a58c6618d41fb84b317c6239c111821516a6298a09fc83f13cd015e1f686330b7e17242da8a8f0a4e14f42778a85089a309202ac00d004218cc0ba84b100ae06945b38055139629e45558aa307e6024403f866d0e4a19e41b380a9022204a450c8d1b195d02a604d819318da014a02ac057001a18e431981a516ce17842fe85f106ce02a411b805505da0d7c49485c707d6296202ac21306ce18e43198b670c7617f42f88a4f135e0bb447e82d3117a0d6c2bd83b10c6e1cec38e86a5119a0f9c02a82310c6a22cc09f8810846f003402b81a50c662d9c1b380a90bfa17c419f82ed0b0a12bc52640a9896205d431a8a8314be2ac41f6809100fe19ac33687310e4a19fc34e8693015208dc1af8bdd0e56076a054c02113aa026c0ba8a73196e068c10c8223045227cc41f8bdb02be02a450443b78042312a0d2c00d0bfa17c41dd81a514f20bb468d8216834b0eec00685fd0be206941db8a5d096b0bb4257c35f07d70b4c45e43bb801a0d9a10bc35f117904fe47b813f0fa6019c4664057801a18e431a805704d2192202bc00d0bfa17c431a805714f229a418d82ed06ce346c1af88aa80c3026c029405f81220fc403f4057801a18cc0308b67042e0fac1dd84b511fa00bc1f5831b014618cc5b384b102ea12cc02f87310d7a0d7c051863316ce05d466a8c0500ad017e33f869d095e017a25ac63316ce00340108b6d11f90eee18d800d096205d431986390c6a09041dd82290112205c25983b314ba01fc0d186a287d718cc5b381a4842f18cc5b38216845f19bc03f41a5876e29fa030c00d096205d431981a500c229645268a4f07da024418d822f09d60fac2bf822306be2f8a1f5ca4f149a296431d86390c6a09041f389e1079608a440a422f876e2972030c00d034a18cc03084eb045e0fac25a857e8b030fb4458457f805e026c41f818300a514c62f285590b6912d60d1831b0962088c10c869f0e4a0b4c64843eb8c6613bc22684b102ea2984535809107d508be31984ef089a1374258863b0c7218d412083e70a620c6c1178a7b13da08a440b83b1102908be0ba83ed0afe2794048807f045e19b44ed8725096a1b6a2bfc3ed0636026c31a808b079608bc40a82290456284c6178a3e8a6318cc277844d096205d453089e314d602241f5c3ed00fe0fac3368a670e4a12d61b78cba80c312c40ba8061042e0c6c0d183b7155a0fb404d8a7f012201fc33587310cfe1a7410c84af844620fc5ed815f140e02a60548144842f0edc53740618c7618cc31c863504820f9c030831b0776085c53d8aad045212cc40b43bb93e20ede25988fc842f18cc31a83cb102a23cc11484b314fd018631989e314de29ac2598060834b12c40ba8021138227344e189c501220fb418d81a300fe19ac398867f0d3a08641118229044a26dc4df803917b602544dc80690152057c0a2400d8bae0032089c129020d01861e5896c801b00340308c7b02ea2a1c22a8a6280c3044c515817913620184505411382ea05cc2f78a1500c331640d2400d82260d1463d83b7096a17f42f882f50c6a0c6c0068a5714320b6c459400d8bfa17c417a8061042e027400683b585a60eea02bc4b31a160b6c52e400d863618cc31a88af076612cc2578585076a02ac52f8ab5034613bc226822f01fe19ec33c87150e4a192c3508681001a08640a2801d00ae088c0af806913e512d654384558b0a05221ddc2d5141d085e0108216876f0d1463d85fd0be2044c17a8061004218cc4e18a63149a284405582db076e0e5c1dd84ef089a03fc33d87150d2a07fc51e83df833e076a1ddc6331a0a235a1dbc5f90be2299c2ae8a9311bd089e04e80828227044c1a28227013a047c04e8387850e020a140c289010508de1698a5e844f00844e582178b0a275209ecc930d7d047e6378b90822701840108633138629a4526811314e60fe408f8c5909de299c226836f15260e8436b86fb03fe1a5c63c8a3c823f00844e1809d144e29a45318a6f0966269a089c0211386021e04e8b8c80c30184129825114a101865328a6280bf086400381a30296295c2598a5c8043008460c805f00c2085c010405f80c2008402f826b02b218d41c3835280bf0084030863504d60d5c1728ca300be18cc6198aa5183208da030c6330c6a044c08f8113004201843198635010e289c1338a94810f021c0308a29144a0084015805f00e601e446e80208227044c0438021005600845f4826f076d044e043805f00e601e401080610c6a2894514811317e6099c110822306a60d5c0ce879c8227018402f807300f2008431a8aa50fea289a02fc0210226017c09e8217844e0a0209ec21700bf044c3198635023e044c043802100c22894514824b00be00aa089c021022618d41358353194604f41dd815906320a040c289a8877718d4010835300c2))) (q (ReplayFast.packedGroup 6 0x2d6a058c0e901e202c416346a7813a014a352c04107291a8e084801707491a8600780528d3f0dd41d246898d1214ba204c2d708111a7623483a48bb3176431f469786ea0e52349c24b0a5617145d081dc8d1f09bc2dd468d86ea0eaa345c65900911a2634a84c706151a1646886e486ab09bc1aa467f86220d641a7467b8066018233cc37b06f2181233bc089005208b4620467581461052179c61709690bae17585f705e519ce312830c8cdf00fc5c3466d8062014a271c3ff09c519ae1fb8aae8cd313645d346678c6a2eba1e8c40307a10b0e30582c2887f182421f443d8c1210f221dc609087510e6304843889631cdc25846638e4a1c12330c7250d1919363978cf28c971b2435c46498d921ac2321c6c90d1118ee38086fe8c6f1c0437646178e021b822f7c71d0e1d175e38e86de8b5f1d0438545878d8a1c222c0c6c50dcd15fe37d87068af71c5437c45318e2a1bc2263c7150d6d1316398868a89871cfc31b44b58e7a18da258c7350c6d12be39d863688ab0c6c0ba8253068510260558bf887d7027c20c43bb81462de2192c63506490ede31984c4876b18cc26343b38c66130a191c63506450dce1d68026853f185c14f435b86fa0e9219fc0351709008601089d0862f00844e742f58042273213cc0211395090601089c8846f00844e24231804226ea10bc02113a5069e017809300a506962d1863e824b049460841658d521a720a4c017074d051e2828418828313f40ca413f89fa065a09ec6fb0d85047e0468cdc80ff095c0ba813d19a9017e342869680b70b5c605405584ae05d418d8bef06921a4c39286be804f3064006c02700be29e41b385fd0be200345f482ef1432331c10b8a86804f008402a89c70136009c6518a630b0a02a40a44027801a308c02a89e702b205944ff8027026e326402f8a750042271c319863502ba00540af85fd0be22fa4177863914a20b5c02d8a63191a08846538269040605242ef8a8f0b8a238202dc24b01122fbc114866680ab003461185fd0be22fa4177805f06ce18e402d80551946090403f811f03ea19dc16a8810823f003402f80551946016c04d833f015309b4041407f8c72328c1208a1313b628441af80a880ab003409b85fd0be22fa4177805f06ce23dc1d9805b0c6618d40ae80a7001e0564611863b0c7217ec1da84b100aa0f9c1f48b67170608dc4d8862d08e204440c1813f01ee19ec38a866f00fe0504044811f13dd050653f8a7d08a22304467413f8be218b45098a1d023f0d7c460890c80b705640b2815f18462fa40108633138a26ec3e889b7137209340bc8027023e016c33187310cd6160403f89cd07ee2d9c4e8411f8042088c1148c8d138502a6114882880bf008402f8ca303f2272c4e1858501422e344ea405f801a2fa409b80210c6617f42f8863505ea308c0ac815d02ca0054054805f1932271c52889e713fe298c0ff8c850592290465382d7023d017e319863502ba0054054815902ca308c5f485f90c72017c0ff82050a3d047e16087f6815318d4652405580aa23da02fc0210c7618cc31c89c1139626ec4dc89c300be0b6c2c28181022a27543b883db07620f9c3b7405f91ee008431d86391382272c4dd89c305b60ec42c288cd13aa0f6c1f3405587622332006c0210c7200346518055145626f451380a9145207d41b38a23047e0d7c112882880ab003465180210c6617f42f8863900be271c5438a6300aa29d40fe81f50c560d9c520823f058e089408f84b3151a069422a411f9006210c182882680ab008402a405f801a328c2fe85f10c7202a408f831b027e07f40fa862b06ce08fc163814700be069419f81a705de16140a041a78be218ac31a812906be23a442e83070ee906961368c4c828f18d453c81a51489017e2fe82c70636051c02f8635149206961af82251025051e53f805f8966017a0a0c63514420d7c16a88aa827f047c18d80a9001a328c01086330c6a271409f836702820d7c473414180422e040d3413f8042272c1db89d4823f003465180a9135a05d401085fd0be218e44e18a6114d207f40fa862b06ce08fc51e82c706be047c0178bdb13f60b0443a8b85183d047e31989e30cee022441383b317c502a6338800c80bf18cc31a88e711f20c144314057820202fa02ac1f9138d003602a8a25001a28ac51485fd0be20d9c25a4055801a0084319863900aa271c5438a5114ea092c02b805f16ce0c5c2f0811f0b0219b41b387250cf202a40888129142a0b5c657411f829229442fc85f102e6285462c855d150a1c8c29b814111fd017e02b8021138e294431985fd0be22a34259823105da0d9c1018b9914820b1c4ff82c110aa21c416b82fd142a04a43b1405794a229d41258021138e18cc2fc85f10c72017c5b38317023e29041b3805702e6285462c82030a61015e31984eb09e20c5c04883ed0042271c04d85810cd219b439787250dc61b4c02b80a917c210240c18223079604fa08fc63309de113427584f101220fb4125819f023e05cc50a8c59150a0dbc1b98398823f067c04883ed049616045fa86690a4e1cbc2da85bd0d4e16fc1348cf504fd017e53a8a510c6a17bc54684b306ce017c08f8a6304d2347411085bd0a7a06ac104411f8bfa17c417684b307ee294401089c70c66068c08f81470112279c0178b83151618b40d285d3151e) (q (ReplayFast.packedGroup 6 0x26e62b989b891cf18244734a3b902e0d2c51945ed8bda0b0a51cc40d0a0d28de20685dc946b0a741404a3393b627ea518c5f70c5528be2ba85dc8ff716542c987fe866b0cec19a87fa945b0ac41a583249457187c4fd43d580b212d430b83d494530e0c1bb8a278aea1472512c3950a45236617b88d89447183c48e4a218a1615a428f49fd86960d9a31bc637087d23961be83be90db034400d485f8b121bfc50d485b8ed60c0442d432991ca217c194886c91cb0cc419588e489eb1bd427a40ed802e004c076487391fa22923bec307060a1df242bc30512451cbe49583030f551bde14682448bd3215c43945e789b61c722c6c61908dd12ee39785e70bd2163437b84ba8e5f1ccc397856d13f9287e182890e943b12144ac4a1b8ac223f24aac48512a92866285856b0aa5285e17780b502ad17b62f6843a90af0bfc42b47dd86720cc43ee474b8192031c3a54a1588fe24da509c01b05722846217860485270a4c12248118546185227cc6270c1e227223cc479019213e44084a0f8f960cd443b41d5872207542914a0d852a0d9a3aec48508f2251a3adc7690eba0bfc3ad4a0b85fe216a490c485110d011e047804691bb093449048438122210a378c49311b91bb60bd86ec84a7094c378411f8496047a504c09f0cd905861978160896705dc2594a0787fa291a459c0a5116503de1308318811705e407b401f8116007a502c2531959280e05189a889c705f427149eb84aa27aa4f2c4cb13c916262c88588913f09b444f4a018ade0e9a4ffc537097d27f62f584ba93cb05444f249fb85620bb24fcc5710c5127de300855893eb023425f49af86d60e7225fc4bf135d24060d1890093e700f407749f189a2111a309c6130c1e268a090c121157527be2d5895e93db1e342b0878893d327a443683070ef127a618283090ebd279e03e807b03b6303407e4093833e095c0ed402f812600ba4f2c425076d278e302867913c3144c00d49dd8a7a0e9a4edc1b1176d0a3e12b828e93ab130427549d385d20b8c0d986050706006a4e8c1a903e1273e0cf81db037a1314348403b807601a24d3cabd022e2be24bec47d0902120c4be46fd8a6e269a27cc6e90dfa13e24e6c19f136118ee31d84f8939713ec25684e693930f645b187630729271e28e89c58bfe1122153c215054d1d5e128875691bb188446e49c380120e821b9c37304f12706285851e8ab717fc2f984728aaf156c2f98556937f135c395473d8846135c39e48cf82e6233a4dec59f077d12fe0058003097d26ee2ce851c9373186431549b7883a10e24d9c61b0c551dc63b882c68da3142c2ac41df833e1b4436b84c517f615fc0de81df05f61592023c65b0daa0e6400280469363092c5fa405b822e016a4d7cc3103b926b61b583989357067c4d3c25903b91a2e34586e4932b02042de499186ee0ef2490c35f050512ce259814a869305f412d8348815705cc05580fe923f13045d2490184a2078a47fc17901fd226e182889a8def17bc37b48fd8c1a189a47dc4230f0b1884302476f88560ecc3e8847487af0cec1eb45d78a3e1474020878487af166c02c84af0bae0f5a1e8c2af01a60b2a179c2f307a116262d585090b1110f60b18687087901c601d80708e3f127431646158c2a142438f44f78c7613da24ac4950edd23e61d88b4891ef037439848f58c020b1a479c4d1091e1caa25bc3b1096d1bbe20f843a8c93192437748f1895e194c2e5471b8e3612ba474c29b06cd0a16142858a91cf18dc21c48dd8206108c2228b6908e5235627e84ec91a70fe41b785370741233e055853291830efc1e284cd01e122de19081549167176c20b48b187960f24569411995b6046456248af8146025456c48ab8496093c57f489f8a9e07c231dc63b096921ae020801a90c7187c302485d849209ec0b2821890ab0ff4294839a9087171c141483f88b20ea2413c32104ce0d3a11dc23b012e01b20b7c16f0c7d205e1a582b10645204e43583371041204620e847908751fd6268863e8fe3186c38240f188560eda075c0f1001e03aa3e9c42508891f461be83a68f3f169431f479d8b3a17923c8c4af0ca6173a3c2c37707291dd62b986308ee3180429146378c6e12d23b7c6190c591d8e2658425088d1d0621284488e7f074c166473d871e112239dc20904da16f239cc62108e91cde31082ee8e6b0a6c2ef4731839e0b32397c4af0bde16321bcc5ff0a3e1474020837907291cae21184468e4b0e3c29147238c42040c177471d8c6a18fa38ac4c90e1f18cc31f470d8a1a147227ac6fd09e91c2e287801a8e13074c0d746d38a1e1b4a142c5af0e6508d614282348e0f167431f47058ae618aa380cc9d0c4d1bfe394870c8df70a341b346f9807601aa378c31b06911b7e1e083c506ee2dea25fc39b136a01220c3c4610dbe12fc0c384e68ddb115c3358b9701fd1b9e01286e3811a0122017c02f00d51b8605a81128dbf12fc5a646db810216e207bc2d501ed175615085d504191b4e286801a8d9f10ac26484e50765152e31285668a8b095c0ba8bfc870315142a5860486ff0e041bf86048d9b108c22246cb85520b1a0d2c4db03491b2627f819a80bb19545f586bc803f007c1e7804719620172362c65f0b02102a361c2d70a5d1af6169852e8d73195c26281ba8d6f0c6c0ba81448d6309841b646a98b3e) (ReplayFast.packedGroup 6 0x248443d444393d21cbc443444188b61d6a0b5c16b0eba285449f441b82d61d743b9879712fa25e20b5c93912ae11ec4a140e18c22183446f40d78b1a038420d838d0726035c211861909761db206bc0e1071e18d426c841b0e0e104c28a8393071a05ac27488a3114e13d43c880d70c762d14220844316221db400a850f148e042c60a8b1881af136406b849d088e17d438f441b8b1a038420d851589b210940a887590769106e0b580e1071e2934454841b1776136431a863f0a2a295442d441b91461d8420d4791880621e23b2c60709611d86443847f10f9162e28485ab0b150bf63b4885905fa21d2070c16b09b20384212844901c6222237ac5590aa617be0f485b881c303842c6c2ab01c60b22070c0e10bde136446c816b1146163431dc75f090221f22c6c16b09b2038446c86350e0e179c451841b8836229a27ac8a109be227220dc87910fa13d443f40e182d6136420d84231776112407188a910b6295426c8423089203842c644b990ee0ccc405441b89b218ec06b87610c76035c26c879302d618ec06b80e30bce22a437a841b0abe12e23b0c6030f25106e2ff841b0a4204dc33346f58ec21d942418896897322a445184f90e4e1bd4450888f11f2227220dc63b0bfe106c0b580e301ae179c45188a90ec212e427c855f0f5112e625c88a28ec3122c23f87608c77136422584a9030218ea25cc7270dea228425c8b51111518ee26c85e7089217fc301863b0e3a04dc20d844b08ee05ac3c887a98a42074452c47918a320b2c454855f0ad61e423c9c4a908891e4630388730e4e1fec37a84b10f220ccc4378b5110e11e463ff8b5110051dee15b83248ee7122c23f87828edb0adc00d814d064d0ae63c3848312850ade15b82b9003506de28781b688b7116c1ac876d05ee0c0c3b9445b8eda116c45d44f5880613d231dc0d709b205c4193817f002201b227ac3b109e9116e17c877a87730f141f4416b89b205ac21289e502a20ed4276844d17761d6446c8445089211dc22d80d101c212ec193860105621df431d83b90f221eaa1dcc2f300360ee424887a9131d1df62ce8a268eb30e3c394c377077d05ae275816a8c771e8c183899e897718d415b850f0c090afe24e863082d7238415f82f308420e3c0b544218b26165441c42f38b2a164442642bf908e0afc25d89510c1612441c7838509b218d44b2870705e6137c2108b591269124619b883085e70bcc1c7849112d512ee15f84d90c6a179c25d896d133223643838985132e100c2f787a10902182c42283370c7517be26c8a568977182c26c84bb08ee1114225842301ae17bc19b883d09021d622f7c477088a108c20d894909be12045ac87928977136452684bb066e213c426883911b2100c1d884f5107912ee526860b09b212bc2f7877d09761ca41d8885711b2262c2c489f91311215e4d2898d0b122eec4d187ab14761e4617c88e28efb182c25785ef09b212ec39483b10efa236448e883d131609d420185890f2226242af86288efb28ac4d2472992ee23644b544bb89be13da15fc8e109760e3c3948a4d08261df419b884d108a20e420183b11686110c15f8b0a8efb1ca41c7860b0efa25b446d863a8efb182c1c78385143e23344ce82f387620bcc4b1472988fe122c3c78bbb129112ee4b78a4d0bce12ec19b884d108a20e420183b109ea20f45dd83070eb113d626f84f5169112ee4b7860b0c8a1ca425d89971436264c42b8a3b11ad12ee4b7877d119a26741d884bb0f53182c31187a91457100c31d499d92d62eec4c7c3070f25233630587330ada137c25c842116b204dc17d8a2d11991df626c877d0892106c211898f060a24724c7c60b09be0c145ac891092df136423b847f09161114225842301ae1e6a198c331066e20a23bec0d70ef920de2c985950b2220da46dc403129921062c885951081212e2ca85911095176630f81eb0a1615ac2aa416b8b3a136431a8bb507d2176428e85250bfe18040b58666908f211c2ca8337131e182c26c863511b6267c383899d0bce25bc25783b10bde16244fc899a91b7211c2ca8337131e182c526899d0bce25bc25783b10bde16244cd8305124e0bec51588da90db0d2c4fd458d89b217fc287850d10da1122248c393071a136431a84230b1a124439580d114be186400d82b70c09297e28583a6897728b440b8137042612ea46cc4230922111245cc8d905f60c1445c4a5d874a1562526c4d91499238627589e50bce0f023d4c8e1134a262c1808bbb0f51235e17d88d686470ac41914a57893a295a519c34b102e188451945718ae22e2a1e9c40300b20f4a1c1c3830a3928ee30f8a3a8b1b108c2c645e78b46179a52cc1c3063d295e06b844a94ab18d452a458d89221632492c4d90e390c8e51983228a27187c289860491b32364492416b82d61122193c32717560c92505ca0b10ed1db618282fb060e1db252ac2b111f51c06303870094a7143c0e1851e94a3167428585690a39293e3068970949b167438e48538602214a525c61f13c528a62ce8a28948f18d4158861b0c091f062ce8a46866b0cd43d683330f811ec61988339066e1ec2408c8cd102225c2524c41f11cd28ae1a581eb14551dae062876a9473134c51c4a4794520ef2385c5250a3e0e443854a45996a1792521c5750bc9290665e85e4947f0ac451ec61f05e1))))) (q (q (q (ReplayFast.packedGroup 6 0x101a4c2c1cf14620b1a4bec1cf12f7167445e49799142006c06582c892e714441d1855886f716740e78a5316d6147c165837b007e032c00d496f8c0617dc23849698bee0b1a4a8c1eb0c3e15542dc8263069a0d9a4a7c29b18e1248e2b5851e8e770a6c3c985750e76177a490c9f90aee26cc5a582089213092c4fa42d981220b62475c54316d122e61f784531359227604f8082911f099404143af87ea0eba445c09f09f61052327c3fd033e193a21fc0c9087d22061548bce90e715dc4d948478b420a542ef484380d609123eec71d06ad1f4e3ee8a0e808f0fbc02347b1849e210a129c17504a5047e16b811e8e3f167438f43358f620cd20eac5a703a91c962d1872481e3132407847c189961f4a24fc61b093d175613185d48f570b4c049464f8a6e193c37e47878d2a196c63180448d0f00cc5e045f5807e0e522f4c10f06c70abc1644333893627c213ac33304ea0d8a0b0c41f018a10ec34381608bbb29042ee42938b22164c4b9406380c60a4a036c59d0aea01b40e788bc8baf179414e8b8e89ef04141d38472899f187c0f5845b820a0bc20cdc8971199040608082f080db01b40cd882b12c90d462fa85f7017d0cc663f835285fb16741c8871e8337136c2ba859d05361cd45dc863f0bca14741ec8a03001901b62ce857500da072c1488a210a3e17e44b7406d80da248c0cd42bb8a160eca0cdc59d0aea062442d8787111d01b62ce857505760ca44bb8a53099e16742ba82bb12d2294c4bb832906a2142c06b84d900361e84068847700da02d405d833105fa12a40cd88d70e6d0cc65dd83310767187c0f58a5c86631eac30385e90662108427b84f5060a22021a8c59d0aea0aec26c8969124618fc4458920865314341c6851c857716742ba8a5306f2116c5288a210a161a5c0e885d70576253c0c48351001a216a15dcbb1070a035c4b4835105760034423832909da0eca194c87301ae0ca4422889c88b7116c2ce88eb0b3a15d44bc830908b622e43e087878f0e216c0ff837291730a6c4a8445b8b3a15d422d89208bd322e42f4445b8b3a15d414e828912110c26292851f0a1a0e5217ec2fd08b60c224bcc59d0aea074438f8035042229c410649778b3a0e4c38f4951831225424b7c85b124115362a6860492db079c2de46978aea1674510850b03d625ac0e8869692d7187c2ac4969853625460c288e087a30e4c1e844cf899e006a484c4150b7a17721e0c3c1001921c628789088c270ac43ae41698c4205a20ebc61310e1033e0eb80ce920f241423d890681e31394078423793be08da4a7c63510b5250e1c68427089124e630e8a1092131674484492b8c6624aa49ac935165a2bbc1158b22926b24d4112822d15d524d65718229163d24ae44b8784924f08dc4ef800c843b097410e478588561e12491ca29077d248647089950bbd06ae4ca88e0823b06ac10f4115934e047408a8abe923b0ddc00d4915877a14341bb852290330cdc195881890170cb4195880a9213004400c8a2491f3349400648f58c060b22475c63310b5238e13785bc899f133c219814f077e0ed2470c4150bc9033e5ae88a1019d227649f8933113a253a46fc61f112e181246dc37511411dce10a88ea85731dcc15c48d98172181246bc08106a5033e06782c8919b188450848bd91ea147a45dc0cf0035228615682af00350f461c683d0912f0acc44b489d8b26292244bc2b500351e1e42d85df17920032245c7870f02122c49c4787891212143c343d181c60f42447c5f90a3d121e243893e911732ac0064881924e247426f892287a30f4416582ad003521fe310842f056a18123d0c4d9063e006c0688446897712ec18287a090f3259443bca1d128121d608182ea81ab0354166487389761e843b0c3050ec11e864868905090a2422070c0e10c4d1e6e3d084df0f350ece26783b290e318344c4481190222452437c3050ff9218e49f878d08fa251a415c83d121d1d3e41584830e9d214e08384728883189c1828a228613188c220830910a5216e26a863e90b3083c61082088c5b0c14453449f893e18b242bc4d9088d213e30e86050a222782426c3890891211e30e89e285fb116c17e48458eda222241ec305111112e650582fb060a22f2198c3310971204618288948f5722a4495876185ee238a3aec621178d179e1bf83aa8b5f13ac2384589875a2f4228ac3850923073c29040d781ae1d841558bce82d310b430240d78aee05a406b8889177e0c9e31586310c32128a0b4c0d7057a1d843d585e702d2054419341698922035c15e87610bce1eac19386350a2a05a43834515826e182c06b82bd0ec2179c28a85930e6616bc3d5875d0c5216223aec60b0b261ccc2b6875d12a1145606b82bd0ec21eac31485e70a290c9e51883268a2b26cc2108515066e20e228ac96912da182c20f8810864f1454193458992d225ec4c0898307621622401c2750b990c9e33383270eb614823d5c5770ec11ea628585208f27167451047918b3a14923b0c8890ec225943b6c2fb11951d86444876112c901b60b8809500d91d8650f881713b628b40a6834b13f60bac310818102111d7620f8b508eb7004400c83948eb300d4105472f8a16218a38fc57503a2149231dc38b0a45121e243878c8c2316442ca883a8b1b143c0e18522890f121c4ab45158c02143c19344bb9102) (q (ReplayFast.packedGroup 6 0x9ac04d81fd113a26a456f839715b100261ef8acb023613c455c808d19a2195460780fb01fa002403d839889e313c40fe813b15bd13c656c84f107fa2b841368a6a8c9f0d7c1a344f188ee26b45698035075e0e6456b836913910f7e08d824b05ae067c1ef89e70d2a1a645ca86d901f600241cc41718b52193c0b88ac5040a2b3c2788111149a093c1fe853705ae078434a8699172a1b644e180fa89e3026c62d8ad306d613c45b28a5915b113c604d8c5b15a6193c0198ac9149a295c29b86d717f626aa0b8cae10c9e026c0948c5b15a605c456c820316ca2b24007820503fa044c5678acb11560b3c52b880f07bd05c652f8ae107fa193c04d812918b62b4c1b5839918861b942008a730b8e024416c8adb08160f3427884f3032a2b7427589d5097a05c2327c09b0e222b14094864f18b60dac5694a5f840a2b3a526c1fd1595151622687110a8a2b12388c44d0136114c22b8adb15ba04cc19f84fd0282139c25184d90e81151604d81290212278c0868083001e2b1c167826304de09a41368b65159e2b445668acb15b202440d18544805b0dac1f78397005a2b3c2e48a5f0a5a2b2c2a5c26d08fb026c04141df811e0122016c13b15b60cfc569836b07de07fc564802d03be07e4565439782762b6c19f8ad306d60e5a09dc13b15a60dac53f439795c2170c388413b813629fc005813b14ea29f404d83ef073e11342298ac50252278c041834513522b1c1368acf15a205d45658091136104ee53f836f15ae11dc2af83ef072e2b843318529159e18942a5839f089a114c2278ac515ba04a40868109149a04ec0fc80b9088e155c23e454b8b8614a42a54a7f94fe2b8429488550b86152e36b857f0a9529fe04d83ef14ea0e6c53ec52d14f702a45654a7581361b5c5fd8a7494f302442e4840a94eb020c123826904da2b3456581a30a5a0772539c33f15a60dac3318adf14b3193c52c427f844a09fa388c5290e222152538c35b15a916c61018adf0b8a09641fe85370b6214dc1fe8c4311a20e6c00586fc94df198c56f8a6d04062ae2536c09104b227fa535c3ef14cf227456c4a6589822e8a170c0730b0a2b5c1708ba28f971714125819d0006068c56682670436088c13f86ab0cb2012455c809b17a51a4e1258bf517c206740d1822317562b32343c52b0f950b865328401115e0df42e2852b0b5227645e98acd03461d5c349869517d608945ca8655159223941ec8ad30dce2ae41d28c2105c22e6c226842b02222b1434382d7014e03ea532c52b00f62b643318ad506fa2e8c5338ad114ca2f4c56687570d32160416c8a69878e0efa533c17d02ea2b742608ac694cb09cc2af81d90136083a1ddc5270a9e2b2c12583bb18ae020c56c809b1572299c5328ad694cf0fb414b4a658776020c04d8ab90a9e2b2c1ad8469023f047c56243bb8a7a2b7c2a78acb0a4e09bc13485b315a22b343ab88d10d560eec56c85c911b914d656281190a69298e4ec863e94b3296455c4a5f87361c4652f86d68cc7171c127852907de198c2d8c7110b61198e2e385290cc6158a530cacf0b8e024452c8adf14c2160e36b865d0b062152530c52914bf15fc2b14a59849e02444ff8acb0b8e07dc56480230092197461a827f044608944ed8acc8c9f07f41018acb0c9e2b22389cad3067e2b6a270c1a309c21bf456a44e1834609640ee852f0a4e0b3c1d3801702250b86570809f074a0e9c226846908be149c56e8adb07fe0b84568825b02fa16c4389857b09c213c420c8415053e26fc094848685c30e9423289d914b22e4c17080b702252966570809f17a62b341d2846908ca2e6c4ec8adf010609ac565858515ae230405a868713bf277c5644a578a6e0dac1fe83a0940311342348a0115ba10641ff817d1a5111d61f9808f0b8e1b14026427784ee11d2245c29d0bca027c10844878916121a3dbc46108ce06ca3ccc9d104211d363a587988e6f225c39b47438e861d343db80c70f591d3606180c510011d0e3a9874301921d324c4c8b1160d0f364c48b0b079a2b624c4c3cf07922b5a345c08f0d162622077c03f01dd26261e489888f97096414b476b8a0619d23a5c74b0ed61f2a526c3dd097a2642524c41d08f610ea523c41f018a10ea517c5a716b527de2fb86010aa51b761468a2e8c3707ac107413b8c3618ba09cc13902761b7239dc59d0e75240e2fb89f68cd719ac48184b28e17168c3854a3b8b4614724e2c4d7071e2714392477b8036054c3bd41c58a1e071439249b58982139a0a8c15114591fae4da804a87c70f8c37c47c98fd6031c3e442898512079c10747a38b66177a3cdc79b0f4528c622c835a945f072c2d282449453072c2d2851e944f135c1c784448337066c00d4a258b3a28ba4f2c9e519a1288e2118621020611ca0abc4c909aa055a1bbc8f906ee0032510c8f309a2123c50ec03f0889285608181349423168c29240b3815e02cc1db498789b211224bfc2d314211e961348c5688fb261c3d2847d12fd284612b81e093ff0ff44ff4a0f84d20882505c1eb041127ee13785b88e530f6439449f5986a09ea4f2ccd304f521760d0822510b9278e05a810893c30df41d549df8a5626ac34c85870ac5077e29681df0735269e0058bf4929f16744a749238a16248a4cec1a7040d263e056810a81bb0374166498b92e6225c3ae498987da) (ReplayFast.packedGroup 6 0x2b3a003c09b01e62b7c03a800701522b843308ad10b8a0d7c03a81f515921984568824d0136020c44781e7159a1b8411281a1158e09f40b28a0480ff13fc276400780ea19845688ac502f201fc570825b03f2001c56786b305aa0d7c35d8346800f01d43308ad101e62b7c0fc8acf05aa0d7c0038adb023619ca03fc54b00eb026c565807500fe2b6c099809115aa11f45c28c21159a004c00e8ac903460e9c29387570d2213140dd82250c9e2b3a048c07f15b60e5c56e833f15a601d456580f315be026c296836b07f60e6c36b8bfb0eae021e5668269010501fe03a809115b201fc3d28acc80ff2b2c0798adf010e2b54296807501222b6407b8ad30136315c137826315a22b3c0b8813b0eae2b1434c86d9135e1134227810d13c62b741678ac70d920d6403f413b85b614bc34c86d908a626ba048c075013611f4566808300ea2b2c0798adf04de098c5688acf0122172416988dd173e14ba043c0f301ee026c0438c2100a6004c3d483a6810f2b2c03a847d159a05c40438ace81ef11dc03a8acb01e62b7c0308129158a0b5c312825715b204ec56a847d06ea2b341d383a502e215c456788c901ee21d212bc0f315be01843128acb02522b1416b84770c62095c56a852d08a62574464894712061d7212bc07500c204a45628111006a11dc565847d16d21a7c5668527089a05c43ab8361159e15741b64061806a018203ac0f315be2b2c570852b04b2095c1868adb13be07fc56786250ace1c0c5f5897f03ba01d43e58ad0861b2b8412b80f315be2b2c4ef81330cf5095e0798adf159614ac2df85c30b8a2b6456781ff159226ac34c858703b22b6c28283ea83b318942b241718346092c0798adf013604440948ac505ae076c041869504de131c568835f0ce503ce0798ad50d4205c456840f3949a026c1018ac903b21a845688257040a2b3c16987ab06be1a544688b95098e1aac1868ae108fa27745668013044a014c5c2827b02522b6c1b880f315890c361018ac90d422b443d588d10d561a542638b95040a2b3c1af82d303b21ec456c830d158a001c0798ada861b026c1018ac90d422b443d588d10d560814567835f0f622b6434a857b02521a8c0298013140103ce56880f3023605e4175830d01fa114446184ff15b905c60fe8171159500b6016813b0e251afe62b8ad88cc3026c13580828c9f0cfc0ff82050f510c4e3e88ad686070e9c1ba8ad2800f05e4126835f000e2ae40468117188a04f41a3400782f2026c09980530026001c35f8312800f30f40038093889a0e92003c17901fa23fc08881170002001c55c809b18422b2418186bf0cc223440498acb03f22b3c0dd8225111e2b32181c1171572026c0888c21159205e41898acf03f22b2c12b89cf06060d1a189c24d0c9d05c61018ac90f562344355869118e60814567835f04ae067c0b88ae106262b3423ec26908f90c4e0b882031592157c4eb8225043209f413d83130b22024447846a18136245c56a81710d41245e04d8bd3159a26a4570858515ae15ac3e848d98a561a864d48ae082272b1408981290d4101d603a80850eae078456682d317a62b420f1c17905b6317c32088d1000e078a466c5c70122091c135826715962b345378ac90eae2e7c13f48ab848e097c1308acb15a2068c16d86c183c63034055429f95c202041f983fd07fe0fe456c8ad515ba2b5c22c8adb08b223945d189bf09ca106414f88788abb149c2268acb03462b6c56286c115a209bc30e817b15ba22742ff84610ab92276562817b15ba05cc5638527089a068c56d86c115a209bc570861d08e62994445c58515ad1b06123808102f20b6c0f18695172a03f4360811100a62ae23f7c527048e00d40208ab9159204640478cd10caa2fac3f78acd04ca31e456547ef9592149c3f781e9159521ae56282e515a1195e32b809b1571195e0d080850046012432b80a1098a2b3c11281ba901f02dc46c47ef834209440ee467f849208944f2867f04311c4613589d9002a02ec3888605119a18740f847118a8e238a0d8c26b03620c8411046d58eee303c35482cf05ca2b1408b80fc8d532d3c5a58ad50a63149c1cf448d88d22b721bfc37f0c0a15241d3443d80b62b2a1b8cad90122297a1b0c695172a0b5c07e4047808e2b720bfc68f15c1011e08186510eee0444457817f0142062c0c6812b159e2b6c279844f0fde011c48b89ad073214c41b08371087a1232328c111059e04a455c86d50ca22b541fe86a914f62b82328c1030752040c094880f15b22ae403b8111059e194457083f915ae1c4462b81ef1595194629387a50a9e2b3456586511201203e03b807b07de0fb41f883f315aa2b5c56e8ae113c20d141dd8ace8e23040c538840102220b3c45786a88dab040c03b807b115e02841f783ed07e20fcc5678ad515ae2b7457083bb13c11aa603b807d07fa2b840418269159a068c0ed8651981201322ddc67910d515164ec8cd1008a2b2400e81a9004a006c33c8ad289e304440918cb915b50e5e19f8ad3026613f42788ad513b2026c0a085bb15b20fbc1b58b85001e32e40168ac515be05c41028ae1159e26a42a28091072e2b441cc81790ca116ee44586a9083113c641f845913f212a21efc5bb15c10e5e1258a4c80130f7c565811b00121b5436c8b950cbe03ec07e800100e605e40228ad11572))) (q (ReplayFast.packedGroup 6 0x1ec02f8ac50caa303c04980f8814b017c56286b1014a2b442e082db159505fe2df85c702fd0a3e012808f0d16101c56b83c7123d03ee1908acc81e704ec0798acf002e0e94217844d074e017c56280a701f6116456e817b01fe2e5408b81650a4e017c562823313b21e1c565839b0a9e02ec5708ac707fe233a07dc0f3159e059400b83a5085e2e6c02f8471023203ec5ca865b0099094e0b2804c82eb1b8c00181da81f7017c56280a7089a116408c80fa81e7017c56280a7002e0c6412f826104ba2b2c5688acd074a0e9c226852711fe02e660689008123017c04840ab83e20eac167844d015502de34088d114b5017e11980a7002e02d4563825302ea03cc570826304de09a45678ad1159a059418d805f016e2b542288add08fa2b5c25983f7182d02de12980f315c209b4565826f15a209a456686bd04a603cc57080b5158e09bc5688269159a0c6c1318acf02ca05d411980a7002e1a444688b9d0a9a317a02fc25301e62b841368acb04d22b340d18263159e05941378ad1016a2b1c05c80b704662764293838115aa157402f81dc81e7094c0798acf04c2097412f8ad1159a2b2c147869105ba149c169890085bb0a3c348825301e62b3c12f8acb04c22b4412e8acd02922b5416989ea851f02d4563825301e62b3c1308ad104ba2b3418d8175014e005c5ce814b0b0a152a079c28f15aa03cc5658253002e07a41d3428f81e62b2c05a8ac704a609ac5688265159a0c6c0b2817504660ff464d8c3506be059442e810d06e103ce0b2817504a608cc00b80f315ba0ffc16e8ab905d22b5438b816519da2b34133828f15a10ba60b28537139a16c456442dd82ea08cc62f8c4319362fec1748ad50a6e1bf42be800b00060b3c1d082dd17d90ba60ba8233052f0a5c681852702ef009418140f3802e03cc1fe869d15a903ce0b2817504a602e405b8233002e326c5fd80f315a205d400b869d0a5103ce0408267159a068c27086fd157203cc56a417584a6020405a8ac7017202dc119801700e601ec0bb817515ba2b444d4800704d62b8455c8acb01e627fc56a40f393b203cc2348adf0a820eaa129c0b5158e005c1db8ad504a605dc34e8adc84a7020c457831d15c20c6456785c707e602141298ad105d22b2c34983b715aa005c38b43b7863a2b8404182e9159608cc042836d800e27fc55c431d810602141298ad105d22b2c05c80b7016a08cc00b89d911c616e429383810b7e2b5418e8ad7076e0f141df89bd097a0f1c20787dd15b20b3c1f784070d0a078218ec083010a0ba4565823307ea001c25f8ab884a70db434182531a4202d4563833d05d22b2c05c80b7002a2764266852707022b5418e855d82ea08cc0538017063633b42a6c14b07ea152e25683c515ad13362de8252876f0f141df84cd076d11f646083aa88a311a41d5436d84a6348405a8ac702ea02e405b8233002e2764117836d15ba10d41f783ed15aa2b5c234838113c10db64ec83fb15aa0e041d342539a42094a18ec36d1599094e57080b5158e05d41748acb0466114423e8c9b18be2fec6218253089a052456a85370742002c18e425385d22b2c00b82530a6e0eac56a452995aa14dc147447d816e02d41ff83fd07f22b7456a8ad717522782228c52704a702d4563833d05d22b2c05b801506da2b34169825286db0c94110425392021a54661825285d334841748ad5016a2b1c1b682e515a205d4167823308a22b8462b8ad907de326c09e847d06be2b3c0f981f91592340455c447d82ea08cc00a845506862b341888a0e88a305d4227c23307d610d6457808287d70ff40048ab914c207ec628852915bd0ba61b680b7017227641748605020a005c2a483aa86db02e405b801513b207c41b68ad5073715242a88604872f0c44110436d93b202e405b801503e20cfc570808306da2ae4004809f15b10db64ec80b9016e00540f8833f06da2b821b8cadf03ee2b221b6c083115e0d8618c8a6084a31f3c07f8add089a08d622984ed09fa2b6a119c235048e09445708255049e2b34567823313b50b8656e84b315ad094611a8247002a020c1288221159a0924567865705c109461238235002e003c4ec82b704a216f419fc5470a99094600b8311046a091c05380b9086602f42178ac5078a2b1c56b85bd0a4e153c56a866b09de2b7211ac247002a2b2c12c824b04a22b845678acd043608d42dc430d84b2115c29b86c085c307cc564425b87e6096c62f405d959a0174568427d811e100456b83cd07da101212bc69917d61b6432a839b000a012a0fec1fd03f62b2a0fec5270a6e2dc457041bb97f62402047c08f027505c65708ad706fa27720b2c08d0277001c55c410d849e0432089c3fd07fe0fe456a8add14622b5a086c5c5050503de34f8ad281e7020c5e9826b04c22b345658acf0346236404682e1136102a629487eb073d01d617186050cf202e418f843480c307ec567402d84da16da004c1f903fa2b3c3318ade800f026c0798adf00ea001c56a81f5005a2b64004806115b61414508841481230b54562406180ea07d4564800715aa02a40798adf005a2b643308ad10136044c16a8090801301d40fc8acf03ea2b240038ad50cc22b4419f806115b604a456282d508a60022054c07503ce001c56a80f315be00b4533409188a60024567825f18ad001e03a800703f2) (q (ReplayFast.packedGroup 6 0x138c02a8311095a016a000cac502ca2b3c12f8acb04c62b84295825d159a1d5c5f586550d2a2e541308ad1022e022c000804a80e7076456d406186be043202fc5851599016e0ae8ac68013024c56a8061158e00241fd83f507de2b7456b8ad909822d9a004c073014a2b84690809100122b2c0498ad500be2b141198007068a2ae456783c300b61b5c36c8bfb0cbe05d407a804c80b7024c56a800915960294570805b15ba0d145678007157224242968adf0a4e017c5628233012201cc69083c302f22b4434785d100c22b1c00b83af07322b5c1b584c1077a2b4c1ee8a62814b01cc0498ad500122b2c690823306d901ce04880091596024c56a805f158a08cc05d8073017e2b8429b81e315a209841338acf159a23343ab8ad90d321b644698a5715ae2d8c569407381220024565809315aa017c56280a700e6023c0b28ad9159e0294131825d01fe2b84566867d0a6e06ea05fc09100122b2c02f8ac50466029c07c40bb81220024565805f158a08cc05380bb017e2b8407cc26f15a205e40a140bf81760184563805b15ba130456b809100122b2c0498ad500be2b14119853703c62b442c28267159902ee02d8add02ca2b3c131825d15c202ec56640bd91aa2b7205dc061158e1304445400980120994566805f158a09b4570805b15ba0184563809315aa02ec226845315b613f44da888a8177001c55c800904be2b3c0b2805f158a09ac568817904da2b84040805b15ba0184563809315aa08cc0538533022204640a08a61029e2d9c56c400980b62b740308ac7017a02ec02f8ac50466029c00a89d91a4202440048ae1067e07c404182cf0c8205e4568871109de13b40a9819106a5002600486be8153045c026400980122ae4049836115a90026049800915a9024602d8add089a024c56a805f046a2b1202dc061158e02f405d809315aa017c562801513b2115c02d8acb012209ac05f82cf03e20cfc57080f902ca2b3c0f981fb03f22b2456f8ab90046045c05440f980c22b1c04880bf059e005402d8acb04d607c44ec80bd01760cfc570805f158a05ec049844f15a902fe02d8acb012209ac02f8ac502f6024c05f8ad4817306c4566409180b62b2c0a28090816f07ec56f409195a2024c56a80a700be2b14048817b08ae08cc320405b85d2016c567809315aa02dc57085370172017c562817b017f115c11980a71a42190205cc09315aa017c56280a704ba09845668ad105b602e43e740b780b62b3c02f8ac502f6024c56a845700c22b1c11980a704c63484299864102220b3c16d8ad106ca02841a7814d0325016e09d816500be2b14119817b00b501860498ad500be2b14119817300c22b2c0a48acf027e059429380b715ba115c1fd8d0d0db2269c1d040b782922b3c05b808301262b5405f80f387de22ba05fc0f915a2052456780b702ca017c5628173026e08cc0538017001e30045ce80f3059e0d5c18882b7029602fc256813c81e705240798ace81f3052456780611596017c56282db01f105261178ae100c22b2c02f8ac502e608cc1318d21044e016c55c413f80be2b140308acb05ae2b3c07c8ad1045e238c57040f9816e059400a8149027e03e41cb8acc8293024c0a48ad4816f05941178ae100c22b2c02f813706a22b140b9809315aa08cc053826f04d22b4456682db063602dc09f814b07f60fbc2568add15b213bc275842f17cd08be0308acb00be2b140b9809315aa08cc29b83fd04a20a0c5678165045e0b6c16e8ad0850709440498ad500c22b2c29b805f158a05cc053825d04c22b3456881a311560c6c16d830d089a114c4f5822f15ba2b6c348808f173a2b644e5814a84a3348402f8ac500c22b2c16b822f81262b541fe805f158a05cc1198061159614dc2be406180c2051604281650b822b3a030c13700c2051402f8ac5045e09941358acd15a20b5409f422f84a22b8402f8ac502e608cc09b8061028a08bc5ca809315aa029c00a81f1059e0ad41f586410f9e02fc56c844d08a62b742198adb09f6139a128c05f158a05cc119813700c205141178b9501262b54053801504da07c41678250828b024c56a805f002a0ff41fd8ae115ba09b40f882b5017e10cc09ec42f09dd03ce02f8ac502e608cc623813a80c303cc56c806104d6315a079c1eb0ce22b3c030826b1a42017c562817301262b5411983ef07d6326c5708c350a7e2b7c2e4828306b20d52030c0f315be04f40b28060827b2b440798adf0a7e2b84048809315aa0ff409f8acd01f20c4464f40f981262b5402f8ac502e6029c119864108a62b6c22b8add186e044464d813d18022e741a180f9028904fe0498ad500be2b140b980a7046619042298adb08ae2b7461b8111193604f46008b9d0d6e115407cc15f06b204fa079cad1026e024c56a805f0abe03cc13680f902930fbc21a40f980be024c09b855f01e609b46908ac502e62b5411980a7045e2e54048825081e70d444fb85530bfe02fa049c0f301260244568409380be2b1404989d9029203e45658319158e05cc119831d18022e740f485510a9203cc16780a7002e003c00a835706220adc509839b08662e8c27782e0863b052407c8acb03d2348218cc0bb017a0e6a174c05f05ae2b1216ec26104ce2b3c566816519d903e602f8ac505ae03ca049c13b00be2b1408b809300ee0132049c017014e) (ReplayFast.packedGroup 6 0x1c55c800116d202ea039c08700c22b540bc817d0155017e01281de80bb01740308ad500020124565824b000e2ae40b2805f010609a4566807318be33b432c85270dce0c0a039c05f00c22b54041826f00fd017e0398ad715c2018456a808700fe2f4c02f408780020124565824b02ca001c55c805d00c20a5c56a407f95a205e40be8ac515ba11a403f407380c22b543e885270092018456a800115c201cc568805d1596092c0038ab902ca0d6c22681e3158a11a456e817d010e1a1c56f408780e62b440308ad506b60174000816500922b2c125844d03c62b1422f8adb06fa001c55c80870f0e15ec5004087800e048c55c407380c22b540038ab9000201245658bd3159a1f4429387290eae2b4c5f580250caa1b8a02ec06115aa01740398ae107f20c4a039c06115aa017457083f915ae020c14f835a80bb00040248acb049605940038ab900ba01cc05289a915a101ce0308ad502262b840398add07e20fdc56c8ad701061f442d9814680e7044c570807b00c22b54000816508b20eec1d4405d80c22b540038ab900020124565800913b201740838109059e11942348add07fe0fdc5708ad706fa020c1348acd0a5e2fac32a86e30dce0074569889714962da202ec06115aa001c55c800100922b2c0b2800902221944087846915ba0ffc5708083009a26a4134805c80c30024030807b00e6021c22681090ca2043a030c0491596018456c80770002092c0038ab902ca12fa07ec12b021101de29b852d00ee2b82043c08300c22b6400080491596092c0038ab902ca27fc570807704d214b456687570d322fac36c8655073a0014371407380020124565800700e5018600080491596001c55c8a6d15c2021c0248acb000e2ae4000824b07de059425f852714da2b8403088e315a101860248acb03460fbc0038ab90002092c0b2800900c2193462f83c30caa2344226804d03b6044416d8109158901861f78007157200040248acb049605940048179158a01840ed869917d61954371804d000a0444084844d0d59018602482d3159501260038ab900020594041824704da2b841328acd04d62b440308ad901fa2b540248ac90cc62b7c28d8ad3004a02de00380b7157103f604181e90fa203f205bc1df0cba0d7c61a87b08093008c11281a10092195432e869b186a086402a827b068216b432640618002020c05b8adf01fa001c55c826b15a209b4570816503d21f4456a8061186a160a07ec08304ca2b34136888b15c102de05b80fd0e522b5a07ec08304ca2b34136858515c102de041826b15a2099456682470002001c55c8ad3004a05940038ab903ee0124564865d06be08944fa405b8222013202ac24904fd00060008ad9027a2b3a000cacf00aa000456f8007157201dc2ed8ae106ba1064566825503f62b2c0d1820103ba2b245f580230caa141456d8123009501560008adf000e2ae402a8acb04022b2402d8ad50a6e04ec57080770baa2b6411180b680b7016c0008adf0a4e04f456c88b316d21f4407e413f8b561a2a09ec0071572000456f82011592008c02a8acb03be19545f587ab062a2b4202dc38700b504ee000829b03fa2b7a02dc28100b62b6431e80071572000456f82011592008c02a8acb06ba090c15081df04c2017202dc00115be176c02d411989e61b140ef40fd8b460fa205bc19f00461ae40ef4055816e000609d80010a562e345704001971a2b842af8007157203f42e08acb0aae09641ae8083159a0004130875715a21a545f58cc30af61954026811100aa2b1408c817905b6044c2be40fd81fa04ee3388aca81fb2e345708007157209641ae8083159a00043ab8beb0caa03f456a83fd097d03f60038ab902ee0122055c48d1589024e0bd817d10d5023e338883f15b6276456780930756113423487b7158a046412986550cbe19646078581011e07c405582cf158e03f403d817901062b44021817f15be0a3c4758ad2811f023c135826d15a22b840bc825a81270dd4569802506fa2b5c04780490d16171c570826d012504de2768adc821b067433f8acc80872b3c086865b098e157c02184770102048c3128799059e19cc1af8ad105ca0b9c09a862f0f190436042808a805b2b7c0fb8ac9021a19543bb8adf03ee2b24086865d186a021409b80ff14ee2b44567824d005a0d7c323413795be07dc564810d0cbe160403b8ad907de0ebc1cc8ad7023f0da404085b7010a16fc5348406821b008c042804881ff00242268453158a0b9408740f984960594004865911a201340ba811102320b3c08340f586ea059453c840b15be171c4ee8ae0817f2b7c29e8ae081772b4c012817f0d160c4a052cac502f214d2049c65f0b020fb45b48ad31162009434582d90b7e0f7a048cacd116e2b1a03bc3db15be01dc2e986da80ef2b3c03b8adb01060594123826f04d209b45688acd15960b4c1af852f11a22fac355865504f6089456482031572022e091804c80ef174c0a34073823e2ae202dc41709a61062000cab902ca2b3c0478ad900ee0214004826304be09745708acb159a14ac3ab86990db2000456a8855140e095c1b7836b089a044456b8ad302120f6408c85050829000655c8165159e097c565826315c214ac12e8acd0eae1a642c386950af6330c1308ad100020154095807280ab00240848107089a11a41678add0692)))) (q (q (ReplayFast.packedGroup 6 0xb2035c095006e01aa045c63d0536290a043c61d03d62f1c43a81030c26180c2fe860108e6235c1d1808311be0984027805f040d0216242870080ff100c2e5407d869628b405a82ee80f7108c21383b280f3168414a85e480ef228416540738a42180416540618a220e8c2a9405f807a00cc09a405d8c0e1c6a02dc5a70489015600b801301cd013602680c5018e1f1a026c7e901862242001c00315e22b941128aec8093124c39540478676166c1ea40458b22162a021c635066100b62d28522803b0cb4432400b8c0217cc17640098b4a072c4914007822a046c09181208007000c597822b1649000e116822916410006005800101422b3c1268ad104922b341278ae104962b2c03e807900062b140038ab900122b5400e86550daa113407f8457017a2b6a00ec001000e2ae40018ac5010a02a2004c00b049a2b441248acd049e2b841258acb00fa01e40018ac5000202140038ab9001227642a78b4f05be0b9c2f38117089a151436a86548017000c5628001010a001c55c800b00f622bc21e801d15aa001c55c83f107e62b74570854f011d007607980008017000c56280071572045c00e802d0cba30d432a877700062b140bd8add02e62b1c0058043159601745678001115e011416f82e7008e2b540248ac90172000404280550b7e171c36d8ae0809300044578003158a00244ec800515a60dac45c839915b6113446a4047800222bc0018ac502f62b740b98ac7000e2ae44ec808f030e0e6a022c001115e0074016865d0afe195434d8003158a05cc563800b00862b2c02e8acf010a02040038ab90012011c5668045159227440fb852715be17242b14047916e06144134045834219fa021c003158a010c564819f008a19545f582d703b501160218ac9000e2ae40118003158a000404281170089010e0038ab900062b1408b800b008600b432a8beb181e000c56280010012061436184090121010e02e8acf0016000c56280010102001c55c801d02e62b1c457802d0caa197c5f5858100862b545368ae106aa0b3c1a9852f01f5010e0008003158a22bc0bd8add02e62b1c0058007157200244ec818700862b4c14785c90b8e02fc0bf404380820dd400d819d035a077423385270d1900b60008085000e013455c401d800202140038bdf1571002e0008049000202140038ab900062b14568817918be2344326865500162b2c16d81748017002c0018ac515a205e40038ab9000202143268655005a2b4c021801d00462b240d480010102001c55c800903e2149c00d891d06ea2b5c66c8ad48087000c5628ad102f2001c55c8001010a314a016c001000e2ae402f88ae80172b440018ac502f2001c55c82cf00ba311c5674005835216ea001c0010142000c0028ad508d22b7422f8adb000e2ae4567802d1596000404280f90dca002c56c83f109e6101420580f514f222c42e3817115bd002e0518000800b2b3c0168acb0496000c22680050caa1ddc5f5804300ee0774005839c8087000c22680050caa1ddc1d78ad7159e00b4565824b000e2ae4000808513fe2b8432f858115b20fbc48483990a4e047a002c007157200040428009000a016c0834005800e2ae4567802d1596000c2268001010a0b3c0028add08ba022a002c24b000e2ae400083fb115e077c0ba80050d5a1a62016cacf000611340008085000e2ae40048047020e188417282e315a209340308ad5005a19542a284f115ba0fec04983c2805b018456a800715722b3c0048047020e0b94568824d000202140168adf00e6010c56d8cb915ba0fec049864c80e700240f58106805b002408382e30006188422689d9005a149c29d80730c0a118c56e402d8abe1aec004810705ca2b441af824d059e07dc564802d15b632e456e8093068d00b60038ab9004600040168ae1016e22ba030c009008e041c17180030c422764232837e808f2b3c0018001010a02040038ab900122764081804715aa117c232846d08d22b6c0d98add03e2227c1d1854315c2006c56f83ff003a171408c88ae808f04440008085000e2ae433287770006040c0888acf089a011c56e83fb00c2093c1248ae10d522b32030c00715722b3c34d8001010a02040308ad100e6149c3cc81f7169607c40868ac880e70fec3bb839e80c30fec000808502fa1932023c003089a000404089d908c611ac0d988af03e20fbc298400380062b54004810f021204440008085000e2ae40c6804d0caa13b40234003801203f400088af0002000c024c0a1159d000e0248ae1000e2ae456d8009021e04243288111000202140c6804d0cbe16040018a7901ea2b7c569853d13c209f2024cadb00ba0124567405d81420002024c0071572002408481110002063423a800389e604da000c0491596021c0008ac502f22b445e98acd00fe19545f586c2800301cc02e8ad900c22b5400080491596092c0038ab90012043c167807f0caa2fac29781db03c22b34001852713c21a340418ad715a609a409f8ae080ff01cc02e8ad900c22b540038ab900be03da039c06115aa001c55c800100922b2c0b2807315a22f4c566807f0a4e1d5c5f58655014a117c045c08b15b502960038ab900922b2c02e8ad900c22b540398ad117a62b3403f85270eae2fac32a805f15a6021c562817b15ba118422c80830fde227203fc07315a2017456c806115aa) (q (ReplayFast.packedGroup 6 0x157c2928309006a28d42ef896d041502ee2af829b129e23a4501879c8077157c30f8a510a1607ac05d838b0076297205ac55f045501e6310859d081a0de40ac84fb0e720e9c5b4870c80771e4c2af859d00f2179411c8a510082142c05a892b0dbe00ea03cc55f0a1601e4208808280f3187c2d981ef0aa900162ce800500f2157c52982a9039e2dac28f82cb0a1a034c2fa407980f2001408089e882b316741bc805108e626ec1ba80b48297188427b41018b3a157c14d86750bc901e603c855f05520dea03cc00500f220aa05ac59d13761a9428f40798b3a157c14d818b11c100862af85250a3e0e4c3694005800a188c0368021032e0bf42af829b129e1e742078053051216f2030c0c10141015e2af852507161c2a010c62300da157c05a802100f21e72010c6230042167402b806107220e2c2af806d112e0dec2008949128222244ac84790fcd02d611a88e8814f21bc4114079853a066203ac55f108e01e45018a0c80c316742af8a110a3a17cc38f86d30202079c0f98d2d0bc9015e2af8329071e05f428e850f026d0146286814a80430014010838b0722225c3ae81e70e4634b44718a248043040c31080050b3a157c508851d0c021d7417781e703e634b447185e2800b188c036859d0abe187c52887930a160104002802100a212a415c8057065229740f681f5062e08b202bc02101750146020850b0c3e157c028832914ba225c0f6822d00360c7c09b815900ad0146020850b0c3e157c3ad8395094205ac1ba86d103ea0c5c3378075026900860fe80058c46008452887930082142c2ce855f000a014403083290846295449583bd11be0ddc46b88e100a60dca002c02114a21e4c020838f0716225c02884ab090e001431a8377062e235c610402194a21e4c020850b0c3e149c2ce82cf0abe02d40fe82270652297444b81ed03ea08bc116801b09d226441bb8279014e00841d282e504821bb41184227817607f6528850b0abe0e2c1d9414387c21c1a05aca510f260104285859d0abe050c0fe80610652108c46f8377051608cc2f2809f046d018630f839506f212ac08d8061074602d423741fd8f26187c52880410abe262c33a81f30f39050e528879300820e3c1c581430956121c0fe867b062d07f6528879300820e2c44b80058a16157c30f872f10fe001411382f08287040c0a181fc836706cc485422b8456167c2068a40848f0c1444c424393c60baa11ec8a5060e1e9a11ac34d03f904ee21284cb015f04ec05783b48467157c14587a3010505e63cd830702f108be31984250c0908b618f88de81a70394069422b8b3e28da05ac54f0a8e02d417180ff09d508a650e8446844f17fc232896a81f303e4224415380821d62028c1eb0abe040c3ae887500a228fc0a985b306a501462af829b0c36089c0288c1a844f07ac30f855f05da054c2d98083146a014430d422585620d2c50b8a2c8087010c47c42199136246a104c62d1251034e069801a82030ad4080413d883a032409e843a83fb062c04141cd885a213a074c2ab058e07343338bbd015e03a20fcc7e1067620b20f1c29b0e6a178c2cf86748283167c0a0416d89ca05b20d8c28d133a1bda0aac1b1117d03de0aa88ca816702cc07b41e1810209b4029820a83bf2b0408b8b1a83bb221c3af848310f9076e241892c83b3083410480350d4d075e07188f480f717fc03d409381260b2a0ddc33906761ff20dac5a700ce090a0d9c305110506c617d887a82ab0bfc4874097812e05520d6c389036906a606f88ba8347203c084419f83a6169445e419d87920f3c579419b89961d02098c5ab0261064e272876e82f7038c0bd405b80ce016a0c3c5910b56172a0bfc7bb067220220bec5a3071e135c4e34173867205ca0bdc4d9089505e627a88a282e710fc064813c80eb0b8c081817300e905de31084730ab617ec301816882eb0c7c224416982d2066a0b9c6330c0a05c62198431003503be4f980ef0a45011650d86ff008905b6215847082cb01343a380c90ecd05765998af504522cda04bc44d0572255c240878c8077134c20685e507ce025c01d41558572251a0a9c5f70c02155201dc3e700760f920a7ca270bfe1c920a6c4030b9d012621180490926047c09b83750889041e0e582910f2204ac083824481871d2c3a687ed018622520a5c3a70ab5050e44b8142829321443e680c91159051e0d0819f165105165d880ee828718845fb8736818b050c3e480c50186224a0a1c7970e9203243b44141881a179209fc1fb193e08f209ec649058503c60aa80f0827705541da4137819a036c00d41318b32200a03ec2b500f904ae2ce8a4280c318740304123826219b2090c4d71099047e2498a22823718744b941198c46075a035c16d00d504562118a20822715dc4c2410d8be217e42da85590c662e8c4fd800c820f02641f140ff8c661e12055c0ab10c503f6159851281f7025437c40f9807a2f0207bc0e701d600fc3e040f596620f2c57440f38b4a2492063c5a30e1d02fe14d879c80ff165c03f40bd8a161bd205dc69714a102e62d2828d18b902de4d185ab134902d630e8472815702ac2418489126d02ae3c0847b0f0502a6103826b03e102961a582b10e45028e19d832f103d028630486368127004400a80e880df0254037409182520baa047c1e7069a21d2016c6d303a6) (ReplayFast.packedGroup 6 0x5c0878b3b17320b4c5de811d0275043e5958bad021e04ec16b8b1a81bf07d40888359057a0b3c5e2813b024e2eb417540a3805a028c06cc12d0599028e101802d839e0b3406c81af0d96008c01086230c0e063c0b5802d01ba005407087270e5a194c0518367019b09cc14688370962037c09485ab0b99028e2d1838b0ee100b60e782c7055a1b2c1b280dd0151008e01181cf058e0b34300802d016200fc290402d839e008c089819f117a00b42d181af031e05ac3f28961127e255c49980a30c1228aa018c10b05520332011c113039e1b2c16680230162129c055810b006205543c685b5016e2c7408b8ac28047073c36582c7055a0b34089856b004604b4054402386b20af4088830f0d6a131416382ad059a0a1c10281fb051a086c097818f02d602dc2da8b271586051c01181bc82c3205441a87b5106605843a8417584de0d5a0b6c9ef12c503961668031016102a6054836681b7308402980e50599033616382c9007a2df2016c84b005a0a4a01bc28d0e7e1c240e48037016102663108497020605b2034c6d3112e23ea01cc9c5071e135c2d18943077200e40ba81c500d202641e28bb481971834307891880ef271439280cd01b61b4a016c1d300ee0364065802d0716066203bc1d30b4e0b2c03b86010c7501de0e982cb00ee18040ea41bb90fa11ec43d41418aea28d40a041a3871e066a0ccc8a1058d062e1d184ab10a505962ca8593104901360b2804d0f2905fe377884080ff16ac03f417384be07c2083c575020d0146285805082470cb4091407b8a1a01ea090c42702410566310898a811b02344f241558ad6142c0e7849102a71cc401f80b08217263c1b1810a81c7038c0eb8987039e0f4209fc0e303ae215a01bc037006204fc10340dd8ad6142c0e784911382168c0a980dd12d20b342fa83750ad61b440f48a190f2616e20a9c56b039e1e4c28584910e622f3c4b4803f11b607642f78a188293188c23b82b913e202aa09dcb350d122caa00ac8a1002901e606b807910d20cb4404412982521f5c19687ba82530cbc19d881c8213071c023401592f200545af4035806a1eb419687be819303245244011802206fc42140f9883e12da06fc0df0f720cbc40d40df86760cb43ea40d5848e2462067c29b0422083c4e8826b06cd02f619d8820815f202c40940938ee620a2030c0cf058e0b3406f88a0808f0ab4049403586760cbc3fc40218abe04a40cf806102b204ec0948623004202f407c402182b20bcc0308153015e15840848159025200d4498812900c205640e7855f179e008430080d50a2a011a057c06102b2054c179813b0c4604a4303855f12b620b40fc8155125e130c25a864b0c2e02bc0a480f9860203e20a4c13b039e06bc0a482a7031e242a057c1cf0c0e254c20183d307ae0eb41d881af070a252c5b5849100e618f42ff80ae82ab04a401ac1cf02aa00d20acc1290abe25f20aac2af179d041e2d0810682a71f842b087e2829323bc2b088ec827700144628561118d035649d85611279018603080210251034e09d8762817b073c06a402180421cc45e78075871a0ab406940618252073c094855f0f5201d416382cd12d200fc46d80bc808f181c19d804700c20eb41d8847b12aa2534367894480c301841664129911200143b6410d83761ecc19b87c280eb1e4c0e780750219028618287fa80eb1e4c00280750142073c0aa40a194a216742af829b0f3a0284094871c814318943c981cf14a2253c2d481b9070a188c036800501420bec444413d867204f2094c3e10ed5048e19d83370f7d028630381230b2a0282091c12910190286050812302531fdc3d782a502e5048e196821511ce17ac14240a190a220340a483370141043600284b88213158441740f993da1e2a03dc38b1475015e28586d106ea297201dc42f029500d62d18056800f0e3c51d400582a6001c002855f110201ec01a82bb071a00ea03dc8850ac2220a010c1cf004100ee2af850b03d6176403d83b31766147408686db01fa004c31e808302ea098c01d40ed8852010a01dc1230c35001e440812902a603e408481110c46001401d855f0c3e142c0f585d9021a1b6c1d984a70346004c0768053000d054e1838109825215844af80050bb21b6c04189fb04c604243c74129800a258a084c55f03d60bac094861a81f3158444088828177201c196833b10ce035c3e240b5866e0cac19c881b01ae1ee203cc337065605fc06b881c8077001401a89630ac2257a01ac55f0a1607ac2ec811b021a21fc01a8043007616e2021c1d10386006a01dc2630f52054c0f0403583d617644fd887480170c7c00540218abe1484039850d0a1e034a007c60d1091002e09b8332800b002c00280430abe16742ee859d09a2003c2af8a53063e02ec194803a801f003c1c980350041010e002800b082216742af8329017625dc529831f0076010c19980530abe0402021c55f081a0efc09b8a090086238c2ef83730fe9010e47c87f48077142c02188de806b157c194851d0bfe17e42f980f88017188c036859d0abe041c2af859d000a002c5228a250c4601b401d85bc80170014311806d007602d42af859d006a074451a85df00f2238c2de81e700162ec417581090252083a005c00b0a3901e6208855f00f2040c02981018512020a01ac0050c4601b401d80b50b3a))) (q (q (ReplayFast.packedGroup 6 0x20dc00e80350e0218344af401d906e0d2c00e40818e0212bc3068a4f0ca6266c0a689a0805f0a6c000401d8646188408687010c1e2522000c0db0002003e2b58a0a80030004007801d0b4a08fc0798245193e081c0c081a6803b188c007806d031220dc00e400f81b6003c016c5a5048a00bc11f89fd193e081a007c0db13fa003c0158021005a20dc054402d8102003c2ce802c8103003c00080db0056008403c81190e7620dc04080350e01003e39d80db0002063c03f883701b600ac01089fd001d01fe37884cb00e7108c2498621020616ba023c4230e5608a4039402d805a19d4023407991e60454211848f00e701540a580e68003036c03980010b4a08fc1228181034e059c1038a2d193d0006311807300da20dc000801d80560084303818101d21c9c39686530962035c00e807880e700041ac80db0c4601cc250807f0446169411f8245005e02d410385b5193e0d2c04a8195022205b459c8b3d15862c9c126808c816b21c4506808986962f2a03fc0730002036c015802100fe20dc040800f8232003c091870081030ac41a5881713b60204048820680e7000406d80730112169411f8245193e00bc1034089804200ac06d800100e601fc04440a98c0e003c07481231939003e054800e811320dc30380350e021834527899b1456268203fc59d0aea122c470400f801e1c02039c2b1069628cc2d282450e4602540ca40018312036c01580210002163c2d2818f13fa00d4039801502321c02039c02100e500d606e8034802b188407881050005000600080db0a4618042f9850f13fa005411f8071993e2f2c176401581b600044fe8715031e01bc48a85230a1e087c2fc802b01d618fc2808503126a1d0c00a81608053040c24b8050800713240c94001831200042d280b4800300ac0a2875b01b60084311807101f2000428b89fd043e000c0c780fa800303e43468071005605145d8875b06b2036c3118715122a01fc10f815b031e129c49a874315fa00045808b0916062c3457d802901120684124885d06de0fd409c867681f7129c3a18b1481f303e428b818f0322316c10840f98e76036c41b802b1762008403f818f01e202bc03940e991fa08f2071c74509061f7a05dc1db0efd02d607d824480ff1c740ab8a2c803b00741958337103202d403f8814803b0074071807f017503964ba898301f2265a071c7ff065a218200ec01d1009038607088090b362232070c5970b321ffa06fc02b1111037619c83370f79036e015884481b3241c18281ba819b20e4488813112e102f64a084890f1d02a605480bd0fb102a6196832f0f79028e05189670b3620ea051c5990b2e20ca01cc1a3007100ae440802a8103090c192407583e607dc2ef40738c0e191438086eb0c1a264c3d38981148e1fca030c1870b12217a025c7550dde1d4a023c5bd0bc100fe24e8774806f30840ff8036807b11dc3668096806f10442f2403184c60a82015c11312ca004c07b401f894626e4255400d803e0032011c36703e60baa00fc5b5005608040ff82168033267c4cc84df1319004e0098b990e61004e440801f0312044c00f80610032004c5b080e30302008c01881cf015100c600f8185070d008e00b861d0315007e01b8881039e008c009803d058e17dc30182cd0062049400f8276807b0a1c0118191010500de2fe8bce803f00dc01e82c50382007c29c8549041d00de1088543040d008e440811300460a641c340238046073c018402380461cc40e780130c3a0b1c10882070c06150c5bf812508e5008e39888f7179e0ab41628207004600b40f84023979e0b142b58210803f24e40e6801a802b0f344c48b048027007c0098015059a060433d401f9732004e0898013002a062425088f70951004e08980150026007c1c58060803f073c0098015027e1d6c0c0801f0d9603740ec81730421007e00a81810312025c00985170a360b3418b816e8027004c00a81cf0a4201cc287850d0351004e00a8181110200540bd818902d60c5c0d2801500c2004c00c810b02f600dc0c4816b0046057c0e7856b0ee202a411d85b502da2b0c5a08b47163a2bdc08b801e806f00540c4801502f605ac18b8023034a104a019c9611266100c4ab4023802a0604011859d0ae6038c31583270be2216a011c06d002b005447b80230136036a011c015039e0b1c16680750046073c0c88033070e081a019c1cf058e18040d786cb00660d9c1358356806707ec2904023802a073c16382cd00ea073c16386010c0600540118025888a18f42914023802a23dc08984a8802b073c00a8b990599005601181cf008e1b2c00a829b042215bc0544023802a009401180d903fe04b40c78367178a2ef401981750bc500ce50181e28047009400a897b004a008c1628bce80470b242fb862b031e12840114031858e0ab405440258aea0052011cbc50bd204d200ac015004619ec07240238046188c00a80ab094e00841ac82bd006603740188b1b03be00940e78152804b188c05584a71582181c59f80250f12012c3c187810f1618342848a1b0cb6107439384c70e420b4418540338046188c00a80ab021203740e78731110200dc07480b1007e1dc42d180a90042181c07087270e5a194c066402d8102065200ac023005a028c06c81110042188c1ac82bd006607d40c7816b09422cac0e480df002a) (ReplayFast.packedGroup 6 0x21cc0008003039601dc006c05d12c90006000800310e6003c26a800c801f000c007800110e6110c008c5a5051a02e437d819100220222007c00110e6000c269800d888616940e580b90362328c31f400b817201f411040018006002c43980010886072c02e85a5017206c400c81e503ce0544110400b90e6000c00080670dba110a000c1970006002c006809d094a03ac20d81cb00020314050400d8016000c14681cb0172000449084a9003213b4018400b8016027420d8003094a169c0e580b9001206c4651800d0de603ac0bc84e901862c4a006c41b01d61294039400b80060a340e580b90102248425440038006002c0078497002a02b43118087001a005c036803b0052167400d400d801e000c0c18021001e000c00580990206125c056805d00be00ec0bb8ba500de005419a8049031a021c0028607001a005c014804313e605a400d8375003a0ac44b7858f0a32020c20b81ff03ea087c26e84b10e6616d413886c70e3215b419e80a701ca057404980cd033a03d2010c00f0016000c00a8087092e005c014807e8017003c0118015000602b431185750b3a015c0368a53028201740e8800b00a60082011c00f0006060c00a8003015a0014007802300ba07440e1800b01b2026c39386e9005e03841828069012900be19a87648017134424d800b063e0e342224023802a000c0568005001e02d4023802301b2026c39386e9014e00bc2cc8095114d008e24d8080802b003c0c78003815a27a400780ad00060a6c00a805d0aea167409580370822040200ac00f00060a6c206812a8007003c0c48039015a003c02e80350c6607440e181710046188436780b3002a000c436807d13a500d60118621044a00d4056800f00f200e402e81b9000a02cc05e860701d21c9c35786e90962028c070804d0bd9008e056803900ba008c01a804b00ba06e40028623016602ac08c86270e021c9c05180e1009a1abc37485ec809702b401c805d004600d40e181d1000a181c18f80b3023220dc380874f029202ec07184c30182016432181628073003c26980c7001e062401c8437015a003c26985a30e3a00d400280b3017a10dc30380e90e4e1ba4258804d02fd00e60078189015a003c02580390f2a0c1c448404b801e134c2d1871d006a02b40028607009601e4059861109621c9c05e80e88097003c26985a30e3a02b400286230166046401c80ab006a181c31387270dd212c4026859900960c1c40040398b46134c1c7805507722f6c01c404f8052005c00dc0490206125c077801d009e006c0bb83750a46080c28e407f8076012424b85a300f628540c180ee80f7168c027801b00f60e2c1018522809313440244023945a0d2c4f1802280e70314020c0b70b6a2c5a007c959015a003c03f804101960014439806d0886029c0d980730c1a00f42ca805080ff22240078091143e02b2007c0ad107a243c04680ad000a003c4b1895f111220c43068307066e16643c7808500fe2502046c08d01590186313872d0ca60182046c005016604640468963111220c42cc83370e01003e43980b3001e110a056c87312c9024602b809080e702b403940cb8e7615d406881d101a502462ba829b129e16f44ca88e303ce0a240488858800f032c2878006808329442b487930082034e0f5811b112e133c02140d18aea167439d894f01a201ec04b40d183a218840218897020a238c17740578c3e29442b48056815b18cc26580ac80af07ac02b40cb80f604dc0be40c990e6110a056c0ad0de1003e2b5800f03d607440ac40b58ad6142c03d83b2816715ac2858950810302040a780ed144d02be304860b10f501363a18599009902b621180fd009102a615a845a814300cc2098b0e813b128c5e1405580aa048204bc29b03561cd200cc4e90032104c019809709522d1203cc02b00f223cc08a809d01cd01e60c48078813b0ad4056809c8127024c13a8c76813b07ac51e403b856600ea043c497010d026e22084f8812b0c143ed891b0192244a01dc1e50eb9005e00b803a8103109c0d64031899602cc3b1400f8f2615ac00781eb0bb2083404e803080d316642cb882480bb0004015882a80a702840b2402589260092010c04700420364028c7d30e01011e307860d048e032a01ec623097500be19a8700803b040c24b813480030074146800108ee007401786230312036c06b821d10ee13640c082b9007a1cac1c9838d01a2225c3d0802d0da606dc31c8c86805f0074146801d04e6036c0158021021a1084023802f02da01744b1404785360072016c393071a01a2012c423023e040c1d38051071a009200ec01d005a1364000847701b6188c0c08189057200f4310872b07260e3406888970da601a41178639122a249c0c28052805b036c016801d000211dc06d802b0102025415c84230c42003c02384cb06ce19a42d7809b05ca081a04ac02b00020204086801d01b6188c303806f012a038c3a780bb0b36016439d800f0986190c2da816d03ba2b9c1608162812b003c03c4081803a000423b80db031e27f4040808d92b211fc4a44081823e01cc47280d2803b000431188790002063c05e400180020a34311801d00da000406d802f0c4600740368837000209cc01580210c0e062406b80af0101007600e879301b60004017c5d9050e16e200ec001051a00ac06d8021005e)) (q (ReplayFast.packedGroup 5 0x160028012800728d42b980030b3a1794004809f11c218ac2f885f302861df2004c59d0ae627e4107800d0421001e2df800a800b001400088ca800b0a8c17b800b0b3a000c15e8575000a10dc00387050eea0c9c2f9861908ee147c4a481b9121e060400a400785f62592002c00b0aea0be417d8003000a1e34004893f017e001c33a4005801615d417c82f70b3a000c382877513f217cc3be8005003e1de41c78096800b002c4fc8001007e0014482400d93660042001c5750b3a000c28285d68007167400184ff0bad000e2ce8a39001a000c2ce8b6f001e280c01385de801f167438a840d0a06003a00ac7e7027a2222009c02b115100464e8826d00e9003e1e0863e801b141c0068001011603da006c77512c9002e00080df0eda25942bb80df00161e3c00082f91195002e0058013111218ac2f98a2900160afc4b1894100260afc057862b0c322524314841d0002232c4af88310546166419b8614801700ac487888900020bdc465400980021d8400088b505f62432002c7750af204cc0674003877e1ca41c140018056003400280030306000400284950006062422140038002001400180090b4a002c24b803b009d002e0058001000a1254221400b80020014001800b002100160018001002a072c02e800500ce1b744f4803b003100160018001002a072c02e800b041200540018001039601740058009000a27a4012803d0366183400b400b8396169414686dd00ca002c0d8800f040e00ec369807a80171b7403280b90c4207940f3800b04421b4c15880ff0449005600080150932259200cc4db194e1e7a00ac0030002032405c8019002a0a340e580b91242169420980330362079c00d80630105006e2d281cb0362079c0f286dd034e0bd414680b91242006c24380c5095603ac587401b8dba02e4310800b044200b4112806b0335005605c8015003300ec04780a50441005636e806503960a3402d80b91242169400481b103ca079c00a8487018a02c42558040802b1b7403281cb051a016c310873d0016039a007c62101510006000800d80061fc403681068003000400181cb001e017403b800d031e03640048047000a005410c80d50b22011410981b500a1005600181cb00120004006818f001e017403b80d9008e08240e5805d09a601dc002818f0b4a002431387270dd220440d989b7070a0182007c001001a127c4b2400d929221cc001800f03960032007c96300060004007887302d602b4002860f0c4e1c9c37485a50396250420e8439070a148c00a85f9145e005e2c88050802b16940e585230a1a17cc300858d01721b740c0808900e201943bd8224801f) (ReplayFast.packedGroup 0 0x4003800312c50006002800101b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25626 : (runProg 6 (evenMask 217) (s25626,get4 s25626 0) p25626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h80 h84 h94 h100 h103 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u69 := (R (R (R (R Z4512 u36 36) u63 63) u100 100) u127 127)
  have u53 := (R (R (R (R (R Z5704 u36 36) u63 63) u100 100) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s25626 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5198,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1009 84),Z6144,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z2030,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z5356 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,Z6528,Z1206,Z1206⟩,Z2249,Z3445⟩,⟨⟨Z522,(R (R Z5580 u63 63) u127 127),Z522,Z522⟩,⟨(R u28 Z1404 28),Z7114,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u80 Z2493 80),Z3763⟩,⟨⟨(R u80 Z796 80),(R (R Z5782 u63 63) u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,(R u65 Z1701 65),(R u53 Z2731 53),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5234 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6232,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u57 Z2095 57),(R u121 Z3060 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5396 u63 63) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1232,Z6652,Z1232,Z1232⟩,(R Z2289 u100 100),Z3522⟩,⟨⟨(R u28 Z562 28),Z5630,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1487,Z7510,Z1487,Z1487⟩,(R (R u114 Z2610 114) u122 122),Z3835⟩,⟨⟨(R u1 Z817 1),(R (R Z5867 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1791 u3 3),(R u126 Z2813 126),(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5289,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),Z6368,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2164,Z3318⟩,⟨⟨Z440,(R (R Z5445 u36 36) u100 100),Z440,Z440⟩,⟨(R u28 Z1302 28),Z6879,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2336,Z3610⟩,⟨⟨Z615,(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),Z615,Z615⟩,⟨Z1556,Z7814,Z1556,Z1556⟩,Z2647,Z3881⟩,⟨⟨(R u84 Z892 84),Z5980,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z2882,Z4939⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5329,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u71 Z1163 71),Z6452,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2226,Z3372⟩,⟨⟨Z484,(R (R Z5507 u63 63) u127 127),Z484,Z484⟩,⟨Z1379,Z6900,Z1379,Z1379⟩,(R Z2426 u63 63),Z3677⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z5705 u36 36) u100 100),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,(R u28 Z1617 28),Z2671,Z4790⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6052,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z1961,(R Z2928 u128 128),(R (R Z4997 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5205,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z6168,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z2054,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),Z6584,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2258,Z3458⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5591 u36 36) u100 100),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u28 Z1413 28),Z7154,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u57 (R u53 Z2518 53) 57),Z3800⟩,⟨⟨(R u80 Z800 80),(R (R Z5810 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,Z1743,(R (R u53 Z2740 53) u61 61),(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5246 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z6252,Z1079,Z1079⟩,(R u121 Z2119 121),(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5417 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z6668,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2293 u100 100),Z3546⟩,⟨⟨(R u80 Z577 80),(R (R Z5651 u63 63) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u62 Z1504 62),Z7574,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2619,Z3860⟩,⟨⟨(R u65 Z840 65),Z5886,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),Z2825,(R (R Z4902 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z5306 u63 63) u127 127),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u7 Z1132 7),Z6392,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2187 u122 122),Z3322⟩,⟨⟨Z459,(R (R Z5452 u36 36) u100 100),Z459,Z459⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6887,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u126 Z2377 126),Z3620⟩,⟨⟨(R Z624 u5 5),(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127),(R Z624 u5 5),(R Z624 u5 5)⟩,(R Z1579 u63 63),Z2655,Z4749⟩,⟨⟨(R u84 Z901 84),Z6004,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1925,Z2897,Z4950⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5337,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1171 71),Z6472,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2233,Z3382⟩,⟨⟨Z488,Z5519,Z488,Z488⟩,⟨Z1387,Z6974,Z1387,Z1387⟩,(R (R Z2450 u79 79) u127 127),Z3708⟩,⟨⟨(R u80 Z682 80),(R (R Z5716 u63 63) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,Z1659,(R u114 Z2693 114),Z4797⟩,⟨⟨(R u84 Z950 84),Z6076,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1975,(R u57 Z2936 57),Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5221 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z6188,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z2076,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z344 7),Z5379,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),Z6600,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2271,Z3500⟩,⟨⟨Z546,(R (R Z5607 u63 63) u127 127),Z546,Z546⟩,⟨Z1447,Z7164,Z1447,Z1447⟩,(R u121 Z2547 121),Z3821⟩,⟨⟨(R u80 Z804 80),Z5829,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u114 Z1757 114),(R u62 (R u53 Z2774 53) 62),Z4856⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1100,Z6272,Z1100,Z1100⟩,(R u121 Z2126 121),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z421 65),Z5426,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z6688,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2308,Z3570⟩,⟨⟨Z587,(R (R Z5660 u36 36) u100 100),Z587,Z587⟩,⟨(R u62 Z1513 62),Z7661,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2626,Z3868⟩,⟨⟨(R u65 Z849 65),Z5918,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u53 Z1879 53),(R Z2850 u63 63),Z4924⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5313,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1141 7),Z6416,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2196,Z3328⟩,⟨⟨Z473,Z5483,Z473,Z473⟩,⟨(R u28 Z1344 28),Z6892,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u126 Z2386 126),Z3644⟩,⟨⟨Z635,(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127),Z635,Z635⟩,(R (R Z1602 u79 79) u127 127),Z2659,Z4773⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z6020,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R Z1945 u46 46),Z2905,Z4961⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5344,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1177,Z6488,Z1177,Z1177⟩,Z2238,Z3388⟩,⟨⟨Z492,(R (R (R (R Z5531 u36 36) u63 63) u100 100) u127 127),Z492,Z492⟩,⟨(R Z1391 u92 92),Z6990,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2454,Z3729⟩,⟨⟨(R Z703 u94 94),(R (R Z5746 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u1 Z1674 1),(R u84 Z2701 84),Z4805⟩,⟨⟨(R Z969 u67 67),Z6092,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u7 Z1986 7),(R u121 Z2954 121),Z5048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5228,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u5 5),Z6212,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R Z2081 u100 100) u103 103),(R u121 Z3047 121)⟩,⟨⟨(R u71 Z364 71),Z5385,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),Z6628,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2278,Z3506⟩,⟨⟨Z555,Z5620,Z555,Z555⟩,⟨Z1459,Z7284,Z1459,Z1459⟩,(R u114 Z2599 114),Z3827⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z5837 u63 63) u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,(R (R Z1787 u3 3) u36 36),(R u62 Z2787 62),(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5267 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z6288,Z1114,Z1114⟩,(R Z2157 u46 46),(R u126 Z3197 126)⟩,⟨⟨(R u65 Z428 65),Z5436,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z6713,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2318 u46 46) u61 61),Z3596⟩,⟨⟨Z602,(R (R Z5665 u36 36) u100 100),Z602,Z602⟩,⟨(R u62 Z1519 62),Z7729,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2642,Z3876⟩,⟨⟨Z864,Z5960,Z864,Z864⟩,Z1902,(R (R (R Z2875 u103 103) u117 117) u127 127),Z4932⟩⟩,⟨⟨⟨Z267,Z5325,Z267,Z267⟩,⟨(R u7 Z1148 7),Z6432,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2220,Z3353⟩,⟨⟨Z480,Z5492,Z480,Z480⟩,⟨Z1352,Z6896,Z1352,Z1352⟩,(R u126 Z2393 126),Z3651⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R (R Z5692 u36 36) u63 63) u100 100) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z1606,Z2663,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z917,Z6032,Z917,Z917⟩,Z1951,Z2916,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5352 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1202,Z6512,Z1202,Z1202⟩,Z2243,Z3425⟩,⟨⟨(R Z515 u3 3),Z5564,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u28 Z1397 28),Z7049,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3754⟩,⟨⟨(R u7 Z722 7),Z5759,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1694 65),(R u84 Z2710 84),(R (R Z4826 u36 36) u100 100)⟩,⟨⟨(R u84 Z1002 84),Z6120,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1993 7),(R u121 Z2958 121),Z5194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5200,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1012 84),Z6148,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2044,(R u121 Z2963 121)⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R Z5358 u36 36) u100 100),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R Z1207 u20 20),Z6532,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2252,Z3446⟩,⟨⟨Z529,(R (R Z5585 u63 63) u127 127),Z529,Z529⟩,⟨(R u28 Z1406 28),Z7124,(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R u80 Z2495 80),Z3793⟩,⟨⟨(R u80 Z797 80),(R (R Z5787 u63 63) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,(R u65 Z1704 65),(R u53 Z2732 53),(R (R Z4840 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5235 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z6240,Z1076,Z1076⟩,(R u121 Z2112 121),Z3071⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5402 u63 63) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1239 57),Z6656,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2290 u100 100),Z3524⟩,⟨⟨(R u28 Z566 28),(R (R Z5631 u63 63) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1495 u94 94),Z7518,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R u114 Z2611 114) u122 122),Z3839⟩,⟨⟨(R u1 Z823 1),(R (R Z5868 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1805,(R u126 (R u114 Z2815 114) 126),(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5290,Z141,Z141⟩,⟨(R Z1127 u94 94),Z6376,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2177,Z3319⟩,⟨⟨Z452,(R (R Z5447 u36 36) u100 100),Z452,Z452⟩,⟨Z1313,Z6880,Z1313,Z1313⟩,Z2342,Z3611⟩,⟨⟨Z618,(R (R Z5673 u36 36) u100 100),Z618,Z618⟩,⟨Z1574,Z7833,Z1574,Z1574⟩,Z2649,Z4734⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5984,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,(R (R Z1922 u69 69) u117 117),Z2884,(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨Z287,Z5332,Z287,Z287⟩,⟨(R u71 Z1165 71),Z6460,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2228,Z3373⟩,⟨⟨Z485,(R (R Z5508 u63 63) u127 127),Z485,Z485⟩,⟨Z1381,Z6955,Z1381,Z1381⟩,(R Z2427 u63 63),Z3689⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R (R (R Z5706 u36 36) u63 63) u100 100) u127 127),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,(R (R Z1630 u16 16) u64 64),(R (R (R Z2689 u20 20) u36 36) u50 50),Z4791⟩,⟨⟨(R Z943 u3 3),Z6056,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1963,(R Z2929 u128 128),(R (R Z4999 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5207 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1019 84),Z6172,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R Z2055 u36 36),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z338 7),Z5364,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,Z6588,Z1217,Z1217⟩,Z2261,Z3489⟩,⟨⟨(R Z543 u67 67),(R (R Z5593 u36 36) u100 100),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z7158,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,(R u121 (R u114 Z2535 114) 121),Z3801⟩,⟨⟨(R u80 Z801 80),(R (R Z5815 u63 63) u127 127),(R u80 Z801 80),(R u80 Z801 80)⟩,(R u114 Z1744 114),(R (R u53 Z2741 53) u61 61),(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5249 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z6260,Z1082,Z1082⟩,(R u121 Z2121 121),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u1 Z398 1),Z5418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z6672,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2294 u100 100),Z3547⟩,⟨⟨(R u80 Z579 80),(R (R Z5652 u63 63) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u62 Z1507 62),Z7628,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2620,Z3861⟩,⟨⟨(R u65 Z843 65),Z5890,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1817 u67 67) u103 103),(R u53 Z2826 53),(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z5310,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u7 Z1135 7),Z6400,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2188 u122 122),Z3323⟩,⟨⟨Z469,(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127),Z469,Z469⟩,⟨(R (R Z1339 u94 94) u122 122),Z6888,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u126 Z2380 126),Z3632⟩,⟨⟨(R Z625 u5 5),(R (R Z5682 u36 36) u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1580,Z2656,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z6008,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,Z1928,(R Z2899 u64 64),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5339 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1172 71),Z6476,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2234,Z3384⟩,⟨⟨Z489,(R (R Z5520 u63 63) u127 127),Z489,Z489⟩,⟨(R Z1388 u92 92),Z6978,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3710⟩,⟨⟨Z683,(R (R Z5724 u63 63) u127 127),Z683,Z683⟩,(R u1 Z1663 1),(R u114 (R u84 Z2696 84) 114),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),Z6080,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1976,(R u57 Z2945 57),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5222,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z6192,Z1023,Z1023⟩,(R (R Z2077 u100 100) u103 103),(R u57 Z3032 57)⟩,⟨⟨(R u71 Z361 71),Z5380,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z6604,Z1222,Z1222⟩,Z2272,Z3501⟩,⟨⟨Z548,Z5614,Z548,Z548⟩,⟨Z1449,Z7167,Z1449,Z1449⟩,(R u121 Z2548 121),Z3822⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z5831 u63 63) u127 127),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,(R u114 Z1758 114),(R u62 (R u53 Z2780 53) 62),(R (R Z4858 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5258,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z6276,Z1103,Z1103⟩,(R u121 Z2128 121),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5430 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z6700,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2310,Z3581⟩,⟨⟨(R u80 Z590 80),(R (R Z5661 u36 36) u100 100),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u62 Z1515 62),Z7680,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2630,Z3873⟩,⟨⟨(R u65 Z851 65),Z5930,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u53 Z1885 53),Z2858,(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z5314,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u7 Z1143 7),Z6420,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2198,Z3335⟩,⟨⟨Z476,Z5485,Z476,Z476⟩,⟨(R u28 Z1346 28),Z6893,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2388 126),Z3645⟩,⟨⟨Z644,(R (R Z5688 u36 36) u100 100),Z644,Z644⟩,(R (R Z1603 u79 79) u127 127),Z2660,Z4774⟩,⟨⟨(R u114 Z908 114),Z6024,(R u114 Z908 114),(R u114 Z908 114)⟩,(R Z1948 u46 46),Z2910,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5345,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z6492,Z1182,Z1182⟩,Z2239,Z3390⟩,⟨⟨Z493,Z5534,Z493,Z493⟩,⟨(R Z1392 u92 92),Z7025,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2459,Z3733⟩,⟨⟨(R u7 Z716 7),Z5750,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u1 Z1675 1),(R u114 Z2703 114),Z4811⟩,⟨⟨(R u84 Z997 84),Z6100,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1987 7),(R u121 Z2955 121),(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5230,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6216,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2083,(R u121 Z3048 121)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5387,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1226 84),Z6632,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2281,Z3517⟩,⟨⟨(R u28 Z556 28),Z5622,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1461,Z7288,Z1461,Z1461⟩,(R u114 Z2602 114),Z3829⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R (R Z5846 u63 63) u127 127),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,(R (R Z1788 u3 3) u36 36),(R u62 Z2792 62),(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5274,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,Z6292,Z1118,Z1118⟩,(R Z2159 u46 46),(R u126 Z3198 126)⟩,⟨⟨(R u65 Z430 65),Z5441,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,Z6731,Z1282,Z1282⟩,(R (R Z2320 u46 46) u61 61),Z3606⟩,⟨⟨Z605,(R (R Z5667 u36 36) u100 100),Z605,Z605⟩,⟨(R u62 Z1520 62),Z7792,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2643,Z3877⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5964,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R (R Z1918 u103 103) u117 117),(R (R Z2876 u103 103) u127 127),Z4934⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5326 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u7 Z1149 7),Z6436,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2221,Z3355⟩,⟨⟨Z481,(R (R Z5493 u63 63) u127 127),Z481,Z481⟩,⟨Z1358,Z6897,Z1358,Z1358⟩,(R u126 Z2394 126),Z3663⟩,⟨⟨(R Z650 u69 69),(R (R Z5699 u36 36) u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u28 Z1607 28),Z2664,Z4784⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6036,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z1954,Z2923,Z4988⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5353 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),Z6516,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2245,Z3427⟩,⟨⟨(R Z517 u3 3),(R (R Z5565 u63 63) u127 127),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u28 Z1398 28),Z7064,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2485,Z3756⟩,⟨⟨(R u7 Z723 7),(R (R Z5767 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1695 65),(R u53 Z2722 53),Z4836⟩,⟨⟨(R u84 Z1003 84),Z6124,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u7 Z1995 7),(R u121 Z2959 121),Z5195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5201,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1015 84),Z6152,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R Z2052 u36 36),(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z334,(R (R Z5360 u36 36) u100 100),Z334,Z334⟩,⟨Z1212,Z6576,Z1212,Z1212⟩,Z2254,Z3447⟩,⟨⟨Z535,(R (R Z5588 u36 36) u100 100),Z535,Z535⟩,⟨(R u28 Z1407 28),Z7146,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u80 Z2498 80),Z3795⟩,⟨⟨(R u80 Z798 80),(R (R Z5795 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,Z1712,(R u53 Z2735 53),(R (R Z4841 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5236,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z6244,Z1077,Z1077⟩,(R u121 Z2115 121),(R u28 Z3091 28)⟩,⟨⟨(R u71 Z370 71),(R (R Z5411 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),Z6660,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2291,Z3531⟩,⟨⟨(R u80 Z573 80),Z5636,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1496 u94 94),Z7520,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R u114 Z2612 114) u122 122),Z3854⟩,⟨⟨(R u1 Z825 1),(R (R Z5872 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u126 (R u114 Z2816 114) 126),Z4896⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5291 u63 63) u127 127),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R Z1128 u94 94),Z6380,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2183 u122 122),Z3320⟩,⟨⟨Z453,(R (R Z5449 u36 36) u100 100),Z453,Z453⟩,⟨Z1322,Z6884,Z1322,Z1322⟩,Z2344,Z3613⟩,⟨⟨(R Z620 u5 5),(R (R Z5677 u36 36) u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1577 u63 63),Z7843,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2651,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R u114 Z897 114),Z5988,(R u114 Z897 114),(R u114 Z897 114)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z2885,Z4947⟩⟩,⟨⟨⟨Z292,Z5333,Z292,Z292⟩,⟨(R u71 Z1167 71),Z6464,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2230,Z3375⟩,⟨⟨Z486,(R (R Z5509 u36 36) u100 100),Z486,Z486⟩,⟨Z1384,Z6957,Z1384,Z1384⟩,Z2428,Z3691⟩,⟨⟨(R u80 Z679 80),(R (R (R (R Z5707 u36 36) u63 63) u100 100) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,(R u80 Z1640 80),(R (R (R Z2690 u20 20) u36 36) u50 50),Z4792⟩,⟨⟨(R u84 Z945 84),Z6060,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1971,(R Z2930 u128 128),(R (R Z5000 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5208,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R u84 Z1020 84) u92 92),Z6180,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z2070,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z340 7),Z5370,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z6592,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2264 u36 36),Z3491⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5596 u36 36) u100 100),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z7159,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,(R u121 (R u114 Z2541 114) 121),Z3805⟩,⟨⟨(R u80 Z802 80),(R (R Z5816 u63 63) u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,(R u114 Z1746 114),(R (R u53 Z2744 53) u61 61),(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5253 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z6264,Z1088,Z1088⟩,(R u121 Z2123 121),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z415 65),Z5421,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z6680,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2295,Z3550⟩,⟨⟨(R u80 Z583 80),(R (R Z5654 u36 36) u100 100),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u62 Z1509 62),Z7639,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2623,Z3862⟩,⟨⟨(R u65 Z845 65),Z5906,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1871,(R u53 Z2828 53),Z4921⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R (R Z5311 u63 63) u127 127),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R u7 Z1137 7),Z6404,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2189,Z3324⟩,⟨⟨Z470,(R (R Z5463 u63 63) u127 127),Z470,Z470⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6889,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u126 Z2382 126),Z3633⟩,⟨⟨Z631,(R (R Z5684 u36 36) u100 100),Z631,Z631⟩,Z1584,Z2657,Z4768⟩,⟨⟨(R u84 Z904 84),Z6012,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1931,(R Z2900 u64 64),Z4952⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5340 u36 36) u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1174 71),Z6480,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2235,Z3385⟩,⟨⟨Z490,(R (R Z5527 u36 36) u100 100),Z490,Z490⟩,⟨(R Z1389 u92 92),Z6980,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),Z3713⟩,⟨⟨(R u80 Z689 80),(R (R Z5731 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u1 Z1666 1),Z2697,Z4800⟩,⟨⟨Z958,Z6084,Z958,Z958⟩,(R u7 Z1981 7),(R u57 Z2947 57),(R (R Z5020 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5224,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z6200,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2078 u100 100) u103 103),(R u57 Z3033 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5381 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1223,Z6608,Z1223,Z1223⟩,Z2274,Z3503⟩,⟨⟨(R u28 Z549 28),(R (R Z5616 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1450,Z7168,Z1450,Z1450⟩,(R u114 Z2592 114),Z3823⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5835,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,(R Z1760 u100 100),(R u62 (R u53 Z2781 53) 62),Z4865⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5260,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z6280,Z1105,Z1105⟩,Z2131,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5431 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z6708,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2313,Z3582⟩,⟨⟨(R Z596 u92 92),(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1516 62),Z7683,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2631,Z3874⟩,⟨⟨(R u65 Z853 65),Z5942,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u53 Z1888 53),(R (R (R Z2872 u103 103) u117 117) u127 127),Z4926⟩⟩,⟨⟨⟨Z247,Z5319,Z247,Z247⟩,⟨(R u7 Z1145 7),Z6424,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2206,Z3351⟩,⟨⟨Z478,Z5486,Z478,Z478⟩,⟨(R u28 Z1347 28),Z6894,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2390 126),Z3647⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5690 u36 36) u100 100),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R (R Z1604 u79 79) u127 127),Z2661,Z4776⟩,⟨⟨(R u114 Z909 114),Z6028,(R u114 Z909 114),(R u114 Z909 114)⟩,(R Z1949 u46 46),Z2911,Z4974⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5350,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,Z6500,Z1197,Z1197⟩,Z2241,Z3422⟩,⟨⟨Z499,(R (R Z5541 u63 63) u127 127),Z499,Z499⟩,⟨Z1393,Z7029,Z1393,Z1393⟩,(R (R Z2475 u46 46) u64 64),Z3735⟩,⟨⟨(R u7 Z719 7),(R (R Z5751 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u65 Z1689 65),(R u114 (R u84 Z2705 84) 114),Z4813⟩,⟨⟨(R u84 Z999 84),Z6104,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1990 7),(R u121 Z2956 121),(R (R Z5055 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5232,Z35,Z35⟩,⟨(R (R Z1073 u69 69) u117 117),Z6220,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u57 Z2086 57),(R u121 Z3058 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5389 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1227 84),Z6636,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2284,Z3519⟩,⟨⟨(R u28 Z560 28),(R (R Z5624 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1464,Z7289,Z1464,Z1464⟩,(R (R u114 Z2607 114) u122 122),Z3830⟩,⟨⟨Z811,(R (R Z5851 u63 63) u127 127),Z811,Z811⟩,(R (R Z1789 u3 3) u36 36),(R u126 (R u114 Z2809 114) 126),Z4880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5284 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),Z6356,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2161 u46 46),(R u126 Z3207 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5442 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z6744,Z1288,Z1288⟩,Z2323,Z3608⟩,⟨⟨Z606,(R (R Z5669 u36 36) u100 100),Z606,Z606⟩,⟨Z1553,Z7793,Z1553,Z1553⟩,Z2645,Z3878⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z5968,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,(R (R Z1919 u69 69) u103 103),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5327,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1158 71),Z6440,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2222,Z3357⟩,⟨⟨Z482,Z5500,Z482,Z482⟩,⟨Z1359,Z6898,Z1359,Z1359⟩,Z2401,Z3666⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5700 u36 36) u100 100),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z1608,Z2665,Z4786⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6040,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z1955,(R Z2925 u128 128),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5354 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1204 u20 20),Z6520,(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2246,Z3428⟩,⟨⟨(R Z518 u3 3),(R (R Z5571 u63 63) u127 127),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u28 Z1400 28),Z7091,(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R u80 Z2487 80),Z3759⟩,⟨⟨(R u7 Z725 7),Z5772,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1698 65),(R u53 Z2723 53),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u84 Z1006 84),Z6128,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u7 Z1996 7),(R u121 Z2960 121),(R (R Z5196 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5203,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z6160,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R Z2053 u36 36),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z335 7),(R (R Z5361 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),Z6580,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2255,Z3454⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5589 u36 36) u100 100),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u28 Z1410 28),Z7147,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2501 u128 128),Z3799⟩,⟨⟨(R u80 Z799 80),Z5809,(R u80 Z799 80),(R u80 Z799 80)⟩,(R (R Z1735 u36 36) u50 50),(R u53 Z2738 53),(R (R Z4842 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5239,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1078,Z6248,Z1078,Z1078⟩,(R u121 Z2117 121),(R Z3092 u64 64)⟩,⟨⟨Z387,(R (R Z5416 u63 63) u127 127),Z387,Z387⟩,⟨(R u57 Z1248 57),Z6664,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2292 u100 100),Z3545⟩,⟨⟨Z574,(R (R Z5637 u63 63) u127 127),Z574,Z574⟩,⟨(R Z1498 u94 94),Z7563,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2613,Z3859⟩,⟨⟨(R u1 Z827 1),Z5878,(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u126 Z2818 126),(R (R Z4897 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5297 u63 63) u127 127),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1129,Z6384,Z1129,Z1129⟩,(R Z2185 u122 122),Z3321⟩,⟨⟨Z456,(R (R Z5451 u36 36) u100 100),Z456,Z456⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6885,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2346,Z3615⟩,⟨⟨(R Z621 u5 5),(R (R Z5678 u36 36) u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1578 u63 63),Z7845,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2652,Z4748⟩,⟨⟨(R u114 Z899 114),Z5996,(R u114 Z899 114),(R u114 Z899 114)⟩,Z1924,Z2888,Z4949⟩⟩,⟨⟨⟨Z293,Z5335,Z293,Z293⟩,⟨(R u71 Z1169 71),Z6468,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2232,Z3378⟩,⟨⟨Z487,Z5513,Z487,Z487⟩,⟨Z1385,Z6958,Z1385,Z1385⟩,(R (R Z2449 u79 79) u103 103),Z3696⟩,⟨⟨(R u80 Z680 80),Z5714,(R u80 Z680 80),(R u80 Z680 80)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z2691 u20 20) u36 36),Z4796⟩,⟨⟨(R u84 Z948 84),Z6068,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1974,(R u57 Z2935 57),(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5217,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z6184,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z2072,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5372 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z6596,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2269,Z3498⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R (R Z5597 u36 36) u63 63) u100 100) u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z7163,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,(R u121 (R u114 Z2542 114) 121),Z3806⟩,⟨⟨(R u80 Z803 80),(R (R Z5822 u63 63) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,(R u114 Z1755 114),Z2772,(R (R (R (R Z4848 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5255 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1089,Z6268,Z1089,Z1089⟩,(R u121 Z2125 121),(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u65 Z418 65),Z5423,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z6684,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2306,Z3564⟩,⟨⟨(R u80 Z585 80),(R (R Z5658 u36 36) u100 100),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u62 Z1510 62),Z7641,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2625,Z3866⟩,⟨⟨(R u65 Z847 65),Z5910,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1876,(R u53 Z2837 53),Z4922⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5312 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1139 7),Z6408,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2194,Z3326⟩,⟨⟨Z472,Z5479,Z472,Z472⟩,⟨Z1341,Z6890,Z1341,Z1341⟩,(R u126 Z2384 126),Z3642⟩,⟨⟨Z632,(R (R Z5685 u36 36) u100 100),Z632,Z632⟩,(R Z1600 u79 79),Z2658,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R u114 (R u84 Z905 84) 114),Z6016,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,Z1937,(R Z2904 u64 64),Z4957⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5341,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1175 71),Z6484,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2236,Z3386⟩,⟨⟨Z491,(R (R Z5529 u36 36) u100 100),Z491,Z491⟩,⟨(R Z1390 u92 92),Z6988,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),Z3715⟩,⟨⟨(R u80 Z691 80),(R (R Z5737 u63 63) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,(R u1 Z1672 1),(R u84 Z2699 84),Z4802⟩,⟨⟨Z961,Z6088,Z961,Z961⟩,(R u7 Z1984 7),(R (R u57 Z2948 57) u61 61),Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z6208,Z1034,Z1034⟩,(R (R Z2079 u100 100) u103 103),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z363 71),Z5383,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z6612,Z1224,Z1224⟩,Z2275,Z3505⟩,⟨⟨(R u28 Z554 28),Z5618,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1455,Z7169,Z1455,Z1455⟩,(R u114 Z2598 114),Z3824⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R (R Z5836 u63 63) u127 127),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,Z1765,(R u62 Z2786 62),Z4866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5265,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z6284,Z1108,Z1108⟩,Z2136,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z427 65),Z5435,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z6712,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2316 u46 46) u61 61),Z3585⟩,⟨⟨Z599,(R (R Z5663 u36 36) u100 100),Z599,Z599⟩,⟨(R u62 Z1518 62),Z7725,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2632,Z3875⟩,⟨⟨Z859,Z5956,Z859,Z859⟩,(R Z1893 u5 5),(R (R Z2874 u103 103) u117 117),Z4927⟩⟩,⟨⟨⟨Z259,Z5320,Z259,Z259⟩,⟨(R u7 Z1146 7),Z6428,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2207,Z3352⟩,⟨⟨Z479,(R (R Z5487 u63 63) u127 127),Z479,Z479⟩,⟨(R u28 Z1349 28),Z6895,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2391 126),Z3649⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5691 u36 36) u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R (R Z1605 u79 79) u127 127),Z2662,Z4779⟩,⟨⟨(R u114 Z910 114),Z6029,(R u114 Z910 114),(R u114 Z910 114)⟩,(R Z1950 u46 46),Z2914,Z4976⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5351 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1198,Z6508,Z1198,Z1198⟩,Z2242,Z3424⟩,⟨⟨(R Z514 u3 3),(R (R Z5558 u63 63) u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u28 Z1395 28),Z7033,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3738⟩,⟨⟨(R u7 Z720 7),(R (R Z5752 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1692 65),(R u114 (R u84 Z2707 84) 114),Z4818⟩,⟨⟨(R u84 Z1000 84),Z6108,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u7 Z1992 7),(R u121 Z2957 121),Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5233,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6224,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u57 Z2089 57),(R u121 Z3059 121)⟩,⟨⟨(R u71 Z367 71),Z5395,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1228,Z6644,Z1228,Z1228⟩,Z2287,Z3521⟩,⟨⟨Z561,Z5629,Z561,Z561⟩,⟨(R Z1469 u61 61),Z7508,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R u114 Z2608 114) u122 122),Z3833⟩,⟨⟨(R u1 Z814 1),(R (R Z5852 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1790 u3 3) u36 36),(R u126 Z2812 126),Z4881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5287,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),Z6360,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2162 u46 46),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨Z436,(R (R Z5444 u36 36) u100 100),Z436,Z436⟩,⟨(R u28 Z1300 28),Z6760,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2334,Z3609⟩,⟨⟨Z609,(R (R Z5670 u36 36) u100 100),Z609,Z609⟩,⟨Z1554,Z7813,Z1554,Z1554⟩,Z2646,Z3879⟩,⟨⟨(R u84 Z891 84),Z5976,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z2878,Z4938⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5328 u36 36) u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1161 71),Z6448,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2224,Z3359⟩,⟨⟨Z483,(R (R Z5502 u63 63) u127 127),Z483,Z483⟩,⟨Z1378,Z6899,Z1378,Z1378⟩,Z2402,Z3675⟩,⟨⟨Z652,(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),Z652,Z652⟩,(R u28 Z1611 28),Z2666,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6048,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,Z1957,(R Z2926 u128 128),(R (R Z4993 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5355 u36 36) u100 100),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1205 u20 20),Z6524,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2248,Z3443⟩,⟨⟨(R Z519 u3 3),Z5578,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u28 Z1401 28),Z7106,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u80 Z2489 80),Z3762⟩,⟨⟨(R u80 Z795 80),Z5781,(R u80 Z795 80),(R u80 Z795 80)⟩,(R u65 Z1700 65),(R u53 Z2729 53),(R (R Z4838 u36 36) u100 100)⟩,⟨⟨(R u84 Z1008 84),Z6136,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1997 7),(R u121 Z2961 121),Z5197⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25626 ok25626)
