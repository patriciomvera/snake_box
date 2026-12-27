import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s9743 : Store4 := (node (node (node (node (node (lf 155653) (lf 58830516477995) (lf 96761989693452) (lf 155653)) (node (lf 2214846487) (lf 3244331) (lf 7305793455477668479024) (lf 2214846487)) (node (lf 3959873587) (lf 11543707692) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 981902372551442504) (lf 1728595) (lf 1728595))) (node (node (lf 42334217805837) (lf 2023603) (lf 96761989693462) (lf 42334217805837)) (node (lf 125906229469349) (lf 3424613) (lf 127558248759390) (lf 125906229469349)) (node (lf 135252682399922) (lf 622664) (lf 135252682399922) (lf 135252682399922)) (node (lf 6107521051) (lf 891787497707847688) (lf 6107521051) (lf 6107521051))) (node (node (lf 1812111379) (lf 3178761) (lf 4966400026) (lf 1812111379)) (node (lf 26940786663433) (lf 3383707) (lf 26940786663433) (lf 26940786663433)) (node (lf 12752216242) (lf 819738699897421848) (lf 12752216242) (lf 12752216242)) (node (lf 6510338135) (lf 1044926382142177288) (lf 6510338135) (lf 6510338135))) (node (node (lf 1677910025) (lf 3195163) (lf 792724798848761894) (lf 1677910025)) (node (lf 10994736881380318601250) (lf 128653330300956) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1753287) (lf 92364077596712) (lf 1753287) (lf 1753287)) (node (lf 1892455) (lf 127552476233736) (lf 1892455) (lf 1892455)))) (node (node (node (lf 872488965) (lf 1957999) (lf 81368826724372) (lf 872488965)) (node (lf 4228112407) (lf 3211569) (lf 8781650082664010203198) (lf 4228112407)) (node (lf 3557072917) (lf 116560447045686) (lf 3557072917) (lf 3557072917)) (node (lf 119311307415701) (lf 1053962166686400584) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 253969) (lf 991351) (lf 107757508788246) (lf 253969)) (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (node (lf 3691421721) (lf 983112) (lf 3691421721) (lf 3691421721)) (node (lf 1794258) (lf 127552475807752) (lf 1794258) (lf 1794258))) (node (node (lf 99516339658901) (lf 3178765) (lf 14496120858) (lf 99516339658901)) (node (lf 3288670217) (lf 94568200896536) (lf 3288670217) (lf 3288670217)) (node (lf 4228341815) (lf 1053925882802536472) (lf 4228341815) (lf 4228341815)) (node (lf 1827030) (lf 792708306576998408) (lf 1827030) (lf 1827030))) (node (node (lf 119307280490633) (lf 3178785) (lf 127554489499686) (lf 119307280490633)) (node (lf 26941055082509) (lf 11274879016) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 837768491569725492) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 127557845450760) (lf 131407143526599) (lf 131407143526599)))) (node (node (node (lf 73735) (lf 16040935654) (lf 127553281589268) (lf 73735)) (node (lf 10625756950164884619280) (lf 3391803) (lf 127556502814788) (lf 10625756950164884619280)) (node (lf 12148048020) (lf 126456051843126) (lf 12148048020) (lf 12148048020)) (node (lf 118761551593620) (lf 126451891093576) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 1140957193) (lf 16577781943) (lf 15569911830) (lf 1140957193)) (node (lf 88859811120685952352403462) (lf 3375481) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8120606761) (lf 14227865684) (lf 8120606761) (lf 8120606761)) (node (lf 794709) (lf 7305631303900850290696) (lf 794709) (lf 794709))) (node (node (lf 116558702772373) (lf 3293455) (lf 87965896622112) (lf 116558702772373)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819243169) (lf 810733699665920028) (lf 12819243169) (lf 12819243169)) (node (lf 15504023779) (lf 882780299124572168) (lf 15504023779) (lf 15504023779))) (node (node (lf 18143888236557) (lf 3162407) (lf 96761989693482) (lf 18143888236557)) (node (lf 3288719399) (lf 128654135607336) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 100060658991158) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 4966236172) (lf 9076843046387410583718) (lf 9076843046387410583718)))) (node (node (node (lf 11275534473) (lf 7449747505) (lf 999887084514967574) (lf 11275534473)) (node (lf 2885984291) (lf 3277119) (lf 127557845958726) (lf 2885984291)) (node (lf 4228309015) (lf 119859250413626) (lf 4228309015) (lf 4228309015)) (node (lf 14564376788) (lf 74771756843016) (lf 14564376788) (lf 14564376788))) (node (node (lf 3288473609) (lf 210014640652350) (lf 999887084514967578) (lf 3288473609)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (node (lf 1405189058061565976) (lf 983136) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 696349) (lf 1044923083607244808) (lf 696349) (lf 696349))) (node (node (lf 1253401) (lf 3227927) (lf 90164919877668) (lf 1253401)) (node (lf 1044931881915957384) (lf 94568469331996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1736901) (lf 954848888547278876) (lf 1736901) (lf 1736901)) (node (lf 128108474179749) (lf 972886380290555912) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1310877) (lf 3309863) (lf 15569862698) (lf 1310877)) (node (lf 4228243495) (lf 11543314476) (lf 4228243495) (lf 4228243495)) (node (lf 5436465229) (lf 116553870311496) (lf 5436465229) (lf 5436465229)) (node (lf 15638249640) (lf 4966268940) (lf 15638249640) (lf 15638249640))))) (node (node (node (node (lf 286725) (lf 15973834978) (lf 104458571202572) (lf 286725)) (node (lf 2080595991) (lf 3260715) (lf 882802289357127728) (lf 2080595991)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 117654187327560) (lf 14430150867) (lf 14430150867))) (node (node (lf 9887652997286160605188) (lf 1859763) (lf 104458571202582) (lf 9887652997286160605188)) (node (lf 125906229502117) (lf 3457381) (lf 130857454731374) (lf 125906229502117)) (node (lf 135252212596902) (lf 14630469704) (lf 135252212596902) (lf 135252212596902)) (node (lf 50033349713947) (lf 74771756924936) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1812127763) (lf 3227913) (lf 96761989693466) (lf 1812127763)) (node (lf 2751782921) (lf 3441023) (lf 2751782921) (lf 2751782921)) (node (lf 1556667) (lf 837753098406936600) (lf 1556667) (lf 1556667)) (node (lf 6376087639) (lf 74771757088776) (lf 6376087639) (lf 6376087639))) (node (node (lf 1677893641) (lf 3244315) (lf 972874287675736102) (lf 1677893641)) (node (lf 1417261) (lf 10469965852) (lf 1417261) (lf 1417261)) (node (lf 1884359) (lf 981877083783888936) (lf 1884359) (lf 1884359)) (node (lf 128108608643239) (lf 118756383260680) (lf 128108608643239) (lf 128108608643239)))) (node (node (node (lf 1409359877) (lf 7449960551) (lf 747678906970325012) (lf 1409359877)) (node (lf 6375596055) (lf 3178809) (lf 972886384317087812) (lf 6375596055)) (node (lf 99517816152213) (lf 119858981978166) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761551708356) (lf 126450683084872) (lf 118761551708356) (lf 118761551708356))) (node (node (lf 385041) (lf 8121147495) (lf 127556502716438) (lf 385041)) (node (lf 56628540153895) (lf 3424627) (lf 56628540153895) (lf 56628540153895)) (node (lf 8120623157) (lf 14630469708) (lf 8120623157) (lf 8120623157)) (node (lf 794715) (lf 74771756957704) (lf 794715) (lf 794715))) (node (node (lf 117108525703317) (lf 3195149) (lf 1071978764487606298) (lf 117108525703317)) (node (lf 10920688686960707141640) (lf 98966247473176) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 11732412989545260630046) (lf 83570937364504) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332689952801) (lf 972874285662470152) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 972865490711117960) (lf 3211553) (lf 127554489548838) (lf 972865490711117960)) (node (lf 1441965) (lf 11274911784) (lf 1441965) (lf 1441965)) (node (lf 44535120453641) (lf 963869282075738164) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 1071984263790706696) (lf 127008828350631) (lf 127008828350631)))) (node (node (node (lf 188423) (lf 16040935654) (lf 4966268950) (lf 188423)) (node (lf 10805813401) (lf 3162431) (lf 127557845942340) (lf 10805813401)) (node (lf 1499191) (lf 128655075131446) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 116554675683404) (lf 1761367) (lf 1761367))) (node (node (lf 2214731789) (lf 16577650871) (lf 15571025942) (lf 2214731789)) (node (lf 127005875314855) (lf 3408249) (lf 127005875314855) (lf 127005875314855)) (node (lf 8120606745) (lf 14228062292) (lf 8120606745) (lf 8120606745)) (node (lf 794701) (lf 720650712136286216) (lf 794701) (lf 794701))) (node (node (lf 116560313385109) (lf 3195157) (lf 855771895097180192) (lf 116560313385109)) (node (lf 97318121808009) (lf 10201333784) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564849) (lf 819740898920677404) (lf 1564849) (lf 1564849)) (node (lf 15772459235) (lf 972885280778911752) (lf 15772459235) (lf 15772459235))) (node (node (lf 15944730714125) (lf 3211559) (lf 104458571202602) (lf 15944730714125)) (node (lf 4228259887) (lf 11275272232) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 954863182198407222) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638249700) (lf 5368889356) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 1245321) (lf 24696963120) (lf 127554086502422) (lf 1245321)) (node (lf 2886000675) (lf 3309887) (lf 1071978764487606346) (lf 2886000675)) (node (lf 3691307031) (lf 12483035194) (lf 3691307031) (lf 3691307031)) (node (lf 14564376728) (lf 74772159496200) (lf 14564376728) (lf 14564376728))) (node (node (lf 3288604689) (lf 210014640521278) (lf 90164919828506) (lf 3288604689)) (node (lf 26940786663461) (lf 3219847) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576050203) (lf 15436021862) (lf 34638576050203) (lf 34638576050203)) (node (lf 630813) (lf 1044925282630533128) (lf 630813) (lf 630813))) (node (node (lf 18143619768341) (lf 3277079) (lf 855774094120435748) (lf 18143619768341)) (node (lf 58827831877675) (lf 100066027552796) (lf 58827831877675) (lf 58827831877675)) (node (lf 1867973) (lf 85768350040092) (lf 1867973) (lf 1867973)) (node (lf 127558718603460) (lf 8191246156226359771144) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1286292) (lf 3522857) (lf 1071978764487606314) (lf 1286292)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 6443073608) (lf 5436448841) (lf 5436448841)) (node (lf 15638233256) (lf 87965896540172) (lf 15638233256) (lf 15638233256))))) (node (node (node (node (lf 286739) (lf 1949931) (lf 15571025932) (lf 286739)) (node (lf 4228112411) (lf 3309867) (lf 891809488611885104) (lf 4228112411)) (node (lf 12550840499) (lf 12080578612) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 119853210615880) (lf 14698586323) (lf 14698586323))) (node (node (lf 9887797112474236461060) (lf 1728691) (lf 891820483057057814) (lf 9887797112474236461060)) (node (lf 98967590600869) (lf 3285391) (lf 98967590600869) (lf 98967590600869)) (node (lf 135252682399910) (lf 786504) (lf 135252682399910) (lf 135252682399910)) (node (lf 14899962066) (lf 74772159578120) (lf 14899962066) (lf 14899962066))) (node (node (lf 83417800140907063963435012) (lf 3260681) (lf 104458571202586) (lf 83417800140907063963435012)) (node (lf 3288670245) (lf 85772107743256) (lf 3288670245) (lf 3288670245)) (node (lf 1532082) (lf 954846689523990552) (lf 1532082) (lf 1532082)) (node (lf 14967062742) (lf 127552475971592) (lf 14967062742) (lf 14967062742))) (node (node (lf 2214797321) (lf 3277083) (lf 855775193632063526) (lf 2214797321)) (node (lf 26941055131661) (lf 98967321215016) (lf 26941055131661) (lf 26941055131661)) (node (lf 15436792007) (lf 92367030386728) (lf 15436792007) (lf 15436792007)) (node (lf 131407277777063) (lf 999873890375827464) (lf 131407277777063) (lf 131407277777063)))) (node (node (node (lf 1409392645) (lf 909419) (lf 81368826855444) (lf 1409392645)) (node (lf 10625473221738958618640) (lf 3277113) (lf 1044943978355015748) (lf 10625473221738958618640)) (node (lf 12148162724) (lf 12214599734) (lf 12148162724) (lf 12148162724)) (node (lf 118761551708308) (lf 8053850184) (lf 118761551708308) (lf 118761551708308))) (node (node (lf 385055) (lf 8121147447) (lf 108857020432406) (lf 385055)) (node (lf 88858040197222780681601030) (lf 3473779) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8120623145) (lf 786508) (lf 8120623145) (lf 8120623145)) (node (lf 745549) (lf 74772159610888) (lf 745549) (lf 745549))) (node (node (lf 117110136316053) (lf 3293453) (lf 130857453862938) (lf 117110136316053)) (node (lf 97318121824421) (lf 100065759117336) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819325111) (lf 83569326784536) (lf 12819325111) (lf 12819325111)) (node (lf 1859683) (lf 855758700957646856) (lf 1859683) (lf 1859683))) (node (node (lf 50031738724379) (lf 3244321) (lf 127557845696550) (lf 50031738724379)) (node (lf 1417380) (lf 125355600674856) (lf 1417380) (lf 1417380)) (node (lf 44535120437257) (lf 98962489540660) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 1745010700) (lf 135805726941383) (lf 135805726941383)))) (node (node (node (lf 319495) (lf 1958122) (lf 87965896540182) (lf 319495)) (node (lf 10805805208) (lf 3211583) (lf 118760544010310) (lf 10805805208)) (node (lf 4228309043) (lf 12214796342) (lf 4228309043) (lf 4228309043)) (node (lf 119311441748167) (lf 882780298318807048) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 3288473613) (lf 25233924214) (lf 130857453862934) (lf 3288473613)) (node (lf 12215189671) (lf 3449251) (lf 12215189671) (lf 12215189671)) (node (lf 8120508441) (lf 14630518874) (lf 8120508441) (lf 8120508441)) (node (lf 794653) (lf 720650712538939400) (lf 794653) (lf 794653))) (node (node (lf 84022336846697872777953286) (lf 3162391) (lf 747687703063347236) (lf 84022336846697872777953286)) (node (lf 128104984289445) (lf 128653061865496) (lf 128104984289445) (lf 128104984289445)) (node (lf 1564833) (lf 954848888547246108) (lf 1564833) (lf 1564833)) (node (lf 15772475619) (lf 8191237149027105013768) (lf 15772475619) (lf 15772475619))) (node (node (lf 18143888187405) (lf 3227943) (lf 1071961172301299754) (lf 18143888187405)) (node (lf 3154468903) (lf 98967589650476) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 100062001168438) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541542568) (lf 2818785292) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 1376393) (lf 1666396739890462770) (lf 91264431472662) (lf 1376393)) (node (lf 1351717) (lf 3547567) (lf 130857453862986) (lf 1351717)) (node (lf 34638307581975) (lf 128655343566906) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564360344) (lf 1044916486537379848) (lf 14564360344) (lf 14564360344))) (node (node (lf 5436219409) (lf 3195139) (lf 91264431472666) (lf 5436219409)) (node (lf 2751782949) (lf 3416479) (lf 2751782949) (lf 2751782949)) (node (lf 32439015923739) (lf 702645109585575960) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 747672309900558344) (lf 1826911) (lf 1826911))) (node (node (lf 1677910037) (lf 3293463) (lf 91264431505446) (lf 1677910037)) (node (lf 10994736874783114616866) (lf 10469572636) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15302557893) (lf 954848889352650780) (lf 15302557893) (lf 15302557893)) (node (lf 127558718603428) (lf 1044943974328483848) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 10738704532) (lf 3162411) (lf 130857453862954) (lf 10738704532)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510223437) (lf 8053686344) (lf 6510223437) (lf 6510223437)) (node (lf 1925227) (lf 91264431472652) (lf 1925227) (lf 1925227))))) (node (node (node (node (lf 9518817198302440767492) (lf 1925346) (lf 81368826691604) (lf 9518817198302440767492)) (node (lf 6375596059) (lf 3178801) (lf 127557845778480) (lf 6375596059)) (node (lf 1482805) (lf 102266795671606) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1035947767908483144) (lf 14698602707) (lf 14698602707))) (node (node (lf 9887797121270329483268) (lf 135255098540210) (lf 107757106135062) (lf 9887797121270329483268)) (node (lf 125355869667493) (lf 3441009) (lf 125355869667493) (lf 125355869667493)) (node (lf 3691421737) (lf 15704342600) (lf 3691421737) (lf 3691421737)) (node (lf 1818843) (lf 118756382785544) (lf 1818843) (lf 1818843))) (node (node (lf 83418980732527781374738436) (lf 3293449) (lf 108856617779226) (lf 83418980732527781374738436)) (node (lf 2751766537) (lf 92369177608216) (lf 2751766537) (lf 2751766537)) (node (lf 1564735) (lf 83569326751768) (lf 1564735) (lf 1564735)) (node (lf 1827034) (lf 792708306174345224) (lf 1827034) (lf 1827034))) (node (node (lf 88520954912905) (lf 3293467) (lf 1044939578295173158) (lf 88520954912905)) (node (lf 24741897609229) (lf 100066832859176) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 819754093060210740) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 127552476282888) (lf 128108608413863) (lf 128108608413863)))) (node (node (node (lf 2483134469) (lf 909415) (lf 855765298027413524) (lf 2483134469)) (node (lf 87046200935750735069642768) (lf 3309881) (lf 118760409792580) (lf 87046200935750735069642768)) (node (lf 12148162708) (lf 125356540198966) (lf 12148162708) (lf 12148162708)) (node (lf 117112082825364) (lf 1053968763756265544) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 9961593105864873607174) (lf 16577781975) (lf 5369315350) (lf 9961593105864873607174)) (node (lf 88859811120685952419553286) (lf 3252619) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8120623129) (lf 983116) (lf 8120623129) (lf 8120623129)) (node (lf 745501) (lf 7231844327605877866504) (lf 745501) (lf 745501))) (node (node (lf 117110136348821) (lf 3260687) (lf 747685504040091680) (lf 117110136348821)) (node (lf 92919941079177) (lf 10201137176) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819316918) (lf 6715371533333206204444) (lf 12819316918) (lf 12819316918)) (node (lf 6913040483) (lf 882780298721918984) (lf 6913040483) (lf 6913040483))) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 1071984265803972646) (lf 10404224882845128286226)) (node (lf 3288719403) (lf 126455112319016) (lf 3288719403) (lf 3288719403)) (node (lf 58829979623499) (lf 837769591081353270) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 107756703105036) (lf 135805189808295) (lf 135805189808295)))) (node (node (node (lf 79790579942186610048679940) (lf 1958118) (lf 118757993480214) (lf 79790579942186610048679940)) (node (lf 2617548835) (lf 3244351) (lf 127556637032518) (lf 2617548835)) (node (lf 4228309031) (lf 12482838586) (lf 4228309031) (lf 4228309031)) (node (lf 119311441764505) (lf 891787497707765768) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 2214731785) (lf 210014640652382) (lf 87965896540186) (lf 2214731785)) (node (lf 15436415143) (lf 3539321) (lf 15436415143) (lf 15436415143)) (node (lf 1405152774043533336) (lf 14630715482) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 696397) (lf 972865489569316872) (lf 696397) (lf 696397))) (node (node (lf 84023517546408279848181766) (lf 3211543) (lf 1044926384021225508) (lf 84023517546408279848181766)) (node (lf 128104447385737) (lf 10201530392) (lf 128104447385737) (lf 128104447385737)) (node (lf 1450145) (lf 85768350007324) (lf 1450145) (lf 1450145)) (node (lf 195719848542244) (lf 1044942874816839688) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 10738704532) (lf 3260711) (lf 5369315370) (lf 10738704532)) (node (lf 4228243499) (lf 100067101294636) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 100063611781174) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542568) (lf 104457765601292) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 11275534473) (lf 2023651) (lf 4966400022) (lf 11275534473)) (node (lf 99517413531813) (lf 3318163) (lf 15571026000) (lf 99517413531813)) (node (lf 104465887019174) (lf 12483231802) (lf 104465887019174) (lf 104465887019174)) (node (lf 6376087579) (lf 882780298318888968) (lf 6376087579) (lf 6376087579))) (node (node (lf 1543675923) (lf 3318163) (lf 127554489204762) (lf 1543675923)) (node (lf 3288670247) (lf 3359103) (lf 3288670247) (lf 3288670247)) (node (lf 1414164371814629402) (lf 810731500642664472) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338139) (lf 972868788104249352) (lf 6510338139) (lf 6510338139))) (node (node (lf 2214797335) (lf 3162395) (lf 127554489237542) (lf 2214797335)) (node (lf 10994736881380318609451) (lf 10469769244) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 56630151012419) (lf 6863008542915004121128) (lf 56630151012419) (lf 56630151012419)) (node (lf 125909249589412) (lf 74772160004104) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214846491) (lf 3195179) (lf 855780691190202416) (lf 2214846491)) (node (lf 11879678120) (lf 11543511084) (lf 11879678120) (lf 11879678120)) (node (lf 6510223433) (lf 116554675683400) (lf 6510223433) (lf 6510223433)) (node (lf 61030076604459) (lf 4966400012) (lf 61030076604459) (lf 61030076604459))))))
set_option maxRecDepth 524288 in
private def p9743 : Prog := (q (q (ReplayFast.packedGroup 6 0x4ec020826301c20a0426980d6803f03d404d8073018a04fc20780190172007c21140d7880e006405c84df04a900be131802f082903161e6809982760264070408d8846010c00f4047804603d404d8046810b026c07a80dd0502134c05c806f822e0952023c40302760384140825905360fc2013c08500fe114a011c003087a009c1de83fd008e035c227807f00de00c4004824d011a02e4135824b018a008a06bc00302a2011a037c07102a2113a023c43d08ba009c1de83fd006200240378011087a02e4001845d08ca04ec07b8047052a133c06f80c581c603fa037c46504820a4c0234005827603dc12f84d500de0014070406f8276021403740a582ae000a017c0f7027600ba013c043000610f422e8027089e02940a984648163085c10a81d5040d029607b813b07fa01c4019802e81330a0c14c804789be052a017c07f03a5009e001815108ba10f4001846502760ff4013845501a603a426f814306bd009e04c80410815000e0018027099a0f1c0308420804f000c221847108c200bc2708026805f00bc021c0b9003900be001847108c2110c013c01f0841000e0178003099a0f0c030841e8007000c017802708a2110402180c5083d011601281b7008d010e03f803b098209a4046807107fd009e01784a5000600bc05f844101e2009c1e1803589c6107a013c02f088202c401783ff00061104078801b00ce107c206804302360944039800d006a009c12b84590496094c011804501c6041c052403581e2046c013803508b102c6041841e806b035c23c402f8006026c01780e5006a02fc05840ef80e20232017c3f9000600bc077805f07e103be05f80ee824b017c1d1411f823e0952062c11b04a1003e073800e800710f4001845c805f000c05f8125005e031411ec0610829049600180c500b2049401a801b0731049604d84cd0732039405840f381e60a02062c003005e031208fc277047a04da077c01f07e1031620a801f823609542628250800700bc2278125023e031423484550006016400f4003807601fc07783fd00e20234135824b099e0394011800301b90496017844f00760ff403880e501de0a2400180b0801f003c04c802304fa0372031c0630021047e06483bc805f0554017401980ce0062020c073008103ce26982548083010402d40e9823e088409240b181de03ca02dc0f701d1005e040805a8023004400b40ad802a02b2057c0150161015e00a80ae8027004c02b405580260152137c2b50555099e15a82a084cb0a7413d426185520a8a12dc29f051d08f6152828c800f0aec003421d855a0872003c23d000d093601b80110499052e09d808501ee052a12ac01509b50946021801309910936258801683a70304046417983a6081a09fc0f9013603f609d80e104fe0aec14a8085022e1342079c13f01b903a6042813b04ca01ba060c26f04d60a9415d828304c21362017c0c1005e119423f84730846026c07880150806039406e8281055e09d408d82bc805f00bc221846108e21084042813b01f2026c08e8296805f099c0798441005e107a05dc08505360b04046402f899a047414d825504b60ae41528287051609dc07e4027806a005404b80bb01d2003c0568279053e0944126802f004e05e423b40f381e6026c14282bf08250a1604d801501e60474200811d01360054079813b050a0382200c3f901ca0374142c4010501099e079845d087a10741fe80850276010c07280df050a0a7c133806f00e201cc227840b895e102a07ec01501e602fc09b80ad020e025c22c80fd094b00f423b40fd81fa038c23c80d701491006157827505790afe09d80e105020abc13a801501e6137c15ec0bf09490a6e0428015023a0af214bc0e104fe0aec14a84d084cb099407041c9838e07240c381a884cb0afc13240c189ba030404284df052e118422e83bd083a03cc064803900c21344265829f05350a5e04280f909c20a5c1e384210802018401884c2852f03e40428297083e0f0c01c84d6852f03e400a808509a20a5c25244e1817e1382060c46508fe0f3421180f10072030403084e38106046c261429784ea0abc14b44e181860f1a26fc1170232107226ec43d088a0eac221841301f2030408e803900c20224261425f8572097a02dc03f00b60152127c24f005d098e00a826289b703d425244d981c2001403744d780c2130a268c13b0295130e00884cb053e09e405680050006130a265c011048e09742654299854a0a62131c043010604ec08e806f057a096413144b189a2023215ec04300a90a4615e82908583096413642bf854a0a0a13ec285053e093209fc27d096203f2080c101029204fa11dc2c1057e08ea26ac2b904f9134e157827489a309b4121c2af0485092e15d824a899f0aec13f44cd80b2006a265c01700020152144c02301fa092c15d828884b30abc12c44c185720952138c4c104e113260418054898f0ae413844c584b60a9413b44c380aa005c12a84c185720902129c2bb04a508fe11f8278894b026c0564239845208e42528234847708a411d44bf8092043e081810e897b012425dc105021d12e60c181970096063225bc105096b013408742ab85560872259c0d30031007e06b801e89630ae4143429385720a4a257c067003512b6152825a8957041408644a981a60072253c0b30245129615882c1057d) (q (ReplayFast.packedGroup 6 0x28c03740b1809e063a047c04f032101ce03983e7011e125a043c45f01860f12026c087096a0884111804d021e12dc022802f017602d4000804b03f607c2043c04d096a08940c6407380e6021c1ee408b819e0072040c103024101c603880b107e205dc217403d810200f40458438806306ec0db8354801300c400440bb832e0582056c38103820e12055c0ad091602ac24a40b7816e048a059c3d102e60f3a058c071084d029605280c3017a0eea031c10300c502ae056816d07b1027e04f80aa815f07ac0f782268123072c04840ad815a0f4c0b5848e815b059c0b483e281570edc0308416814b115c06383c0810f05ac0b383d6807f060c01f406d809e01ea010c0db00420ffc1fa816f00da0c72041c083065a06ac1954083835a06cc19a4045803e0114017407f81660362035c09300d500f6041807f010e106201cc039007600f41da409f80be01941d3408d8206023204dc04f021d02660508006812f0704019408f82d2124200bc2b7002d015602a81b1036e0dea013c187004d023605b806281130f242418169090901be03781dc810b10a41cf816b084901e6097833e80c708cc0914057815611aa02ac37903660dfa019c033002d00fe1178226805b08c4091402b805600b41ac81b306b900b60da81bb072500ae0db81b103720d6a014c20f0471004610682388017046c03080c3007e002c0158055005a00a402b8271002100ae00580c304ba12b411f824500ae00ac031407382d601ca03bc20f041a0e3a021c3e90086126203ac16707c901ce246816d092d019e1d783b502ce0ec202dc1670749010e0b5849e806b0f7c0ba839a8047028c011810c804f08cc1134001805e00040fa804b00860c5403382f2800302d4017807500020b9c0138179040e0bb407580ed040a073407d809d0412086c04281d6804f0bbc1788213041610d408d846e8003000409683108003016c05a8035005e04b4039800100ee009c1094077825a01e4226847d008604f40258077061d009e03c8179061e03ac07680fb013a086c013808584ce0a9a03cc209041608141894077839e068403b830a800300040fe820b0426127203bc077043a098405e81d680ef06040d44073816a01cc01a4075816a00d419d831505e602ac039c45f087e04ec0a7846680cf049c182404b814603b2017c035005e019c0398047066e0c0403a82e300f6012c02782d702520c1203ac32f004201b41f68119029e0fda039c02f067206c4199407180e20fcc0b883ee80e305cc0ba842880cf0c54017c071061a01c4039802f008e0b7c0d78334805f019c0388073005e06e41984073806e0c3409782d280e3019c0da807100ea01dc01b8067036a01ca03bc077025e0b1203bc07b009e04bc09582ca80eb01c40398037036204bc168407380e200be0a780b10292081401782e080e30b6c03881b1061101c603c807b0126013c1668133060501be111810c80cf0bdc03382fb00de06e416c406f825e04ac16482f500d3024c024807680cf0bfc02381ab05f9016e116822b0621011e0c281a8801300240084041808204da022c09f01d9010e021830302620b9a021c12b025a0b92020c25b048d00de0498078806b0c1c18f822d060e053c0e480b10636069c1028319063a06fc106847b0912112c24d8237040204540d1826f058500ce11d82b0805f036c1068474804f073c0eb4025830a062a011c22303bd007e08281448033040c1198120802f08a411a4015813e001a007c1850349001608281408007075410140018006000400284cd0786055c0328450800b0294002800100ca08f2006c1e903da089a002c001001a001409283b2801b003c0008003099a0eac0a880f501360032007c001000a0ef40528065089d00162668001800a0004052845100660ffa002c0010006003c01b800502ae10da002c001001e00c401b802b0046000c1fd800502a2100a002c0c30009003e00080230006003c1d5801502a6111200ac01507f200cc21b8067003212cc21d80e70109005620484a90876045c08480bd023d003e00181530046026c000802b001a023404d802b0131003607e83cc800b026c09d811701e60382000c00302a600140008441004611cc07c80c30069001600181530009001e081810c800b000c00083c30046001405e800c800b00041e180030002008c2208473000e116425980d307fe045c007845100e20012007c093003203a42068073069d00362548458800f045c07c8097015a09dc256829b083d001605d841e8003000c0a98001000a008c22280c307f200240088241098e01ba002c0010046030c000802301ea026c0028423027603841408243002200241f8400581ea138a000c00302a6008c0018001088a0eac20983f9000a10dc00a811d000e10240068075002e00fc12b824b04a60112003c11d07f2001c21d84b300d21122003c0f50136039c06e828109a6010c12a400587f2104c07a809b023a02240028409003202e40698255087609cc07384cf01b9001607a809b002a003401f805504ae09742568007047e093c057815f03c2058c2234001804603d404d8003008e007c0138041001e0f341d9813b00b6001406080010492023c0d98024801f03d4007802f0952116a020c0f5013601c4229813b01c20a0412c829b0829007e07a809b003e031404680f50136) (ReplayFast.packedGroup 5 0x1cc018800906ee016c02b83908023075401f400980620d92001c0110006002403e80930035004600180090092006a001c003019e0662001c009000601b40ac400380c2000c011809903b607440194003801201940308023013207e404b816103ca02ac1188081028e0554001809f00220d2a011c061004602ea030c009011e0184060805480cb0124035405b86fa05f41c64041886205b4215401180220d22004c02b009a006c00480c3018a0024050815a805305fc0bd834c801301040048029018e05e40534029801202fc01580cf0051009604280ad0049002600480418196001c255802e804b016c1d040098012034c01280a103e601da012c0d30056002406581f902ca010c02380da8013034c0128009008201fc0224041804a034402040098172041c06680d50011009601580d30196009405381d9008e007c0b080430041009606580a703a2076c06980cb01b200ac01280dd02c202ac03280b681bb00940f380ab01b7007c01040d981fe032e06580ec80ef0594021821100ee128a014c025018200a206bc2e9059e04d419440d38056033e026819a81970314063c0a302b50316015804d033600ac02681610156025404f82ce805300a40e284a08083025c0224009818a10cc236800902360102061c007008901d61ea807507b502fe0bc81fa80430c9c190831705f20b74010832280cb019405f80c3079501961df80c908c5017e02f80648183124c1f4816d093d02f619e81b5068d0076022801c8177007c01740178196099400b406183e601840fd400987d200242024097820600b2043c0970186021c23781ff08d102de1b181ad06c102ce1ca839b02ce0e5a056c16d02d210b204bc3e1078a07fc1f540838946121c10c849e80f3011c041407183a200fa030c045009f040c11884a68067088c10f80b6806300c403c8037006500c60278031009a01c40da80b300c101c60388352809f003c25e84bb009e025c0d88347025e0dd204bc345025e0dca014c0ad037e070c1c1400f865200a4007803380c204ac1a881b506d900a602a800f017600a40a4812b025e0cfc25c836b012e0db2014c37503660dc2007c00f018e0182007c055017a08b411a82b3052205240148239006600440808209037a067c00780c100060e22063c06d00a902f61b78055009a04bc1a14031817a00c41bc40b3825e0d1a038c12f067901861a981b506e90176030805d073900d60388061016600d40b88177073103161f48061086503061c581ab070d02f60dc81b106ad01e603c813302560d0203cc07906cd02ee1b7812b06d102ce059839480cb0ea4032841a80bf018402f83b880df))) (q (ReplayFast.packedGroup 4 0x7ec007815d00d200fa002c15d018100060018001000a0024046800300020014005810300c602bc0c38195001a079c018400d85ba06bc191400b8206060c0b180af005900260278162800b00040048005011a000a002c009000600040878005009a0564005807300a9002e00081030006001c0878009000a018c0548019029a01340ac8059013a044c0c9810703f6078c0518179004e03fc01081c702aa009401e801304ba096412d826d026e04e4005800d00ce005c03a803b01210036064801a80170224064803900ce02cc07783ac800b0144081807103f6011c002832303560c92004c009009a00aa004c0010132013c0f980950002043c002805f017900060228000800b01cc0198042800300ac005800509760002002c00b03f20104002806f01fd00160058163001607e4020804d016a0024019815300860014007400b8082013405a81e1001a0124005804b01fd002e25d800f02b6008c02e8029082211ac00583e6801b013405a80030306007c017810b002201c40ad81fb001e0254039805f001a0b5404382c6805f013405a802f03f602940ad82c7006a0baa017c04b005d01260888003030607ec0ec818e808303ac05d403f807e0674060403f830602c2019c18900a100c60ac80c0804701041d4401b82da05ac240400983ee) (q (ReplayFast.packedGroup 2 0x8cc0458122800b0074000c009000e000c000809b097e001400a80a302ba07ec01f8054800b00040048003013612fc0038005013205e410a80ff0466040c0ce808303b207e406b80ab03ce048a002c0090006000404d84bf0206001c053819d00aa001411980d10245002605d804b0002000c022801f00da) (ReplayFast.packedGroup 0 0x1e401580370002014c03d40018002000c00280070206))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9743 : (runProg 5 (evenMask 217) (s9743,get4 s9743 0) p9743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h56 h63 h64 h66 h69 h75 h81 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have u102 := (R (R (R (R (R Z1974 u70 70) u101 101) u104 104) u110 110) u118 118)
  have good : Claims4 f s9743 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2738,(R (R Z6986 u70 70) u101 101),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z3521,Z7705,(R u7 Z710 7)⟩,⟨(R u57 Z1248 57),(R (R u69 Z4248 69) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z5672 u100 100),Z2083,Z2083⟩⟩,⟨⟨Z267,(R u121 Z2957 121),(R (R Z7242 u75 75) u101 101),Z267⟩,⟨Z905,Z3778,(R (R Z7849 u44 44) u52 52),Z905⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R u69 Z4472 69) u100 100) u102 102),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u46 Z2304 46),(R Z6757 u75 75),(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u1 Z392 1),Z3351,(R (R (R Z7337 u77 77) u85 85) u101 101),(R u1 Z392 1)⟩,⟨Z976,Z3881,Z976,Z976⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R Z4801 u100 100),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R u63 Z2407 63),(R Z6816 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u28 Z554 28),Z3443,(R Z7582 u101 101),(R u28 Z554 28)⟩,⟨(R Z1049 u5 5),(R u69 Z4108 69),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R Z5127 u100 100) u102 102),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨Z2613,(R (R Z6872 u52 52) u101 101),Z2613,Z2613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2825,(R (R Z7062 u77 77) u101 101),(R u1 Z36 1)⟩,⟨(R u7 Z722 7),Z3546,Z7795,(R u7 Z722 7)⟩,⟨(R u28 Z1302 28),(R u69 Z4332 69),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2177,(R Z5683 u100 100),Z2177,Z2177⟩⟩,⟨⟨(R u7 Z304 7),(R u63 (R u57 Z3019 57) 63),(R (R Z7267 u75 75) u104 104),(R u7 Z304 7)⟩,⟨Z917,Z3830,Z917,Z917⟩,⟨(R u28 Z1397 28),(R (R (R u69 Z4508 69) u100 100) u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R Z6762 u52 52) u75 75),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩⟩,⟨⟨Z478,Z3372,(R (R (R Z7384 u44 44) u77 77) u101 101),Z478⟩,⟨(R u28 Z987 28),(R u69 Z3984 69),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u63 Z1566 63),(R Z4845 u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R Z6834 u104 104),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩⟩,⟨⟨Z587,Z3469,(R (R Z7621 u52 52) u101 101),Z587⟩,⟨Z1088,(R (R u69 Z4144 69) u100 100),Z1088,Z1088⟩,⟨Z1822,(R Z5328 u100 100),Z1822,Z1822⟩,⟨Z2651,(R (R Z6879 u44 44) u52 52),Z2651,Z2651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R Z7165 u52 52) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z783 u32 32),Z3591,(R (R Z7810 u52 52) u104 104),(R Z783 u32 32)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R u69 Z4352 69),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5700 u100 100) u124 124),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z3059 121),(R (R (R Z7285 u52 52) u75 75) u104 104),(R u7 Z335 7)⟩,⟨Z943,Z3858,Z943,Z943⟩,⟨(R u28 Z1409 28),(R (R u69 Z4564 69) u112 112),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6786,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3388,(R (R Z7428 u85 85) u101 101),(R (R Z488 u66 66) u73 73)⟩,⟨Z1000,(R u69 Z4012 69),Z1000,Z1000⟩,⟨(R u96 Z1640 96),(R Z4940 u100 100),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2535 121),(R Z6858 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z654,Z3498,(R (R Z7637 u85 85) u101 101),Z654⟩,⟨(R u7 Z1135 7),(R u69 Z4176 69),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R (R Z5443 u100 100) u102 102),Z1925,Z1925⟩,⟨Z2663,(R (R (R Z6911 u70 70) u75 75) u101 101),Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u56 Z2888 56),(R Z7199 u75 75),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u1 Z817 1),Z3610,(R (R Z7828 u44 44) u52 52),(R u1 Z817 1)⟩,⟨(R u28 Z1347 28),(R u69 Z4392 69),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z6725 u70 70) u101 101),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7304 u77 77),(R u7 Z340 7)⟩,⟨Z970,Z3866,Z970,Z970⟩,⟨(R (R u28 Z1417 28) u32 32),(R (R (R u69 Z4668 69) u112 112) u124 124),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6791 u52 52),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨Z546,Z3425,(R (R Z7506 u85 85) u101 101),Z546⟩,⟨(R Z1021 u92 92),(R u69 Z4056 69),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102),(R Z5002 u102 102),(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102),(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102)⟩,⟨Z2602,(R Z6865 u44 44),Z2602,Z2602⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),Z3505,(R (R (R Z7676 u52 52) u85 85) u101 101),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u7 Z1146 7),(R (R u69 Z4208 69) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2033 56),(R (R Z5653 u100 100) u102 102),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z6926 u70 70) u77 77) u101 101),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z2766 u101 101) u118 118) u125 125),(R (R Z7003 u70 70) u101 101),(R u1 Z6 1)⟩,⟨(R u7 Z716 7),Z3522,(R Z7707 u104 104),(R u7 Z716 7)⟩,⟨(R u121 Z1265 121),(R u69 Z4256 69),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),(R (R Z5673 u100 100) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩,⟨⟨(R Z268 u5 5),(R u121 Z2962 121),(R (R Z7259 u75 75) u101 101),(R Z268 u5 5)⟩,⟨Z908,Z3780,(R (R Z7851 u44 44) u52 52),Z908⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R u69 Z4484 69) u100 100),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2313,(R (R Z6758 u75 75) u101 101),Z2313,Z2313⟩⟩,⟨⟨(R u1 Z398 1),Z3353,(R (R Z7347 u77 77) u101 101),(R u1 Z398 1)⟩,⟨(R u28 Z978 28),Z3883,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R Z4814 u100 100),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R u63 Z2413 63),(R (R Z6823 u85 85) u101 101),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u28 Z560 28),Z3445,(R Z7584 u44 44),(R u28 Z560 28)⟩,⟨Z1076,(R (R u69 Z4116 69) u124 124),Z1076,Z1076⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z5130 u100 100),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨Z2643,(R (R Z6874 u44 44) u104 104),Z2643,Z2643⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z2826 56),(R Z7101 u101 101),(R u1 Z37 1)⟩,⟨(R u7 Z723 7),Z3581,(R Z7799 u44 44),(R u7 Z723 7)⟩,⟨Z1322,(R u69 Z4340 69),Z1322,Z1322⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5688 u100 100) u112 112),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z3020 57),(R (R Z7270 u52 52) u75 75),(R u7 Z305 7)⟩,⟨Z926,Z3837,Z926,Z926⟩,⟨(R u28 Z1398 28),(R (R u69 Z4524 69) u102 102),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6773 u77 77) u101 101),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨Z479,Z3373,(R Z7396 u77 77),Z479⟩,⟨(R Z993 u52 52),(R u69 Z3988 69),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R Z1574 u32 32),(R (R Z4847 u100 100) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2463,(R Z6835 u44 44),Z2463,Z2463⟩⟩,⟨⟨(R Z598 u92 92),Z3470,(R (R Z7625 u52 52) u104 104),(R Z598 u92 92)⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R u69 Z4148 69) u102 102),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,⟨Z1825,(R Z5354 u100 100),Z1825,Z1825⟩,⟨Z2655,(R Z6883 u52 52),Z2655,Z2655⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z7182 u75 75) u77 77) u101 101),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z796 96),Z3606,(R (R Z7813 u44 44) u52 52),(R u96 Z796 96)⟩,⟨Z1341,(R u69 Z4356 69),Z1341,Z1341⟩,⟨Z2189,(R (R Z5710 u102 102) u112 112),Z2189,Z2189⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z3060 121),(R (R (R Z7288 u44 44) u52 52) u75 75),(R u7 Z336 7)⟩,⟨Z952,Z3859,Z952,Z952⟩,⟨(R u28 Z1410 28),(R (R u69 Z4584 69) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6787 u101 101),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3413,(R Z7455 u101 101),(R (R Z490 u66 66) u73 73)⟩,⟨Z1008,(R (R u69 Z4024 69) u112 112),Z1008,Z1008⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z4954 u100 100),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 Z2538 121),(R Z6859 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z657,Z3500,(R (R Z7654 u85 85) u101 101),Z657⟩,⟨(R u7 Z1137 7),(R (R u69 Z4184 69) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R Z5444 u100 100),Z1928,Z1928⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z6912 u70 70) u75 75) u104 104),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7200 u52 52) u75 75),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u1 Z823 1),Z3611,(R Z7841 u101 101),(R u1 Z823 1)⟩,⟨(R u28 Z1349 28),(R (R u69 Z4396 69) u112 112),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z6726 u70 70) u104 104),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩⟩,⟨⟨(R u7 Z342 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7314 u77 77) u101 101),(R u7 Z342 7)⟩,⟨Z971,Z3868,Z971,Z971⟩,⟨Z1461,(R (R u69 Z4704 69) u124 124),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6804 u52 52),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨Z547,Z3427,(R Z7533 u101 101),Z547⟩,⟨Z1032,(R u69 Z4064 69),Z1032,Z1032⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102),(R (R Z5005 u102 102) u112 112),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6866,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z3515,(R Z7686 u85 85),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨Z1182,(R u69 Z4216 69),Z1182,Z1182⟩,⟨(R u56 Z2042 56),(R (R (R Z5656 u100 100) u102 102) u112 112),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R Z6940 u70 70) u101 101),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R (R (R Z7032 u44 44) u52 52) u70 70),(R u1 Z15 1)⟩,⟨(R u7 Z719 7),Z3524,(R Z7713 u104 104),(R u7 Z719 7)⟩,⟨(R u121 Z1268 121),(R (R u69 Z4308 69) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),(R (R Z5680 u100 100) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z2963 121),(R Z7265 u75 75),(R Z269 u5 5)⟩,⟨(R (R Z911 u66 66) u81 81),Z3823,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R (R u69 Z4488 69) u100 100) u112 112),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R Z6759 u75 75) u104 104),(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R (R Z2342 u101 101) u110 110) u125 125)⟩⟩,⟨⟨Z461,Z3355,(R (R Z7364 u77 77) u101 101),Z461⟩,⟨(R u28 Z981 28),(R u69 Z3976 69),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R Z4839 u100 100),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z6827 u52 52) u85 85),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩⟩,⟨⟨(R u28 Z563 28),Z3446,(R Z7599 u101 101),(R u28 Z563 28)⟩,⟨Z1079,(R u69 Z4128 69),Z1079,Z1079⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R Z5136 u100 100) u124 124),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨Z2646,(R Z6875 u104 104),Z2646,Z2646⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 (R u56 Z2827 56) 63),(R (R Z7112 u85 85) u101 101),(R u1 Z40 1)⟩,⟨(R Z779 u32 32),Z3585,(R Z7801 u52 52),(R Z779 u32 32)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R u69 Z4344 69) u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5691 u100 100) u112 112) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z3022 57),(R (R Z7273 u75 75) u104 104),(R u7 Z314 7)⟩,⟨Z938,Z3839,Z938,Z938⟩,⟨(R u28 Z1403 28),(R (R (R u69 Z4528 69) u102 102) u112 112),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6774 u77 77) u104 104),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨Z482,Z3378,(R (R Z7397 u52 52) u77 77),Z482⟩,⟨Z997,(R u69 Z3992 69),Z997,Z997⟩,⟨(R u96 Z1580 96),(R (R Z4852 u102 102) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2507,(R Z6850 u101 101),Z2507,Z2507⟩⟩,⟨⟨Z609,Z3471,(R (R Z7628 u44 44) u52 52),Z609⟩,⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R u69 Z4168 69),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118)⟩,⟨Z1831,(R (R Z5356 u100 100) u112 112),Z1831,Z1831⟩,⟨Z2656,(R (R (R Z6901 u70 70) u75 75) u77 77),Z2656,Z2656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R Z7196 u75 75) u101 101),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z806 u72 72) u79 79) u112 112),Z3608,(R (R Z7823 u44 44) u104 104),(R (R (R Z806 u72 72) u79 79) u112 112)⟩,⟨(R u28 Z1342 28),(R (R u69 Z4364 69) u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2217,(R Z6723 u70 70),Z2217,Z2217⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7292 u52 52) u75 75),(R u7 Z337 7)⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z3861,(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R u28 Z1414 28),(R (R u69 Z4624 69) u112 112),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6788 u104 104),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨Z514,Z3422,(R Z7495 u101 101),Z514⟩,⟨Z1009,(R u69 Z4036 69),Z1009,Z1009⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z4992 u100 100),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 Z2544 121),Z6860,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z663,Z3501,(R Z7659 u85 85),Z663⟩,⟨(R u7 Z1141 7),(R u69 Z4192 69),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R (R Z5447 u100 100) u112 112),Z1931,Z1931⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R (R Z6920 u70 70) u77 77) u85 85),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7221 u75 75) u101 101),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z864,Z3620,(R (R Z7842 u52 52) u101 101),Z864⟩,⟨Z1358,(R u69 Z4408 69),Z1358,Z1358⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z6746 u52 52),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩⟩,⟨⟨(R u7 Z344 7),Z3319,(R (R Z7326 u77 77) u101 101),(R u7 Z344 7)⟩,⟨(R u28 Z972 28),Z3875,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1464,(R Z4739 u100 100),Z1464,Z1464⟩,⟨Z2401,(R Z6812 u101 101),Z2401,Z2401⟩⟩,⟨⟨(R u28 Z549 28),Z3428,(R (R Z7572 u85 85) u101 101),(R u28 Z549 28)⟩,⟨(R Z1046 u5 5),(R (R u69 Z4076 69) u100 100),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R Z5014 u112 112),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6867 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R (R (R Z704 u70 70) u94 94) u110 110),Z3517,(R (R Z7687 u52 52) u85 85),(R (R (R Z704 u70 70) u94 94) u110 110)⟩,⟨(R Z1203 u32 32),(R u69 Z4224 69),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u56 Z2044 56),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2719,(R (R Z6965 u70 70) u101 101),Z2719,Z2719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R Z7047 u75 75) u101 101),(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z720 7),Z3545,(R (R Z7728 u44 44) u52 52),(R u7 Z720 7)⟩,⟨Z1288,(R u69 Z4316 69),Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R Z5682 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7266 u75 75) u101 101),(R Z270 u5 5)⟩,⟨(R (R Z913 u66 66) u81 81),Z3828,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨(R u28 Z1396 28),(R (R u69 Z4500 69) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R Z6760 u44 44) u75 75),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125)⟩⟩,⟨⟨Z462,Z3357,(R (R Z7377 u77 77) u101 101),Z462⟩,⟨(R u28 Z984 28),(R u69 Z3980 69),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1553,(R (R Z4842 u100 100) u112 112),Z1553,Z1553⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R Z6833 u101 101),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩⟩,⟨⟨Z583,Z3447,(R Z7603 u52 52),Z583⟩,⟨Z1082,(R u69 Z4132 69),Z1082,Z1082⟩,⟨Z1819,(R Z5315 u100 100),Z1819,Z1819⟩,⟨Z2649,(R (R Z6876 u52 52) u104 104),Z2649,Z2649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 (R u56 Z2830 56) 63),(R Z7139 u101 101),(R u1 Z41 1)⟩,⟨Z780,Z3586,(R (R Z7808 u44 44) u104 104),Z780⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R u69 Z4348 69),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5698 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z3058 121),(R (R (R Z7278 u75 75) u101 101) u104 104),(R u7 (R Z317 u5 5) 7)⟩,⟨Z942,Z3854,Z942,Z942⟩,⟨(R u28 Z1404 28),(R (R (R u69 Z4548 69) u102 102) u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6785,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨Z485,Z3386,(R Z7417 u101 101),Z485⟩,⟨Z999,(R (R u69 Z4004 69) u100 100),Z999,Z999⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z4906,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6857 u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z620 u5 5),Z3472,(R Z7632 u52 52),(R Z620 u5 5)⟩,⟨(R u7 Z1132 7),(R u69 Z4172 69),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1879,(R Z5419 u100 100),Z1879,Z1879⟩,⟨Z2659,(R (R Z6909 u70 70) u75 75),Z2659,Z2659⟩⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R Z7198 u44 44) u75 75),Z162⟩,⟨(R u1 Z814 1),Z3609,(R (R Z7825 u52 52) u104 104),(R u1 Z814 1)⟩,⟨(R u28 Z1346 28),(R (R u69 Z4376 69) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2272,(R Z6724 u70 70),Z2272,Z2272⟩⟩,⟨⟨(R u7 Z339 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7301 u77 77) u101 101),(R u7 Z339 7)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z3864,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R u69 Z4644 69) u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6789 u44 44),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨Z518,Z3424,(R Z7499 u52 52),Z518⟩,⟨Z1012,(R (R u69 Z4044 69) u124 124),Z1012,Z1012⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z4995 u100 100) u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6861 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z3503,(R (R (R Z7673 u85 85) u101 101) u104 104),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R u7 Z1143 7),(R u69 Z4196 69),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R (R Z5452 u100 100) u124 124),Z1937,Z1937⟩,⟨(R (R Z2716 u100 100) u124 124),(R (R Z6923 u70 70) u77 77),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u121 Z2955 121),(R (R (R Z7232 u75 75) u85 85) u101 101),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z901,Z3756,(R (R (R Z7844 u44 44) u52 52) u104 104),Z901⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R u69 Z4416 69) u124 124),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u46 Z2299 46),(R Z6756 u75 75),(R u46 Z2299 46),(R u46 Z2299 46)⟩⟩,⟨⟨(R u1 Z389 1),Z3326,(R (R Z7330 u52 52) u77 77),(R u1 Z389 1)⟩,⟨(R u28 Z975 28),Z3880,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4787 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),(R Z6814 u44 44),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u28 Z552 28),Z3441,(R (R Z7576 u52 52) u85 85),(R u28 Z552 28)⟩,⟨(R Z1047 u5 5),(R (R u69 Z4096 69) u112 112),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1777,Z5088,Z1777,Z1777⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z6869 u101 101) u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z3519,(R Z7699 u101 101),(R u7 Z707 7)⟩,⟨(R (R (R Z1231 u72 72) u87 87) u120 120),(R (R u69 Z4228 69) u112 112),(R (R (R Z1231 u72 72) u87 87) u120 120),(R (R (R Z1231 u72 72) u87 87) u120 120)⟩,⟨(R u56 Z2047 56),(R (R Z5665 u100 100) u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2735,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2735,Z2735⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9743 ok9743)
