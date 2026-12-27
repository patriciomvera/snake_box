import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s44626 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 121506572230805) (lf 1053942380443287606) (lf 121506572230805) (lf 121506572230805)) (node (lf 335897) (lf 1130507970409906202) (lf 335897) (lf 335897)) (node (lf 123710025162959) (lf 720660608143589402) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 352267) (lf 1008906381149601846) (lf 352267) (lf 352267)) (node (lf 15235113123) (lf 1117010367546572854) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 1130522265537675312) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 855775195645329446) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 136354743910424) (lf 1812127763) (lf 1812127763)) (node (lf 7046766601) (lf 1080990368634110054) (lf 7046766601) (lf 7046766601)) (node (lf 121509793800333) (lf 7010429357724455305228) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 972881980096708670) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233367) (lf 8043699242826365239336) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819243183) (lf 1130514566271811592) (lf 12819243183) (lf 12819243183)) (node (lf 135804653068487) (lf 909808495569223700) (lf 135804653068487) (lf 135804653068487)) (lf 3326221))) (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 4228112411) (lf 981902378591273046) (lf 4228112411) (lf 4228112411)) (node (lf 516155) (lf 1130512368859136032) (lf 516155) (lf 516155)) (node (lf 1585320401457315872) (lf 792721500716531744) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112710479093893) (lf 136354072682586) (lf 112710479093893) (lf 112710479093893)) (node (lf 125906229469349) (lf 1117024661197946934) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 138001863278660) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726093) (lf 909820590197129258) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108257235091) (lf 1116992773615435804) (lf 117108257235091) (lf 117108257235091)) (node (lf 58827831861283) (lf 1117024663345430614) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 8191075021639542636556) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 999907975907491910) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307280507029) (lf 8486484150990983086120) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318524526761) (lf 96766418878476) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709622509721) (lf 720658409120333846) (lf 123709622509721) (lf 123709622509721)) (lf 3195163))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 1318945) (lf 1053968768722354278) (lf 1318945) (lf 1318945)) (node (lf 4228259873) (lf 1130525563267301412) (lf 4228259873) (lf 4228259873)) (node (lf 15772442819) (lf 7969885240535582031904) (lf 15772442819) (lf 15772442819))) (node (node (lf 81605370723245044590002182) (lf 8855193843688383250456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 88859811084653856798556166) (lf 8634112156672061128762) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 138003608223824) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 8191246178216592326704) (lf 7449960527) (lf 7449960527))) (node (node (lf 7822230220957885309074) (lf 8855491083462813499420) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1053944579064422562) (lf 136354878750822) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698586323) (lf 855760901994168332) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 1071978764487688286) (lf 1941725) (lf 1941725))) (node (node (lf 50029725442067) (lf 1117021361723490344) (lf 50029725442067) (lf 50029725442067)) (node (lf 12148170899) (lf 1130493676355878932) (lf 12148170899) (lf 12148170899)) (node (lf 190221820584010) (lf 792716003158392854) (lf 190221820584010) (lf 190221820584010)) (lf 3211559))) (node (node (node (lf 1237127) (lf 963853892201398296) (lf 1237127) (lf 1237127)) (node (lf 1008894837821505688) (lf 954875283403014198) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8338874188302428700867) (lf 1130507971483648042) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 1071944679627227168) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 1116994972370288664) (lf 5435957261) (lf 5435957261)) (node (lf 1384489) (lf 1008923978503028822) (lf 1384489) (lf 1384489)) (node (lf 8634058124478226456770) (lf 8191029983444245594120) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 882809987549134910) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 6863008542915004121128) (lf 118209782161559) (lf 118209782161559)) (node (lf 1062946280693907596) (lf 16845946950) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 972894631594852500) (lf 7010456383720266088468) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260675)) (node (node (lf 837756402579759250) (lf 8855355984270085161004) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396149973036613654) (lf 1130496975025029142) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 15101305045) (lf 891795196571336726) (lf 15101305045) (lf 15101305045)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 121506572181645) (lf 136351925567546) (lf 121506572181645) (lf 121506572181645)) (node (lf 172627486793770) (lf 137999044706330) (lf 172627486793770) (lf 172627486793770)) (node (lf 1008928926708973774) (lf 8781370839695903424538) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 42333143965709) (lf 981886982408585274) (lf 42333143965709) (lf 42333143965709)) (node (lf 1315073083908046852) (lf 1117012566569861174) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 56630687883331) (lf 130853695766576) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307900334251) (lf 1071947978162110502) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 14161191059) (lf 810740302372732956) (lf 14161191059) (lf 14161191059)) (node (lf 97318121808009) (lf 1026940576169934934) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970472097464460) (lf 7231799293808627335180) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056419) (lf 1071961172301643838) (lf 2056419) (lf 2056419))) (node (node (lf 18143619751945) (lf 1008922876038610984) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452267) (lf 137997836943368) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 972858890352525332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3228009) (lf 1597603) (lf 1597603)) (node (lf 6375858207) (lf 1053959972629332054) (lf 6375858207) (lf 6375858207)) (node (lf 4228341807) (lf 122056528871456) (lf 4228341807) (lf 4228341807)) (node (lf 1013431976714764448) (lf 8781442900588476366880) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 918820095555379332) (lf 1080992560946429959) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125905692565637) (lf 963886880972783674) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253833) (lf 1130522267014070342) (lf 14564253833) (lf 14564253833)) (node (lf 16175177901) (lf 1071950177185366058) (lf 16175177901) (lf 16175177901))) (node (node (lf 86321931657349) (lf 8633913981795782049820) (lf 86321931657349) (lf 86321931657349)) (node (lf 90068884532267569981440010) (lf 8855446081551400173658) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 738667311682322444) (lf 16040714443) (lf 16040714443)) (node (lf 17181909238) (lf 1071967769371213898) (lf 17181909238) (lf 17181909238))) (node (node (lf 88520954912905) (lf 8486511172588747358248) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833321) (lf 1130511268005314572) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272277) (lf 8781370837496880168982) (lf 15101272277) (lf 15101272277)) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 6509830173) (lf 136355146793066) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 1130500274633703462) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 909815091028377632) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695889) (lf 1116987275788779544) (lf 1695889) (lf 1695889)) (node (lf 100616656707747) (lf 981901280690257996) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291233317385855918090) (lf 138003205652568) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090855) (lf 909823888732012592) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237015) (lf 8043555127638289121320) (lf 1237015) (lf 1237015)) (node (lf 24741897609229) (lf 1117021365884239974) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 891789699013197836) (lf 14430134467) (lf 14430134467)) (lf 25636487230)) (node (node (lf 85231410240267290920763402) (lf 981883686356729900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550824099) (lf 1130507970007253012) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 8781442895090918227990) (lf 122610245066955) (lf 122610245066955)) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 1053934680841994280) (lf 22541666230281) (lf 22541666230281)) (node (lf 1335331) (lf 8633995060882726027318) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 138000118448170) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 765702103586127908) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 1117004867975086104) (lf 3288604689) (lf 3288604689)) (node (lf 26940786663433) (lf 1035947775290556506) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173263995074) (lf 7305631303900850290696) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129454063665) (lf 8191246185913173721150) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 8264961092519480180776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288719403) (lf 16846274670) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 7010510426915794632724) (lf 52232775721031) (lf 52232775721031)) (lf 3350935)) (node (node (lf 981886983952621714) (lf 125358554054700) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015642742935) (lf 1130512368188047382) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 82470352060438) (lf 14832803997) (lf 14832803997)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 990878240020267148) (lf 117661972725846) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004372998078634) (lf 1130534358689366042) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926440472734) (lf 84669375315994) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 81000833945388945089052676) (lf 123159530496096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905424130211) (lf 1053967669344944182) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736550504854511622) (lf 1130514569895690302) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 129207851638955) (lf 8781442906086034505770) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 1026913084486516764) (lf 12013756563) (lf 12013756563)) (node (lf 92919873962120) (lf 1117012568717344854) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436465227) (lf 6272586616372495335436) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 909835981749305414) (lf 1859763) (lf 1859763))) (node (node (lf 48929945329673) (lf 136353670299688) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781505959783715651750) (lf 1130485979237498892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 7010456384819777716246) (lf 1777753) (lf 1777753)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 14966595743) (lf 136354073051226) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 1130534359092019232) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214430691488) (lf 8191210140623480274976) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 139271) (lf 7895909108658213191704) (lf 139271) (lf 139271)) (node (lf 8412490009117514285188) (lf 8043744288718243676218) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13289160840) (lf 138002265931850) (lf 13289160840) (lf 13289160840)) (node (lf 8855504637150434525356) (lf 855780693203468336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108257235077) (lf 8486421093999130017820) (lf 117108257235077) (lf 117108257235077)) (node (lf 129204227498147) (lf 136354744451162) (lf 129204227498147) (lf 129204227498147)) (node (lf 1071978770998051014) (lf 7010555458514021908492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056427) (lf 8781650089261079969866) (lf 2056427) (lf 2056427))) (node (node (lf 7969714099905612644488) (lf 1035953269895905320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080961229026328744) (lf 122055186694156) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136903762026649) (lf 7010501420816051503126) (lf 136903762026649) (lf 136903762026649)) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 88521357631641) (lf 7896044233139708969014) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624713411) (lf 1130514568285077542) (lf 13624713411) (lf 13624713411)) (node (lf 1062975421309026468) (lf 972865486348484640) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1433759) (lf 1053941279052611608) (lf 1433759) (lf 1433759)) (node (lf 127005875314855) (lf 136353670594636) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509478091) (lf 1130534363252768862) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192058031) (lf 96764003221552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84022336846697872777953286) (lf 8855211866882985787432) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318390292645) (lf 16845471756) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 76972793921548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17248952545)) (node (node (lf 102815008792731) (lf 6863008545114027376684) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148162708) (lf 137998642053140) (lf 12148162708) (lf 12148162708)) (node (lf 9224371956933029675162) (lf 8191210135125922136086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326251))) (node (node (node (lf 9740061028098951421958) (lf 117659824873558) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11208532131) (lf 1008922876978135094) (lf 11208532131) (lf 11208532131)) (node (lf 14295867589) (lf 130853293113386) (lf 14295867589) (lf 14295867589)) (node (lf 1108012517094375590) (lf 7305766427282834440228) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805715085) (lf 1080980469002928152) (lf 10805715085) (lf 10805715085)) (node (lf 3288670245) (lf 1035951073825439840) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 8781388844198808289288) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 7969903271426765963326) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7896026205551422750854) (lf 1116992774420742184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3154468903) (lf 1130488177992351752) (lf 3154468903) (lf 3154468903)) (node (lf 1540282755513507862) (lf 792714905257377812) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3227913)) (node (node (lf 15944730714125) (lf 8486484153190006341676) (lf 15944730714125) (lf 15944730714125)) (node (lf 855784546461073558) (lf 1130525562327777302) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690034775) (lf 8781623039076013375510) (lf 53332690034775) (lf 53332690034775)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (node (lf 2214846487) (lf 126458065748070) (lf 2214846487) (lf 2214846487)) (node (lf 9224227823600260169882) (lf 1130500274231050272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 7010555469509138186272) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293082253) (lf 1008923973335646294) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413531813) (lf 8855473083357955145782) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777987) (lf 1130525565012131902) (lf 15503777987) (lf 15503777987)) (node (lf 9224435015574619766954) (lf 8781505956480817807402) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10182728842672787832836) (lf 136351522717724) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32438747504683) (lf 8855446079352376918102) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 7010483400919983849484) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 108858631127110) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 8634040089182418419752) (lf 5972959257) (lf 5972959257)) (node (lf 62125695672361) (lf 1130493675819008012) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043093) (lf 6125039690877872898070) (lf 136903762043093) (lf 136903762043093)) (lf 3277079))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 12819095703) (lf 126459139489894) (lf 12819095703) (lf 12819095703)) (node (lf 105015575691422) (lf 1130507971080994852) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 882793493264105504) (lf 15369789603) (lf 15369789603))) (node (node (lf 385035) (lf 954855490180153368) (lf 385035) (lf 385035)) (node (lf 1368103) (lf 8634058113476532584506) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 138002266128458) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 8191237171017337569328) (lf 7584211047) (lf 7584211047))) (node (node (lf 117110136348821) (lf 1026943870812553244) (lf 117110136348821) (lf 117110136348821)) (node (lf 837765199746654370) (lf 136354744500320) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396716465226540220432) (lf 792710507210866700) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056429) (lf 1071978764487606352) (lf 2056429) (lf 2056429))) (node (node (lf 972865490711117960) (lf 8634112146776456478760) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1080961228892078224) (lf 1130485979774369812) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711884953) (lf 6494019608349008805910) (lf 16711884953) (lf 16711884953)) (lf 3178789))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 123705863938201) (lf 8486340043499488362550) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161600707) (lf 137999850209318) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 8191327234213792120864) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 1026920780799590424) (lf 1187857) (lf 1187857)) (node (lf 8486285992611741450374) (lf 136354744336460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410416439491) (lf 7010429355525432049672) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317913796782) (lf 999895881279586352) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546408279781031942) (lf 1008905283852566568) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318390243469) (lf 16845668388) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 5903633724897170210836) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)) (node (node (lf 120409073885339) (lf 8043618180232095678508) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309031) (lf 1130488178931875862) (lf 4228309031) (lf 4228309031)) (node (lf 15101305051) (lf 882787995705966614) (lf 15101305051) (lf 15101305051)) (lf 3309873))) (node (node (node (lf 11342651529) (lf 128654941151338) (lf 11342651529) (lf 11342651529)) (node (lf 11476983971) (lf 8043744286519220420662) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 1130512369932877872) (lf 14295801989) (lf 14295801989)) (node (lf 197919610052710) (lf 1071946878650482724) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 11879587985) (lf 8265123213309972791320) (lf 11879587985) (lf 11879587985)) (node (lf 57727112224777) (lf 128658163007594) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 8191210127429340741640) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990128) (lf 999903577189777470) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1677910037) (lf 8633913988392851816488) (lf 1677910037) (lf 1677910037)) (node (lf 7449468967) (lf 1130496974085505032) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 855765300040679444) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 88521223397525) (lf 837769598329110582) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107989974220062870) (lf 1130493676758532122) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087631) (lf 6493974574551758274586) (lf 6376087631) (lf 6376087631)) (lf 3293511))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 286725) (lf 286725)) (node (lf 88521223348365) (lf 136351657132086) (lf 88521223348365) (lf 88521223348365)) (node (lf 171527438139416) (lf 1130511268944838682) (lf 171527438139416) (lf 171527438139416)) (node (lf 123710025162911) (lf 7969714100451206758426) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 614411) (lf 136351656763446) (lf 614411) (lf 614411)) (node (lf 8338730055520019054755) (lf 8265123229802647207990) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 122057602613296) (lf 125908377182341) (lf 125908377182341)) (node (lf 199018987479114) (lf 8781505954281794551846) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 10134659219) (lf 8855491081263790243864) (lf 10134659219) (lf 10134659219)) (node (lf 97318121824421) (lf 1080992567657365610) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062970472097464516) (lf 6051207673089068548108) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023651) (lf 8781623061066245931070) (lf 2023651) (lf 2023651))) (node (node (lf 1677910025) (lf 1026932876501418024) (lf 1677910025) (lf 1677910025)) (node (lf 16040468655) (lf 137997836746760) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 972858889278717972) (lf 122609976533143) (lf 122609976533143)) (lf 3162383))) (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 6375596059) (lf 1008923976355545174) (lf 6375596059) (lf 6375596059)) (node (lf 4228309039) (lf 1130514567882424352) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457250336) (lf 7969786161343779700768) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552835717) (lf 136354475335776) (lf 112711552835717) (lf 112711552835717)) (node (lf 125905424130181) (lf 8043699252721969889338) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489704943750) (lf 1130534361507938372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726061) (lf 93465468338218) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626131) (lf 7527109337371195686940) (lf 99516339626131) (lf 99516339626131)) (node (lf 90067113590792198824411146) (lf 1026943874973302874) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 720652913172807692) (lf 7449862223) (lf 7449862223)) (node (lf 1117028512710705334) (lf 8781650087062056714310) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88520954929289) (lf 8634058103580927934504) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849709) (lf 1130500272888872972) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885015) (lf 7969714098252183502870) (lf 16711885015) (lf 16711885015)) (lf 3244315))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 2214830105) (lf 1080990366486626406) (lf 2214830105) (lf 2214830105)) (node (lf 401441) (lf 137999715991588) (lf 401441) (lf 401441)) (node (lf 15772442787) (lf 8191246169420499304480) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187975) (lf 1116985076765491224) (lf 1187975) (lf 1187975)) (node (lf 88859811120682653817520134) (lf 8855473085556978401338) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979607107) (lf 16845176912) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960495) (lf 891809490222497840) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822230218758660702340) (lf 1117024659453116444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1417261) (lf 136355147186282) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 8781505939988143390732) (lf 14295916739) (lf 14295916739)) (lf 140754267504860)) (node (node (lf 50031738724379) (lf 1117024660258422824) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550856883) (lf 1130494775867523092) (lf 12550856883) (lf 12550856883)) (node (lf 190221820583962) (lf 7969786155846221561878) (lf 190221820583962) (lf 190221820583962)) (lf 3227943))) (node (node (node (lf 1368199) (lf 1008889888475185176) (lf 1368199) (lf 1368199)) (node (lf 1008894837821505680) (lf 7896125297933001785398) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1459208065340948484) (lf 1130511270018580522) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 127008828350631) (lf 7010510435711887654948) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 954875281389748248) (lf 2214731785) (lf 2214731785)) (node (lf 22542605918217) (lf 136353804877910) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300482) (lf 675614717875765256) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856913489) (lf 8781532989073698357310) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 7527091329569755938856) (lf 100615985488019) (lf 100615985488019)) (node (lf 1062944631225090188) (lf 16845979722) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990909030104334484) (lf 693635713455046676) (lf 990909030104334484) (lf 990909030104334484)) (lf 3285391)) (node (node (lf 981871590655615122) (lf 1117004869317263404) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642841255) (lf 1130500273559961622) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 909809593470238742) (lf 15101305037) (lf 15101305037)) (lf 3473723)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 720662262378037388) (lf 116561924227148) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 172627486793754) (lf 1130522264061280282) (lf 172627486793754) (lf 172627486793754)) (node (lf 8265145767599913156766) (lf 765696606027989018) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 42333143932933) (lf 1008908577555300359) (lf 42333143932933) (lf 42333143932933)) (node (lf 1315075283132653572) (lf 1026943872557383734) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12027664488512300269574) (lf 1130534360165761072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407411962059) (lf 792726998274670634) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 7527028272577902870556) (lf 10403111059) (lf 10403111059)) (node (lf 792726454291169416) (lf 8486484176279750525014) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854107422429315212) (lf 7453160222693544607756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 891820485338775620) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 125358554021928) (lf 2214797333) (lf 2214797333)) (node (lf 12819226791) (lf 1130534357481406472) (lf 12819226791) (lf 12819226791)) (node (lf 9076770979996205891734) (lf 1071938082557460500) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455))) (node (node (node (lf 873787397950718084) (lf 3309929) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10805829787) (lf 136353804615766) (lf 10805829787) (lf 10805829787)) (node (lf 4228341791) (lf 1130525562998865952) (lf 4228341791) (lf 4228341791)) (node (lf 9445746397716005191840) (lf 7305766425083811184672) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 918828891648401540) (lf 6198808653873847435288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229436549) (lf 981901279482298426) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564237449) (lf 1130525565549002822) (lf 14564237449) (lf 14564237449)) (node (lf 15906676941) (lf 855780691592855600) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516339658901) (lf 954875281658183708) (lf 99516339658901) (lf 99516339658901)) (node (lf 102816082665643) (lf 1117015867520712794) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 7010510422517748121612) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477912) (lf 8191327257303536304202) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 119307280490633) (lf 8634085125178692206632) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833297) (lf 1130512367516958732) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622493337) (lf 6125057705276382412822) (lf 123709622493337) (lf 123709622493337)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 53328528744465) (lf 136355549446256) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033730115) (lf 1130507971215212582) (lf 5033730115) (lf 5033730115)) (node (lf 129757741859012) (lf 7969903254934091546656) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1302663) (lf 116560313384984) (lf 1302663) (lf 1302663)) (node (lf 127004935774371) (lf 1008922878454530124) (lf 127004935774371) (lf 127004935774371)) (node (lf 99740291233317385788735498) (lf 1130534362850115672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090831) (lf 8781560002974881234992) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 30238247673875) (lf 8264916056523206393896) (lf 30238247673875) (lf 30238247673875)) (node (lf 26941055082509) (lf 1117024664419172454) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 8191264172823892541452) (lf 14430134419) (lf 14430134419)) (lf 25636356158)) (node (node (lf 85232590831888008332066826) (lf 125356406571052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550824083) (lf 1130511268542185492) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 7305766419586253045782) (lf 122610245066907) (lf 122610245066907)) (lf 3195179))) (node (node (node (lf 79790579942186610048679940) (lf 136350717239336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2617548835) (lf 1117004869988352054) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1130522265135022122) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 7010555471708161441828) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5436088337) (lf 1008922874964869144) (lf 5436088337) (lf 5436088337)) (node (lf 2751782921) (lf 1080983771564343386) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173398212802) (lf 7969714090555602108424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657386792662138960) (lf 891817186803892286) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7895918115861830975622) (lf 1026920781873332264) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288719399) (lf 1130480481410842632) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 765693307493105684) (lf 52232775720983) (lf 52232775720983)) (lf 3482023)) (node (node (lf 1286173) (lf 1080980470345105452) (lf 1286173) (lf 1286173)) (node (lf 135802505322663) (lf 1130514567211335702) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 1071939182068891670) (lf 14832738461) (lf 14832738461)) (lf 3522881)))) (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 990879889489035404) (lf 119860995981402) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998078618) (lf 1130493677161185312) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1004422578034032798) (lf 972862188887408666) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 81000834017446539126980612) (lf 126458065379430) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517413499043) (lf 1080989267109216310) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 138001460625470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234498250) (lf 855777393057972266) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161240211) (lf 8855193845887406506012) (lf 14161240211) (lf 14161240211)) (node (lf 96768366002312) (lf 1026943874704867414) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436465223) (lf 7010456379322219577356) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7969903275824812474438) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 8265105207707556298792) (lf 5972893717) (lf 5972893717)) (node (lf 1450033) (lf 1130488178260787212) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 693636811356061718) (lf 53332287348761) (lf 53332287348761)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 10671579287) (lf 125359359426656) (lf 10671579287) (lf 10671579287)) (node (lf 105015844192430) (lf 1130494776941264932) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504023779) (lf 855771897110446112) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 1026906487148216344) (lf 253969) (lf 253969)) (node (lf 8412526037914533249156) (lf 8265105217603160948794) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118760544960648) (lf 1130522267282505802) (lf 118760544960648) (lf 118760544960648)) (node (lf 1957999) (lf 8781505959779352690736) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 8043744272225569259548) (lf 117110136316053) (lf 117110136316053)) (node (lf 129205167038635) (lf 8634112174264247173210) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192781) (lf 7305703363693911605260) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056411) (lf 118754235842640) (lf 2056411) (lf 2056411))) (node (node (lf 972865490711134356) (lf 1053967668405420072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8855234388183685070992) (lf 1130525561656688652) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711950553) (lf 7305658333195195957270) (lf 16711950553) (lf 16711950553)) (lf 3244321))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954589) (lf 8043618185729653817398) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 137999850012710) (lf 14161584323) (lf 14161584323)) (node (lf 129757741613220) (lf 999887084515360800) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1695903) (lf 136351522684952) (lf 1695903) (lf 1695903)) (node (lf 127005875298467) (lf 8043744298613848326220) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 138004682096744) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 1071953475720052784) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517438318590189256710) (lf 1116987276862521384) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318390292621) (lf 16845553686) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 1071933684510752780) (lf 119311307530389) (lf 119311307530389)) (lf 141303889133792)) (node (node (lf 120407194837147) (lf 7527091331768779194412) (lf 120407194837147) (lf 120407194837147)) (node (lf 99517749035156) (lf 1130525562193559572) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224371956933029609626) (lf 855766399552307222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391789))) (node (node (node (lf 11342520453) (lf 119858848129114) (lf 11342520453) (lf 11342520453)) (node (lf 11476967587) (lf 125358554136630) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 1130534359763107882) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720617126) (lf 8191210142822503530532) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879456909) (lf 136353670168600) (lf 11879456909) (lf 11879456909)) (node (lf 26940786647049) (lf 1080987070099226720) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 7010510420318724866056) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363505) (lf 8191264200311683235902) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 8043618178033072422952) (lf 1253401) (lf 1253401)) (node (lf 4228243499) (lf 1130491476527284232) (lf 4228243499) (lf 4228243499)) (node (lf 119311441748119) (lf 7453340371076686266388) (lf 119311441748119) (lf 119311441748119)) (lf 3260681)) (node (node (lf 18143888187405) (lf 8634058105779951190060) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220161190) (lf 137998776467478) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338139) (lf 999881587628425238) (lf 6510338139) (lf 6510338139)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 4228128799) (lf 128657089003626) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 104464342564896) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 7231916398394055458848) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112710479126669) (lf 1008923970718318603) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119098552453) (lf 1117019163639726134) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430101703) (lf 138001460822078) (lf 14430101703) (lf 14430101703)) (node (lf 9224444022773874507946) (lf 7969885246033140170794) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1243006692703223812) (lf 6863008536317934354460) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 58827026571307) (lf 1117015867252277334) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 7305631306099873546252) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 1071965570347958342) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972893705) (lf 1117010366607048744) (lf 5972893705) (lf 5972893705)) (node (lf 7583703085) (lf 91268860657676) (lf 7583703085) (lf 7583703085)) (node (lf 119311441764505) (lf 6493974572352735019030) (lf 119311441764505) (lf 119311441764505)) (lf 3293463))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 14966579351) (lf 128658162745450) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 1130512369127571492) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772475619) (lf 8191237162221244547104) (lf 15772475619) (lf 15772475619))) (node (node (lf 385055) (lf 8264898033328603856920) (lf 385055) (lf 385055)) (node (lf 30239321546787) (lf 8855419042361449857082) (lf 30239321546787) (lf 30239321546787)) (node (lf 50032947060803) (lf 1130534361910591562) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856897071) (lf 7453376415266868084784) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283269) (lf 1117015863359963164) (lf 117110136283269) (lf 117110136283269)) (node (lf 1053937981860438178) (lf 8855473106447699329120) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 101553901350691461298487312) (lf 8781442889593360089100) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056413) (lf 130849266532432) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 8855473075661373751336) (lf 1269787) (lf 1269787)) (node (lf 12282405043) (lf 1130488178797658132) (lf 12282405043) (lf 12282405043)) (node (lf 9150593986187843240088) (lf 765694405394120726) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3195173))) (node (node (node (lf 319495) (lf 98966248153112) (lf 319495) (lf 319495)) (node (lf 123705863938193) (lf 8633913996089433210934) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 1130534359494672422) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 972865487422292000) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140957193) (lf 8633895965198249279512) (lf 1140957193) (lf 1140957193)) (node (lf 8486322021408760414342) (lf 8855473095452583051340) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129206509461699) (lf 5903633718300100444168) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913600174) (lf 8781650074967428808752) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 100615582834835) (lf 125356406538280) (lf 100615582834835) (lf 100615582834835)) (node (lf 130304007577765) (lf 16845717546) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 7010438369321756573716) (lf 121510330671253) (lf 121510330671253)) (lf 3219847)) (node (node (lf 102815008776339) (lf 8633913990591875072044) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309015) (lf 1130491477466808342) (lf 4228309015) (lf 4228309015)) (node (lf 14832853205) (lf 882787997316579350) (lf 14832853205) (lf 14832853205)) (lf 3326257))) (node (node (node (lf 6198790635083801870468) (lf 16644472967) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12013854883) (lf 8265105215404137693238) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 111062486171696) (lf 15369543813) (lf 15369543813)) (node (lf 1621357445551800360) (lf 7010555472807673069606) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 1204243) (lf 1026940572009185304) (lf 1204243) (lf 1204243)) (node (lf 3288670217) (lf 131956697890928) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 8781505937789120135176) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011731837104) (lf 104460584615998) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 48929945346069) (lf 8855274917277769089064) (lf 48929945346069) (lf 48929945346069)) (node (lf 7449600047) (lf 1130500272620437512) (lf 7449600047) (lf 7449600047)) (node (lf 135804250415255) (lf 8781505944386189901844) (lf 135804250415255) (lf 135804250415255)) (lf 3244301)) (node (node (lf 88521223397517) (lf 116560447832118) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 1130494776270176282) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054863) (lf 7010483408616565243930) (lf 6376054863) (lf 6376054863)) (lf 3342663))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 121506840682645) (lf 981886985428484154) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 1130512368456482842) (lf 1531963) (lf 1531963)) (node (lf 122610245099727) (lf 8191075029336124031002) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1155085) (lf 918836583665713159) (lf 1155085) (lf 1155085)) (node (lf 1351717) (lf 8486484158687564480566) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1130525564072607792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 199018987479082) (lf 7969885243834116915238) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 10403094675) (lf 1117021360649748504) (lf 10403094675) (lf 10403094675)) (node (lf 92919941079177) (lf 136355147055210) (lf 92919941079177) (lf 92919941079177)) (node (lf 990904631520952460) (lf 6272568601973985820684) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 999903577860980798) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346057) (lf 8855355982071061905448) (lf 48929945346057) (lf 48929945346057)) (node (lf 11745452199) (lf 1130522262853320712) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571270) (lf 81370840432660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 4228112407) (lf 125358688338006) (lf 4228112407) (lf 4228112407)) (node (lf 516151) (lf 137999447359520) (lf 516151) (lf 516151)) (node (lf 123710025179297) (lf 8191147090228696973344) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552966797) (lf 16644866183) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499013) (lf 8486421110491804434490) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564253893) (lf 1130514570432561222) (lf 14564253893) (lf 14564253893)) (node (lf 16175177957) (lf 972870984980430890) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 8043618171436002656284) (lf 117108525670547) (lf 117108525670547)) (node (lf 90068884478223274941366282) (lf 8486511200076538052698) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7010501415318493364236) (lf 13893198023) (lf 13893198023)) (node (lf 141303956299993) (lf 1071965570348154950) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 119307817394327) (lf 8855419032465845207080) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 104463000387596) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384921) (lf 8191075027137100775446) (lf 14564384921) (lf 14564384921)) (lf 3277083))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777241) (lf 136354878357606) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926021586976) (lf 1130534359360454692) (lf 175926021586976) (lf 175926021586976)) (node (lf 8634112179769926238370) (lf 891800694129475616) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302673) (lf 954857689203441688) (lf 1302673) (lf 1302673)) (node (lf 88859811120685952419553286) (lf 8855491099955487916090) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 138004682096720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 8781541988576371720240) (lf 7449927759) (lf 7449927759))) (node (node (lf 7822230220957683957892) (lf 7527046293573482151976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 26941055131685) (lf 136355549839472) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 7453376395475658784780) (lf 14295916691) (lf 14295916691)) (lf 7449862207)) (node (node (lf 50031738740763) (lf 819754099771097132) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388643) (lf 1130496974890811412) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 8191147084731138834454) (lf 122610379350171) (lf 122610379350171)) (lf 3260711))) (node (node (node (lf 1630343) (lf 136349643497496) (lf 1630343) (lf 1630343)) (node (lf 1008894837821472912) (lf 8043699250522946633782) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758931139) (lf 1130512369530224682) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941351) (lf 8781397866791225835556) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473609) (lf 1026932875427676184) (lf 3288473609) (lf 3288473609)) (node (lf 57727112241189) (lf 1008926177526284378) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228418) (lf 6125039683181291503624) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129856913457) (lf 891817185193279550) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171532435) (lf 954863187835404328) (lf 118208171532435) (lf 118208171532435)) (node (lf 1062946280693858444) (lf 2056272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 990910679573102740) (lf 7010483405318030360596) (lf 990910679573102740) (lf 990910679573102740)) (lf 3293443)) (node (node (lf 981886983952629915) (lf 981901278542774316) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642841239) (lf 1130507970141470742) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 7969903249436533407766) (lf 15101304989) (lf 15101304989)) (lf 3506491)))) (node (node (node (node (lf 548875) (lf 3293521) (lf 548875) (lf 548875)) (node (lf 990879889489084564) (lf 125358017249356) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911276715) (lf 1130525562596212762) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708973726) (lf 792718202181648410) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 42334217805837) (lf 1053944574500093959) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119098552483) (lf 1117015865104793654) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736546106338197510) (lf 1130511271360757822) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962027) (lf 7969786166841337839658) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 954855490448588828) (lf 12013723795) (lf 12013723795)) (node (lf 96768366002340) (lf 8634058128869695373398) (lf 96768366002340) (lf 96768366002340)) (node (lf 1062970472097415308) (lf 675616915288408076) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056371) (lf 8781560013969997512772) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233365) (lf 1053958872312397864) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040452263) (lf 81373255860236) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061472918) (lf 5903651740395191353366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 10805829783) (lf 1008926175378800730) (lf 10805829783) (lf 10805829783)) (node (lf 4228309039) (lf 137999447556128) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564941984) (lf 855771895499833376) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 918828892453732493) (lf 810733705034432536) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 6641602578041397330052) (lf 125358554169402) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14497136836) (lf 138001997692998) (lf 14497136836) (lf 14497136836)) (node (lf 15906676909) (lf 7969849220534656024624) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525703317) (lf 8265060165114212745244) (lf 117108525703317) (lf 117108525703317)) (node (lf 129204361732267) (lf 1053967671760863322) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 7969759128750899150860) (lf 16040714439) (lf 16040714439)) (node (lf 16712122584) (lf 972888577166475338) (lf 16712122584) (lf 16712122584))) (node (node (lf 119307817394313) (lf 8855446054063609479208) (lf 119307817394313) (lf 119307817394313)) (node (lf 132503030800529) (lf 1130514566540247052) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711885013) (lf 6272631657866327261206) (lf 16711885013) (lf 16711885013)) (lf 3473693))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 6509830169) (lf 7527109351664846848054) (lf 6509830169) (lf 6509830169)) (node (lf 5033746499) (lf 1130511269750145062) (lf 5033746499) (lf 5033746499)) (node (lf 129757741858980) (lf 909815092638990368) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1433735) (lf 1008905282778824728) (lf 1433735) (lf 1433735)) (node (lf 100617059377319) (lf 125358554316876) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813212455107) (lf 138003608305758) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090799) (lf 972874282441506864) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650343447) (lf 8486276985408123666472) (lf 30238650343447) (lf 30238650343447)) (node (lf 1351106279510458404) (lf 1117024664687607914) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 909804097522712588) (lf 14698569923) (lf 14698569923)) (lf 17249018097)) (node (node (lf 85232590957989897477251082) (lf 1053941280394788908) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 99517816152213) (lf 1130512368053829652) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 855766397941694486) (lf 122610245001371) (lf 122610245001371)) (lf 3244331))) (node (node (node (lf 9739988966106397196292) (lf 918828891043889196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2885984291) (lf 963886880704348214) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1130525563669954602) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 7969786163542802956324) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436219409) (lf 125358553890840) (lf 5436219409) (lf 5436219409)) (node (lf 7046766631) (lf 136354073313370) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 8191075019440519381000) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138928) (lf 8781541996272953114686) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7896026202252887867526) (lf 8633895973994342301736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228259887) (lf 1130484879457419272) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 7010555462912068419604) (lf 48934106488855) (lf 48934106488855)) (lf 3178761)) (node (node (lf 18143888236565) (lf 136353670332460) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322647) (lf 137998776270870) (lf 135802505322647) (lf 135802505322647)) (node (lf 8265136760400524181660) (lf 8191327228716233981974) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 123159530864736) (lf 1302559) (lf 1302559)) (node (lf 1126004372998013082) (lf 1130494776672829472) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 7010510433512864399392) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136398098442) (lf 16644735111) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125905692565667) (lf 136354744156214) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 1130522266477199422) (lf 13893165251) (lf 13893165251)) (node (lf 9224444023324234498218) (lf 7969849217236121141290) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7748434236364146507923) (lf 1116985077033926684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96768365985928) (lf 8486511197877514797142) (lf 96768365985928) (lf 96768365985928)) (node (lf 6376005711) (lf 7305604284502109274124) (lf 6376005711) (lf 6376005711)) (node (lf 1126035161941164210) (lf 909835983359918150) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214797321) (lf 1026938374059638824) (lf 2214797321) (lf 2214797321)) (node (lf 3288719401) (lf 87970325725196) (lf 3288719401) (lf 3288719401)) (node (lf 123709622509781) (lf 693636812966674454) (lf 123709622509781) (lf 123709622509781)) (lf 3211543))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 12819095707) (lf 1053965470187470944) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192414) (lf 1130496975964553252) (lf 105015844192414) (lf 105015844192414)) (node (lf 15772459235) (lf 8781505950983259668512) (lf 15772459235) (lf 15772459235))) (node (node (lf 647185) (lf 1116978479695626264) (lf 647185) (lf 647185)) (node (lf 8412526040113556504708) (lf 8265123232001670463546) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14497136776) (lf 122059347443786) (lf 14497136776) (lf 14497136776)) (node (lf 62129856929895) (lf 7305793455477668479024) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516339626117) (lf 8486484144393913319452) (lf 99516339626117) (lf 99516339626117)) (node (lf 129205167055019) (lf 8855473103149164445786) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716473473078771788) (lf 792710505600253964) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2056379) (lf 1071975465952673872) (lf 2056379) (lf 2056379))) (node (node (lf 972861642219094152) (lf 1080989266169692200) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1080961229026328720) (lf 137998105378828) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272217) (lf 7969741119849947774998) (lf 15101272217) (lf 15101272217)) (lf 3277089))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954585) (lf 8264979114614571089974) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 1130522264866586662) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 87967910199328) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 6863008534118911098904) (lf 1695919) (lf 1695919)) (node (lf 127005875364007) (lf 1117010369022967884) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 5534689829625983565832) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 972874283515314224) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546404981246148614) (lf 116560313516072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 95119232770189) (lf 16845586458) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 8781623033578455236620) (lf 117112149942421) (lf 117112149942421)) (lf 3162371)) (node (node (lf 102814874558611) (lf 1116992774689177644) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148048020) (lf 137998642249748) (lf 12148048020) (lf 12148048020)) (node (lf 9224362949183415074970) (lf 8781505945485701529622) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178801))) (node (node (node (lf 10268844169) (lf 123157383012448) (lf 10268844169) (lf 10268844169)) (node (lf 12013838499) (lf 1080980471016194102) (lf 12013838499) (lf 12013838499)) (node (lf 13758931077) (lf 1130507971886301232) (lf 13758931077) (lf 13758931077)) (node (lf 9076870067985174806694) (lf 855774096133701668) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 8043744270026546003992) (lf 10805715081) (lf 10805715081)) (node (lf 2751766537) (lf 136354475966560) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 7305658325498614562824) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753663541484) (lf 909831585313407038) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 18143619768341) (lf 1026922980896620584) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468971) (lf 1130493675550572552) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 855765298430066708) (lf 122610110881991) (lf 122610110881991)) (lf 3293449)) (node (node (lf 1279039888305635348) (lf 8855491092258906521644) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1107989974220161174) (lf 1130534358420930582) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338135) (lf 8781650060673777647638) (lf 6510338135) (lf 6510338135)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 6375612447) (lf 131955623886960) (lf 6375612447) (lf 6375612447)) (node (lf 4228341815) (lf 1130507970812559392) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 7305703374689027883040) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 1035945568885194763) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905692598437) (lf 8855491097756464660534) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503843527) (lf 1130534361105285182) (lf 15503843527) (lf 15503843527)) (node (lf 16175177963) (lf 891806191687614506) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321931657363) (lf 7527091322972686172188) (lf 86321931657363) (lf 86321931657363)) (node (lf 58827831877675) (lf 1080989269256699990) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 720652911562194956) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 972886378143219782) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929301) (lf 8265123222106065813544) (lf 88520954929301) (lf 88520954929301)) (node (lf 7583703081) (lf 1130494775330652172) (lf 7583703081) (lf 7583703081)) (node (lf 15101272279) (lf 7010483406417541988374) (lf 15101272279) (lf 15101272279)) (lf 3326231))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 14966841503) (lf 131956697628784) (lf 14966841503) (lf 14966841503)) (node (lf 516145) (lf 1130514568150859812) (lf 516145) (lf 516145)) (node (lf 15504007363) (lf 7453376406470775062560) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 1026913084218081304) (lf 647199) (lf 647199)) (node (lf 56628540153895) (lf 1117012566838296634) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829040083011) (lf 138003205521488) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449960551) (lf 891809488611885104) (lf 7449960551) (lf 7449960551))) (node (node (lf 6641530511650192507012) (lf 8634112140179386712092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1053944579064430763) (lf 1117021365481586784) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12396716473473078771728) (lf 7969849200743446724620) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2105581) (lf 999917871512141912) (lf 2105581) (lf 2105581))) (node (node (lf 32437673631771) (lf 1117019162700202024) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550840499) (lf 87970862596116) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 765694407004733462) (lf 1794139) (lf 1794139)) (lf 3326245))) (node (node (node (lf 581639) (lf 819738704125280280) (lf 581639) (lf 581639)) (node (lf 725166411895472272) (lf 8855274924974350483510) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14161633475) (lf 1130500274902138922) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 8781623044573571514400) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 1116992773347000344) (lf 2214731789) (lf 2214731789)) (node (lf 8486322024707362447494) (lf 1117024662674341964) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 129207314800843) (lf 7010438362724686807048) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317645164718) (lf 1071953475720249392) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118207768879251) (lf 1053941280126353448) (lf 118207768879251) (lf 118207768879251)) (node (lf 792728653582860428) (lf 16845766704) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573217476) (lf 675621313334919188) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227907)) (node (node (lf 120409073901723) (lf 1026932876769853484) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691307031) (lf 1130493676490096662) (lf 3691307031) (lf 3691307031)) (node (lf 14832853197) (lf 891795194960723990) (lf 14832853197) (lf 14832853197)) (lf 3424567))) (node (node (node (lf 106507) (lf 837769590141796359) (lf 106507) (lf 106507)) (node (lf 15235080355) (lf 8634040096878999814198) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1130514568956166192) (lf 125908377247941) (lf 125908377247941)) (node (lf 197919610052648) (lf 7969849215037097885734) (lf 197919610052648) (lf 197919610052648))) (node (node (lf 1543675923) (lf 1026943870544117784) (lf 1543675923) (lf 1543675923)) (node (lf 7046832169) (lf 16644866260) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 8781541966586139164680) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541424) (lf 1071961172301447230) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 18143619768329) (lf 1116994973444030504) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702699) (lf 1130507969201946632) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 891794095449096212) (lf 122609976631495) (lf 122609976631495)) (lf 3260685)) (node (node (lf 121506840682651) (lf 981884786405228598) (lf 121506840682651) (lf 121506840682651)) (node (lf 450601) (lf 1130496975293464602) (lf 450601) (lf 450601)) (node (lf 105784551419033653416149022) (lf 7231844337501482516506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443))))) (node (node (node (node (node (lf 548871) (lf 3178833) (lf 548871) (lf 548871)) (node (lf 121506840682637) (lf 1053944579466543162) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576050203) (lf 1130514567479771162) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099679) (lf 720660609754202138) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 24740152582149) (lf 981886979388424199) (lf 24740152582149) (lf 24740152582149)) (node (lf 1315075283132653602) (lf 8634058111277509328950) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1630279) (lf 138000521297968) (lf 1630279) (lf 1630279)) (node (lf 131407546245323) (lf 8781650069469870669862) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013707411) (lf 1117024659184680984) (lf 12013707411) (lf 12013707411)) (node (lf 97318121824393) (lf 136355549708400) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062962225558880396) (lf 6493929530858903093260) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 8781650082664010203198) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 981901278274338856) (lf 5972893719) (lf 5972893719)) (node (lf 12819226795) (lf 1130525561388253192) (lf 12819226795) (lf 12819226795)) (node (lf 8191327264458147414166) (lf 1071938082557263892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 6375596055) (lf 1035945574119817302) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 1130522264463933472) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214564942040) (lf 792721502327144480) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 774704907479523460) (lf 1080990361923141643) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125906229502117) (lf 8633995063081749282874) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277897) (lf 138001997496390) (lf 13356277897) (lf 13356277897)) (node (lf 16175177933) (lf 8781623050071129653290) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 1026922980091314204) (lf 117110136283283) (lf 117110136283283)) (node (lf 90068884532267570048622602) (lf 8634085152666482901082) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 7969732107153134878732) (lf 14966972619) (lf 14966972619)) (node (lf 140754200477912) (lf 111057654382666) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 119307280507017) (lf 1026943871617859624) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318390276241) (lf 1130507969470382092) (lf 97318390276241) (lf 97318390276241)) (node (lf 136903762043033) (lf 720658410730946582) (lf 136903762043033) (lf 136903762043033)) (lf 3293467))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 53328528777233) (lf 1080992565509881962) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 1130496976098770982) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 8781541979780278698016) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433745) (lf 1026915283241369624) (lf 1433745) (lf 1433745)) (node (lf 88859811120685952352403462) (lf 1117021362931449914) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 1130525566756962392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 909823887121399856) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957885309060) (lf 7895981175048344272936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 26941055131661) (lf 8855491124144743727206) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 891789697402585100) (lf 14698602707) (lf 14698602707)) (lf 25636487262)) (node (node (lf 50031738707987) (lf 918833291573428268) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 1130500273425743892) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 792716004769005590) (lf 121510733373595) (lf 121510733373595)) (lf 3309863))) (node (node (node (lf 1122313) (lf 1035920280117379083) (lf 1122313) (lf 1122313)) (node (lf 1008894837687255184) (lf 8486421108292781178934) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14295802051) (lf 1130514568553513002) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 7969759141945038684196) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 8855355973274968883224) (lf 5435957257) (lf 5435957257)) (node (lf 3288670247) (lf 125358957035610) (lf 3288670247) (lf 3288670247)) (node (lf 1053962173398221003) (lf 7010483398720960593928) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856716849) (lf 7969885257028256448574) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782145171) (lf 7896026211044618059816) (lf 118209782145171) (lf 118209782145171)) (node (lf 1433647) (lf 16846143582) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 720657311219318804) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 981886983818403986) (lf 1008922876307046444) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 100617327796375) (lf 1130511268676403222) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 909809595080851478) (lf 14832804045) (lf 14832804045)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 990879889489084556) (lf 136353133527116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015911211163) (lf 137999044902938) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 891797395594592282) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 80999653353768227677749252) (lf 119860995612762) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517145063587) (lf 1035953270835429430) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736550504384708614) (lf 1130512370872401982) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407411765419) (lf 792726999885283370) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 8264898035527627112476) (lf 14161207443) (lf 14161207443)) (node (lf 792726454291169416) (lf 8855419057754612645974) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 675616916899020812) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 1071964470836527172) (lf 1859795) (lf 1859795))) (node (node (lf 1677893641) (lf 1080980470076669992) (lf 1677893641) (lf 1677893641)) (node (lf 16040583343) (lf 1130484879725854732) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 6493947550754970746902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 12819112095) (lf 125358956773466) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 130852622024736) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564909216) (lf 7969849211738563002400) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 918828892453707908) (lf 7526974227183351070744) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8412526040113757855906) (lf 136353670447162) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118760544960648) (lf 1130534361642156102) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906480301) (lf 8191210149419573297200) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516071190661) (lf 1026932875696111644) (lf 99516071190661) (lf 99516071190661)) (node (lf 102815948431523) (lf 1080989269525135450) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 765688909446594572) (lf 16040845519) (lf 16040845519)) (node (lf 17181909208) (lf 8781623067663315697738) (lf 17181909208) (lf 17181909208))) (node (node (lf 720660063086346376) (lf 1117015864165269544) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 797232803100295312) (lf 137998105182220) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564368537) (lf 6493992586751244533782) (lf 14564368537) (lf 14564368537)) (lf 3178785))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 87046200935750735069642768) (lf 954865387798216758) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 1130512369261789222) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 8781559994178788212768) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695879) (lf 125356406407192) (lf 1695879) (lf 1695879)) (node (lf 127005338443943) (lf 1080980472492589132) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416455883) (lf 130856782774366) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058063) (lf 999895880608383024) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 47832447000599) (lf 8633850937998068514856) (lf 47832447000599) (lf 47832447000599)) (node (lf 1351106279510409228) (lf 16845438984) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569875) (lf 972854491232206860) (lf 14698569875) (lf 14698569875)) (lf 17249018081)) (node (node (lf 85232590957989897410068490) (lf 136351522848812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12148162724) (lf 1130514567077117972) (lf 12148162724) (lf 12148162724)) (node (lf 9224371956933029675210) (lf 7969849206241004863510) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260715))) (node (node (node (lf 9740061023700435124228) (lf 112162266734668) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2886000675) (lf 981901279213862966) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 138000118644778) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 792723701350400036) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9731940489) (lf 1053958871238656024) (lf 9731940489) (lf 9731940489)) (node (lf 57727112241161) (lf 125359359688800) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 720650714149552136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792661942320) (lf 909831583702794302) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7896026205551489900678) (lf 8855256902879259574312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449485359) (lf 1130485978969063432) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 792714903646765076) (lf 52232641372183) (lf 52232641372183)) (lf 3211529)) (node (node (lf 18143888236557) (lf 1026940573351362604) (lf 18143888236557) (lf 18143888236557)) (node (lf 135801968320663) (lf 1130522263792844822) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 972859989864153110) (lf 1826911) (lf 1826911)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 2214846491) (lf 15302557876) (lf 2214846491) (lf 2214846491)) (node (lf 1126002723126591642) (lf 1130496975696117792) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690018385) (lf 747685506053357600) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112709673787525) (lf 981902375571374166) (lf 112709673787525) (lf 112709673787525)) (node (lf 125906229436579) (lf 8634112154473037873206) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430036163) (lf 122058542137406) (lf 14430036163) (lf 14430036163)) (node (lf 9224444023324234301610) (lf 8191210146121038413866) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 1008905283047260188) (lf 1220629) (lf 1220629)) (node (lf 1400875) (lf 8634085150467459645526) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 6493974566855176880140) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 8781560015069509140550) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233353) (lf 8486466136592473571368) (lf 48930482233353) (lf 48930482233353)) (node (lf 3288703017) (lf 1130491476795719692) (lf 3288703017) (lf 3288703017)) (node (lf 14564384981) (lf 8781343815899115896854) (lf 14564384981) (lf 14564384981)) (lf 3227927))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 14966579355) (lf 136354475704416) (lf 14966579355) (lf 14966579355)) (node (lf 105015844126878) (lf 1130500274499485732) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789635) (lf 7305793446681575456800) (lf 15369789635) (lf 15369789635))) (node (node (lf 253963) (lf 6346436649659320827928) (lf 253963) (lf 253963)) (node (lf 8412526040113757855876) (lf 8486484160886587736122) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14497120392) (lf 1130525565817438282) (lf 14497120392) (lf 14497120392)) (node (lf 7584211051) (lf 882802289357127728) (lf 7584211051) (lf 7584211051))) (node (node (lf 117108525670533) (lf 8634058096983858167836) (lf 117108525670533) (lf 117108525670533)) (node (lf 129205167022243) (lf 8855491117547673960538) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396644407632502292496) (lf 7969786150348663422988) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105595) (lf 122052770775120) (lf 2105595) (lf 2105595))) (node (node (lf 972865490711134344) (lf 136354744041512) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1080961229026295952) (lf 1130534357749841932) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136904298930329) (lf 8781397859094644441110) (lf 136904298930329) (lf 136904298930329)) (lf 3293473))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (node (lf 88521223381137) (lf 1026922981836144694) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624729795) (lf 1130525563401519142) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 1071944679627030560) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 927837191354318982) (lf 954863186761662488) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6715398561535624495238) (lf 8265123241897275113548) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314784459) (lf 5903624711100845686792) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080995317913796814) (lf 8781623053369664536624) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84023517546408279848181766) (lf 963869287578779688) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 130303739125925) (lf 16845635616) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237781) (lf 1071933684510949388) (lf 121510599237781) (lf 121510599237781)) (lf 3187075)) (node (node (lf 120407060603027) (lf 7527109346167288709164) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 1130534358286712852) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 7453367393773962166294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211569))) (node (node (node (lf 11342585993) (lf 126455917895782) (lf 11342585993) (lf 11342585993)) (node (lf 15235063971) (lf 136353670414390) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 1130511270421233712) (lf 15369674949) (lf 15369674949)) (node (lf 62129454243881) (lf 8781505953182282924068) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456905) (lf 8265105198911463276568) (lf 11879456905) (lf 11879456905)) (node (lf 7046766629) (lf 126459139752038) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849541) (lf 8781397851398063046664) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153054011731837104) (lf 972881979022901310) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13745439023113) (lf 8486340035802906968104) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243495) (lf 1130494775062216712) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 7969849205141493235732) (lf 122610110881943) (lf 122610110881943)) (lf 3178765)) (node (node (lf 1279039888305586188) (lf 1117024660526858284) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1107986125593821334) (lf 1130491477735243802) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087639) (lf 1071939182069088278) (lf 6376087639) (lf 6376087639)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 2080595991) (lf 16644735156) (lf 2080595991) (lf 2080595991)) (node (lf 4228341807) (lf 1130511269347491872) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315920) (lf 7453277327278972731424) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049477) (lf 1035947770123173978) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517145063557) (lf 1117021362663014454) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 1130512371275055172) (lf 15503909063) (lf 15503909063)) (node (lf 15906726117) (lf 7969903260431649685546) (lf 15906726117) (lf 15906726117))) (node (node (lf 99516071190675) (lf 8486322014807327686684) (lf 99516071190675) (lf 99516071190675)) (node (lf 58827831894059) (lf 1117021364810498134) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 7969714092754625363980) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 8781623065464292442182) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 1026940573082927144) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494582086001678942224) (lf 1130496974353940492) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136904298930391) (lf 7305631311597431685142) (lf 136904298930391) (lf 136904298930391)) (lf 3162395))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 16644866228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516129) (lf 137999715794980) (lf 516129) (lf 516129)) (node (lf 15504007331) (lf 891800692518862880) (lf 15504007331) (lf 15504007331))) (node (node (lf 647215) (lf 8633832914803465977880) (lf 647215) (lf 647215)) (node (lf 88858040197222780681601030) (lf 136354744188986) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 14898937936) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 7969885249331675054128) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7822122132367603810436) (lf 8855473069064303984668) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1053944578930204834) (lf 1117024664016519264) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14430150867) (lf 8191210129628363997196) (lf 14430150867) (lf 14430150867)) (node (lf 2105565) (lf 1071975465952804952) (lf 2105565) (lf 2105565))) (node (node (lf 32437539397651) (lf 8855491090059883266088) (lf 32437539397651) (lf 32437539397651)) (node (lf 12148170915) (lf 1130491477332590612) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 7010555464011580047382) (lf 52232909840411) (lf 52232909840411)) (lf 3162407))) (node (node (node (lf 1122439) (lf 116558434197528) (lf 1122439) (lf 1122439)) (node (lf 8264866511433774596240) (lf 1116994974383554614) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15235375299) (lf 104465013653546) (lf 15235375299) (lf 15235375299)) (node (lf 1612349146718330918) (lf 8781650066171335786528) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 3288473613) (lf 8043618169236979400728) (lf 3288473613) (lf 3288473613)) (node (lf 8486322024707295297670) (lf 981902380738756694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 7969669054559328321544) (lf 129207314768067) (lf 129207314768067)) (node (lf 1076488969238724782) (lf 8191237178713918963774) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 100615985504407) (lf 136351522816040) (lf 100615985504407) (lf 100615985504407)) (node (lf 1062946280693907620) (lf 16845881406) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573217428) (lf 675621314945531924) (lf 990910679573217428) (lf 990910679573217428)) (lf 3252619)) (node (node (lf 120409073868947) (lf 8486421102795223040044) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 1130494776001740822) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 7969885235038023893014) (lf 14832853149) (lf 14832853149)) (lf 3227961))) (node (node (node (lf 221195) (lf 963870384875814966) (lf 221195) (lf 221195)) (node (lf 12013887651) (lf 8855401025763917086774) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 138000521101360) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 8191210143922015158310) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 1117015863091527704) (lf 1812111379) (lf 1812111379)) (node (lf 57727649128457) (lf 1053968770869837926) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 1071931485487693832) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663525040) (lf 8191327250706466537534) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 2214797335) (lf 954875282463490088) (lf 2214797335) (lf 2214797335)) (node (lf 11879702695) (lf 1130512367248523272) (lf 11879702695) (lf 11879702695)) (node (lf 118211661586583) (lf 891794097059708948) (lf 118211661586583) (lf 118211661586583)) (lf 3293453)) (node (node (lf 86322065875085) (lf 125356540854326) (lf 86322065875085) (lf 86322065875085)) (node (lf 450585) (lf 1130500273828397082) (lf 450585) (lf 450585)) (node (lf 123710025195735) (lf 7453205266386399789082) (lf 123710025195735) (lf 123710025195735)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p44626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41741af806316d21cec3848701018a085411e8239046a08bc4a6808106ea418c4bb82e105b2417c021807b014e083408e802b093219aa831cc3717ba2fe46098c4101d2148c830817f205541860f581ed014e012c5e0497796d20e2c82e894d06ea02041178235047208f410a80c50e720d7c4bb8c1917fe2f8c6428523206a2dec02180a703d605fc815904d81d631fa815c059205540d602c803301c605f40358fff81823f667ff876c92ef2da41c5905d129a09b41178235047208f410a873906be0d147ec873508660f5c4bb4fd981d203b4612497786ea0204399873108862fdc5ed8c2b0202016429189f30182308c3c38f930ebe30843cb856f02b125361178235047208f410a873518ba2ff45f08c6d182e0dbc03f810100b2148c07480c10f0e1d7c3cb904d0865001e39c838b20ba0d7c5b487330e62006c01280292052253482580c501a6085411e822f0156029c27584ed03d6001c11c8976800f0094814808106ea3f6400382f117fe321463e81010a4616fc34084c9206a072a4f9c37501021ccc398851d0d0227cc19287cb0eb61e1406080e917ee16fc6154007986e2fe46098c41187a04040748006a0bf0bc417a8b7a9fb31ce41c5905d06be1cd47ec843b07d22f8c1788bdc9fb3009481480290e661cc4069823d047213ac7ec494d8e6a253416484329fb32f8c5ee8bd917d62fc41a286810b7e27ca4bbd05f17c1253600d8739071641741af8b690e6a10d41f482d3129a41844bb8be120ca02ac2768fd920c5419639a80c5086d418e01487330e6213ac0129029071641745fe821f0036018c05380d703d608f4117905ea0c31ce439b873113721ae437d89be92ef1cd418e86bd12ed2536398894f0d7a253282fcc1718ba2ff46368c6701d20dbc03f8101000f148c2df8006a0bb1cd439882790681416e32a8492a0b31cd482bc235086d41561c38436a0a716140b5505186d6016c39a80c10f0e1d7c21987c307ae0afa827c3d7086541361eb817f02a1412e39a9030a093087c0a8504783f640ba822c05f00f5410e42487a0a0831ce439a873106c20d941c3903ca07f1cd47f5c0c51fd540f61398340a07714446624f5f89da1ccc3988f9309f632bc6518cc500ba144c22487a519a2149c30786130c2a159c7af4803908e1fc23d2c51300ba088c06087830f0e1d5c3af88070fea14dc2f8848a8ec721243c2400783961e843d2875b0ec61e1440180c1000e131281cc22f206f1cd41c08436a06b1e9441a8802a02b40543c550338e6a10da818c38b086d40be39a873303c9252e386870100c2018c1fb894aa05b1d5c3b6806aa057040406087830f0a1e1c3ab875b0ebe1ebc3d08797049e072c2f88152a05308d47ef5027820605a2812c75f20471dc403850218f32407e41a87c4a03b0544035901b8f26211c3b6501990921e4280bcfdd0865405615f90138ece1f1a808c1e9004e13ac06a8436a01f10dc806c38b07ed402e428882f909620ba804c7c701821d9c3c550038e6a1ccc80150078e6a1cc415bc38706790abe157801b056d401613782bea007042c0f4500181821f547ffc8470f053ff60758cc49ff707ac0f681ef17ae2edc7fcc04b014d3fde39987310a3e146c7faccaf1f2632ea4a5c7350196033421d48b78e661c2c3808949116e17dc2f98947129616842c44ff3818a031c21d4ff180c60e2c7f7c27105ad3fb639b87010e5120fe031838b04e20b623b5c76b107d3fae06384369fd31ce43848047009219427f3c01d00520ab27f0c73b0e163f827f2c0f500f53f8e23985029fc311dc2ae4fdf8e6a1ccc0f44fdd8e1a1c041fb44358e6a10ce21a80d108653f6e39a8731071e1b7c7ecc0d3086d3f5e2388fd58bce157213ec5990e5509ee13d827d0e293f4e2d687269fa309143104fcf82c20fda7e6c09b0a193f2e0958fc987760f427ddc23d1f7610da7e3c5a30e593f162d18fc38e361cb27e0c74d0e4d3efe13b802a9f7b04ac7dc4fbb81aa18427dcc3bd07a13ede12b812d04193ed629f859b0bd204b42af4fb3877a04cc1e84fb180a20ac27d7c7170e513eb607c83ae9f5717941074fa98e6a104c20a83c906753e9e01280270c893e96140838906753e8e1c38338909f0e1419d484d909a213c41c4fa18c963e7e3a0855c9f3b09d413984169f37104c20b82731f330e1c19d4f978b0615f408a4f9580be03dc184807a8b1b115c2c64f938a4a115c2754f918e9e1cba7c7c39f0f7e211c3ea44178e6a105a305c52b0476160c3054f8d8192034c12f4f8b8fee3e2641a87989f0f0ef41e74f858462183a7c1c0cf005509de13a82770e293e0629384ea9eff1c643044f7d81ea08b40d1825c9ef71bd437f83831ef314bc06b4f77821215427bac5e30a113dce381870f0b113dc638b872c9edf144429d4f6d804e114c22a8145079a1c527b5c19d1ed3040c09f4f678bc61432133c0c30196098a130c267018a09827b2c5b30e5d3d8e06882629ec303e41da4f5f891614dc7aec7f11eb7211c4034f59823e0a4c0154f5787061b722c6c52509c5161e2c687050b0d3d565c085bf170d183615086528c13183406986089ea70aac14b802a9ea317ac3a14f4f87120cf27a6c27906713d2e427884c9e93044c0f14f478e1e1c14338866b071a0b5a7a2c5430a8a00aa7a1c279070a0b7a1a6c39b0699) (q (ReplayFast.packedGroup 6 0x1cd4399906717fa31946348b790a421b9c59a8ac3038a41ae06087830f0e1d5c3af876d0fea229e835806e8163001c7ee87010e1219d411c900316d227cc1b782e10e721cdc39a87330e6202c483286fb215e229c5a38b3515861b0485a84ab216e0e1c5fe8c6518c6071422490bd818212343c390bb90861fd285cc7370e021ca45a550b7847240ca85ac7370e021c9c5a550b186aa0cf2857c6e70dca330a856c7c7103a1fe2832c0811fba1c04384867506de1ce439b86fb18ee41947cb87bf0f861d5c3af87d50f0e42b43738ca7181233042908223018142b639a8731168e2b0c18e839ea0cb02041b787350e62314c5fd8c570a2e1b9c1118b471586030418e878b0fb20e7a7eec05b00ba313a63bc08106de1cd4399873118ee145c3738b47166a2b0c18e839f0faa1d5c3c187bf01823e5c0e28bfa98ef1ccc6298ca71f2e148483240b181de001c11c8b6913e60dbc1708733016202d40768c771fba314c6538f9720cb1f1c3b387f9091a124422685671962149c3094fdd8472018439a8c6918a6329c1c3843b01ae0f5c29382c519621f1c22687670ff2123263bc0ed01620dbc17087350e623f748328c7718d2314c1c382c1215309a41a050658e6a1cc48568c6c9fbb03b466080ed01620dbc63b8c531f2f09bc1604c7781da02d405887c70ece1fe4653848d092211242b48ca1095632f24f9c2e1000e2da4624805b06f241dc7ee9065214608e480190af17fe3174137831318fe03ac60c81a313e6321485a82c10f8e1d9c3fc8f9718f2123424884490ad231dc2558c809f2f312485a87330e621c243808f9318fa19b434085bf166527ce11c900300c20de402d870d13e61fe43b387c721420b041eb865d02d205bc63c81031f2d27ce83b805b13e614ac2938c7918fa1974852c44d0919428e00390178e6a405a844c44d0ade124a832cb6920ee001c624837900b60b848328215047208d45f18bff00fe428a832cfdd000e31245b490a9215e317483280d52162422485250b184de0de402d82e121620b0485ac659190d42ce3999080a163400c5ff907706f2016c3e187c70ebe1d9c3c387f90182088c64289f318fd41960038c4916d23f748578c5d04de42a483b837900b60b8439a87330e621c34384870108760f5c4a5906507ee0afc06b90030f862ffc3af87870182088c642852b0a4e19d463c8c7d0cba1a0456081c5166542be39a8731215b0e1c19e8355061942ae32e848ca1531cd4398807f01022ffc62e8fdf070e429e0128340a14b2f8c83b837900b60b84851c0c10f0e1d7c3e183dd2143016c39a8731057e40141348c5d213f0e1c1a05089a112417c84cd04718313f7639a8fdd0865422610b821917fe400c5f150818b06184a7eec00716d23f7463f50778e661cc428e852120e331f47c98c78a09b1a0422685bf09953f766249041200e3174137837905c2016c1eb82bf0f861d7c3c38ba300fa038428b80c1042a3f748018bff0446321402d807d0a2e0de43e1875f0f0e038406082150f8e1d9c3fc87c10eb61ffc4f985270a5631f463c868109e2113426349f38a2e016c39986130ace160c63c865d0921001e39a838b213e2da48269089000e0e2c39a908f20820e2c39a8433086e0f5c1f4823d046a27cc8388ba293e70dd404082e121320d1c06f908520ee148c02c80c10f061e1c3ab875f0faa1e5c1cf89f30dca420284acf93195541360039041200e2da45cf90952099427e10a8436a113001c820900707162da439a9089173e423c826509d8f2e054284dc0fb020240a45fe509180f601145e2504d98ba037c03e836f07161cd460b8433086e0fa410a823d046a2f84636904d17f942265b4800720820e2c031873501020dd48489095086610dc1eb83e9018a085411e82352132421429180df068e41dc02c8375010203043c3875f0f2e42240a889f302023032844c17302f205fc5df908b211127ce02c87330e6205440ab800f020215bc4f98c051f26301a84ccb9717222ecc5c980e900b205fc2919097820241d284ac38b0e6a423a849c06b00020542848cb69000e0e2c39a8ba320e2423e1178436a117011403d507186ea02041c58735183210cc21b80dd07d2085411e823517c632145ff904d82fe148c0f7902a800f001c1c5905d16d21cd4832904b042a08f411c8235045e10cc1eb904d060a41c45ed844317c541c6838852320ce01648458c1917fe31745bd817f02020dd40719074a11b41f4060508ba0ce0dbc221908980b22fdc5b9810101ca060c83ad0750181420e4218796a0e34214642504da0e24174138806305b2420c826508788863082842c4431855420e39b87390e661cc438487010dee19ac7c98443182e30b461186e50d0226fa840cbf302fe30b283fc7390e6e1bda83ec79720f7210c3c35071a0ba09c4026806305c20b64838904ca0f3110c5fb507788862f6a83ac78920e73e240a8507185c21c24380866b20e20bec17e8b88a0e31ce4384807b093212a4253802b0366192c08f82b2a09b419c60c8bff18ba2f8c642837500b204040bf852302a21e5c3af8787209a03023ecc7670fb141be17d8b70a0db087c1118bf0a0d7001424650698d022faa833c07f01022ff2831c0ed01ca2e0a003c38b0e6a001c21b505f97fe087c5f1497784063fe24a6c8470f25001e00387390716) (ReplayFast.packedGroup 6 0x1e44600900317ca01641a1913518c20c648a58c4b200a1f1c40e879b228a1f9c3f6885901f604145e4817902a2089c3a5514b868644d463090030e1a1c041fa914b18ea0d1c5d38443227630728a5c70d0e620c0c1e78a008f2310848a5879107ae453c80183dd17c94526648851d193944d6398873522911e4680183d7229e2f9402c83430e621cd4625915318720c14138830316fa0cfc63a913303063184072834700d62e9c3b7913110922f243c880fd2269454e3868285079e454638087370e621ca4524514f8e6a44b48a6c2350875452e2108c0107ae10d28a4c33f067a00940688fdea28f09a419f51458842102a8a1c10503d1450601a806ea27f10f45ff513d87b22fea89dc22b208d44e61fb8fdb0606001a89bc349068e30e41848c74a00708cc80151358e661cd48988bc9023207ac0f281e7018a006405351318e661cd489851338e661cd40178031174e2f24898c10503fe079a897c51f0a36145486c8c06a0b34164896c38f070202c2895c38f086d44a6213840aa24f03c44bb508582fa05dc5df9047171d25463c888490edd251e1c987312226251c5b49085129e1adc83f8950a2472ff43408c06a10b0e4c4a3800705ce0bf462c501781ea068c03d49478e6a0e3c4a384369eab3d545b849498e6e1ce4398852f2205251e1c791130e661c04398870b01a608e411e822f0dbe405c333858f210a448c4a485f7128d449608090e2a2470bf42218c2ca2271cd42199113072602c41c791218e1a1c0439a83f7223f08e421b511d8e121c04398911b8ce21b7a88cc36906d6311a88bc00300dd4456297860ea2270e4c7ed80b0a223113400a4fdb8e6a10cc1688fdaa21f011488250e58a3e146c872510d85e630ca885c0ef216940a60829028a21303147fc5107a20e44245c781ed172544260f981ef1775441e5df8bf703e22e5a882c05f0e6e1ce4398807b0192440e37f86daa203308c10c8beaa1a7434c5ec821717b541ce10a8c17042e08645fe900317c11b1683986c4a1db054408080fd17751b1602d87890f8a030436282c6a14743b48518b9ea1ff03bc03d50fd8a42147428b90d9196143ee399873118ce3e4c632505184de414287cc3870e6a1cc41a0826920a143de137865d058d43d602d9005058a197463250f390861f0a878cbe1178a2de4877c17702a143b61a58347186943ae421877093e7016c17489f2a1d31a0462850e78e661cc428e852121cb31447c98c4ea1c70164060907d02b1438639985670ade184c62b50df81da030286ec0d30875436e1ee8a96a1b31ccc3988f93194d435e07480e516e52ed639c87370e621c2438086f70cda0e6c5a38659176a411c60750d584d60b02869c219043e2fda851c34517312a763988a9d0d722a5a058c0b1214527ce018806a8ebf1cd43868701045e0fdc21d40b18e6a08e482a80b08eb7314432e8ca4816302c4003875f0eb627cc628507b90921de2800d001073d27ce0038b690e621ccc7c990cc8eb72da400380b10ebe1d6c4f982e120f62da4868c65d0cb232b2867c3d720094326399873117f6301c32e8f9318091d7e11c90030162001c5b4875f17f61964607475f96d21d6c34082390162001c864875f18ae42cc866cc4f0cae3162864cb69047202c432e90c916c242cc5b350cb994e42cc66050c981622da43ad86810ebf1ce439b87330e6216fc35c86f7166d1d6e11c900320ce02c45b489f306de0b8400387350e661cc46238bfd00b619746328f932166432c6338c6d0a3a088c2df80c10f0a1e1c3ad875f0ffe1f0c864904f057d432639887330cba31947c98c670a3a004c35e84ca9067013405340b18472400c5b489f306de0b8400387330e6202c47c990b3106643246238c6d17fa319c29180832196016c11c90b318da1cd411180c10f0e1d7c21987c307ae0b12865c0ed18d1432639a8731070e0cf41a0828d061920ce11c80b12166400c5b489f306de0b84003883320f61a048658bfb2192315a865c08100b609bc7cb87c1864a1f0442487caa1932da400382e113e602c483d86810e661cc438487010b7e19b4599507b810208e485987310e663e4c8018c0718a232dc111826f0a4643248284833873620ca454d07b0f8520ce859900306de0b84865851d0d021b1c419875f0f8622a462b805b1f2d22a617087390e6e1bdc399873111522cdc7cb85bf17f5432e04090b30e621ccc7c9900306de301c6288cb700b63e5c29182230f861d7c3c380c1219303b465850b38a5642ca7c7cc5117023e5c0728f8ea18f085c0f780c1012243163c188470eed42e602780aaa16b010c05350658e6a1cc435b8ac0927f1cd43998b351586070c49f50638e76010c02282108163001c38087090cea2da44f987390e6e02c4820900720c61bec63486e721711d5e01788a700de0b043b680130eae1fc424650638472400c058800716d227cc170906501da037c5d740b1800e08e480189f305c22da405890b520c6419285fc51d0a4232923b3d0bf1f2e1f1c453876717021fe485250bf8e6a1ccc3988bfb18a21a042268ac1166612340e287698ff603043b4878c914f1efc3e387570ece1db43fc88a6a16b001c85a8fdd0e021c2433a823920062da44f982e1217d430e3af90c18f0e030285fc7390e6e1bec85750b58e6a1cc41c3833d06aa0c2a857d06306de))) (q (ReplayFast.packedGroup 6 0xe048a651798202087c040840707be07248a990830f451d8e00a80c10ec61d6281ec7310e6a30dc81e8c5ca2ef0e0c36f5175a2ea30424b6c27312d945d62038c72a2e71fa43fd51718e621cd41a9833ca2df4314060516d84e60ab28b5c8490f0a03028b3c0c122ce14da8b4c0c10a7a459e7ad8782a2cb0e0c37a495192a2046289dc0e301b6305489d8b9ca2c7085481790d2a2c331742038c74a2bf11a47a9496d8e621cd41a8833e920705dc4814197832e25b28aec05122b709c41564ac78e121c043988ac6a2af101c0e449278e6a10844934bc180ae036c8ab4b8f805e00c45e08b8f10662f1a8acc0c5075d455e047806d22ab43ac3bd5153820205428a8c4070645453e2f885c2a21f018c40950858d9e1cdc39c86f4a0f31cec399873506fe0ebc06280f303ca3f7c0828212832306440c28bb8a0df0dfc1d7500f8e721cc439a8fe586ca0d8c613c37d06812eee3988735176925763c580c10a2a146c28f90d918451f8642587e092831ccc39a81e50e763f7c0828213010a400c8428bb9120706245ed43198632400c21a870d0e021cd41fa83f7046a40c218cc31912ba2ffc8378fe517ee41e44ae8bff184e2eec18c82e10e761cdc39c873100be011403d90ff018e083c8878c0918221bec3738903048625027f2d079184e2eec18c82e1201e2dc402f80451fc941e64ae8bff184e2eec18c9079035241ba83cc95d20f22ffa4aecc27177610d418c82e10e1a1c048a7805f008a03dc03d81ab033e25741fa514fa01e2dc28a5c799106a1fdc24851458fea123289cc70d0e020fca896c80f22531fa43c0495d98161cec38087370e621cd4385903907022fdc21b8239047a2f6460685890c562572807d00f181d1dfe40e877ea22700bc0198b9321172fe482cc0f306b20eba807c301063120ce079835910653fbe81c8bfe9fb316d42d28608984f045c38683d122a12ed613c838506812c5e5f88a9f8e8a2fd253ec37f05ad276e380870b0b1e06942c249ab818226667ec806c92f30064021821303cd065e4bc8bdb032e2dba4bcc18503022dca4b6cbef184e05f45c2495d8ad6186458b48db818a032c84548bf8fea21a6226848a886b281c21a481386fe3fba3f3c73b01a2031411583af06b2084a3e0c8511096204a21ac3190e6a10cc39987010e6e1cc41fe8401153e2a1c46d872b0b4e16dc53e86090bee326218cc7330e1a1cc439a8319086a1f0411581e9020a25723e0c73106321cd44bc8421086a300481c822f086610dc5ff83d706ce0e1c1c5838f17fa2fec5b487c1068e2ed23ebc78b01811ede600900317c910d63988735063225e4210873106321c343db843517ee40a44ae44358f6e1cc418c8869117e1f9c38687d7086a2144425881312da045c4aec3d112b925b639987310632268c4b68161133217dc2e148698fce1edc398831910d205cc0c5819512da400c5dd8b71008a40fc03d496d97b240a45dc48119022209442b47e78e620c643f3817f117d1f9e3db8735086605243868701201e1ccc398831913461cec39b8235047a1f9c60647d78e621f5c4e047e78be617dc4d589990b4218aa3ebc7310e021cdc39585a70b6e266488f89aa8f6f307460090030e621cd418c89790e1a1c043db912907ea25b23dbc73117ca1ccc4d187010e6e1f9c3f6885902fe22fc3a585f7138226642d3872a86330c643c887b713b641643eb89cd939a307285bc4eb192127362218c748faf416463a87330e621cd411581e903ca411c012810503d62e9c5e4807d01be00dc047877910921f5c4e6834106ce0e241cf8c9d0dce324a4e6c70d0e721cc41b083d1139941761a08c60a0b3400c38687011fb70fd4503c7310e6a108450347c180b62ff4833826f0f8240124edc79117fe1edc21e8c009297016c3988735200a0afc8548bfc8f6f1e4482c911317fd1e4618c87350f2244b482b83190f221cd421983190f2244b438687010e6a10dc11c83f70e6a44b421b823d181a08e45ec821520722fdc18183071fb641745fc8b7116d22ff4833852306ea40d23c8c79108422d7a3c8c70d0e021cc439a89db07520e843c8894b20060fd452d842517ca0f743db8c4a958f19b4338852d0db51e4639a8731158a10cc21b80d3046a08e436d8b690f221ae41688ac08f232f6438687010e621cd45fd83f707ba296a18cc3190f21281e2128a5a9297300438687010e621cd42128a5b07e61ede18183cf140d1e4638087370e621cd43948ac68bf744fc60045f9884a401218cc735229644b482b83432296401c5fe831920ce252c8968791084245143f387ed10b217e41a2834917fe2e4c81c80f317ee42dc5ec90d300b205fc3db881d0f8e40145fd830716e2038c019903500d6143c3b680d7108e08f43c98c0d0bf6055a3dbd03917ee2f640bf805921a603cc38687010e6a1e6c3db90ed02ae012c05381eb223e093c071843316e20c1c1fb511f8bea1d2a2fcc3432296401c5fe831920ce44b43c8873517f2447c8968735086e2f64399870d0e021cc410a823d045e30345fb817f0bf244e454345f980b217dc2fc81570f3220d43c487c5018240140718bfb060a2dc28a5c791084230048018be500b20d0c89a8c610632452c62590050f8e20743cd87330e621c3438083fb150e453c7ef8215046e08ac64c8c1d0bee05fc0ab514f8842) (q (ReplayFast.packedGroup 6 0x7ac8d68423204208ac10a805701821e0c3c391b5108e210c5e087af0f2e0d1c0ab91b7183146e61b9836918e90c6e0f591ad204206ec18c822b046e08d4801821501a6034402b873b0e021cdc39887350e160c6c8d991b501820dcc1ba831f183a327436f86670c5a324c2c78c8f0c3615bc55951b588464084115821500ae1e0c3c3884710861ebc3cb815102ae03f48da91b78bea093a8dacb9722622efa8d9c22b2363038c8d7c0e718490c6e0f581bb063208ac10a805701b62f041a1831b01821e0c423876d00d60b8483c51ad845608dc11a8c99235710fc6154423a04208dc11a842307b632628d4c0d301a21cc428c851d195633448d3c6670dbd435e3408cb6884706241158235042a034c06880570e661cc439a90d72276312c60a90e523464694623913506820d0c012802903ce13ac0f58c510106108c4248779011e2e748b884411891108e3c28423018146960c491a321ca40841158c1502fa08d4625913b042a015c04083731355468e0178031173a44c45e1519f806a01b2872c7330e62439286bc0d301a21cc486b919d8a46145428f8ff70dbe199c65350d7a04208ac11a805721ae1fc4423876d233a00cc8cf8c1d01c605f403582f9193546861bd8c72a33f0f6c810519da04208d48ce83db1871467611a90211776461c1eb81bb0632034c06880cb0e6e1ce4398827105ae0b7c181919d23361a04881918ca33b034c06887330e121c043988f930cd6466436d519b87b632428ccc7370e721bfa86bc3d7204208d402b90d707b6416a8c4c0d300ae1ccc3988c3d1f2613ac61d84470ade122a82dc0d301a2032c399873119223e4c2758c8f0052111c2b7905b05bd435e5dd902103760c6411a90d70d02461e1ed8c60a1af0f5c810823500ae435c8c391890caa42248c6866707b6323a8c6c3db1939462606980d101961cc416f86df04e231128c3c083177640841158235042a034c068873123121b7c0418bbb00ae19548448667191e30848c38c64a31332746188c73230f0dcc81a50d781a2032c02b82e105ae0b741388655211242a462282f919a542a63338c3b05f232b2810d003046a2f941158a9f887e2f6a481c65505b112f630d853c831308ac11b82352006085406980d100ae1cc40c484bd17b62f945f880e306ee461c481918901821e1c42187c320420b8c5ee896d17c209bc16386550dbe2a7a810c0d10e621cd480282bf21522f82481d003046a12f45f2822b17b611045f144bd8456019c25e890312bb038c86b8c18920712f40c49003046a1c3438082b907f606ec18c822b046e085406980d100ae240c17482e318ea321460c903d22fa20d48c791929207062411582372006085402b918d06ee29ec481817d177e30ac8988b9700fa40743e3881d12b9407606887310e6a401415f90a9182d29ee02b8775103a1f1c15f800f0006407225ec189045608dc10a80d100ae1cc439a84bd231a0ddc8108a7b185605f43ba881d0f8e401415f9093a15231b23bac0570eea1e6c8495021897a46341bb818904560854068805701c6036c5cb913122e22efc60b817701fa4014810815094f712f48c683770312085406980d100ae1cc453d88350f121f1415f82c50016195406086df232b148c7fb4a7b897a46340c49195231e29ea8cbc8a9058929ee0c49003046a1c3438082b907f608ac11b80d301a21cec38487370e621d142fb85f318621b7c338862d093e29ea8cac4bd231a062480182350e1a1c0415c83fb232546360c48235045608dc10a80570e661cd48998c1d1932038c0be806b0eda1dc442388430f261ecc0a8815701f617d48c644bd846a0bbc64d80d104560b8c17784bd0312400c11a870d0e020ae41fd81bb063208dc10a80d300ae462c8be8835232608ac11b8c2d231e33328c9c7330e6a1084529519198463e4c610518f8f6a1e6410a80570e661cd40be815102ae03ec2f8918d83ce07ac127518b988625b46375183982e25b460944bd81c630b20c4c23503120f7c8c182bb85de326a0c4c22b046a400c5ed8be5031211048bf4189a00608dc5f89187046a2f941bb822b17b6038c10a80d301a2015c39987310e6a46240608783108e1ddc0c48b91005e0aec4818bb9020a079c0f5809109da139c5f584f117d90aee8018189172200bc11b8bf1230e08d45f2837704562f6c071821500ae03448c480c10f0a21243ac8783108e1db43bb81bb06320314399873500d60b8415d84bd03ce07ac04787e786860eba25ed00304562f6c06987330e62009c07d810509d600545dc8beb097a07cc0484189a00608dc5f89187046a2f941bb822b17b6038c10a805701a246240608783108e1db48988bb90062062403582e105c62f743f38832a313020403e8be122e22e428c3c7330e62146c28f8beb1f262fa28c1c22b046a034402b87330e621cd41ef9133183a038c0be806b0eda1dbc42388490f061e4c3bc918301720dac1b88c7518c244d48b8834106862e9c012808f03d6079a8c1c235045630740be80e3046e326410a80570e661cc48c18bc901fa054c2b78c8f1f26324404191858a3603028c1c2350456307407182371932085402b9131174e01f406091818a36145428f90d9192145fe63a83df17c51f9e80187e717b945f61b8826f01021cc43c487c501820b1c32a86bf0dbe3fdc668517b8e6a) (ReplayFast.packedGroup 6 0x454a3bfc08f0efe1f1a89dc73512c310844b0509d85de33320cbc07f07be0ddc0a48215018a034402b8067046242740cb91530f3220d43e287cf203a0b8417482e31832460c1d7911984de101c873c34306454276118810100fe42746108c250462085406280d100ae1ccc07385130182438c3c187870ace211c4218609100e1f0c30a901d0a7a0b8417486e1076e306284ec23100fe085402b87330e623e4c2ba8c230c12130425f8615184a039c8b3508b981a08c45fb4a5587be464c21085ef02921c0439a870b0be617dc52a8a510b3a162282ec2c30292062406980d10e661c3438087310e6a1c2c5fd8c150ebe08c41fd8c4b18ae40842df8c511f2613ac627858f005215bc1a08c47080e10945285021884a464a7ffc34322111ed602b82e3006601aa18dc10100fe1afc0e442c382fa038c0a48189042a031402b873505860f5c219831b07be300403f87b512ba324c252802d005e00cc01a8ba718723234054883309f645fc64882e906d614443aacfff00e112960c48c01020201fc1208149047e05f4071821501a6015c39d87330e6e1cc4036876d108e1d543c9801502a6111c2b384eb0c123244318844b089a32342528c8e92bb0344398873504d209bc82e47b582fa038c10a81eb12ba093c3d988430ee21ed24aec24103121cd41eb843307be30040808149047e05f410a80570e661854304856702a61e4c423876d0f6b1cec1208189041e07ac39a83d708660f7c6008149047e17bc0be80e300ae01b4038803305c20ba43da917e8d7f1ccc3d187a1108621243cb87b102a6107e12783958ace1854304431b8e6a0b0c1eb843307b6312a161c17d01c605240c4821500ae0c6c1618bfb00fe454c3c98799108e20d43bb876d0f12107c06083951866108e01982f500d50e5607180c500ae0e54035802d005e2e7441980a718920d5488c439583122fec03f80e3018a03441708395189220cc1d78b9d068600bc4ae441f81a60344399870d0e121c0439890e721ca316c62b86df047a0fec6259193140e13046288f930ce10b0e0be80e303120854810841f17fe0b0c5fc896d17fa0dc453d82ef181d0b0e0be80e30312085406980d100ae1cc4171826b14f61dd41bc881d18221f1c161441f842a4084211817d01c6015c03f91530f261e6442388350eda1e243e286bf1746107c01782e300d540860be80e305d20dac53d46bf80ae05f410a91530f3220d43e28793108e1db407180d301a21cc435f902114f601ac1bc800300661dcc161c2c320ef195436f502185c60bbc8c5495d83de023a3b9cc7312da311235fc05702fa08548a98799106a1f3c3e2878900fe038c06980c501a21cc41378371018229ec16382e10caa0ebc36f8343064a0c8c8be86bf080e08f464e442382fa038c10a80d100ae108c03f91530f261e6442388350eda1e243e2877305c20ba417182ef083e4164621441f842a034c0688731207a09bc1b880c1058e41dc32a86df19150c6e12081890e76083c18d842300fe1cec1208189041e015c0be82150846454c3c988470eda1e6441a87c50ee60b8c17482e10f2e210c3d1810103d6034420f81cb039216fc3da903d190a0c5c11e91608f6b03448b89059188230d411e917918711dce0be80e3042a034c06880570e6229ec035836b06e20de40018033207a0b0c8b886550dbe31ca211c17d01c6062410a80d1084629ec1b5837117fe45c45fe44238312034417082e905c61df220fc1eb02fa038c0c4821500ae1ccc398841f106a1e643da915302ae093c60385670c2a3e4c3048c050ade303220fc17d01c61dcc20f84228efb422c5ff441f8f8a1e2439d82410312083c071821501a6034402b87330e621cd401a841f1f26139c27d80a5193e328419e851318c60dc4060441f8066000c0688c3d0efa0b84174841e8efb05f4071821501a6034402b873114f60b0c1bc86550dbe2da2211c05700d9107e82c8c7c86371cec1208189041e07ac0be80e30292085406980570e661cc45fd807f0202454c3c987990f2e211c41a88430eda1e243d181c903960c6c62884e709f6467c626431b80fe085438687010b7e315c11e83fb1896281c20f84c10181062606980d10e661c3438087310e6a400c11a823704560624810842306360fec89d8c4b18ae30548d191a5188e44d41a08343004a00a40f384eb03d631440418441232631248c79171106a2e743be808e8637408411582372006034c0688731177646b444d919d0635226e39d87330e021cdc398870b0102020c60b8c6721f63e4c2b7858f0c5a31a430d889a863746b45dd8423204208ac11b82352006085402b831b18c2305c071817d236603043c3895d1086000484e51b39776305c06980d10e761c0439b87310e6a1c2c1bd8c730dbe199c3168c690b1e319430d856f08522aca4aed02104562eec60b817d01c608d463091ad0846085406280d100ae1ccc39a87830f0e211c42187770eda1e5c035815105c203ec22081e718ba07ac1d791b50686023a18dd021030646cc2119021046a085402b831b000244cc0a8837321190c6e8d991ad0846408411a821501a6034406580570e661cc439a831b03ce009401380fb09d605443c98799108e20d43b687890fee01ac06082e106e60dd416c8c91193a19543339089191d0c6e11580670636257411a831b2372)))) (q (q (ReplayFast.packedGroup 6 0x1296069873101a21b7c32a8197090e06245dd9067042a1cec38087370e6a1c2c252831918022ff46078c09045e08e411e8bf70c5a163c5ec8c0d0602186c2b7906b063e2aca252c0d30e62034436f8655042a129464d822f047208f46168bf322963332252c0d30e62034436f8655042a015c25290b7203630741168be5020215bc24887f7106a1e64875c18302a5406e10a8057045e08e45ed8183060204042b780712036054a85bca55193208bc61544a581a61cc406886db0dc21b7c32a821500ae1ccc85b85ef047a4074649817d0202129424687f10fee211c41a88070f3214f41ca8152894b001400984a4a16f034c06887310dbe195402b90b7032a0c04038876d108e1fc4246844d0ebd42de069873101a21b6c37086df0caa085402b90b7047243ac8a5c101229542de06987330e62324c30d853d1016210c3fa848d088e113485b50eb81a61cc406886db0dc2015c5f6861b032a0c0429e807121d6202a8a5c05702fa15bc8a5815296bb460c5ae51a78e62469a8dac373080e004400981cf09860ca28d9c43f183146be08083db02a1460e06980d10e6e1ce439891032305464617f906b80ae41aa291c51d0a45460e0cb8007087a2d7a3afc0d300ae1ccc3988cb71f2613ac65584470919148e39987310ebe148c2908231212946067c98cb6a0b708548c080c10f0e210c3fa87330e62324482d8f9307ae323c85fc56f21c50c960cb8bbb18c2062483380d300ae1ccc398803304da005419284470d0242da849c17d22a5407e85f8caf0a3232ea80ecc9904762f927fbc7830181310e8dc836d18c1065e80f822d032e3054071818917f601fc8c1821500ae407462b90e501821e0c423880701a61cc40688ff70db61b8425e8c52832f460c06980d10e623fdc36f8655203e08b480e818900ae065c6068c2b00fe038c8498c43213b034c39880d10dbe1ccc38487010ce233047c98511196d424e0cb901d2139310e10a80c10f0e210c3e180d10e621cd48048f972125065e8c180d301a21cc47fb86df0caa407c1168189042a015c39987351886065c5fb80e3225e0b0c1a0802904d213ac8048083180d0b0e8338bfd04de40220cbcc432306034c06887311fee1b7c32a901f045a085402b873300fe065c16191af2012146c28f919085870344398873504d209bc161419780fe310c0cb918301a603443988ff70dbe195410a80570e661c24380873501c619c42438f93236609a4007826f068243ec28d85bf01821e143c3884910861e843e181cf084e0b128d9d0090a2a46b628d8cb09887065c7fb901f045a40740c482e905c60bbc6168c0f190e034c39880d10dbe1cec39987090e021cdc39a8671188618b46618f9312da186c65c8c6f0b7e46962038ab4832f460c06980d10e623fdc36f8655203e08b411c901d032e085402b87b7183a257464c807f01c6460415d9008a307034c39880d11fee1b6c80f822d047240740cb81890e761cdc39a91a506ee0dac1b887b7183a32646308c75067a45c41d48c9b041e2e9c3168c9305de460a8d2c0d30e6203447fb86db203e08b411c901d03121cec39b873517f630546258c5706e60db46238c49067a45c44b683a918b2083c5ce8c330c5a314c17c918383de186c4874ff7a03e08e47fb9179a2f20de41bd8c4aa2f3316c1bb8c9c9fef45e480f822d047240740c4821501a2015c39887352306316c6088c31193a33447fb807f01821e0c423876d234a31cc1a08273188a06543da51a58312304403f821500ae3fdc060878510921f2c3d080d3018a1ccc398840704de0c8c1a18ffb0392073400885bf19763e4c2738caf09da1e946625183a2f2407c11c901d03121ccc398918318ae326460691a518da101c8d6851d0a42425684a8cb6a35b4694636826f0312303403f821501a6015c399873101821e143c3884910861f2c3fa83290d0232dc7c984eb1956111c85551a58312303403f821501a6034402b87330e621cd41a0802904e613ac6208cb705c600cc28e9192a33f110460b519d8b7e40828c9c0c1231f1e0c423876d00dd462e3a28c60a307407c11c874516bd459e39987310e6a459c60e517d8d022ae28bcd01f045a46c28b3cc23080e1a042df8ab8a0134024160505d81ce2fb280fc19716a540760cb823b047a2f941188a9e93031444060475f8e661cc428e852123210b0e1a08c16832f0b0c0a4818901a2065c52a898118021d7c5fb4a55846208f460e4981a0ba0bac06881490586065c52a905d0e1a1c044c083fb07ba2574080807f042a015c3998731203a0afc3e3881d0f161e6c0ac856f191e3e4c648851b0182039c649501d81a6034439d87330e721cc439a836b06e20de463a8c61193a0d0419e91710db600a45d383a909d6324c2848c9109e2258a4c0c10120ba0b0c0a480d301a2015c39d87330e721cc439a875f08660f5c80f8c230b7e40741b5837106f2306460b8c31200e45c436d8b970752309428484f11301407602b8101203e308c28d807f042a40743e3881d0f1646bc060501f842a034c06887330e621cd47c984eb184200a42b7834102b2305c3cc8371203e401252acc990ebe30aa0cbd05d058605240c4870d0e02106c1ef83fb2326281c52a908b032e42741ef8377042a034c06880570e62459c40e87c7058a195435e86df19a1459e02b879b0306) (q (ReplayFast.packedGroup 6 0x47140e78101162d47168ba840723892ea60f58189032e2eec83391bf042a015c21691a10182307c5c78231045a1e1c42187f50f0a21243e587a116ba070c8e48ba923ba477c8ea91e106860c8c8c4826d17b9478606980c50e761ccc39c8731014e02b400e804f09d6140a8efc83323ab47543a28bb6a3bb02140f891d50e8a2f5a5d4c0cb01a2031410a819703122eec8338b5d237e10b48d080570182307c5c7822d046247248eb878710861fd43c288490f96106c069873b0e661ce43988fff23c6477c8f491e123120d0c8848ba923ba14228c4c189032e2eec8338323064e09b46228c410d0246228f1c0cb01a2065c5ae842d083606245dd9067237e085402b91a10182307c5c7822d1ffe031439b8739010a0d8c37a83b4a39347146394fff8e1a1c0418183f51025307e8df842d032e062406980d101961ccc39891d309d6470c2288c02971f06240cb8bbb20ce46fc10a8057085a4684060878710861e5c5c78c1f18e6472460b4c1f971e06240cb8bbb20ce46fc10a8057085a4684060878510921f2c3d084071ffe07225e5c4ed09cd2e3e0c481971776419c8df821500ae10b48d080c10f0a21243e587a116ba031406880cb03d62e3c60f910720c2101c8eb81cf001e03fc1918bcb0686476602780a6a0c3305c0f68bc4983f2e3c0c481971776419c8df821500ae10b48d080c10f0a21243e587a1183e101c0e78fff801e0c8c1a19060983f07ac0c481971776419c8df821500ae10b48d080c10f06211c403876d16ba03146348c1703de2e7c419804b015230d427680330a6e09140364b8f83d606240cb8bbb20ce46fc10a8057085a4684060878510921f2c5ae8393038647648f18c1f000600cc5c78c3517323ffc1914c1f8312065c5dd9067237e085402b842d234203043c188470eda1cec39b8c1f0c5a08ec8f791e717b62efc8f8c17700d9479e0f691e7177147be39b873b183e18b411d8615032e2eec0c49067085a46848df821500ae03043c288490f96070c5ae91d923c607ac3c18847100e03148ef91e923ce30945cb80a923d713b429b51e78312065c5dd9067237e085402b842d234203043c188470eda05f40364c1f832e2eec0c49067085a46848df821500ae03043c288490f96070c5ae8787108647648f181c103d61e5c3998c1f047618242b391e723d62f6c5df91ed82ee054a8f5c1ed23ca2ee28f3c189032e2eec833821523d247945cb8c1723ce304a8f4cbe117222f748f3d10921cf09b487351e580ae05f40a951e383de305c609826d06920c8a60fcb5d085a46fc0c481971776419c10a8057234203040e191d9038207ac3c288490f961d6420d80d301961cec39987390e621c2c11f8c1f03da07bc8f2810323be478c8f091e70aba11ac275802b0a1209a48848015068611341918c66a3cf040c38683cf028947965eb874517a5478e38681030342477c1e7813ca3c3034c06287330e62139c0548bad0b7e2eca8efc197177610b48d091bf16ba06248338215018a0344065805300962e7c8eb8ba8983f065c5dd842d2342106c8df8b5d0312419c10a80d3018a034406587330e6230c460b8c2b23ae459c60f91dd88a213aa8ecc197090e034406587090e0209c418191d8a3b70b8403751d98cd60b62830c189032e2eec83391bf042a015c21691a101821e1442487a10f06211c3b68b5d018a03441d782e1060601bc000802f0066072460990611731475e02b80c10f0e210c3fa878510921f2c3c188470eda00d4224848d00de195417082d904d21f9c19151c180ae006c01691c0a3ab2fc45e98bb3020207c40e451d3832e2eec0c491d18632448c60851cf8d02132a8e6c5bf23971d1465d51c9a38a0c6e0c4819717762ff410a805704762f840be9153083a0c6a8e3c231238b1d1463651a186e646828e1c78710861fd43c188470eda111c0148057006a01bc246890385c2240a8e0c06f05c20b628dfc42d237b14842898cc4a37705f418d442d890e034c03387330e6210b428c851319621d7e27584a588a212c2216c0d30e62034436d86e10dbe19540cb81891776419c10a80570e6612942168c6f19860dcc06091b70f0e14e442184ed0fea139c246844d197110b625280d30e62034436f86550312065c5dd80570e6646ec3af842d092212342b78447089a13ac5f5822d184510b683382150fea1fdc42188350f0e1e640608373182e2ff41168be1020215bc21681588ebf015c0698215032e2eec0c4906701a21cc436f8655094a46dc36d86e1237a08c4636875f198146f68dd805701a608540cb8bbb0312419c06887310dbe195425291b70db61b8460b8c250ebf0dcc29e80c10c2a1e348b9875ea377015c0698215032e2eec0c4906701a21cc436f8655094a46dc36d86e10e6646ec8de853d0c2a1d7c3fa87f7108620d43c3879901820dcc5fe8c6d047618245f0856702fa04040a9475f80ae1ccc248848d0ace1134304875ea37b46ec2528b5d01a61cc406886df0caa06240cb8bbb20ce085402b8cc118d2302411d840706e62fb4835817d05f20c6c61f81eb03de20cc5d751bb80ae034c10a81971776062483380d10e621b7c32a84a5236e1b6c37084bd18d20dcc180906aa36f1ccc398880b101e210c3f487f50f1a12340608447089a0dcc8c1c4eb18cd452e8338bfd18120dcc80dc61b22d1) (ReplayFast.packedGroup 6 0x2eec833821501a6034402b87330e6203043c288490f421f2c52a8f93234e0c6c20f81c9001e0404194906917e9107e5f380bf06361e1c42187970f06211c3d7823d0bde085439981c7080e107c60e431b8f0e210c3cb823d032e2eec630831b182d29565f48c65191e04048ab40bf97ce08ec0e18a55017e307c85485238a4630c2854c197177606fc81180bf038607ac5ae818920ce015c0f681ef2152145c28e90d917d62f3c5d6817d1066442461e8343006609b419187cd10861dc403650a9a0762ea23aec8430eb9408e87d851d18e5307e0f581bf16ba06240cb8bbb20ce034c06880570e621b7c8d38c2117d231940f7817d206a2eac3e68833108642a48114a5597ce08ec11e81971776307c52a90e7a342475252acbe7047a08ec60f81c303d606fc5ae8189032e2eec8338215018a015c399873101821e0c3c2884710921db43d087cb0ffe40ac81a8f9321ce30c452a8c23236a1a04263832709da02341a180ad172d439e0e181eb04762d740c481971776419c0f681ef21ce2da4875868116c543ae0be8189032e2eec83380570652000c03650e797722e4441991e8a06b07ac61081ed03de2f345d588332212439c61d502b8312065c5dd9067042a015c060878710861e5c60b8be102fa461c8a94c1f83d606fc5ae8189032e2eec833821501a6034439886df234e30845f48c65191e07bc1b98bab106642a481a8c3a97cf06fc0c481971776419c10a80570e6a10b48268be7047e40945b4837501821e1c4218797183e2fc48e18c2a983f307c0cb8bbb037e10b40c48be7204a2da41ba904d20ce085439987310b7e43ac7c98c2320562faa875c1bf0312065c5dd9067042a30845f4902b82fa40aa60fc189032e2eec83381bf209a085402b842d17ce40945b4837501821e1442487cb0e661cc40f581c321d6307c65550eb838607ac0c481971776419c5ae81bf209a085402b842d17ce40945b4837501821e1c42187970fea1e1442487cb0e661cc42df90eb1f26308c5f581ed03de2f3c5d6883322120d0c8c450eb838208546108be90bee4792812c197037e413406980d100ae469c5c78c2117d232b4405817d060240925f3c197037e41345dd842d0312419c10a805704721b0c203837301822f9c3c288490f421f2c0e48001001e0c8c1a18189032e2eec833821500ae03043c188470eda2d7406280d123b60eba826c0d301a21ccc3988ff5232a32ac8d491809feb469c6558515194d2f9e0f58197177606fc21682390d860dcc203818920ce085402b87330e6203043c18785108e212440387cb171e2f9c6558cd1183f30ac7c981ed03de32dc5e98bb30d0244241a1832697cf1b0c39987310b7e2ea421f8c211f26459a5d4c7330e623fd25c7c1bf032e034c06887310db6469c3708cab184212f465346c38e661cc46478c991f2616fc648442da1f616fc63641bf8312065c5dd9067042a015c21691bf037e30445fe8c1f06ea0302192c681192106fe39986c3037e1cc439a8325157210b424387090e022da435e866b156d0c9636181bf209a2e3c10a8057064a2ea411e8a5523762f925d4c6c3209a46fc2168189032e2eec833821500ae2da45d480c106ea471c0808be097530c943618ba902022f9a192c6c3209a46fc21681c1064a08f48e390ea8d8741345c7842d090e065c5dd87330e021cc43858241045e08c485b8c61193a47145f2858f0ade324434085bf161906fe0df904d171e46fc2168189032e2eec833821500ae477c8f080c123ba121c39987010e621c2c2c786c316d147868268189032e2eec833821500ae1e0c3c2884710921db43d081cb000204045ed819500d9477e0df904d171e46fc2168189032e2eec833821500ae071c5d480c1238e477611e91d598c20dd464e51c7832e2eec10a80d300ae1ccc3988b6906ea305c5f08c6d0ade16fc8f28c670f3213ac41a84470fee122a5d4cb8f042a1ccc3c18787108e210c3d78797175217bc11e8a55083f40740be841f23c92ea63c388430f2e41345c78189042a015c39a823f17522f9c8e1c17d209f413c8a94be7a09a46fc0cb80d301a2032c399873117e216fc5f584eb238611445f3504d971e46fc2168189032e2eec833821500ae052411c901d18c232741ba80c10f0a21243ff91c5209a32428e2c189032e2eec83391bf042a015c5c7842d193a31841ba80c101a6034406587330e62416e27591c308a232320dfcb8f085a121c0c481971776419c02b87330e021cc438581c3037e4714120822d045e08c485b8be50b1e318464e856f06ea2c34340905aa38b0c9411e842d064a2da411c8487032e2eec39987010e621c2c2c790eb0d870dd45f08c6d0ade1b0c58650eb864a08e45ae819703d62e3c8df81891776419c10a805701821e0c3c3884710861db43cb8ba903de108c8f2856f176620cc6208fff85ea40d2211c05717220654419842317b92ea610a8057216e2f6c2b790ea864b07ac5c791bf085a2d740c481971776419c10a805718c2327460e837503da07bc0608bc9174e1e144199109109230e41a187590f960c925c7d1bf085a2d740c481971776419c10a80cb00ae106c8d080c10f0a21243d087cb183e2e3c1168231162e2ea48e281c92392003c07f810106462ee41a18fff224e2f741a48b90a38b065c5dd818922ea101c8e34b17a0ce))) (q (ReplayFast.packedGroup 6 0x16fc05f873522563242192c5bf0e661cc439a8407064a008401180cd019e0d048c1504d80fe1cc439a840718da2eec1c490230682315c65b826904e60ddc62082e30066330402b873101ce144480480c10caa1e1436f88490a5a1d648888caa9fb732c428a8fdaa06b02fc39b86db01ae405607986fe9fb702fc02b8735192232c41c780e708760f5c1f48c5106e209bc175901501810c962df81c500fe1cc439a8407064a10b45dd8389068209a41398fdb20471cd43988389068200a4399852909d53f6e02b8731194a32c46288c3d0a5a039c28a837705c61b7c32a9008864b101c0e281bf837e147c2df807f017e1cec39987390e62065c29484e709d613b4014844708a2143419280f1183e035c1c48c68832f015c398873518ce32c45dd838901ce065a0dfc51f0b7e01fc05f873b0e661ce43988735037e14a427384eb09da00a422384510a1a0c9460f8c69193b0e241a04c1f80fe1e9607387a4864b1cc439a836706da035c1a080f318b906fe02b87310e6a308c63380e317760e240cbc34118a209cc1bb8189987a05f606082e30066463a05fc189017e039c60480bf01ce065c06980d10e661cc439a817d045e08c40df90d9183e2e3c64e8325193232dc668840722f90c9664e8c1f017e039c0df90d902fa08bc39987310e6a3f6c55c90230e8a0c92811c0d101a6065c05f80e7037e2e3c6624fdb82fa08bc05f80e7193a101c6494c9d81a2034c0cb80bf01ce06fc5c7817d046208bc5dd9156983f02fc07380d3037e43640be8231045e065c06886c3171e2f9c88481bf02fa08c406880d3032e02fc0738b8f17ce2eec216822f0d8608b438687010d023f6a5c7d1a7194d2d76668856f17e91afe66287451981108e8848cba837f1c2c0be82310e0208b4243858f045e02fc07381971776417463481bf0e661cd46498cc1080e15bc55841bf82fa02fc06987310462121c07380db00ce1ccc6608baf0b7e32c427384fb096105f68d880bf832e062406980d10e661cc40df80bf180a3e4c8d391d2817f06fc0c481971776419c10a80d301a2015c05f817d045a08bc11887af209a03043c288490f421f2c3ff86bf234e1cc439986bf1f26455c211902b0202073c52ac40716bd108e5fa842319391afe5f48c65191e108e080831b880e073a0bec0bf037e06240cb8bbb20ce085406980d100ae1ccc3988735084608f411d87af171e05f435f8f9306362d743d088490f0a03048549149080e2ae452a86c118612d760e581cd0202101c5f2431b81a2034c0cb81bf047a1ebc0c48bbb20ce085402b9023063603020becb8f084608ec11e80bf037e06240cb8bbb20ce085402b87330e621cd460f8b5d206a3e4c85491490202101c55c81cf0d821e8c618884302fa1e5c8c69152a06b32bc80f8fff8a2e43625aecc1f171e03440698197037e108c11e87af047602fc5ae81891776419c10a80c500ae1ccc39880c10f061e1442388490eda1e843e587ff22ce3ffc7c9902b0202073c2038c1d192205f48df91cea0572f945f591b5239d3ffe64784072069307e5c780d101a6065c0df8423047a1ebc11d8bbb204640aa5c7c0d101a6065c0df8423047a1ebc11d8bbb234e319435f8c8f080e307a211c0bf037e06240cb8bbb20ce085406980d100ae1cd45c784230f5e08e45b48375182e2f8484d817d1ffe072c3d188430f2e413a7ffc1971776108c5c780d101a606fc3d78b6906ea305c11c8be102fa2d7410a80570e6a07ac0f78b9f106630d401982f500d61db44238793209d108e5c7819716ba06fc82680bf03122eec833821500ae1ccc39880c10f0a21243d087ff231208e45b48423039600440808be917c23e4c8e78bea88471cc439991bb1f262d748d48189032e2eec833821500ae03043c288490ffe1e0c423876d017e108c5ed8c230306470c8e744238e621ccc7c981eb0312065c5dd9067042a015c060878510921ffc3c188470eda02fc5ae81ef084605f48e191cf175a20cc7ff8c3ca387015c8dfc00500d946ee0f581bf16ba06240cb8bbb20ce08546108be903de2eac4198fff187546a60f58189032e2eec8338215182e2f840f78b9f10663ffc61a51898f0a21243ff87cb0f42419c10a87330e6246240e681cb0022455c2038c8f193a3e4c8e78c90a313085406287330e6207ac8ab91672312323c60e8f9303da07bc6488bc9174e1a0402584c909da02a28c4c7330e621cd4203903515723e4c86bc74521ad459e6188c9d1ff6101c1a181cf001e0c8a8abd1c918c140963a28c72971f065c0df904d03122eec833821501a6034402b8b8f204a203c11c87e90f5e107e3c680c0817f06fc3998731017e08bc11886c3083e148c7c98be721d644263a28cb6a1d716fc5b3506997e216fc5f54be799a216fc5d44523995e1d14655441f8312065c5dd906701a2034c0df80bf045e1ebc10a8057046241340608783108e201c39987310db6469c3708cab194e16fc29c8bcb194902fe0df8197042a034c06887330e622f9c11e823b017e1ebc20f90690d7e3e4c8d39149080e42a452a8522a1532fd428e8bea94ab015c8dd46bf847608f40df8189032e2eec833821500ae30845f48a55020205f435f5069977631948d390228f5f1ebc1b98375191e469c64e47af9776318463291a72341107e05f8be7047608f40df8189032e) (q (ReplayFast.packedGroup 6 0x474c559865d1892313401a82fb00dd42ae0df8b6900ae1b0c8558c4aa3771ccc39880d509d6111c1b38f93232a088c03f8057237603040738745198946ee3a2878710861fd48ca8057195e17dc24550c3a18646ec8edc0e301ca039c6498c7f23ab40e461251d3991e313c8df8c78a37706fc8ca807f044624f48618b6906ea015c060878710861f0c3fa8783108e201c398873303123e4c8dd91a98e621ccc7c980bf0e6a24fc8d451bba376329a8e6c0bf0e6a472e21b8c4aa38f0f5c21d51bb86ea02fc02b873518a6324c137865d08760f5c16351a9886e323a861c1bf031224f460fc22300fe1d1460f4f5f88a203cc2864c1f983e039c6624c1f86e6465402b80c10f061e1c4238843100e1fd439887331f2632bc8ca8cc5127f015c39987310bee17cc2458537088e13b4274493d817e1cd47af893d177640c4630493d837e3d7c5b49195044601fc60f893d06ce0e1c1be86c3189631d432e80e505d241aa49ecc1f037e2da40c480bf0e6a46ec49e843722f124f639987310e6a0d0401484e909da09cc19e83430e023e4c3848675232a088c03f80570e6e1ce40608783108e1ddc40391b1235245c405286fb0be624f449f853b18a61974653493d8e621adc35c9065038624f260fcf5f0e621ccc0c48f93037e4654111807f00ae31cc6238c6106f2307c8dd90c3238d307e0df8c73188e0de421681890e661cc406a84e709d613b42238c1ea38f1f0c1bc80bf0e6a10ec1eb82eb21e93d7e0c487330e623d7c06a836709ce13ac2768447238e2eec2168c1f983e31a28e3cf5f01aa0d9c8e3837d239603940738c7ea39706fc3988733031213ac2289195044601fc02b80c10f06211c3b687452283015c62d8c8b19460ba48a051c7837e40927afc1bf23763d7c5dd9024a387195c63751bb81ca036c0738c6918fe45c45d74f5f837e106c8bc8189232a088c03f805701821e0c42387770e8a3d7a8d8c02f012546a65ce8bab1732424e32e82e320d53d7e03f80bf0e661cc439a8c73067a0d041a1802904e613a462284ed1ebe00cc0498bb6831316fc0df9195044601fc0c491a918ce46c4648838b0702424c8e151b1837e47328d4c189037e16fc8dd51118cb232e2849c0e301ca44446114189837e16fc65d818918ce0dd48ca822300fe015c84980c101c603946118c7d207246c2849c1bf0b7e32ec0c48c6706ea088c05f80570e6a1e1c42187970f86472c648843b07ae46a46289093000d471621e8c7c831306fc2df8cbb232a088c03f818901ca036c63e91711759470e6288c7d237f0ba482851bb99760e1c8d8c7451921424e1f4903920d2424c611418980ae1cc439a8bbb068231441398379031146a602b82eb200946461ec8c50a31f196c666518d81ca14648c841bf837e2d9a8c1c2ef2011429628880572149451639886df0caa1444073807f00ae0dcc06087850f0e212442187a10f961fd43e191b520ba32ac8d38c572306333282ec0570919413e1a190b882fb015c398873517760d0462b827306ee05f46204ab380ae147c8618ab2a02b039406d8ba29567015c8a241c781ca147c32d9190837f071c1c7836701aa16fc3998731037e1b0c6488c9309ce13ac2768447183d06fe0e3838d07060d9c06a85bf044601fc02b87330e6206fc5b18f9309ce13ac276844708a22acc32a86d70dc240546298c7f194e328417480e50a3e00d48c95015844601fc02b80e70a2a03043c188471fb7201c29c4ab3844601fc5598c5318fe329c17480e50a3e41aa559c22300fe015c0738515183e313c63c826f12070ba480441c7817e1cec39987370e721cc40e386db1206139c80a84ea9207240c82e41c7838e240c82785bf044601fc05f873b0e021cdc39a870b0a1e14b42948ca519223f6c658843b0b1e41a407383d7020215bc2f990e315660da43169111a07231f2827c5bf017e1cd48279023209b10dc6304903817e1cec39987370e721cc4481852909ce13ac36d90158046114480a80d6920706fc1b991110b7e088c0e3807f00ae1cc48348cb10202039c28a80c10f061e143c388471092210c3b688070f421f2c3fa87c30392240c36d86df0dc219548b38ca5234e31441ef826f058d240e658851501ce033c064852d194a240c8268322837f16fc111807f0e661cc419281bf0a52008c27551898882308a888c061038e02fc39d87330e6e1ce439881bf06e6444429484e709d6035c36d8451202b405428651118b7e088c03f80570e6232c4073851501821e0c3c388471086201c3fa87c322221b6c36f86e10caa459c65291a718a232e48c1c2ef1f2d459e28a80e700ae14f42f88490a22301fc2df8cb101ce088c02b851501821e1c42187f50f0a21243e587a10f06211c403876d00c202fc064852d194a240c191904d039203ec00880012153122c036909b8ace05cc0b5490380ae09a4009800304de1234037890318a141360f5873b0e720d0c82680a7015a013c281504d996214545d6808d0be614da0dfc5bf044601fc1929023037e43ea192ccb10a2a065a0e3c1c5038e0c9484d838f209a326284dc0bf0e6a413421b8c98a0bb16fc827c0bf206b1cd43d2c43719210c96192807f0e661cc4827852909ce13ac2768447206a0d9c1c78c930f4a1b0a81ac7390e62413c399852909ce1cec27584510a1a008c81a504f864a) (ReplayFast.packedGroup 6 0x1fd43c288490f961e843c18847100e1db42038189017e1ccc8da91c3214a3ffc245865509da12fc278856723820c9c3098343019214bc0558bb6a417121c0c487090e021cc49038cbb0a5e446e1c1911aa40f0bcc1b9807f0442015c060878710861fd43c288490f961e843c18847100e101c0c491b5238602fc02b87331ffe122c25f85670652184c137852f18b5470e05f80570e66481c8dec52f19893ffe02b873309160e5429b42f38442062403f82f30972470c9059023237a3ffc5d45155a2aa024a905c4b921f6144c63451c38e6602fc29386130ace1cc42758451088e008c0148f930836015c39a91c31776408c1a0917906fa03043c18787108e210c3b687f5228247ac9058c4ea3d7015c24551c38e6602fc293860f0c2a1cc4275844709ce13b425c90fb23521fc442388070a6e31a2179d1eb05e6145c28e8cb085e747ac1bd8221031201fc05f80570e6603043c388430fea1e5c1798bbb18ce2d4c63290b30a562f8430981010ace15d40a9818518d546a605f80570e66481a5a9cbbb18d2470c85242f3a3d60dec1108189216206fc179818904420dec03f805701821e1c421879716a642ae05f80570e66313c859852b17be184c08085670aea054c0c28c5496a70dec02b80c10f0e210c3e187970f06211c3ea841b017e1ccc38687010e621cd48d480cd01aa184c2b3920b216615d41fd8c8105d242ac19f8343073e281c35a82c507be2d4a855c78710861f0c3c188470eda015c1348273057e0f7c8558bdc9903015c8bf8c8117c606140ab520b8f0e210c3e18783108e1f543b6837b017e015c398873518f20ba49058343067e00941348273057e30ec1eb83df0f6a2fa40b98168a4170dec1cf86e7194d46a605f873b0e661cdc39c87310e6a0cf41a0802104e60d945b0852b0c26183c06b857501e218c2179c37b00fe088402b80c10f0e210c3e187f50f06211c3b680bf0e621cd424381c118a21d6c63e82e905820b14134801300060f5c1ef8341092601ac5f580cd0ace46a20e0c07f00ae03043c388430fea02fc399844d03823124179920981aa481e309856709150bce3c188470eda015c3988735068209cc619803305e601ba0e0c44d00ae03043c388430fea02fc39987310e6a197485284930ace184c06a834118fe09a448141bf80fe015c0608189017e1cc439a837d12da24f419e83410686008413481bf23ce070465251e78e761ccc39b852b0c26479c3074b9981f218c20e0c78510921d643c188470eee01fc02b8c3b175600cc0e041bf80fe015c060878510921d643c188470eee2e64019920518a22e7422681bea40b015c32e82e320112e663c288490eb21e0c423877700fe015c61e8b99089a00bc0dfc1bf011d42c61bd807f0442015c060878710861fd405f873318ce311c8fc8c65216614ac8588be0a3f319748528c68a3d706248f5841b017e1c343808c7319762eec8fc901f0982480e85983fb140d47e66398bbb18b6106c8bc822100fe02fc02b873301821e0c3c3884710861db43fa91ef19160ba46228caf216614ac5fa90b18c2604041ef856721c5311622680bf00ae1ccc3988735091601bc2b3802f0066184c5db8c4501aa42c28f7c78710861f0c3c188470eda31cc5dd8c5b083645e405f80570e621cd43b9837d05c609ac3da8341057e05cc010802507ae0f7c0b48bf4a3d7088403f80bf0e661cc4297860f0c2a47ac5dd838d234e1b6c63292010dc247bc3f88847100e14f463451eb8e6602fc2978613044247ac8fd91f9240242cc2ba91f5188e31ac62e8be1030a0ba41ef8a7aa40347f465291ff8a22329a8fec5190a2632c28fdc36d06ee31228fcc0bf23d614bc110807f00ae1cc4060878710861fd43e191ef23ee31948f9838920ed47de399852f0c26159c110807f216647d462391e317c147d639b87390e620e2488151f380ae1cc439a8c4f18ca31e41c4834105d209a416051ef8e6602fc29786130ace015c4348196a3d71ccc29791e98c26183c39d87090e021cdc39883830dbe19c403291e78aea18c48f2c0f901ad478e08091df87be438a8b8d17100fe088420391dea3c31cdc39c87310e6a1b9c37d86bd1589477e39887331f263344655852106ea015c0608783108e1e1c42187f50f0a21243e588071982477c82e86571999477e1ba87330e62111c00984e9065213b435b8538a35305cc0b7517181ce330260fc65715812d9e62b8cd10e121c04398873519562ace33a893f8cba2b0249ec37d22e112ee05f873520a906260c48b66838346c404784bb037f070400a4189837e062449e8ab3183e24fc07180e719264754003493f927a06fc0c48ab3183e2da41ba9195044601fc02b80c10f061e1c4238843100e1fd48d480070d8624fc64951a9837e465403f8223127a06245598c1f16d20dd402b80c10f0e210c3cb87f50f06211c40380bf0e6a0dfc8d48c93087647541eb83e9032a454c5f651dd80ae1ccc39891bb0d6a47728ddc0570e661cc48dd51dd8a7a14e42f884ed0916111c27451d38cae330a8ddd05d0922111c2f891eb09d1430e21e8c8aa15700cc0374c4d81920eda559c189037e430c8dd8ab301ca039c649838118fd2ace0df8189127a430c8dd8b690e661cc406a84eb08a2111c1b38f93232a088c03f805701821e0c3c3884710861db43fa90ab0702))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc39c87310ece324c3d28c7f0df6001c0588c530cea197417489b90d6e26ea3d2c0bf01aa1cd405a81890ece324c21d83d70a5e2da4287807f00ae40e46128217032a1e945dd83e918d22fb484bc375212d1e963b38189016a324c81c8c25042e14bc5b485270a1e01fc02b8c5306f2197417581bf201209bc6344767816a062429787a50ece001c5af4c77817e015c63e8c510eb60ba463b4aa78f0e210c3fa8783108e201c02b8733089a4294245865d0ace312430486e723851e9605a81890a5e2da455383750a4e143c06a807f037602fc02b87350ece1e94648843b20720fa41eb90d317d6060c84b47a58f4a06242978b69154e14ac39b87390e621cd434090d915821ae437a8ac4a1b31c24380866a8f4b062429380d5016a02fc39a87a50a1e01fc0c4852f16d22a9c1ba8057038a03043c388430fea1e0c42388070e661134852848b0ace182430a86b90a791d9e0c4852f16d22a9c1ba85270a56143c03f81bb00ae019c38487010cea43648e38c510eb60bac3b351c7831214bc380852b0e1219d405a8b6901aa02fc39887350d022b0432e91caa1b302d40c4852f16d22a9c1ba85270a1e035403f80bf00ae1cd40e280c10f0e210c3fa87c3239a09bc32e90a5058e471c6484aa7831214bc05a8aa721b22eec0038c60a1b3062429787370e722a9c37d8b690a4e14ac28780d503761c2438087310e6a19d481a833d068607040e28ac3215f19748f08c4895871cd48328ac28383413403f8057038231f462882e90dce4002826c36f06f2312281ac05700ce317462382e90cba42ba553c0d5016a02fc39a8aa717764132553c0b5031214bc5b485270a56143c06a807f017e015c38487010cea47f481a8aa5154e24f46308c4720720de48fc90730ed12a9e05a8ba721b240e410b8b96954b1cec39c808509e214243988735154e1af455251fd816a062428780d500fe02fc0e281c323fa0bcc86c893d2066318286cc1890a5e2da4293850f173e43645ce51fd831214bc5b485270a1e319c62890d986f206fa179c02f089a13c4048877b0ef2210c42487f510123ffa05ac189017e0bcc06c80e501b6039c63f911b080e02d48e991eb21b247f290dc3df24071a0452d51fda3a6106c2f7870d0e021cc439a8ca71962432c90b8c5300ca0fec1ef8f6f14b61a0466251d38a56329a05ac18905e6038c06d80e7175e039463f911b080e036405f80670e661cc424380b50c1e47ac8e984e7184a13ec31284aea3d7018c1bf80d6816b062429380b4a3a7121c5598329996233143408328a2372ebc49e8c6896b331cc49e8bb695671c243808731223502d617980e701b6039405a818900ae46f46588c7f175e113449e8c69098e21243f991d30919131e3d087cb0ffe131a194c4870e121c0439887351566314a179c32905e62d62650c7370e721cc428b920917512d6639987311f262d82179cb590e66062405f83290a4e183c17987370e721cc42908513198a17e41c68cb3220517e639987310a4e13ac2288023017e3dbc1b9805718a631fc65082e9006a01bc3b688470f7e17e2659c7330e6213ac228802309ce1ce41bf80d701e63d9a5acc3290e661cc40c4852709d602fc30784e709da111c309856705e60dcc03f822100ae03043c18847100e1e1c42187f523d6185429b90d886530bcc2038221031201fc05f80570e662d6428786130ace47f49018ca500ca42cc2ba8beb196604040c281530f3220d43e78329234e32ec28b8cb0a34f0e348d3432997d6143c1b980bf18a209bc1ef832914f61b041748cbb1ede31f2901c18916b247f4287851d0a2213049018cc5071a2e3a901c41b017e1c343809203194d486639b87390e62440a7b7c7090e021cc41c186df23ce19c25acc2f306e608840c4807f017e015c39980c10f0a1e1c42488430f421f2c3ff879716b23dbc2638ca5216614ac5f586130202159c2ba8153030a32ca7b7cb5905e60dcc03f822100ae03043c388430f2e1e0c4238807031202fc39991c10c26159c665921121563dbc8f18ca521662faa908c733017e183c30a838d24162522665c733017e4704309856700ae32bc90885750202054c0c28ccaa4170dfc3988b8f0db61b8429e4f6f8e66062405f91c10c1e1854309856705e60dcc03f822100ae03043c388430f2e1e1442487cb0f06211c40384070bde1cc4855826f065212fc8f192112416485436b86e11ede485e8658beca42b015c32a900905d2484e1778c86a4170e0c9055211995e42cc5fa51e3844201fc8f1520ba382015c0608783108e201c05f920b230632bc907c06523cd460e02b87310dbe19548c18cc2a4171ccc05f91c10c1e185429b51c18a5614bc6574b5985e60dcc03f822100ae03043c288490ffe1f2c3d091c116c6131e2038373044201fc8da8681098e0ca419384ed001e09b41a181c903d602345a88b59240f013405751c183121cdc39c87312416481c8e08cbb0a5e48261c69102a3830bcc1b9807f0442015c060878710861fd43c288490f961e840c480bf0e6646d490491c0a40f482c179837300fe088402b80c10f0e210c3e1920718a231f4906c2e90bf1482e179837300fe088402b80c10f06211c4038189017e1ccc398920b06fe470465d852f0db6183c3708cb12387185429e51c180c60bcc1b9807f0442015c06087871086) (q (ReplayFast.packedGroup 6 0x2fc02b8221032e45e429880c10f061e143c388471092210c3b687a10fea06fc2b3825f0eaa44a40b9819d00da0014018905d17ae19745e14755819e02d405f875484bf01fc110805701821e1442487a101aa02d40dd87310e6a2c5c5ae817d12da0d042b78bdd04d248145ef41bf8f0e210c3fa878510921e843c18847100e1db411080c90a2602d403f80bf00ae1ccc398848b0922111c002801109d201b40e781cb09da05cc20381eb0a6e47bc30a82450cba097c60a419784420354067851300fe02fc02b87310e6a06fc0cb8567236203041b9837718ae311c2b7856906822f7c62a8025034a05aa8d8c1970ace06fc2948513090e02fc03387850f0e212442187a10fea062482e90612252069425a5129819e449638687010ff70fcc0b741978a52088406a851300fe015c398873515ae03041b98377032e311c226893d067a122c5ce83430ff613c489491b095af015c3c287871092210c3d087f50312122a0dfc5290442144c05a807f00ae1cec39987370e7218b40df80c106e60ddc0cb8c57188e305449e861b0a122e742788ad6837f14a40678513016a02fc02b870d0e021e143c3884910861e843fa8189091641742b381bf20c3418432d8c570ade2f7a830cccd0ade2fca828c0cf0eab1c3438081bf837e13861f98170837f088406a807f0e621cd401280fb02060d040e781cb080e41820c4c221016a01fc008844d039e101c0cb40b5816a476c05f8735031240c489241898eaa13840c485ef241247a40df9050a10f421c63c505180fe02fc399873118a631fc653921705d23e4c10f8cb10a3a414487c8c68837f47a40c480bf037e47828f4d2090d66138405a87330e62323c8f48f93229148265b488a9224947364548b68a24b02d4649875589c21ccc0c480bf037e183c30980b50eaa48245b48517224a001c63a836f2399449605a81bf03121ccc05f86130c1e13843aa920916d2145c5dd856700fe1cec39b873506fe487421d903907ae0fa486986310aea31945f483752249487605a81bf03121ccc05f86130c1e13843aa920916d2145c3d791cca41302fc38087350e160e348d38c8f08760fa48fcc59d0b151d562708733031202fc0df860f0c2a184c2b387370e721cd43aa8b690a2e47a48f086fb209a02c43d290b323f21b9c904821f038a2f7c174897aa4131b9c28b807f00ae45a28fec8070a7947e603f81bb1892417c5f1810107ba438a3d2c7370e721bec38487010e62313c63c867505d21b9c3d251e9a2f247328f0c7330c1e184c39d870d0e021cdc39a8381207210ec318857707ed473627081890e6602fc0df86130ace02d403f80572397323c859857517ca3254080821f030a4476060907d02a51d560df81890e6e1ce4398878d0eaa0d9c8814755831202d40df878d09c21ccc39888a9191e1d547c98511192122a605f873522551d5627081890e6602fc0df8613016a01fc02b8c4b191e31d417490b30aea2f9464a821f030a1d523c6c733017e47a2270c1bf016a22a4270878d215e001c64950af8e6e1ce439892088f1b138445481bf031201fc02b878d16d214844dc904d0fea210c3c380c1038a1c0424387090cea1cdc39c8c530df619745614f5d890e44723c6c4e1090e06fc05a911d071e324a270c8a90e66062405f81bf0c1e18543098567016a01fc02b851309c22eec4df8b69000e318463a83750dce14f4405880f10861fa43fa878d092203040e291e0937f0e347ae44e18a2622a43998189017e06fc30786150c26159c05a807f00ae471c5b4904d137e07140608aa709c126fe38084870e1219d485789bea38f144c02b8f5d06ce0e3c1c48c61189631d413782e92352122c223844d212e32428d4c7310fe21fe4423881d100e1f1c29e82c10dc2195436b50d383761cd410b90d3183a43d61f4843aa1b32eec6344b998b3a18c2454c1bf03121ccc05f86130c1e22a439d873723d616745cc4f5d8a261cc436d86df0dc226ee32a89ba9153121c0df80b5031201fc02b8ab316d214844548f5d13721fd442187870182085c86c91d51839436681c8c92937314842438733017e184c2b380571372111c22690970eb6124284bc7330e6213aa7aec37918a526e629091a8915302d424381bf15662da42908733031202fc30786150c26159c03f805713721384454865d1eba312c1ba90390182085c60a48a980ae06fc0c48733017e184c2b3860f0c2a02d42438ab316d226e427085210e021c2433a807f115226fa7aec4870e661cc439a875b0cba13ac6238029184d26fe2909065137712447ae853c89c3148424387330e621e0c3c388471086201c3fa853709161244276844709c21d6a4dcc0b5090e06fc5598b690a421c0438486750e66062405f860f0c2a184c2b3807f00ae113424587f10fea211c42188070f0e14f43b388a9838a03041b3837923991d9e37086b9158506fe05a81890e121c0439b87390e6214ac2978b690ece323c8e981bf18f21bec00380b10dce313c33a82e90f4b26ec35e89be837f02fc06a8735016a06242958767191e10ec1eb852f16d2143c03f80572072308410b8195037e2eec1f48c65212e2fa20dfc1890a561d9c05a8c8f2072308410b873501aa02fc21d83d70a5e2da4293850f00fe015c627837905d606fc06088a921e91d9e05a81890a5e2da429587090e02) (ReplayFast.packedGroup 6 0x32641b98c6c93731ccc3988735156a2c9c18f842918c106263c388430fea1e1442487a1214a41740c48c90913f1cd41c080bf086d05f605f903702f90aee8cb80c082fb05f415d8c928ff72da462587330e121c043988735090e197433a889f16662adc06b86b706fa2cd463083a3063a27c2291cb69089a197485e42bb82fa02d405f870d0e021fec2878523057626e48158ca69373148466245238e661cc44dc919519a2148428e91810a4526e628787330e622acc7c991ad19811fee110817d00fe02fc02b87fb193e0aec8bc80c10f0e210c3fa87971ffe26e485587fb02fa327c110807f00ae02fc15d917901821e1c42187f50f2e3ffc4dc87330c26159c2f791e3242d40ae85983fb20413ffe39980bf0c26159c02b825f1995327e05a87330e121c0439a852b0a5e46f48e98c530cea19742108ab68ff7088403f817d0ff61afc05f873115660e0c36d8065243e314c634837704de460a3fdc17d0d7e08840be807f00ae14a42968cb118a6329c226837701821e1c42187f5032e12323c6c1a50ff5065e32d8cc282fb05f40cb850f0a26145c288878d1751065e0cb8c4b02fa02d403f80bf00ae1ccc64f86130c1e1e342b3861522f22da48e587330e121c04398848709c2197433a87f11666211c35b91fc993f02d403f852b0a5e149c6478b691922197422690a5162e30ee3f9824590921ffa0cbc17d017e065c28785130a2e144415d8ba8832f08840be80b500fe02fc02b873b0e661cdc39881970c26183c2b382bb22f203043c287871092210c3d087cb0ffe1fd43cb84e1048a332c85580651f2642cc2ba91e3205618c464f90b0848b1ccc05f86130ace0aec03f822100ae03043c388430fea13843c288490ffe1f2c3d08783108e201c3b6860f0c2a1cc46278caf0a6e13b412284e71949091605a807f048a13c48e78bab127a3192270c05704bd0aee5598383241d065e110817d016a01fc02b852b0a5e149c8bc80c10f061e143c388471092210c40387ff0fea065c6278c5118b611348f48ffe832f01fc110805701821e1442487ff0f961e843c188470eda1c0429787090a5619d429380cf016a065c65284e1048a13120cbc07f0442015c060878710861fd43c288490f421e0c423876d016a02fc3998735032e101c0e78ab701f6004400081010cba122c036909b17e9065e03f822100ae03043c388430fea47bc858865d12da41ac85282e3187905f605a807f00ae1ccc398819702fa482461d8c991896323c11180651f263244912917916d203043c18785108e21243b687ff05762c5a912c0bf0e620e0c36d86df243e195463083712445482639987310a2a144484a4c3b82fa065c91291790a4630ec9024c9f86fa479261dc07f0442015c060878510921e843c188470eda088405a807f00ae327c9048407039e000461d52098e621ccc7c9878510921ffc05a807f23de1d149045225844202d403f80bf00ae1ccc398873515660e0c36d86df00ca1b8432a921f244a315c6238373080e03043c1849f108e2ac440385f50a794896110807f06ee488e175922180ae03043c188470eda01bc0019008a43f1cc439a833d243b0eac06b417d82fa2d7a58bd1cf098a3184278893d174d0aee02b8005057601ba0bec50f032e02d403f805704422c5c8bc80c10a4605f49025209996e31b4262893d09e22eca894c78510921f2c3d0822100fe2ea48f791b52251481662b91db8e8a316a0bec7310e663e4c3c288490ffe327c89487450442143c06a80b500fe05f2894c78510921ffc3d082210a1e032405a807f175247bc262840709da13bc27881cd19462edc0f59119809e02a20bec17d196e473c6364c9f8f06211c3b68057000a30ee175806e962f088428780d500fe1cc439a85290a5a3294627837701821e0c3c2884710921ddc3d087cb0ffe13842628005236a319449e833d17560d0c04944e186ee032403f84ed09de13c464f8bab127a013c632911901550916110807f00ae00148da806f18ca0b8c4b68c3a832f02d403f80570e661c243808731090e144c0cb8ab322f219d41228c9918962da4111865d01822ccc3c187870d6e211c42188070fea14f42fa825e848b121c0cb8ab322f2144c05a807f037602fc02b87330e1a1c04398822101821e143c3884910861e843fa825f0ace091407c912909d6008c01380d706fa138458b51298f0e210c3fa878510921ffc2438513016a01fc894905d23b61d6c32e84c523d3473c27891e1988e24f45ce51db8f0e210c3fa8513225241748d8cc5b234b196c6695129889a108a122c0570a26121c559878710861fd412f878510921ffc3d08783108e201c3b682210e021c2433a87330e62122412284e709d613b422385390d724172122c7370e7618b42898487016a01fc122905d0eb619742658c57182a1ad425e44898e6e1cec31680b50e661cd46688c3123de186c8d24245816a01fc02b8733000a0044226848900da072c61182451649097e243848b0922111c22690970eb632ea0cbc513090e02d403f80570e661c243808731032e3264625822304be2da48bc86750cba030459987830f0e1adc4238843100e1fd429e85f50921097e28980b500fe015c2948c91089a097c85287558cb6326a12fc7f30fea212442187ff0f0e131406084f106e206fe5d3893d18c1065e289848700fe))) (q (ReplayFast.packedGroup 6 0x2b5e63a8745191527c68268b6883831ce40be873101aa1cd40dd81a515ae0cf41a0827306ca0d0c014848700fe015c06087830f0e211c421876d100e1fd44f88b0d0a62070462d8cbb05d23112586c7330e6213a427684fb0a721b9c8a04ad7890e1c0438486750e6e1ce437d903518e527c6624903d2126322a0d2c0d5017e1cd429781a5086e0c020d2c73501aa02fc21b81a4900302fc06a873508760f5c624903d05c642820d2c52f02fa01fc0d28c57190a32641bb82e9231e48820d2c52901aa05f403f80570e621cd440081a5068209cc4df8c4b18ea30e41b582e90066464a4dfc17d00fe015c39b87390e6247ec4bbc0c10312195449bc6ff0db1200629480c901aa05f403f80570e6246e406087830312211c32a88070db21b8429e85391ffe13b46258c9118ea13c427782e920022e9c8278c8c834b14a406480d502fa02d403f80bf00ae1cc462e8c61188e0db417480c124421e0c3c28ad70caa211c42485670ade1b643b687d50f422f84370806f073e4144017803106862e7c4bb8bc482fb02fc0be837f034a143c3b88801171e46545b4851d0f5d20063b8850f0a32147c3d7c733198232c4659860e8ee3143c39985130a2e14449048ba90c1e469c6598ca48913474c244877119261d143af4771998a12262968ca6863714bc66041a596ca05f41bf8063017e069418d822123ca434a192c61323f2183a18dc771034a05f41bf806300fe02fc02b831b0f5e03043c18787108e210c4038797064a12244008c9923ce323a400c37f1776018c05a80bf0e661cc439a875f0c26183c6658cb30f52101c55c868123ce32923d4c56700ae31942c1857517c231ac080818502a51d7e39987310e6a32ac6368cd11f26101c8be8cb68913469c9088caa864b01fc02b81a502fa0dfc18d87af01821e0c4238807064a12245af4325834a05f41bf8063017e469c905861b23ca308218dc1a502fa2eec05a807f017e015c39987a90ebe439c060878510921ffc18d8c6116d232643cf860f1966324218dc78710861fd43c288490ffe1e840be8bbb016a01fc05f80570e662004309860f0ace32cc245832500220c6a400c0b500fe334463691710f3e32da3afc48702fa0dfc5dd87fd0ebe32623fec0bf00ae1ccc309860f0ace18544df475f80ce1ccc3988c6d228a1d7c65b47a9834a05f41bf8bbb00c602d403f80570e661cc43d490e701821e1442487ff091231845b4879f20b63242244c1a502fa0dfc03180bf23ca17bc3a284888f5306940be837f1776018c05a807f017e015c39886db0dc21ea43f391e518391f9e2f789b920351ea60be837f034a1cc436f86550db61b845dd8063017e4794243807f00ae019c39987310f52327c060875f03111ea68db84bc834b05f41bf80bf0e6a10dc0d2479f889a473a3b8c17d017e0dfc81941bd8e661cd455a85f5156106960de81a504420c042958c8e834b2d7c0be8bbb034a439c03f8057018206f405a87330e6e1ce4398873522521d1417a840715721adc37a8aba85eb31b42958c64837b06940be837f177602d403f80bf00ae1ccc398873505ea0884869830118c22da42938c91089a1a0458b8ab9100206f442182f3126e1dc45d38203179200c40c7806c85eb05f45dd81a521ce02d403f805701820bd43c288490ffe1e7c64c8b690a4e32442268b168f3f05f45dd81a521ce01fc02b80c10f0a21243e587a10f06211c3b682f501920dfc05a879f080e073c000800f00de0c8c17087e68f3f2eec6368527064b1e1c42187f5177647bc5a98c6685eb06940be80b500fe015c060878710861fd41928b690f3e0bd432b8c9a85eb015c060878710861fd43c188470eda018c835905d05ea111c0028449187201b4646827100aa063c015810317911e7e2f784870e661c04398870b0b1e2f942b78b0d0d7a1242192c07f00ae03043c288490f421e0c423876d090e17bc29880c902fa0dfc03180b50e661cc4192840723ae07340e78745194607ac07d800101fe11440368bd709d205cc0298471027d0c963a291ee834b14bc2968301034a2d82180c221044632620d2c52f02fa2eec03f8057206e03044f8807f00ae40dc06085290a5e05f41bf8bbb00c602d405f87311372327c1928373192211343d486d90dc2326c1808f6b108e1fc43cf87fd0916132c2b3856f0ad20c7c5f28c95039e069407d816a9ed7015c3b6880700e201bc29e8173031e00bc30a8bc9174e080c7c647a9889a0dcc05a807f00ae19548528c9b0fe21fcc180884710921db43d087ff00de132c000831f039d0c960be8bbb00fe015c81b80c1016a14bc4dc8c9f0a5203241bf80bf0e623184192844d1ed61b643708c6f06021ea430a861718d642ac3b688470fe2122c2b78be1034a0992855c05700e201bc0b9818f005e3e345e28203173d1ea603f80570a7a202c40788430fd21dc43d4806f000210a40e749b98e761cdc120861b0c5a26e27b5cbbb00ae19548528c6f0fe20c04423876d00e201bc0ca81830336063c016802f006a327c5f08c6b178a2e7c63182030ab23daa81bc5290a5e05f41bf8bbb016a01fc02b87310f061e140c48847109219543b688070f421b64370853d206e32646368ccd080e0c040e7800100dd40de294878710861fd402b8fff19221134815c5f509153ffe2fa8ad6993f30741b98c1693e3) (q (ReplayFast.packedGroup 6 0x1bec0e08a55044203043c288490f961e843c188470eda06ec58b44e18f3e07040be87370e72132437d8189016a02fc39984e11376088410f8977060126ee2649179038205f439b87390df6062405a807f00ae1cc439a89bb16d2312c52a86e7188a0ba432a900120120d0c8a349bb899207040be87370e721bec05a87330e6a26ec3738421157526ee264917900fe015c0608783108e1db40e08c5b05d201bc00189ba8f3f07040be87370e72132437d8189016a1e7c5dd90e714aa08844df4a558e661cc45b48c8f18c21b9c7c98a54937f01fc02b80c10f0a21243e587a10f06211c3b68bbb02fa1cdc39c84c90df6062405a81bb137e14ac3af8745162f31cc8ba8b34937f1ccc39a8caf18ca1b9c2038aba8f3f07040be87370e72132437d8189016a138429583010e621ccc05a8189099205f439b87390df607042708f9322f2035403f80570e6a1e7c5b48c4b19221b9c1748b3720021a041a1833d18c11e7e05a8189099205f439b87390df6138429580d50e621cd43cf834104d248144ddc07f00ae03043c388430f8602d417482bf07ae40823cfc07f00ae03043c288490f961e843c188470eda13240c480b503761d7c3a28c7322ea26fa270c7090e0232bc33a8c44838305f439b873909921bec0c480b500fe015c63a8c7919162c5c110837b17760304624878710861e5c27081c1017e1ccc30985830ace15d464044e182fa14ac0e044c9915206240be84c9215e14b45b044c98312138405f87330f3e1324110821f0602323c4bbd08117c913260c484e10f3e05f405a807f00ae1ccc3988977191e312c7c991f505d20dac6488c61018209bc3c2921510921b7c36b87a10ffe031c370900106860d1c1a28ba71872013405580a709da07ac264831d039925de0c484e100fe015c1b680c10f061e1442388490eda1e843e58977080e26fa4bbc17d031213841b6879f23ea25da3cfc17d016a01fc02b87310e6a0354297852d0602313c647837705d203043c388430f861e7c32a86d90dc240041a19021067a0f5c8028c648f3f313c02b8f9723e513860be807f0e6e1ce43988c7518f2088429691f5234e317462491fb04de48540d2c6ff0dad06260be80b50e661c2438087370e721cc424381890df606940038b690cea31145538c490cba1adc59941a582fa1cdc39c81890df6069405a80bf00ae1ccc2708bbb162e1e7c1808b690c26183c3738c450ace18544dd479f831213845dd90e7016a05f439b87390df62c5c0d2807f00ae1ccc39880c10f061e144238849100e1ffc5af8b6918c21b9c3cf8539179632425afc18909c22eec873807f00ae03043c288490f961e843c18847100e1db405a817d0e6e1ce437d8b17034a02fc5af840716692d7e3998c730dce14f43a286150c1e31b2270c17d0e6e1ce40c486fb034a121c05a807f00ae1c2438091790cea1384060822116d2311463a44e1890e1c04384867522f21cdc39c86fb017e1ccc3c18787108e210c3b687f50f8613842b3861316be31145ae806116c931163738aa696cb159c05f805718b62d74174806f00e2000c0b982bf07ae05ba5afcc7516a7322c0e0c745190906260d2817d0e6e1ce43988189071e440a0c4c17d034a42bc05f87330312088418086130c1e159c30a91c6831306940be807f017e015c3988189237203043c187850f0e211c42488430eda1e843e587f50f8607044df840718960ba4910900500de01c432a83d7000a05cc36f848b019a159c0a7816f17c926fe0be87370e721bfc59a41c180fe015c0be91b901821e1c42187f50f0a21243d08783108e1db418b80b5017e1ccc39a91611112073c07d801100020404245806d21362f8a0c4c17d038206248fd836b189506260e081a500fe015c39880c112ee408c1c49077031125de03f805701821e1c42187c30f0a21243d08783108e1db405a8c4718c20ba403780010006073c20e82be838305f463a8c5d20460e244df41a582fa02d439987370e721cc40d28bbb0382001c37d8b1712ee08841808b6918c2149c3738a5599221a0459b4977816a05f40d28bbb0382001c39b87390df62c5c873807f00ae03043c187850f0e211c42488430eda1e843e587f512ee295459ac0b500fe015c3998735039e2aec000800f00de0e641914b178e661cc439a916119162ae4586c6b7157525de39b87390df61ccc3988c6118ba31cc3738b370e8a1af463690a50a4e319a0e0c1a501aa02fc39a852f03820c0487a906c8383035405f8735086e0702400cc850ade2f8a0e0c52901aa05f403f80570e6e1ce439881c1237225da0e0c529034a2eec06a817d00fe015c39b87390e62318462e836d12ed0696243817d016a06ec39987090e021cdc39c8731034a1bec33a89f1038208841118b69154e1b9c63a8c49190a200432e852716661a0463b4aa78e661cc459b86bd1669200606a8057189240f4400865d05c6229a0e0c17d034a27c439b87390df6035405a807f017e015c3998735018207043c388430f862a9c21d8b6901620f5c87b8c4915af1b9c17d89a4954f05f40d289f103820c5c03f80570182121c38087090cea1cdc39c86fb016a2b5c58b8b0d18ae312c62d8527080e2a9c3ad8ac2962f121c38087090cea1ccc39a8c4922c2322c32e8ab695af05f44f88ad7161a476c6254b0d80fe0ba4910865d16d1) (ReplayFast.packedGroup 6 0x1ea45dd80690a5e222428780c915760e0c1c980570e622ff41b987a5016a030427684ef09e219543c18c0317261b64423804f01561db41d48c0f22261df417c806e8f5301a429788890a52143c55d8383017e1ccc39a8a5518a226846038cb706ee02043d44a5580d214bc444850f070602fc39987310e6a295480181e9004a0d0459a8373166f0ddc6234b35889a020c55d8057016a03043c388430fea41842454a5580d214bc444850f15762fec1bb80b50ee3196c607419795760e0c03480bf0e761ccc39a8197180240bc0f4801f020a22a403487b718021ccc39a80bf03d204145e4817722660c6402b850f0a5214bc2968c9119322954647419795760e0c03480bf0e761ccc39a81970ee22cce6048ad7a05e07a400f810511532b5c06b47719576065c03480bf0e761ccc39a88a90ee2469c602902f03d247ac0828ad68ee31cc43998abb032e2acc7c9806511520e0c36d86df0caa1dc41b9808100d202fc02b8f6f111248240608783108e201c599922318a12cce3708abb00d20c6425f853891531cc41c18abb032e1b6c37086df0caa1dc41b9808100d2015c39984870a262acc3fe8889018222a43c18787108e210c40387f522ce14e45e58cb6957701a405f80e301b6039c6128baf208e30220cbc0690a5e222429685290a1e033c3b8837301020e0c05f80570e661cd406087830f0e211c421876d0f2e065c5868abb18120c6c80181e917da03ec0828b178ade47b45e84b0d80d202fc02b87330e6a301480181e917d2009407d8105179a00c40bb806b02a20b841eb8a7c957701a405f80570e661cd44548c07196e400c0f48beb01f604142b791ed179d065e3b8808106e601a429788890a1e015c060878510921d64296852907062aec4d18c53032e32c255dc08100d20c6405f80570e661cd46028c4f194a07a413784c301f6041400a80311799268e034852f111214a428780bf0e661cd44548c07196e31443d4d00303d22fac07d83df217d1dc61c18069017e1cec39987350f52268c5dd8c6917fa1dc481781e9020a2aec8f58ad781e603e41094abb80d22ff48018be10e661cd405f81e9020a2f140bb80310632015c294852f0a5a268463689db14ab130c036c56f00da281624589f190061db24b9c069017e1ccc3988735180225cc63049a38f520e0c03480bf0e62268c55986df0db601942438655243e43ec6348c47010614441bb91e71112488a4d1c7a9070601a4294852f0a5a268c4ed89a111120ddc0cbc0830a1e0e0c034805701821e1c42187f51152302418d8197200642245f649db80d202fc39987310e6a30144b98c64934701a405f87330e621cd45fd8973188d268603480bf0e661cc439a8c0718ce25ce85381e8915301a418c84bf0f492226112822917e2400c60647a58106015c39880b5018219543c186d9108e1b847ed417d98ce25b461e40b580ae020c3b490a480d305f407280e718fe01a40be80e701c64752034c0bf016a05f407280db01ce01a43d247af98962da439987090e021cc433a8c8f0cba2cca3d4c0db01ce446a3d2c7330e121c04398873518fe324c662911b080e1d1455c8cc10d021af46588ab71f26149c3d786748bf3410c3f9406982fa039c06d80e501b202d405f87330e1a1cd463f8c9322360e0c203888901ae14bc296831b097601a44b98303079e2812034c17d01ce038c61280b50e761ccc39b873500d2237c4ed81bd0b6a189a25dcc930e661c34380873518a60fcc1ec8a5282fb12ec454817c85f731f428d8c8482fb05f425d4189a27240820bec7a505f6143c0c4817d016a02fc399870d0e021cc439a8c93215e101c62985f9194e3e4c658851b242e432c1ef83fb14a517e60be82fb0a1e42bc0c485190a3e32c42fc8cc089931ccc398909489770bec0c487330e623314290851d194e3e4c65842fb82fa02d426487a914aa2da400380b113e212ec17d805700ce1ccc38487010e621cd44b989a30d7a0c7434086b713423e3c7c9867489771ea40c484bb18d1295645487a98312324c3d287a9031205f405a84070e6a1ccc3988ab90e6e1ce437d8b0d19891e9626487a5177610f463047a983121ea403f8057099205f43d28bbb188603043c288490f961e8486c8c93031205f405a807f080e073c0e6800f01fe07ac1918343068e0d145e88baf187e42bc02880c9014d26fe8748c5a93770cfc1a1900092ef015c060878710861f0c90647a98442324a3d2c189016a1c343808c930f3f0fcc81044c9831205f463f418982fa1cdc39c81890a1e144c28b85111752328445486ff0a2e144c2888ba92412143c05a80bf0e661c3438087310e6a1b6c1c490fb09923e4c8598c9118a20fec5f584e1880e0f7c52944c98a22144c28b8ba90e62143c36b87090e0219c20e0c7330e6241c20c4c17d016a1ccc39b873909921bec0e08b6901622b5c0c4817d099207040038b6901621e944f8807f037602fc02b8c4909c20304111905f21663212270c0bf00ae1cc439a878710861f0c2708c5d070e0d0421d903d04d20f5c17182be89c31cc43998f9318fa02d43409213134507060be87370e72132437d8189016a01fc05f80570e661cd40e0879f09c22eec8738a55044203043c388430f2e25dc373874515761d7c20387a90c2525de26484e11776439c03f8057016a06240be87370e72)))) (q (q (ReplayFast.packedGroup 6 0x14bc4448abb0a1e015c8fd8067010203043c188470eda0dec55d8c5317da2f4463f846382ee27ca1bdc06d23f601a4297888915761cd406a87310e6602fc1ba81e9004a0d0480180fb020a019c040870d0e020fec4d1902086eb01a489f406d80d20c6405f80570e661cc439a806d06f630043db8b6903d244cc0138105179205dc231808106ea1a0464884eb0a1e149c55d8c99044e26aa231c37b12e60df4630437b80da02fc39d87330e721cc41bd846317760dfc56b89db09ce13ac7af91ea88c70dec03480bf0e661cc439a84630efa3e4c2758c05004e07a23bec46300da45e41bd8069063202fc02b87330e6a1df480181e915ae03ec082837d16ca184c2b38c7719021a046288beb179e09bc1ef817702aa1e6441a87c522220b1a640d00318ce2f8411287ee98ef015c5fa8c7318b608941ef89a10f3220d43e2900505de334a5b2c37d00d222243d487ef09931d1426447ef8e661cd405f81e9020a03ec80180690632015c041851d0d02311c5e28be102ee0f7c0a88799106a1e2406080e301b6305c8238b9e8f5301a444487330e6a02fc0f4810501f6400c02b8c7319a2268404091950f3220d43c48b6501811df603480bf180a30444ed806506fa10a68f3842888c701b41bd8069017e015c39987310efa184c2b387a90972139c27584ed004e111c2288fdf1806304486480350a42124c3f888470fde118a3d4c37b0e6602fc3be86130ace183c243806d22f21c0438587a9200647e23d4c487203e01a402b8c1117f6301c4ed865d089a25b42498bf90ff209ac171881d0f8e0b023bec06d06f601a405f87330e621ea427580271fbe1df23d4c06d090e45e41bd8069063202fc80f87a915ae0df48e4808121ae2f2e3998735017e07a407d900300d222245fa8b5d18b60f7c8718b6581c6036c5994ad78e761ccc39a8ad693b701a48e8437b86f6276c5afc0d500d20c6405f87330e621cd48de8527181232c40f48681004a0d0463449db80da1afc1bdc0d5019e01b403480bf0e661c2438087310e6a0dec4ed888916ca2eec8d08b5f200607a401287a517963e4c3354bcb893a14c25b2c06906f6276c444806d22f22d924edc0d5019e01a418c80bf2382479c29389db0d0232925b2c0e70a1e035405f80570e661cc439a8b5f200607a401280fb020a0d045b084b91f2643ec6278be9179a02041ef817720e92d8628780690632015c033808101821e1c421879713421a046288beb0d8a2f3a4d0c05717ea2f5c3628c5a80cf143c06a805700ce26846238be101060f7c060907d21e12d7e073850f01aa01a418c80570e661cc439a8c0518223e4c8918c0712da24f419e808317f22e4c1a180c1006613c48628092816b039c28780d500ae02d44d08b3597d62f3c586c081006205dc4d5437b8e0201b41bd9003012a033c3998735017e07a40128709090e035433587a4832f0fd453e40958e6a03543988733017e07a40128341020a03ec8018069063202542938197156308945fa8beb137f1a045f04197a342039c28780690632015c0cb88a9010203043c388430f2e26fc02b865d17ea2f5c362c3df21dd065e073850f01aa015c05a8cbb18a226845f586c5179d02568018701090e1c2433a873501aa1cc439980bf03d200941a091a1020a03ec013902f03d6039c28780690632015c38588890a62163c27484ed1562065c8ab808101821e0c4238777100e14e429b86150c3606f418e8095161a1ad4599cc31208e2eda586c7330bea2c2a558c0691112468402b8cd118da315c5f88bd30d8b020413783df02ee1b120cbd1a101ce01a418c8057032e22a404080c10f061e1c4238843100e1fd429b91dd0be22fd48ef8c5a915331cc32e8c46832f46840738057204a02040cb437b80d20c64608837b177622a21bdc06918220dec073850f06322fec32e87571153448c3fec52708511d5e034805712da24f45fc8b9305c61d5a3d4c0690efb3044214c7451819065e06087830f0e211c42188070fea46ea036c069017e1cec399873507062aec0cb8c01205e07a400f8105115201a43db8c010e661cd405f81e9020a2f240bb913300ae143c294852f0a5a324464c8c8f089a01b20cbc38300d202fc39d87330e6a10a45998429070602fc3be87a91566065c03291e724111ea639883830db601a405f91a723d6301407c83ad075641e20cbc731070610a436d86df0caa065c55d8069017e015c3868701156601948f3921f111240841fd900317f6303c1bb82ef05851df639883830db62aec243851315661ff4034888917761b8455d80bf00ae47ac07c83ad075641e4606914b17ed10a60cb8abb00d202fc39987010e6a1c2c28785290a5e14b44448b0d0efa302418d8cb1200607a40418bed0b1e03ec2b78ab108521ea2586c0690a5e2224296850f019e2aec1c180bf00ae1ccc39a89db180a02041b9900303d203045f480fb020a1e0c3c38bcd108e210c0bb876d0f2e054458683df189d1df6034852f111214b4294850f032e2aec1c180bf0e661c0439a870b0efa26846038cb701020dcc80181e917d6163c07d856f15621ea621390e28efb1ea45dd80690a5e222428780cf15760e0c05f80570e661cd43be900303d2009407d81050f4a195485280b50fee0dcc41a8c6d17c22f143cc8a558ade47b23d2c70d0e020fd416f477d8106) (q (ReplayFast.packedGroup 6 0x1cd48bc81a5200640bc0f4810505e6089410d888917c62fd45f48beb17b614ac309860f208e15d412c86fb17da14245c88bef0dce13c40c888e685e701b403380b722f206943998735017e07a40828ad720060bcc64081c085e7019c8bc806d016e0694801870d0e020fec17982fb05ff147481d42fba26a0d0c04187330e6a02fc0f4810501f640bc0f58ad72006015c06087830f0e211c42187770eda1e5c4d082fb05fe468c5ef8bc3011e05dc5ce806b06aa443217fc08300ae03043c388430f861e0c42387d50eee0d0c034831905d20e7c35a902120120b1425f800304d60f7c0498bdd06aa2e4217dc05717c62f1c3628c4885e71ccc39a80bf03d2041407d90030fde31da0d2c069017e30444ed8bff180e30145fd80830a3a0694112888921662f620d2c2e901ca01a418c80570e621cd406087830f0e211c421876d0faa1f0c0d28bd907be0aec15f86b504d226ea0d2c2e901ca01a43988735034a009419f8343073e1b9c60441a580ca01a402b81a50f6a01ac5fc802d006a09cc015844f1805069605f806500ae05cc0b483d7222e0afa05bc06700da01a418c80b71776276c8018ad7030a2ac44ed87330e6a02fc0f4810520064684243901f00ae06941798b3518cd0bce3998735017e07a407d90032342121c034831900ae1c043858083038e03043c388430f2e0bcc309860f0ace162c312894102a50bce8d08057010603043c188470eda01a418c90030e661cd405f81e9020a40bc0f58b5f0efa0bcc3408441166506964ed87330e6a02fc0f4810501f6400c243901f00d20c6402b81a5010603043c388430f2e071c17d868116ba47b45eb42fb80ae2f1452a8c6c838f26fc5fa41a580ae319c5f58bcf196e02040bb856f2239061663e8c5d0d02322a05bc48700ce01b40349179016e400c0c2888916ca02545af418580da019c8bc80b70e661cd405f81e9020a03ec012870120062b5c243870b030a0c94033917900da02dc8018ad70e661cd405f81e9004a03ec0828185090e407c02b82ff01821e1c42187971356019c0369179016e400c17f87330e6a02fc0f480fb15ae121c80f81a5038e44d41a182fa85ff1c2c38084870b1e1c2433a808319762fac65b875b0ade227217dc2e9090e1c04384867500ae2f2c800865d20ca107415d41c798fa45fc5f188010106438a0d2c0b720062b5c3998735017e07a401280fb020a0614243901f00ae118c8e487a918fa0204137875b12050616398873501aa0d045b040b7890e1c043848675203e01a439b87391822301c5fd865d016e1bec2158ac2816f1974041806917fe0ba4072805707b20aea033c06d00ce42bc0e3806700da01a405f87330e6a0614801902f03d207ac08292190712069405b8225043622245b28be317722f845ed86130aea00c48238bef172206441a38bc0834b01b403381c7030a400c05f8ad70e661cd40f4810524320e2407d91fb00ae0bec3098567034a311c5ef8bc318a202040bb81530f3220d43c4877501810696033806d0e6e1ce439881a500ce1ccc05f82fb0c26159c03681c7030a400c56b873503d2041490c838901f647ec02b865505fe0ba46518f97010209bc3e39215103a1e6c3ba8beb07be05623bac70d0e020fec03483190982408217fc06d22fe2f8c5e38c8702ee0bbc53d42fb80da019c0e38185200602fc56b87330e6a07a40829219071247ec02b82fb1892311c8d18bdf1786315c040817721ca030462c878305fe40b217dc06d00ce071c0c29003017e2b5c399873503d2007c0829219071203ec01391fb05f60ba46518bcd0eea2fac6218bce979b1cc48cc86d692ef2fa46218bcc8eeb09bc04080570caa48547cb851b0f8e2fc45e9881d07be05dc3ba42fb80da31f463c917f17c60bec04190e312ee159c2514ca3978a310c5f0497798ba0bec1379214830b47ec03480bf0e662ffc6038c0517f6039417489770c26160c2ba8bd9181608941ef818514f525de03491f517fa020c5ff80e5111230348978976838f019c03690af00ce121c0e3900316ca01b456b87330e6a02fc0f4810523f63d741c4846318fa32066288beb179e0ba4621c3df02ee29ea5b2c069017e1ccc380870b044a086c4448bdb0c26183c312858a95af02fc07180e521324052231c44d0a32020c8fd87330e6a02fc0f4810501f6400c02b80c10f061e143c388471092210c3b687590f2e1f0c1ba846313572f7c5e190e123d9118e3998735017e07a408280fb2006015c137801500622f1c5dc82e907be40121bac7330e6a02fc0f48105200631745e28be108c6311a0e3c06700da01a460390af089a1464036806917fe0db40728bfb05d23d741c48bfd04de071c39980bf0c1e1854309856700d2015c24591a91811071e0348bfb01060db44448c0d038e303a033c06d00d202fc02b87330e621cd406780d50a1e14bc2968abb11120dd480181e9004a03ec08283411346019c63c8ca517d22f34041803102ee03043c18787108e210c3b6879713e601ac0a88c4f016b0b841eb82d680cf01b439a80d50e621ccc05f837503d200941a089a3020a400c034852f1112033c03387a50caa02d24d1d1b91886317205ac0b5198631a46588c7f010246323becabb00ae2f145f0837b806247c2033c73501aa1cc439980bf00da0dd40f480250682041407d900300d2) (ReplayFast.packedGroup 6 0x22a424640b7806a2de407b80610706035c6338bfd18c21c34380852f18da16fc3cf40b181d6019c06b407180e20dcc1b88c4a80e32cdc63040678a5a3f74297850f20ce03040338071016244f460040b18a1e14b47ee80c10f0e210c3e1852f01620b840598c4b191e1d547cb40b387ae40848c885bf07b2315a058c50f0a5a3f74060878510921f2c3d08783108e201c29780c907060edc1d786e1068601b42038c93183a12f464c40718a1e14b47ee80c10f0e210c3e1807117f630141378771058d01c6287852d1fba03043c388430f861e1442487cb0f4214bc386870107e601c41709005189631448ce8c5680e314b47ee852f01920e0c1d7834300da101c6258c8f193609bc32d82c680db0c8c007826f039e31442df8c5680d32b1c36c40678f1220d440d878510921e842878c6118ce2ff46348c6d182e16fc30d85fd0ace414201ac735017e00d48188035017e1ccc39887350162404401a8069017e1cd4033905517f9019e038806917fe2fec17487310e6602c47c98c050972019c05e80b30176015c0368b692192229c7cb40b1806a02fc39987310e6a02c40f48025213e02c405f900300e200d4034831900da2da40c280b7208e41044a380b90d020d1c5d640b98e661cd405f81e901f640bc0f580352052400c038806701662f141ba8be1006205dc4a840b780ce01a418c90730d024402058c035017e1cd482a8035017e1cd489589da80e3019c05e80b3017600d403480bf0e1a1c0439a8381207201c421d83f720062fec5fb821d181a42cc602809516d2276c32e8756812b14bc5594067806a2aec03380bf2095019e03380bf0e661cc439a80b103d2009c27580d5012902c603380710e621ccc7c9803500d2015c384870117f630145ff82e906d602dc5b480b10cea148432e82c310ce43e2038c03500d202fc02b870d0e021cd41c0903908760f5c1fb900317f62fdc175819500e21db442387bf12960dc41bc8bfd20463042033c035017e1cd481880350e1a1c0403380b920062b5c1fb917a81730394071803500d23fbc5fb4067806a02fc38687010e6a019c1b3843b0172400c1fb40b9806a02e40348c0717f60dac1b88bff17fa40e44b6893d200e2fdc5fc8b93068630240ca80330f6a13c48aa406780ce01a418c806d0d822da2036c735017e44ac01a4067806a02541c380670102020c633406780d20c64033803500da02541c3838f030a2da402b80c10f06211c3b683750d0246fc62840958e6a02fc21b803480db019c01a806917fe301c5fd806d0a3a4732036c2e900d2301c0418035017e015c39a80c121f21e1c4ed8bfd10860e3c3e190cf0875019e44f803580d202fc02b87330e621cd40368035180231d43db900303d22b5c012802701f604140338c911f2613ac2748c8f01aa143c294852709da25cc1a090e716d23264040822705f60302033c069006a1edc60087330e6a02fc0f48105179205dc07d801f004a01b456b91330632020c0338c4b177631844d1868116d20e3405a8095044e32640c8c52f215d025602b8095018102d62878519234e323a04ac0570f061e1c42388430eda1e5c03580b502a1019e0418069006a1edc60087330e6a02fc0f48105179205dc81781eb00da2b5c8998c7513e61dbc424877900ce086460e8c93208e2e9c278809080cf01b401a8c7500d21edc60087330e6a02fc0f48105179205dc56b89f30eda211c3c9878306d6020c07d80570182054c287851b0ace184c64c403580da01a405f80570e661cc40338f93012a018c5dd89a3032200d405980bd1112149c309909709ce2d942b3844709da400c5ff8c051822122c60487f11eb60bca01ac7310e663e4c25c8069017e1cd401a8ba9180a07a401384eb0a4e132201ac7310e6602fc02b8735006a06940f48ad7004e03ec08284eb09d2143c29384ed16a6070417d80c1010201f45f08c6d173e411c44d42fb80ae1e0c3c388471086201c3cb82f317da2c5c66042f38dce14e20e0c05718e62fd45868bd6834b01a405f80570e662ffc5ec90671822039429080c10f0e210c3fa81a5212e111c24585670ade184c606403580d202fc02b900317fe419c60880e50a4203043c18787108e210c3b687f5034a425c013844708a2300c01a90a8834b01a43fe8c10832314a485740958e621ccc0338f9300da01a405f8057012a02cc05e88890a4e184c84b8b650ace111c228900318062ffc6028bfb006a0ba4502806e812b01b48fd87310e66019c7c984b900d202fc39a80950382301462780e5200607a4174810512ed0256036806723f602dc3988733017e1cd40c881e9004e13ac04a85270d7d06468fd80b7097201a402b8c1117fe2fec864852101ca0ba491088a700160b0205bc7310e663e4c03480bf00ae14a48119097004e11447ef8c0317fe30145fd8bfd006a0394174806f0eda211c3df87711f2d019e034831900ce06445dd89db20062ac403381911776276c3998735017e07a4082806d15ae400c8d080b700ae06945f58bcf18ce00c40bb808105e603042878ca119610bce02b8998834b019c0c88bbb13b61ccc39a80bf03d204140368ad72006468402b8083034a0bfc06041a580d20c645dd81c700ae1e0c423876d034a1a041bd8bc4834b1e0c423876d00ae0dec5eb4191816e019c0368069017e1cec39987370e72))) (q (q (ReplayFast.packedGroup 6 0x2f407b802d05d70f6412542e9810e1d7c3a282f4810f16fc83483df18ad00b620387330e621cd443e8a5314b613042df81c70d02130c0808c5b19a2470413786130ace478c0ac87990f2e20d442187610f9e1e8c00a8323039200b4043834303d6029c5db41bd96b601b4386870100ce0fec38487310cea06f46488c4b191e2da45f2865d0d02436a0dec70100da1c2433a8b5b23a21c3403383fb0e6a101c0de8c5117d632ec3ad83df14b106f65ad806d23a21c34380806707f6101c0de87010e1219d4123824b87b62f7a123c7310e6a0f7c5f48bf5038e24fa0dec7010e1219d4398873514b629643408c5b234a32ba05ec0350e621cd45bb8b6f24362e2a05bc4a70a0501b65aa838300ce1ccc398806d017a019429686df016e127c30940b7870606f405b40bd8e1a1c041fd87330e1602542c780b7017a32446258c8f19322f942b785bf07ba29e205ec70b0e0202542c78735080e408483480bd18a2329465b83df0ade294205ec70b0e02163c39d87390e621cd483485bf18ae32ac1ef8a5b14a212fc2b68a4d198e12ac28140b78e1a1c041fd80350e661cd45bb8b6f16fa3d54270406d87061c3438083fb006a2de46308c67188e2f8402f80f707be01b429680d680db2f8439987010e160254632858f18da15bc2df8a7880cf419c39d8737016e019c8e8806d05d203dc12590b305d6068c123857901790bae83380b700ce4744174824b2166121c03882eb19221b0c192cb690d020bee64c8c1d0e761ccc39b87310c5a324c30d8b2685d742cc24391d120ce0bac26484072166121c0a487330e621cd428e8681111a2ae42df84c7185621243c280c101d6485a175d0b3090e2f9c12fccd10e761cdc175424b80da03dc03081490e761c3438487010e6e1ce4398870b0cea092c0d182470ace09947be80b10c2a07ac83185851f2a17bc32684ad07e61bd40b4802701f6040c2af848509da097c2038c9118962da41928c9284bf407c7ee82fb03921e8c3d0884310921fd4404825f0a6a32b43718cae849701b407b873b0e661cdc1258c91191e1fec2df83291931092e39d87330e6e092c65d8745065232da125c73b0e661cdc12583298c1e184c2bb86308497101c12586810e8a2d9a125c7010e1219d46578cd10b7e092a175c62d05d63312174c067016e01b41748247093601b412381a3019214c43008264864b326c86886810dc62d1a18dc68106331d9c56242f587b2316a174c0b700ce143c038906705d242cc7ee82f51922314465281a5197603043c388430f86464487b42f580ce419c05b806d05d242cc7ee85ef0a1e01c417a8c4b191e038c29142f58292101c17a82fb8652485a17ac4070e021c2433a8fdd0a1e1cc439a82f50d02131c56088490f0a03040758c150cba308217ac50f01920184386870118b630c413780eb01821e1442487a10f960c8c1a18ffb039203ec07f8bd7033e0fcc0b442e98a62121c17487370e7618b4287807105ea326462b8cd11856330402d80eb22d6131a17ac7330e6216fc24482eb183a2da430d8681164d0bae3998735080e1d1455a861b18610ba62118c9084971ccc39a84070e8a46c455b406d806a1ccc38487010e621cd45bb8b7d17022e2c203868115723d548598675127e2dfa033c0610706019c07c80d700ce03e401a87010e1614bc296806d04962dc2036c52d0a5e019c07c80350e021c2c174806d04962e1a174c0f9006a1c043858b810497091c2c280b183461674132406d8a1e019c07c80b700e2419c2df806d10921fcc40c80b10346091c2b385fd0c2a0992123c1a300c24492058c5bf0a5a3f74297850f00c200d439d87330e1a1c0439b873516fa2dfc203844d20562ad42fe86270ace1e32036c5bf0a5a14bc28780f90e761cdc3ff80b1034601b46498c8f089a13142778c8d095602f6313826480db143c29780b10ffe1f2c3d085bf01f2101c8da84bb00da0734262834303d613c485a8b50816300d45a7406787060184038803500ce2dc46048bf701ee02c2033c383016e01c4833873100ce2acc36f90b30caa02f462b8cb718563304666805b04de14440e0c2ed01d6402205ed0b30706018401a80bd037a3d5205ec7370e7642cc316838300c200d405e840716fa06f607b80d6817b0e0c03080350e661cd455a81bd01ae15e407b8b850c2e2e0a033c0b700e2419c287852f0a5a019c07181a5017a30ac075831a834b32c40758c22817b101c05c8fdd0e6e1cec31687330e021cd438585bf017a2ad40de88490bea16143f981a711be092c4348c2081c7324c0758c1c817b1e842df87330e6a101c55a81cd048e2d5a05cc03516e603ac5c140b780c201c483380350e662de46338c4700b602dc639851d0172068c07180bd01820694859861318ca31a42b3844d115203842498b9f0ff2010c87f881d1f2a0b843e390d5186906965fe8c6718c205de63680e58b7e062205ec0bd18cd038e6398c4718c21c3438487010e6e1ce48ab85ef21660bd433a8c6911520fcc37a8c6f07b202ee3718a988173319c05b8c730a3a311c02d807120ce305c05c80bd017502fe0cf807a817b31cc28e8c4700b61ccc3c388430fea455c859861318ca159c22688a9092502e660b8c6718e61474623805b00e202e405dc0c101d631a205ccc730a3a311c02d878710861fd48c582f5089a) (ReplayFast.packedGroup 6 0x34436d80c501961cec38487390e6a08b411d81c112da24f419e83410c9a083c1d4801b00ce01ec0cf9107124d019e03f803516ee2dac5c38b8316e602e45ba805b06ee146c2788066838300b411d822d017a121c03f8071227213248ce8c5704de016c11d822d01a2034c39886df0caa085484e8c2b1982070466644c98e6e1cec31687330e6a31a460b842d18da186c54184271569127639a8bb318563304211c1ef09e2248a1bdc7370e7618b401a87330e6a3d545c38b8316e6186c55a43718e661cc439a8a5b14a612fc52640bd80fe00b410a80d31fba2acc80f9179017a32446258b69191e2574226865d06e22f94080837b0d0231840df896d187200e400a875910921e143f980c12112037485b437b86e22f94386870107f6312c0698ab316d2323c32e87090cea1cc486d43719896034c5598b69191e197438087090cea1cec3998149045a407460e85bf0f5e1a0463081bf127a07bc1078934817b1c0401680d315661c2433a870d0e6a02f46288cbb0eb6108c0698ab31976091e11d9108817b00b40698ab322f21c043848675203e3f7403f821501a21cec38687310e6a10a41fd83710462127405e831712da24f419e8341041e0d0c13482470992313c5ef8c1523c230cc226810103de00e406e801506f6023a264c3df17d22f6c5ee8b910cba03745f984bb85ca4022123c247219a4344123c7330e6a296454281c3123d02f638087090cea1cc439a80bd048e313c6238c59080e1a0460f449d8e021c2433a873b0e661cd462d8bf5195e0f7c669865b14b22a148ba81c3127a083c48f43718e1a1c0421483fb005a034c559837088531c04016870d04760fcc875902088470fec5f583df0653108452c424787be091c2038be0817b1cc439a8b5b080e480a059c03516f2101c05e40678072431a016c7310e6a00b41be83410042019c0598c01182210a438080670e1219d40598c1117f6301c600802d127a1cec386873907e614241ec84ba8167019c39a802d0e620df41a08021006a1cdc39c80b316fa2da407b80d70652121c8f3849d0d86324c37a8c9b0dc62a9a194c02d062e02cc0df896d187200e4625805b00ce4524648807f22f21cd4398837d068209a4647844d06522f94080821f002a1d6442487850182038464943299896019c5b48c8f0cba1c043848675006a2df40168317037e324439a873106fa0d040128021127a1cec386873907e605a42848c93033e068c2788211220e24c2059c07f00ce1cd4016873106fa0d04010833d068624f44b683170e1a1c041108329090e479c21180f70166035c1fd849d09c2132465d44e18e6e1ce437a873b0a120dd42708489010e0f7c5538c530dc63162244c4890a471af454e44e198b60f7c3998cc516b22f9c2788a64884700d40de8b80816700b439a873106fa0d04010832923ce009449e873b0e1a1c041f98169033e068c1089107016610aa0dec035171614745bb805b03790ca6110807f00ce00b4386870106520fec5b187390e7624f4284837d0e621cd419e834306821c0438486751fba09a418b84230976092c1ef8bed1722109c55244bb927a0c5c398848909c2478425d8c5289131ccc398848915091386398865d194e2eac25dc4f10d7a29a2244ca97097e299a211c07f17ea33145ac8773195e0404211437186e2021c81043718e021c2433a873306e2316c6278c5718b216fc32b8a8486e31c2c380858f0e6643ac5428a7921a22d7465743298e02019c80f8fdd0e6a00b4398837d06820094010833d068624f44b683170e761c3439c83290a120dc407b80d707e605a40b8819f034e068c3008211220e10ac1ec91e118aa314c60a861d125a13c48c8442b8e6a108448d432980ce1cd4016873106fa0d041948035171602563a28b8680cf1cd4016873106fa0d0449e80350e761c3438087390e16142404a852f0a5a019c6068c051802301c5b88bfb18122e4c19484f107f62f642c783df0ade298a033c02d012a14b429787390e7624f428487350e620df41a08317006a1ccc380870b00ce2df46488c93037e3264647832909e216fc5f2858f0ade2b4a04ac7350e620df41a08021243e1b6a033c07f00ce1cc4016837d0e6a0cf41a18341127a25b47ee809524020dc4194842b18a22fac6528cb1175a32dc1bb83df0202118e2b780e121c510ae04a87010e1a0fec7ee807f127a1cd4398837d068209a419e834312da0dd4080919d198232ac6208bb30847113401c84f101c2024c00a837b8eba1dea1bac7390e761424399873520d22fb45c884f11546109c5324371806a06f45c04329804a008438687010e160fcc0b48171034e16120dec03516ee2e0c5ba8b6b06ee00e427880e100db45bc049402d8e121c043988735005a019c8e88221043e0c046488c4b18c22da45f290b30d0219d464787af0cba0714560406780da3004112888900ce2f62036c221043e0c045f28067a1660252016c07120ce1c34380806707f601b48e88b5b037a00b46488c4b16d22f9434083dd06510bee24386c305f50ca6080826f00b6121c3998731150e1b0c29586130ace05643cc88350f8a0b1c32c8c9a805b1c3438083fb00e21ccc3988735080e00b46288beb1976016c137810107be296c3a286bd196e0b1c29586130f8e159c17ac81d0f360562016c70d0e020fec0388487080e)) (q (ReplayFast.packedGroup 6 0x1cd460c8c850b7e18b463f861b08422ad20ded18918f902ce39880b301a6034436d802d233102ce01680b3238906260768515018105de0728177031103960728c8482ef16fc07fc441185502f601a806780ce2dea059c02d016610f462440b3805a02cc399805b017a03fc297860f0c4a06f40bb424b8a22437a0e4c6ff0ce21b5a0dec4070e1a1c0439b873507e61cac1ec8a5e82ef14bc39986130ace47ec110807f18ba31a40768511018247dc3c38c65108622fa07fc05b23f608840de8177080e09bc0728cc10a2203d403f8c8501da03043c288490f421f2c1918343216a449c0f58bd301fe07220dec73b0e661ce439a83610a1206f420382c3049631fc66083470b7e2762161c0e51765092e399873509e2275c55183470b7e32120dec7330e1a1c0439a8b9f18da31a42df84f11546109c1f98a64817b00b405991fb0e761ccc39b80bd037a14bc0e6c60f1732184a0dec0ef00b6088403f80bb080e09bc123878510921e843e58323068642d40de81eb039a07240809068848f091c63f8c25198203a48c242478a22030407680eb183106f602180ef00be1cec38087390e1642d4055820d0a06040c0cf84ab094e414a05ec737005a1cec399870d0e021ce4284820f017a14bc30786130c6215dc1fd8422817b1ce41b0873b0e661cdc39a862d0176101c24e85bf124a2a8c55a89d9011a09245cb40bba33e3172059d1fb044201fc01a8b7717062de45bd805b01da1444203826f01821e1442487a10f960c8c1a18347068a2dac5ba804d0166449c0788b6d014e03fc0f581c8816700d4033c44116e500b63988735005a034410a80671802301c5fd808300b60ddc05991d1182225b449e833d0a3a2fe45c98343007202ec03680dd0e8a422a05dc4f1181102ce5fd837700b6301c041821501a6034439887350dbe303c60486550a2202cc4b6893d06822fe45c9826905ca02f2059cc071812144406880d30e621b7c32a8c0f15662fec01a8b71042a032c38687090e1602cc07080eb17262fdc0218247045a092a059c37700b60bb41614067805a085403f80671896016c4ae80b322f22da48a480bb18c206fc4b68c39193619641728c93017b038480440bb80ce02cc5b4802d1896324405e870d0e121c04398868101760fec5f2866d1936196486d40bb845a08ec17d40b380ce312c648802d01a6034439d87090e721cc439a86db1926326c059831712da24f419e81bf1872193428483a909e20b944c140b380ce32446498511005a034406987310dbe195464d8c4b12ba016c03f821500e202cc11880e3017502ce0388067016600b406880d30e621b7c32a8c9b1926312c648803516fa02f4065870d0e121c2c11f81bd174e010c123824b84a2080c7ca811509320a0c01542478086031439d87390d7d06f6288895d00b601fc10a80e101770bb480440b380ce32446498511005a034c39880d10db61b8464d8c4b017a121c03f873b0e721cd40a4822d0476407460e80e30d8602cc18b896d127a0cf40df8c390a12083c1d484f103de0b9448540b39896016c10a87e680cf00b4068870d0e121c0403380b318a232ec0de83fb17d60f7c123866d197219640be80bb1961091e65d87090e021cc439a840714b61af43368a58837b019c0598cbb048e00b2059c735005a034439880b3067a0d0c39d824b046224f4107896d062e1c34380842907f6019c05e807f042a1c2439b8739037a142437a866d0c9a12a439382e90912109c29a83df18a62a948f042e9998a2edc12fc4f115b102ce016824b0e1a1c0421483fb00ce45e405980bc83831a0450340b3816608c438487010e6e1ce4398873508461bd4336825f080e0c6c39c873b18b62fd41ef81c084bf31cc62384c90cb231ba125c70d0e0210a41fd8067017a121c1258317127a121c38487010cda1382125d1c9080e0ba439987310e6a296c529868117cd021e2df874504bd019e05e807f005a085406980d10e1a1c0439886df0db61954370806718a232e402d8377010e0fec5f5810107be05f4203826f04960b1c65b87c704622074611879b0f4e054412181c882fb1cc439a8c6702fa0cf417283a92275092e1ef810106ee016c3998735080e09bc52982c70bee0bd43e340879962121c10a822d0476308c0d28cb72412406a033c02d0e761c34380873900ce0fec216896d127a142481080870462083c1ba824b07be107429a4375a0420dc40e1842a810f16fc06880d30e621b7c32a807f042a31041ba8bb3010e427462b8cc1199a0b9402c837701c20aea216c70d0e02019c1fd802d01a2034c39886df0caa02f403f8215018a00d439d873900e210b411884230992101c2ba8bdf16ee314c60a80590202010c28880eb01821e1442487a1039207ac35fc0b7015115d611883d904de016c06880d30e621b7c32a82150e761ccc39c873506e2296c52982c70a0613043e3881d0f16030425380b8899308c403f8215018a032c01a873b0e661cdc5bc8c69182e311c5f080430a2203ac02d83df23c60aec2b382e10c1201ec2da863088471cec39c87350a12083c264840706e214d41ef8c53182a108c5ce45358e6a2f6c5f68423172113266348c17188e2e7c5f084f103de0f7c48e442d8e1a1c0403383fb017a121c01a873b0e7240847aa842d010e101c0e0c0b706e1019e01680d30e62) (ReplayFast.packedGroup 6 0x29f42af84ad0052121205dc30700c61c3438080471026405c1fa40b3880e03e401a87010e6e1ca405980b78e661cd455e40b39eaa08c429791ea810f00b401c8bbb006a1cec39c8b7918d2021c022804320c63fa45e28509173e13c40f8892e810f00d45dd8b79060e02c463280f900c61c3438087370e16405c03d8be1035a461c635872b0b160fd42b68a8080cf2da45dd8c6118ea00d45be87370e721cc418286f7193630e41af86e5068a27d201cc03900ce273201cc067007206f2024c271056100e6072802d00ce02f41108bbb13461ce404380bb080e01240e6830506be072417f803901de1cec39c80b7015500e60168bbb00ce02ec203873b0e661ce439887350a1200e4443888d097e221201cc02d1776019c39b80bd039a0c14380872905c2039405d84070442268c833803905a210f405941c98e1a0f3c39c835f0e6e1c0439482e10092419c384901f0cd6072401c80ef0e761ccc38087370e721c2c05590b50a06083403c84ab08e2050c3188103064500e638487390c9a1cec28482e90ece00e20e6c02d00ce1cdc05e8bbb01ca02ec2038049010e018c39d87330e1a1c040e6807b048e03fc29586310c12183c305849f01a20fd416e41cd8e761ccc39b80c501920732123cbbb0e6e02ec04380630e761ccc380870b00f603fc31886090b16058405981c1088630c207fc7331fb1021e05d808701fe321201cc039048e306406f8b96848f03a406e8ba283930174843403981821e0c42387770392306461b8ba303de00e41a4808e8393428c80040498e761ccc39c87310e6a011402190630092441c2858925125212fc49140e5805a02c41c680670e6e08845dd89a320ce1ce439890af0a5e02ec07282c3048e1e143c3884910861e843e587f5236a24dc5dd80b101ca088432a81c9091a32ac6538c21195a16fc07686e90fcd019e136802d00ce00d415f8b7c84db09b401a8b81005a019c15f426d80ce00b45dd9067057e09b2191c58b0c110c6e7fe8c308603127c2c542bf8e6e1ce437a80f7060e0dfc1db426d84422eec87380350e621cd45c58b790a3a1a04203888d098e21243c280b90181019e033802d06fe00d4398852f01621b6c36f86e10caa09b45be8c91183a02d464980e3191e0174226848d0fe2211c403853d0a7218742778c9509563232136c02d06fe1cc4033852f0dbe195436d86e101622eec8338733044209b46338cb1034a32941b9805d0a2603043c18787108e210c40387f50a7a0e54248426d844200b41bf873100ce14bc36f86550db61b840588bbb20ce071418380f703920ebc1a182bf06e60c04191831b184a3084070844d172e123482c87f31826212413687cb22a10c6e1b98343016207241bf87310dbe195407580dd171e0c6c226826d22a21f448b9848c8647101c1b983430392088437080c10f061e144238849100e1e843e5832722a2003c001826d039e12fc0368539063730fc1ac8bae860302c4297805900ba2fa411d91ea857f07245dd8c1718d23194075805d089a12343f88847100e14f429c861d09de31ac2558c628497092c61280e1172d092e07580dd175d072628c91fe838b00d45bc80b917062dfc1b9851100ba069e22690bc80cf00b45dd90670602019c6488c61193216fc1928c990a3600d45be80f7060e30745dd80630162324c0718c8f1372186c02e844d01821e143c48849106a1ffc40d84c50bfa13bc2b78569191a2f9464a8049034e01ea033c067034710fc611406780ce46ac3a2843f1861062621f8c1680cf0c04016837f1776419c39987010e6e1cd403380f7016203940c481a3060e0ebc1db83430dc21ca40e481c501d6305c61584070b7e2af20e4c43f18490716060878510921f2c3d08783108e201c8d585bf038a12f460b41c5880e454400781ce83470dcc64f8c6d18d216fc4dc418986fe143c28c8ff481cb1cdc39d862d0e6a01746328cab194e3084203861b111502c629691a680cf00d45bc840706f500b6033802d0bf5019e01680350e6e1ce403f806716fa32446258c7500b60dac1b8818916d24524058823119261bec07686e7038a092c3c18787108e210c403879701ca05cc0d18be507ba454a0e2cb6918961c24380821f17ca42cc33a8c8f188a19740e28ac28313312c63a836b00b601fc38487010e6e1ce439880b1046214bc1738189043e2f9485981c883131ccc29782310c1e185464980ed0a2200d45be80f504961e0c423880706360394800853b04b20d0c2788322816331d4625870d0e0232642df83f305ce3264180803516fa03d41b5805b00fe324c0c487850f0e212442187a10f2e1f0c0588be502020f740e582bf02a207ac4ae817304b902c607a805f0e761cdc11681a302de0994058862686e3019c01689cc867b0e2436f4323a16a2e9a18dc6e91935039607a91c304c9019e033802d218610f439b87390df61c34380873518920fcc1ec8a070842039217dc42106e10bd62918a9882ef00d404a40e58d6e2972059c185140d019e01680b300ce4712059c739005a1cc405983890e6e05da033c739005a1cc405983890e6a0cf41a0827306ca019c078802101ae14bc21e80e480cf00b40de8737005a1ce439880b30712019c0bbc0d32205019e39c873107121cd419e834104e60d94010803502ee14bc06b80ef00cd0b0e39d87330e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5418b913506fa06fc1d480dd00d245e45b491490cb2402200ac083189601c463090050f8e20743c58c9301c62602007c03516fa02ec07b805f183a312c0dd87b720061c3438083fb0e761ccc39b87310e6a01ec007893d06fa0d040128fdf03ce08dc1098c9903563254395862b07ba1864546400f806a2df405d805f01ee01ec0b98083183a06ec3db82191896400c04a870d0e020fec21a807118c21a045b483831926038c28880c10f0e210c3cb87c307ba003c0a84001805a400c386870107f6000449e873b0e72142405b81a2800300b4801870d0e020fec01c800106120b8400a4001805a400c386870107f600e405d803d22f203dc02f81bb086a01ec0b98087226a24f41be8343076e1b8400081a2810f00b4801870d0e020fec01c803d22f206ec21a80b90e6e1ce437a8086817b041401540bb808a02ea043c0f700be400c39c83b906c644c402190ff02e6021a05cc03901ee1cdc39c86f50e661cd41db80b901a2450a05dc73b0e661cd44bc4067838e019c17d4087812a021c628910118ce069465d8c3d197209bc04090fd0cb212ea043c0950106071c17f822501761a045eb831b01fa021a05dc225188e305c6398c69186a31bc1ef80eb0cb20b9415d40b98e760edc1dc80d106b2084c8174087812a020c0e382ff01821e1c421879702a2019e1ef8c470d02316a01ec02d20061c3438083fb00720e0c03382e1061201a41d49135002b00b4801870d0e020fec03881a30e121c34141902100be400c04a81bb086a1cec39c80830982130c0c48a9f044a0f6c17d85090a0644c402180b904de40143e3881d0eca021c232802b01f600540bf8bbf007a304a05cc43f1829021e3c5879b0182054407e8bbf01d62f42034c73100d1019e1c1802d20061c3438083fb0e761ce4398873500ce0c5c49e83410a1200947ef80d30db6021c05bca9f01670f6c17d408798a246440be8cb88003020c0004067870600b4801870d0e020fec01c80f700be02540dd873b0e121ce4385807100ce02040438283075e0d8c898804321fe06cc0b984ab01fe12a4230850311122acc7c1850f01f602cc1ed81510f3220d43c480c105f60692059c081012a2f7c5f68bdb17ba2fcc5f4826f01d60b9432d9008810f00b4801870d0e020fec01c80f7070601c40338081037610d40238f9502e60edc1d790590dc20d0c0d180018496408404a84c1097e2a7c11280c1010e1e0c000884700da201c29c8bae812b016402d8bde810f03043c18787108e210c40387970a7205441ef8c5280cf017c8018c67188e305c8398be118d2020c02d83df0a2203ac060878710861e5c3e1800f02a205cc0ba9090801f016c39880fb001e3f7c16380d320ed00e60dd8435200600d4398873516ee2e045b98b6f06ee086c1ef803917161a045bc837d068200947ef8237012900e6041805b006a1cc439a8383170602e428880c10f0e210c3e18039058e09a4137834116f100e61c180350e62195436f852d1712196c5bf402d807217ec01c8c07005a2eec8e880b1180a113428c838d18022ff41b9803516e2419c031870d0e021cdc18380f71812303c0338bf7017602f45fc804300f606b439583cf0165019e02e8731043603ac06087830f0e211c42188070fea123432a86d90dbe1b8429784bd181900e60168bbb006a1ccc38687390072021c5be8c9118c202dc63a80e5060a30e41af83cf068a27242df8c9903222da4340806681cb021c0168039016e31d45dd8c61192200d45be80630e1a1c0439c873101ca0fd408c8b690d02061461c835f068a0bc44a7418596d21cdc63a803516fa03d403187010e62011c03d907f035a324c39581778dce2d3208ccc75006a2df407a8bbb18c2018c39c838d05ae006c138807b18720d7c4a48173068a0bc445b8c98816f00d45be80f51776018c38687010e6e1ce418380bb023230e41b1804300f606b439583cf193602ce17b895e810f00b45dd87010e6e1ce404380b3080e1ca48e280b70dfe064421e87310e6a321c0c28c8b18fe1b8c56240b7880e10f464285bf016d03967be9063202d02ce0168bbb010e10f462e4087844200e40168bbb20ce018c38687010e7203e404390e70166039418380bb02320d0c1b18043202e01ec0b983f514fa09a48a887cd10861e5c0bb81c117d6466c02c915282ef08845fa8059235d046618380f920dd0396203837f00c600d438487010e6e1ce4398873517022e2c0bb86810462479c37a866b063102ce01c80f9005a2eec03180350e661c34380873516f20c1c05d8c350166010c80b807b17c205cc0d480590202461c8a983cf07ea2f143c9803d108e27e44fe878f03860462059c02d007200d45dd8b7901760c1c07c837f0e720392043c03901f200b45dd8063006a1c3438087370e6a021c5c08c67060e02f42038043202e01ec5f581ad0e56466c1fa8a5e810f00b401c80f906fe08845dd906700c61c34380808706e602cc18380bd0086405c03d817303520fd453e82dd04d20ebc1db9021068642148a880d70f9a08c44219069037a1e5c02c90ec837b0f6c83440bd8e761ce428480bc81cb0d8c1d740bd860e03e41bf8bbb00c61c34380873901760d8c1d980bd003629f416c83f5210a08b406b40bd8e121ce405d864d060e02c407c80630e761c34380870b202e01ec1fa81ad0352) (q (ReplayFast.packedGroup 6 0x3abc1128dc480af11341bb89f100ad1d6602c856f07663e2c0ac4757806e016406e8755002a25343bb475583e6023a395c63b03091b1606f84f3007601b2361c5e504251b0602180a88d7f18142a381968d3708cc08581e08d331abc285469787b60542317c5b50c5318bc39f86288d2b04441de81e08d273e4413146758e2a09dc0158637056918ae2a385d90bfe065a30dc16902e215dc0dc4619855e0ac41df83d08c17038401d84f5012502c632180b08bf717a43a145d787020ed22eac45b08b21c522e9c3bb079d174629580708b9f08ec0b4457587060ed435386f30e8514ee35081bc8a6b006482245238c6a192a28dc383075d143e2f3874289c310dc265c4390786105a264c3d10565131e11e849c898b04fc0a38107079d130e36e86db0c7606f2260c5970a7e3f5a25ec44906e912ee36580d68947040c0b843ed8a5e122a1f2c3ed07ca1c5224ec38f1ef1124e34e81bc892313d4048448f8c3a093a246c2770561122e1c786dc8913113c038448788920dda231c239086b040c0b4442d8d421d0a215c6a306c110a622a84530e29108e1c7843888331d3439741a981ea06a4022904487f305ac39083f287e30fc438383f8858b0b1420ad0ad06ed01b603e806c8827016c804441180a63db2203c12f1eb10fee28a84bc8767146c844439580fa2f02037c7351f35005610c801480af015c037406b80ae01aa049c07d0125072e03f81ca839f01fc0e7437b80ba123a1bbc05d0919023e03e808e86eb0174245437180ba124a193c05d09210b0602d82c0858b016c162415980b205620a9c05902a5055602c815482af01640ab415180b20542192c0830989024603e80908647020c265402d80c200b218dc845104d0c6642287dc85ff212c3e942fb90961eaa17ac84310510bc642187de85db211c7fb42eb8fda1faa174c82510450b9e412881685bf210441842dd8fd220b216dc7e9103d0b663f4880e85af207441b42c7903a20aa161c8490f750afe080805920910aee2f48fb684fb03bc021904484df017c80b426d8e2e3f4a134c71904f9092e03182d6848f1cc434a41cd80c60b7a0e4c06305b5071e03182d8838b018c16e41c18e6a104a0dfc7330ba106f63988698834b1ccc2e941a38e6617520cbc7330b9d05a6030816882df01840b7417180c205c20b6c06102d905ae030816a83231cc434b41898e621a6a0c2c7310d2505f639a841882331cd420a40ff8e6a1042072c7330bad01a625c806881c7144c90440c180c63d0a01ac035170102fe01a8b7a817700d45bc40b9806a2dca05bc03516d502d601a8b7c816708b4030819d204d02c6320802a812b1d4c3a140878b4601ee38c872680e30194251406980021cd4219800107024482033c7e9100900e60238f94805b011405f4001800200b48e28c90805b00b40dd870d0e02400c1fa8435000200d439987350106019c1159047205e07a40f581f9004a007c01c87b716fa31d45d38bc900b203d406f803700d22eec6308681068e2da4047838d016202d43bd80d705be323c421852f0caa1fd48448c9880d300b4033822b208e00e45d3902f03f22f2401b81bb0f6e01640008c750e661cd40f4802503d6020c386870120060fd438487370e721cc462583dd05ce01a4630834107122da437b866d19361b9417a406986d6037c80283470efd00e601690030002019c11590470e1a1c041fa8069007202ca034c43d17c5019e00089cd000210f48d940398e761ce4284401581fa05d40a84001805a400c0dd80350e1a1c040008bbb00ce0b843c8830707ea2df45c08b6f16f200e41b9868107b608ac82380f9002a2e2a033c00100c600b480187330e1a1c0439a8067045607a4012819680cf00045dd8063005a400c0dd80350e1a1c0439c80670f6e2df46488c6101ee02ec03d83f520f210d44098a7d06c61a0461c83cf004a44c464d8b691fbe06cc17b80b1046e16946478c990ade255a033c00106fe2eec031802d200606ec399870d0e021ce439a83f520f210d44098a7d05ba0d8c01c801b004a195489880f321fe3f7c0f381b3076e034c10a8237014a12a437081a3037610d4810808309820bec1ed900317da2f6c5f88be901d612f402e91b6807300045dd802d006a2e045bc80390d022e2a01ec027090900e601a8b730436020c1bf8bbb00c6400c39987310e6a02c40e286550dbe1e94069800f804a07a2000c02d200606ec01a87330e1a1c0439a83fb000208ac823902f03d207e4012803d00e2003c01c87b716fa312c5d38c61061244dc1e8900f07ba271201cc7330e6a08ac0f48025007a03ec81781f901f2411c0dd843520060bac00a82eb0e761ce4284803900ce2fac0bc8bce807b1cc439a8c26801f00b4000822b208e06ec801870d0e020fec39d873900e2003c3db8c9118962e9c1ee8c930a1213c464d82ed12c5003e3998735045607a407d8019003e03e482381bb086a400c007807b02e60bac00a8039812a1cec39c850900ce319c65d8beb19622eb4040822502a2145c070908c802b1ccc39a81e901f6007c0dd90030e761ce41c180d70a12143c297852d11120bec6338beb19622eb465b8ca50102118a007c0350e761ce45bb8b8116de0f7c28482fa800300b48018095037600d400087b716fa32446258c1d0432020c00782e1061230e464d83dd04d6) (ReplayFast.packedGroup 6 0x172e11b85ca80f71d3c03d4b178d1a3e92586c3851e992ae6054804f15712ade55b8ac701552b5e27384e50a822b4e22885628f07139c272802908ba1e0c19f4ac780360074562c33b158703542724ac183b2069255ec1d9157706fc38984169573007402587b709d12ade06380c9067600a42724ab58a5e0e2406b4ab38a66187a558c1d914a52a9e1e183f2954b16e43974aa38b2e15723e5c5ad0f952a7e2d28586953b009400c82b2953309c40e44a978e2219c2543c6350d3e1932542c71307ed2a0e023915a94fb0ef40e04a7b8606443a1bdc44906f529e60b784a3037129a6297823d0c1d299e2f0855e94cb03e43144a638e3e18cc3354a5d861203dc1db45cb8226172a24ec05f01de127252dc61d0a791b0607786c094b30114081819f027d295613982b094a715040df4a51846e051a526c715085218fe31f802a8897112c2778324909f09e44274a078d42190426a81848db309c40e646d78dae035436c4a058b262bd2160c65d058127f62f5821293e3179c2b149cd83f602a24e4c5ab04b9224e32585fd8e1e158a16dc5fd05b61e7242fc06500c21c3c381858e90bb10943a440098fee42ec7c490c10012054a3d7c6330c9919ce38787030b1519be33987030cdd0f7e35787ae803f29342d1885d003e060c06580c310ba05cc1328a4d07be16b442f43df819e032c03086111b49007e06580cf00c2017c00f861119c1007e06580c310ba05cc1328a4d00ca018c02f801f07ae053c44c89c90b5a27f46778ce519d2281432d83df1126281c673401f8196030c42e817304ca033c02f801f0c2233b200fc0cb018621740b98265149a007c00b89cd0b5a26fc0a1814c90bb275c06580cd08722934067806300c2168c2dc8611124e21723b1c6a50c950536030805f13e1052e0a6814b0ec52936032805f096926fe38d89be93f3033c065806500c218444fc860e940f108c3394a05819e032c38c861093fb032c061805f02e609341328cec924f109449349f98a8e162a4fac18719b527c64ec89f1031627ce0bf8cd493e301844ec805f13b7336c0bc8cd693b306540c781831ab1275e06680cb00c601841f8871b07ee0f0c21b49cd849a22024e4c24d113127161a883ae90bf217c1268890937f018c03083bb07ed26ee0328063058718cc338428984d61fcc161828893731a3c348866a935709ac160c3790581268e0a1813d0bd215724d0c0c9018e1b7a4ccc4fb1303114427140df86de037c86045cb8b9607a24bcc0a71ea202aa0e7c5bf039d25de10f810102b11a5e11280fd02f21a5a4b9c5490dfb117c38a419d833a05aa37cc6f90e7a1bf24b6c40112bd258e10791430d851a2e294868b08be13923f2c7e505ce170a40ac2df1029257629f89578e421c524a8c5ad1fad253e1178842929b207449f494b8c66192a4a4c7210b0925061e0812707a524fe2f985c0927b1ad4341493788d211ec015403d803200f249ac04f015d24c61ed8e62925b37541ec8db6925324a468684ef1a1124a627884f31bb1249e6e883dd1cfd167e2d9872680f7167c03d49258d4a1d0a491c5eb0a11247e2d7855e923b01e40db491b8e3a0c02485c5e10b2a1e5a481c349068a34c246fcd25068e39aa3f1c4bf0b8107b616f87e280af146402b40db81b607b46b281f11a31036e46f8dfa80d7036c4a8806a91cf151c0d148df9ac207cc68941ed83da07bc68048bf870a09e40e348b781f222a6181906e914f0dfc1388303038d227e13f82810e29227638a8281082d1f5e04083690fad0dc628c844d06e230ec191489b8c4a1842446c12f07a9222e07c822f01ad222607c88878462035a442c37d06a209cc19c487d804e20c47a2813e90d303d4433c0472089212e24b802a908f018442348498a8e1e0a3e0c7c10b85211e0328586812313c404848458cce0732421c38701ad21063508246906f016488e483580aa00aa418c63d105b1c7c38a482b8192031c36d4829813a0d82413c5210cae0dda412c233021605c2411c40f1f45207e342841b062e03fa40ec81505be206e35b8682877303cc05543b18772031c1d84819863a1adc74c48178bd602941094813870210ea407c52f1ead201e7a58746900b16dc7c8480187b636d23ffc5f5223e1ff631087fb85d2215a3fac4250e951fc609583d08fdf1c1c1e847ed8bc215723f5c71b0fd31d3439447e78a8e06fa0a3c10503c105060a3801902811f7e31a84770c951f762ae87d58e1e192a3e9c5411fad1f461c384388f9f15042ae47cd8d3a1d0a3e5c55d0e0a1c9a3e3c74d0e851f1635286fe8f871c4432847bf8bb615042af47bb88e2158a3dbc5410ac51ed61de83d28f5f029428647ab83b208423d4c1610f4f1c842c7478d87761e323d2c72107e91e8e23b87a18a7e15823cfc4770ac91e6e3a887428f331d4431847978a7e157a3c9c3bb07a51e462d4855c8f1f11f4328478d8e4205841fa478b8666105a3c4c63503091e1e2ef87828f0b01e425b478383b206fa3bfc4771f411df6239850c8ef704dc2b147798c7218dc01547758a82065a12dc3a32439094e12d825301ad1dce15083ce8ee316a4313476f8666091a3b6c27306751d9e09c83d480b70e1c207914c8017016c3fc90bb2026430400582c08ecb03c406b476180320ab23afc5dd03451d7683d87f2845308a41138dbe8eb7))) (q (ReplayFast.packedGroup 6 0x45c2b18ad7090611447c189c98c720a5432647bb8e3a1c5205ec6a708e21eec2b1804b0a19008e4e484e50052008c00e8ad30b5602f24e4c75101922dac4e4862697bb176c2a0805500a2158a5ebc6a5173d005e00b8a1f17ba1a9c5eb8a168f071af43c1900b0e912f9e352827e97bb005c27380d5143e034c274845d08be2f9421c802917ba0cec07f87070fd12f76294874d17b92f9639a83c30e361c5255bc6a51f2618cc55b864b0a5211b42754be38f06402c5e14be18bca078c20b4baf8d4a2eba5efc5eb1f992f7635486f497af2e7c1d184ea979b1cd47a84bc38d7a1d1a3bec2d10ef913862708fa8977301e425a4baf973e2f325d3c7190e292b162f186268ff31c1c388866a802f005c3528a16858f0b1c3fc46758bea1d1a00bcac50bba13dc00b8675142d12068b286fe813745dc37f40218bba13dc26781d9157a06fc387871300de0704328838709f6120419d820f013600844a746758bba1cd423986750c96194c0ec8b698e2201ba5b0c71f07ed19d6239850d0c96442c3888b6100ca11cc286864b0ca61c3c381804d0ce9095e1d686f88137026c1078257042107de286808503ed2d961d683a501ad2d4e38e849f0b092a9e4278aa6958f092412188cc812f025c5a8419d973e0672562ca17173e1394294827f143d2af62ef8abc8dfb117437e42df85be1e0a55bc7af0cde1be45318a7a90b71c6c39447838d7a1a0a13fc74d0de906765ce84e4823304645638ab7109e1e0c0ec8849041e035406984d91f0606fc1088fa904fe1c140ce885a957714a406b477d8e3e2a9a2e3cb5306750e8e3a68b9c823300940138ac4813f013405440178e6a005c04f877d143e1f1c2e38119082e1c441e483c315760e8c21c4abb818a034c272801d08a202a41b083630752192c15943a3818e03541d184e506c20074054497987520a741af482988be19123bec017142e287c3a686ff06a2193434586f4855318cc326864b055211447c184e489fb24dc32544f78a9e077c0df44cb88ae1494272409f8bbe07640df8abb0a9e11741978bcb09ca1d4406480d31f06027c108820f0252099200bc5dd12f22af400b84cb09fa13dc3be80d3175d1df64bc8017099613f439f84f71052033c3be86f4905303fc388864a89fb132c00b84fd01a62e9a3bec529071e20a227ec4fd12f21df45eb483392be0ff4501477d8996005c0f1802709d614a43be84fb0df220cc32944fd899625e400b80cf01fe046438883c907962f0c5b4802a899725e400b8b6509fa0d841b183a307522a745ee84cb01a608d42758f9d1771132e0f184ca97bb03fc08c83c917860aca5ebc4170786108c21c83a30df1099e07f823503c5053612d8bd7052a0d7a00bc5dd16de17744bc8abb03be134c5ee8021002e0184133814c97bb25e426984cf0e6a17743e38abb03be07745ee80ff04b620a41c786f897bb0f2443d8bd784b600ac05183609053096c41480d697a711740898f8309d52f3e6a98d3b0dd2355a5e6cb9d09d52f2e39a8742979303242754bc78492090c47e4ad3805604f45694bc581a610e205ec55d0abe114405e4b098bea2c225e1c019003a078c06984ea8ef7179c23f877a9783041409e47bb8bce1eea5a7c47107bd1eee5a781050f752d3e2f384711fae158c2d7813c813b077c19785e7169e00ac04e847f0a192efe06981689773007415940cf8046033a5dbc54900552ece0b08a9e9703292c5c08a3684af095c0a140cf819e13aa5d7c64b175b117c2754ba987520c325d3c4eb173f117c5b4c4510c952d4e1be8b5285030a045b44b9d8a521bd2581ca131606286a5ccc5a10b092e5e38e866a92f325e450f4b9388e6252a5c7c29d0c992e2e119810b03c52e1629486da97032534518497992f23e4c5c080c9142e11cc5c24b898c662df25c2cb85170f0a743294b858962194c0238b7097071ae43a34b03943a253450a406d80ba01b257fcaff16052e064bc84eb08a2117c3258a1696ff0c4c1a8831096fb1c5c3354aff8d722bfa5b8cb7109592cee35b86bd16752c0635b86bd16012b7e2f985f515bd290e35b86bd14852dee39f86f496f300ac1e58b778a961c525bac7510de92d9639a8b64962b17dc58a4b7382060fda3d3c54b02ce1e9a5b8c4b10b7241125b7c7350f352db639f86fe96d71d443164a7994f206da55fc421157d2da6139864c96cf0154286485b87ee10e20a6c1450056017c0a6885a96cb1d0c3a68a1e96c70aa43284b6188e612c25afc6b90e912d7611580d696b31204286497992f22d625adc5910e59216e0d7885a96b317742868473142d2d5e1c486f896ab06cc25581ae915b09344564b5387121bda0fac24903e92d4623a850c92f313ec4bc4b4f8656077406b497986aa194c50b496387121b6a481c22b04c5237e2f289628c371cd44bc411b8476186a01fc03f0235226e48188de81bf01f406f4759844e1d620e7c223039d1246070849091170e04445475b8462226a3aac0370ea908a6114875a968f1d4437f4b378d4e1bfa1fdc0eb07f50ece02e83b2872b00bc1ca47918bc21e42560c5df15812ac62ed8ab095070c14541444b8a22112a1efc5eb07bd0676116819c908b0e3442248498bbe212200ac05900292cd63a78f6496671ccc39a81e7004e1cc40f280d309d608d40004b27877a03fa3c4c69f0f11) (q (ReplayFast.packedGroup 6 0x201e2c4858b0a56183a2d3c20d041e012c0a140bd8c9601541564017900e02f40ec8c4f002d00860648610802f31040ec85df002e00845cf8bf90fa21c4c38383cb0346149c2728611003a30ac0a185a70e59201e05e86ed83b231621ccc5491ea50c5e1ff896885030a847c340cf88360c5c59340bd817a033c00b8a1a819f0ef43b98fbd002e263420088ee817b033c05e8a2d077a3ef43b988f90802267205ec0cf050211cc5ac86ab017a31044508c1e8503033c00b8aed002e284c00b82810e9a30f4043889685030ef462b87730e6a261c44789e515922bac1cc8c230a661adc377883b1072201c4178f4b15be207c043887915d1033e06786ed16b20a0462088a3183d0a0635584730c9618e431b828116111bb606786ed002e2bd2376c017142a005c39a83bd18ae1dcc44889e7159626246118c3d097e2bcc40d86b707321bb433b8af1157a17dc570808710f31cf462540cf91c617ac2398b6f16b21aac05e8c410ea6140c0678c3c817b2da4325865303aa074431b80bd184621e442f801e91c7005c4718c4115a2225425f894d187a2c1a471c5f3002e007c4718a0b160612fc3a68baf196a021c30448e3877a3ef43b98c3d11c625fc603898e91c717cc4718c07159d30f61de8c5718461a9461e876318c21932567c3b1159d238e20088e2959f27ac5678397097e320c63d8c638a4e139a630c1d522bd312e38b87150a96312a62ec2a10c9d316e2a48714983f0ef43558c1f03aa315c611864b0c9a11b47a94b039416284c50d84bf160531661de806f1f0d0a063558281077a2c9c20b823503aa3e1c43cc2971ea626fc0158879019a10e45934c57826a0aac1e94c558bea2e0a628c1d90bbe31425fcc1d918820f0c38d8bf9183d1f4620b87d10381225e00f85f5112d306600d80251831314e23d864e98a31c4c2a784e100363062627c6ab08e62da2625c6331296193449b849f04e219c2624c7191f8d311e3a68086988b1aac7f14807900e20e240dc83b105e206a621c52709c900860ec85df00420692620c017143d30fe3198c36987b1a9460f8b6907920f2c49b4c318e3a30c261dc49f096930e6319864e986f127c5cb4c358e3e30c2619c6a50f5d30c624f86709857083410880f10155307e60f806f0c9920b6319882c984f0a8c3294c238c7218dc60a4b598bd61aac0508b58817b07540e881d90c7218dc7c180bd1829307e388863909c1307639a871513f22efa60cc14310e52fae293861085030a0443c4bd3977e03fa43cc87918292e06030805f0369005e23b8016961321d460a4ab18d6a1a12510c8d307fe280a00bc5e9002e150455881d90aba068c5cf85270b2e184243bc6710cd60b3c36d486f877a1f5609c83d08f971cf43254017802e17a42d687cb0aba1cf43ea485f8bea17cc51040178bd2300c00b40bd8c1e217a00bc8770272005c05e886e90f3033419d48778bd2158c2a285430e1e02f400b864f10de3d4c02f8065096121ce60981c1045e0832437ca491462283c25f8b80817b2c2400bc6090bd21a945fa80170c961c3c31c86370ac613a40928137027200ac7c180cd10e621bc43c887510ee1b7c2f986bd097e3cc200bc6a50bd22fac05e80170f1e0ef414b82ab027201bc5e98562982f2efc0e04c15977e00ac0ea84e0977f0f241e5802a8b1f3e4c2738bbf0b1d304e106821101e20992608c6ab0c95303e1be833a98130a8c3274aa38a7e17a45514c07897e2532601c53f1545207e35e881f0e91300639e872697ff17a409685af0ac92ff638f82d10c6619b25fdc4bf17c52fae3528bea97f31cf43944bf78e3616b43964beb8bd2142c5b481ff17d52da63258b690ca52fae3558892979b11dc5fa4b9f81a208f47d44b938d562e4a5b7c6ab17992c4e20d87ac96131cd435585eb01292b4e355847d0c952af640e85c0817b1c3c05e4ab98b623dc23d6c71b07861eb255bc5b91ee12a9e38c872c9513143488584b08043177c55e81190d56008227bc5f51fa1067622884e8817b179c23e85630d56033c388863908be1384275810501a613dc0f14017804602f40ce84e908a23e4c00b8a490b5a12b2154c1690b1d06760118017017a0aa452440bd95121d3405e8023033a28ea544c02314910676352819c874717cc58442a9819e1d3435385e7179a0e8c2758029004e007422e845115a616c42ae4023802e008c3a685ad0e5d07d6212911e8047005c39a8023019e2a242f0875116d6189c2d581f509ce13a406a80d30052009c00e845d08a20aa45694a8980462a242748451097228c451b85f317c629145fa8a3e951328dc0118a310be612e45f18a45156e28fa481c42515111eb655380fe8ef717dc2f98b1a89ef179c3bd802b08a214340ff856289c3105c7cc81c085bf03545e242a98ac607e43a186a9067613820fac5e70d4e2dba04ec5f71625008e00b85410bb606fc0ee81bb09ee2ac425c8a3f013a008c48c8a3703ea0aa45f582df148907d648c8a370492283c3528b9f139e139404680c91572240c5ca409d947e1a9400b85410bb606fc0dd84f7156212e426984cf08fa158c5fa811710f62464522809d17ee28dc0fa82df85be1eb20a6c6390522193204ec6a503ba02740a640bd802e15042ed8ab1017a06fa5fbcb6b224e3d9a5fac6a512950aa635287af052a0aa25f5c6a503ea) (ReplayFast.packedGroup 6 0x14bc36f41d58056075460b4c518a921182627c15d0229312e3908c5a95bf0aac56f4c4194fa08bc3e84c3d855a308e13887ac8f0717fc3f340bb897e1e0a05bc0bf017602da60fc7350f35307623785430ac53066364824696ef1c745bb4c158d4a1932007c00f067130064d086f897f307a41074beb847a07025f1cbe31d1a34dc1a48e6c97c72f8c1a2834b1a592f8e69383471ccd2746212842113a125fe095826483af075c4bf494781aa251a5d7c37d0706091a5cfc37d067108ce119816a959718d43268acb00aa192a5b7c0d122b10e067f58381075d251e06483ae8177401c4a383470175124601d849096d309cc19f40bd8e2209d405e4b1f8466042c0b44b11846a07a23b0c0250ec123ee58888fb163d2d7e228802a96b303f40a94b51a12e0002597c45d09c52cb638983d092af0fdc1f9823902d50e664ab8ad507311d3e062874e963b04ac0da4b1382c21eb43d28b0f8716071a584cbeb03452bd61c786de95e718d43528789037a09cc56749578776255a1fcc3f907e12bc62ef854f03ae2bc462181a295e3177c4e581bf09ca075c7c14aef83a606fa56fcf5315922b7a575c71f157a1c524b0c44f159106be21289608237046c0d74ae98d4a0cfc567878895cf0fdc572c10f0e292b86504831d14912b7e09183d095ab1c845bb4ad18c9a1c441e74acf837a1b3419c4acd824600aa565c635037a45b43264ac9877e0f040154abd878a2af22bdc23b036d15ce2bd85730e291d1679f8f010e8a3cf255ec3c700552aae36f86f895530e340e34a938bea2c4247bcadf11ed25064a083d3077e00aa548c7210a960f1c38a479b8bca1e6a547c0a512452a2e09583d494bf1c4c1f94a0b84b218a2429c42110a523e621e843f1c4523de57085f715c9181630288f90bee23da4fec9fd087a110c71849fd9d5e10fc71249718e461c52461c97107fa0ffc461497191ba10044b844cf899e29da4fcc4250842297a429caa90bee2aaa18cc31910a5279e38d89e6820f041c084871493df0324069826493cf0f1c1f949e58462184234cc5eb0d31272e2ef8196934708ec1f8499d88422d7a4c6c43707e1237e12980d70132237a4bfc54f037d24fe3e9893e92db125c25a45cf8b16173c2c2493f8bca11c47eb85650a8624fc39e850d0a06080c7c08628927f1794318862704063e04282491f92da234a47ec0c7018a10e247dc4bf15a923d61c0843891df20c41e748e38a9225cc23047998b6a1e62450c73d0a05227603c85b5096d15c62b8874691231c5c2cf47c18bee1f043a3474f8192184a2dbc74f0b6e1c9a3eac71b0b3f1d3c2cf40238bd2157a00bc023002e28fc1de87d490f304b448f458f98c6163a439c0ab041d216638e87150c7f18f431f48498d4e11c4281481183b207023fac46b0ac515c640885708fab1f543fa483b8b2e1e5a418c28f053e00aa40ac71f05a218f424c86708feb005c0118afc8f5b1c847e746ed8d4e140a2e1c549106115d607686e706de4002267c3ff11e5008e0118017099e2a2c5778023002e0f0c3ea8a32899f008c00b8a331f7a0ffc47e42eb8bee1f043a542e78b723f020d2c0a113f904663fe874a819f17ac26740239892046400b80cf0c12069417383a3141a28ec25f8c07196a008c51e42e7802e04640678609034a0ef41d182eb05ce1f5457c42e78e6a12fc5f1893f196a0b9c274845d08be215c38a8be50fea1c5c54742eb877a1f5456641a5945e0ef43ea8ae6819f31240d281bb0e6a17ac2678119002e0e8c0678b2f163a453c17388570fea1d2c5898a92819f005c08c81a50376033c7de82eb002e0e8c512914f05ce215c3a386b714750bae00b8a2e819f0e8c06785c305ce215c3fa87470e961adc20d87ad1521033e1d189ef11f62cb412686b70e8e214442c82ff05d6033c51744458e360d362dc872c857717cc2fa8b0e819f0e6c22280cf10760d320d2c1a51f7a046430487350bd6133c00b83a30bd6272c51e8a3b07361adc6418ccf142e0aec2ba45a7825a16c42af41a5823206943898707077a0f2c2d346058be617d447a45a78bd618142d385eb1fae050c050847518021432302c20d0c0a304a2d3c5eb0b5a21e42d3860581a208bc7d441a58bd606940378f8712a22052267c6a70f8d06962f588730232138401480250aa2154c44b41198bbe076439a84cf02321c6442485470b4618140d184cb09ca162c013801d12e6114461583bd034a268a08cc5df03b2005c44887050e2615042a684e1082e1bb400d884f0b7230ac2428119173e1f44308852b07ee06960cf84ae8233177c0ec8119034922462ef81d90f0e068c5cf8bea8ddb177c0ec806f1f0e2052267c5df03b21cd437685b91122133c38c88490a8e27e43af84d3177e227460a44cf899e1bb42dc88978e0a1cb2448c12901420842376c1d90e6a1bb41e1871b09c2105c037889f1f0e225a376c5df03b2224439e86ed112e25443af8787099e20542698b9f0e32168c3888c13183a012c5a848918bbe1cd43a18891010e133c44bc54118a1133e0ec875f0f0e133c5cf86109123177c0ec83bd14fa1f445cf822f034a13fc107465f857a197a447c47117fd21e62f585a7182609940a182030192007423a84eb0a09205660c84e08d072054341483b850a3e1a41cc98b080223b240fc6ff007212c240dc5d500e1)))) (q (q (ReplayFast.packedGroup 6 0x27d6212842114ad0ca621283288db315f42c0827a838b1b640e2419b833633ac0c18da28337066c4fa4cf199e20d241a28d0699e3340c1a38dae8db31b6418a4aef957a1e9254bc7210b11296e2ef8aee8a7317ac281408f81c213c42888539011d1126224882693e708642b6815693b7144c52d49c781022a5a487c68f0de922ee025814489df13bc4e34539a25a14e2008c837001200441ba45c5882e08d407f425584aa18a2157c2370b8a079205ec0bd055d0bbe17282ef19e122ae455824d0486243a455c8bb049222aa4ecc9d913e6276a7d0cefb087e39526d9c4731b6533f635284770ca51a0e23b8c028b8312fc34185c0952f0dcc28347598e7a130a1d9c2d106250dc632d8cfc864b11340a943218e0e2a5a18fc5d90345073e07084f10a71072e0f7824e82a7017407090bc829742ec1bb408ba2e6107a044c21f0202113428c856f0b7e1d641d983710fe61fdc82182451f12073c0e5832502a60c7c19080890116052a7cdc2d10ce21c441f945f9876617e40e74f998e0e0f3a7cbc29915153e56090815d0b3606d22fec5e708fa17f43c74ce5804e15343af8ce5032d3e46238850c9f1f3e341978bd29f1b00ac0ef8c1696c71ab42418b629f030d8c07980a89efb0a641af4f799f0e3ee40288f4c9edf189c3a086f49edb23fc29988e89ed716742ff86269ecb03f40aa4f5f844a2d627aec8890de93d6e2cb85889eb31a8c7aac63b048d3d3619983370561172622e85c909d53d0e083802a92bb0fcc1fb823915ce25740b54f3194a2065a757c32f082d3a6602580ae9d0b0efc1e74e6d8d5a0a9c3d74e6b853a1ab43264df38bce11f42ae4ad595aa00aa444c52f11112b0626b8ac097d708dc5f54223843e088c6f94e67843e085c1118da49c4b144c28b8ec49c171d041074dc58e4205842c54c6d8e66176c3a14043808631b26dbcb5108a200026dac52f1a31306631d8c189b671aac3294dab820a04240df4a5f8bd2158a395c6c90e550dae3828a5e80170dac32d800a9b23389c21e8e329ac310fc775407f810201fc7054d59860a09c41f4838b0495324e2b68c92883f086c075841e9a630b441864d2d8bce1592693c1f303e2381a692c9b7168a19dc5a04d19871e1b6a66fc17f032a066466f4d13913e0ce2688c5bd03c5342610d8d909a03113428c837699d316a45334ce5846e07824f9c18b048227644f94cdb810201fc6884cd787b236aa247c04705660ab4356864a870b03ac247427984f20e141254cd58206236c0b44c139946011c06390449357304c116820c8467042c11947c981ea0992292c52508ae01c2209c65913561f2416e867a8513196c14483768017002c1bb800d0026104a666c24d049222c2626c383189a3d5a4dfc69f137d332e26b875e93c7040c0b649e182c206da4eec13307a9271e288853890db271c43689e313ba277e15083cf0e0e1c44394873d0c99274e564802b023e0f424a2c079192121b64a2886d07fa274a436c9e30e361fa44f085d319962514436867713bd332e1dd877313b921b638f83bb10da278c4ee82970e521cf439b894b105a3f24084893698470eec6118b12998f04cc2d78560998b04e47e44cc18e1e06fc0d1845f188532ee39985df0f8d32e638987070b1132de15085d2996b137c0cb4cb38a96162a657c0c1061932ae02a8b5e866b0cd41958016994b08ac0f042f381da0bca3edc0ed073e14e416c87da99470c14138824a971f1464226837492c71a3c4b14a538d4618d45c749bf8c6a091a3efc69f0fbd26362ed8a52914718ec3b748718a26141a20ac415108e17d44384415803e21ea135c52104d6105244cc68f09c921e62f48878910316bc3df48618bea218243fc4770ec521d62fa887e819b0334065806300c23e1c4c648638bb6065a423c8a31102018c0308875003e17bc423889900ca36cc2b48db50b72328c431488193ae220400f85ef108e226443a806500c615bc2b5814f137e3a1243ac87507ba3292423c5a3108d329600f85ef019a032c03280611946218c4eb8881194a16e454f8899087215a42128dce994b275c44080cd0196019403083d90872372a651c9d707fe22024dfc5b910c51dbe351876e90eb21d44df8880994311dc4a54c9f8cce2aa264acfc90565324e0ba8c9298331a7460c4699814a1a622d3c5e90b4d21262f38848966f1ab45c349c98e9a2cda3c7c6ab0f1d127611e849c8eab03743aa47838bb21e0a0ebc5df03ad21f635689c88f9f176c3e745b78e3616da17bc02910f9052e02c814a85130bdc144450780b241d2004c0590011141628387410a09105632e84150581324e10c8b588e97187c3fd874a9923127c2d284b4991f0ea414c8314991b0a641e74c8b8c96053449b4c8782663202642c3c107a132062d58a6698ff0a647c348898706222204dc09b0de9302603c81610b4a06d24ddc3c7078a1c7c4dd8633102a24dc6048abc98fb17cc3a54c7b81a2034c36d4c7982ce19ca63bc16707ed2b5655e8ad498eb056c1fb4c7386121be2637c7050e0e0452636c0ef015531ae31b846f0c9523e647c8ead088638ba62dc5df18b531a681c800098cf1c4438183f498cb199438a48d588422352630c23d086d316e4e581a30d7e08dc06b4c598e3e19c2368c6c90da20d02595c22b03d1050e029814295271dec5498b2a98af) (q (ReplayFast.packedGroup 6 0x40b67dc8fc9086540ae32084df03110d1e7518d51068e3b4279acf350dca3b32814c433177e1f42813c71507a2042441a4a5181020da486045cb8b962944157855ea04715a42b58dca8a1314248ec8502a03f14a44c0500d8a8a04f2051c545014537ce6f9870f0f1d402631a887ea00f16bc6964fcf8b5e1f4a7dfc4730a4524760b0891c8fcb14a427144fd90fa13f2205c7e508150e2e803838b14690a6e55e8fbe851b0a3414d802a9f7f1c848068aee8fdb14fc3f640dd81ba024a7becf4105fa3b6a6dccdb91c421b9472b4db98dd21b8c7144daf8e220f1c27e40a3814604f2672d11906b92cfe59f82491285256e4ad8401119d15de2bb869b0fcd336e383870d0e263f6266acdb90345328608881e698b7109c88f4131824204c401541cb842e072a180c71d0601147e28f8fce801303ac00449f3830227ca4edc0eb13b531162698ce485e7145c1794a49804a292249fc5a9127d30f62d79022897b144c25e4bb786fe2eda5f0c71d20112d660238f7c8feb179c3fa40b7a08202da578c19f19a9258e29489628f47165c3d147758bb61dd2291c69f0a451cae34e872a95cf01f466d4acf8e621c0438486d70ce214b43998f931a320002562c54718b52a961e38ae6950b1a7456745758a2e15d2524c01915e1291e2ec8be092f31ab44bc42db85b62d62431c53f1f6a218c0f149cd81e22732520c0511f7d072e06e81ca947707240e383d706ce141a007c40f018a031c588800f020a36ba1bcc3890d1e1db2162c379058928d63828a849453178c6224a018ea22b12349c69314f123464688a488f3f17a409685af0f3d234651488d10e9a28ec500873d1941280680f8a350bea28045238a410dae1ae4667474b8bea1d2a2fdc6a90bf5234655288d1187a1ca2514cc491451408625b84890969286e3a68aa49403407c81085670c12292450085ad1435280681388d107fe3f0c50050278b72286c3e78477147540962a08878a04704c423c8560a04328a46248a4885070b4c141501f966a292261ec71b18794076233855ca03704b40dc4ca19942286a7cdc52f0db5213614e8db28ee31d2442686ee8d8f17843b842d785ae1b1a61ec3ff14012d3638f8f9a969730f406080fe96932d245a586bd16992d2635b86b91691400e38e858a98270c14609443584720fa421a42c58a4219741624a5b93a604bc7e446078c0e296a7f3c73f0fde1ca27aec4730ec534160de818507121b72678cf5d0dfd0d2e1a58cf11a093f7e07c82649db3162c08185ce84f70fd41fb838b04f530f61c581cc952f08d421c439987760e624b0c12b0371252634f8fde8cbf05847f38ed9157a30f218dc31b0cbd1bce7e485d3025e0122378c6f30de21d0a0c6c18d0709212e54b894902ce212a3f0c8510fc2102a032c06512c136e60f081e7046e065a6d6c9291bad0d2e0428cf11b5a0d2c6dc4f318036009409f44f389ea13cc7634e89826a048c31f40ad81e202b2275c50d0bba13ac2824e7986a2011c18488851f7245b25dbc307038d1a16028804d042110260848bb683db1a140f68408867b0cf457a80fe9ccb3cc44734e49820a078a68ece4909e63472054c04b01511f0e3a090030f860f4a67fc751191526665648b510e290c062d28300889306f41b1852913310be60148339067e0e2450342ef889214843b442b1804a006415842e385de3a2473c82e319fd0bbe1778cf705f2399280bc69d0e5630642c689b899171cc43e64c27991605343bc8937184d12ee36684ba9f333e64396501595920f4a23fc47f13e1314e3198c52a0271cfc2865011877604bc1e9500f9db234e2804c63d094219aa76cc051008e06d269cc02b023e3252697c3bb0f5934a624f82c295770eec646488780c60e3455d43498a4e221a1a2c3491a7234a41a28d2e9b4b0c144344a05940a2b8a676cb251e6e1b947674b258dc61b9c76c4b0b961617d45924b2985762ca2670cce11b4a060c6764ce1832a05fc67050078e0a1c4c1fa500581a2071a66fc0631fc5066e66f819a8f2f166c3cb500388de120c2ad89409a5b11c469650018e061c143bf4fff847a18427fec019024630aa7fdc6a3066606f226bc4d70a753fde152813b07a53a3e35086af002d228639f88a0951f1abc5474e6f8e221c0c1f94e698d5a0a743d7437b81d20dea46ac42511a90d267348e8f069239ba734c34b068e39a27fac73f04253fbe36b86dd0a5206f27f4c71f07e93f8e1388834938b0df44e2427b84f6071a0a5c44d02950dee1b790c0802345cc1bd40098a2608640c0856d001200340084009830208642b68008890f144c2434fdf8c6a194264ec68f19393f7630a86109fb713ac27285dd037d3e2e33186690e2931960ac8f8b171d14561e3810b07d207021bac66118c9087610e8514801300241ba4fd9913e0d027e9c7410dfd3f463ce9173064d3f3e2b783269f9b14b40384fc7844a0dca7e0c06307ce1c54214810f1e8a15427dbc44d06ed3ea607686e909dd2b960868ae48a2b145480d437381020dcc8604835885220d27d2c2250ed13e8e11d816a8cf709c418281c6858f0b1c1bb45c981da1ba429e42c7858e19ea160c5270b91004e32e8521217643cc1bb801305813df618280489eb71b8452e4daf8132084a681c3cf1f92014409f4ceb8a7e3d6a52bc6a907523df248ec5a51239) (ReplayFast.packedGroup 6 0x3ccc77d8f3b0ada3d7c080c5211fa1005600684ab094e0c14023827100be0f5c00a8d851e663c64661817b0ada3d9464a879d08d219242399173171e3c9c5af8daf0eba40d453189bf1586071a00ac3d7001a12ac253830504e2011c02f8015176e22fc0e38b0f1552031c06a904502e632542348473137e24dc27280fb02023c947618e9d1dd6145c07681cb844a271a080c10102aa05442b682251e01040628980590f3a420c8b9807f0ada2e3c7508ec9005a3bd203fc0591daa3a94780802d81da3f1a00ac0150956017c32a82d5005a144c03f879d22e6072c28f83270ada396c79e80f5069101fe0ba866107ae005400684ab060a011c138805f00fe04046d28173192a073c7b2856d199203bc70941cf97aa03bc6b141019ace396c07e817b0ada055203fc2bf12ee05cc2b68da51cb500b60ba866105aa19541eb8015001a12ac2538305008e09c402f8cad1c8a3c746bf80f502f63254234864908e601fc0778e0f031a087c15f879d05b245cc78a8511037a03f478e817b00be00b42b58100831b14a42718daf00c500b607e8f1d02f6017c0de8f15005a0406790852f020208c43b2834701c23522080c49d1b6a352437081ce805b05ec01640ef88d224dc0898aea80ff11cc234817b195a1c7c0a488991b5e24dc5758f1507ea044c28884c71c1e088c790856b005b16fc30b82da802b003425584a7060a011c02f8219005a01fc1eb80ef177622fc32a81750cc2040400a879d210645cc3d983e91e3a06340f581f31a920d5488543e98caa144c0e5851f064e1144347856d15d60b0479e41019b1235fc28989f30ada3f42077c4ab0482052400680ef036600e2077c305094e12ac016807f001a03bc7e48a8281df0c1425384ab005a01fc1208149001a011c669864901de04021a3c1cb1d3a3bac78a8511138d072e289850681df03bc1b041758e3e003425584a7060a011c53188710cd601243a086af0e1e18f42af8484820306cc822407f84e229ec1258ff106ce0fbc03f84411e0101fe0048ea8805b086400684ab094e0c141388d851e663c640ba80fd0ada00b413c8a7b04963a8c7688367071a020407488370a423cea016c305094e3c642558f330ada00346c28c930f3a45cc5c78f270482052402383d7036600e4822827d018e354433d87570e3e0d0c1a389b9109d003625584a7060a09c402381a91b163b741f48149005a0f1c0bf800d1e663c64661856d00fe326c5878fa080ff04147088cc302120f1c1828271008e411413e80c71aa219ec0f79003105a22c409182b2801b00b408280fb004e362c1f482191dba0f5c25584a7060a09c4023805f02a2420c3d9800d1e3a383c30e8385039607ac6a4910b01de09f4054840708e60aca006c0fb04320f5c0a8879d22e603ac0848105078e0c1402382710a2601fc32a832706ee15b40068cc902020dd464d8f3f00720dbc76a407f917e01fc51d402d87d23b741eb8d8b0956129c182827100be32ac01687350e6633246618cad00022c440c08513161e19546c8402d80be09c41828047005a355a6c8c5070fee3e244f982bf1c25141e1938fb70ada3cb2080c2190a26002428381011c2500b676e830504e2362c1f484ab094e1c1c38f83eb005a071c1b38d9087df389c76143e99dba362c1f7843f060a011c138805f07d22fcc6e98dc7161e0fac1f18039106a326e084811f105a0aca1f7c4431b150fa602f83e902060f9c1f78c9b1fc53c3e0cf810311b605aa76ecd8b060a12ac253827104f229ec1258ff115e20d9c1c68d911bee37a46f08dd32062371c6de851701d61b9c02e821b010245a26c8cd911d863aa62208eea9b2336442208e279da2002476a4d919df600247804d8b860a06a46c58a7b1fe236426c5c4ab060a06a472d84a71c8a362c0cf8da70ada05cc72a8513008e09c402f8e27176e2c3c6c84e2787ae30b432a871f064e1fdc7c4815501f6355a6c5c4a7060a06a47228e550a2612ac72d8c2d008e09c402f80391826411413e8e2707ae031c06c8d230cf601f438f8d5701f60f1c08181050212369c70383750ada087c730836f21c5355e41a8937079a0aca438c87119a70c141388047192922de2b68c6490e3298c31984a70c9500fe669803e86db398421f8f08807f3c2401f843f1cc100fe5418b59060a011c45b826f01ea36940d48edd1bee05cc6c58fb906da0f6c11280fd0d2e2c343ca8ea92032020401f8f0f08e6129c85c8f3b1e4a355c070887099a70c147f88cd307c62d641388b0f15063f2470bc71f14c618cc2ea8f42805b0c1407b88a7005a3fa227ec30504e2011c02f8b2717a60acc01386370d5a13f232ece611c8a197470b4f778c6208c43134e018aaa3dda280c50122311dbe7fd85290edd002e289800a9bf73b3c2b78ebc9b1b08647004d098d46190c19882468443088410f8219044a37ea110cd09042e08846ce4d099a1236326cbd03d1b52085c6cb503d843e0864704503b830605e466c50399ab6063c66e5037866610aa523c29907a918b6523862c856f2c3415b83f280c7018c01581c70496153c41650358a522aa44c0854f06e9226629488988ebb09e445f871f157a26e45da84e90a2a077c2a78114897b12f43ae860a944717dc51150338c82190c098493187ba24c2818cdef0c3a37a27a1c05f008a3d0a817c11d0415))) (q (ReplayFast.packedGroup 6 0x3447f88a7b04f219540b9800d008e191c2398937031a19ac07d81010296002404086e3011606a463789cd0106370c7568e8d1a6e08941ed80e1138d020e21e8ee71de2113417e82c68103052c7818df11d4e3c7c7978ed7044a01640408fb701da1da2004c4a7031a052c323866b137e2e2423b84730c9211a437c8db70956400c32a800903e21b04041861503e6069c7658eb302a634ea0d3c6e9034e17220f9c6e315420ff44e1408382961be43088b070dd21b8c7658229179e3b14041832483e304745248c6f0c26282c5838db903fa02520a9cec51b92020c226822502a500262538b8908ee1be40048b068297144c0a541a790160bd433c414b8a2e144478b408b811639747258e2f1c4639046d1851701063edc076805d1f49022e0d38517029637946e78ddf01063edc02e808a8297145c07580590432052c75f8f131d361f5c34082d68297086402c80eb03e23ab47788e95029629420f8c05903e207cc74f41f184320164075808106e6087420f90bb05b23edc29e8fdd1e55069e0758f031be23a9c78f8f2f043601640408513034d073e6dc86e90dc6002476b4101802a044408f81008223018c63740098dd21b8c6e480091d89005625584a7060a09c4023805f04de35640cf801501de044413c8a7b04962a647a380d101aa0e343fc81770c8e06345cb817b0c22039454989fc82f718bc18f861282ef09c4264417586320f82088cc9502b624da077cf71088a2a62074c4431c5902466e084431b41018e182800d00c600546ae84a71afa12ac6c1856d01222f44023827100be03a453d824b1fe23d1c6b7838d1aea400c37c8d870dca0f6c53f40e9992a191c0774091860a09c40238a99038e2c3c55483d7018e35d46c39045044a195c29081731fa2055a031c305008e09c402f809100c60acc3238469126e044c0748da51826411461280c715d619ea074c27100be0c140238063056624dc08884730c92191c07480150956129c03a81b3139a04040ba8bb7117e0d820bac22b08e6273438f8a6301de0fd44438c692081040618284ab15323dc4419406381d2129c1828271008e0a9c64a806281d32d6454181011b4a03a2085c9c30736254a080c27100be2d64541804708d2274a048c015095609040488b59150606cc074c27100be24dc08984690c8e00542538305008e00e46099045018e032433d871f14c6042c4cc40918482005425584a7060a011c138805f012203a420d81b3208a031c064867b1b6e1c7c0ba866101de0acc1dd810082eb298c66940e981220f5c1a18241002a0c140748b55007209f46e087571a6903a604883d70482005425584a7072603a40bd810b1b9a3b9477b8eef01fa086445b410b84e20c1455486610cca0e34023805f07c62d5488281018e2a044c7f140e987ae0d0c120830501d237ac3ab8d5316aa09f2074c305072612ac253827100be0dbc6698a63126e22fc58780fb1b9a3bdc0c0807e8123090400a84ab0366304a047cdc11d9a3af47698c930ada040203fcdcd1d563b9477e8e931dee08640748521010215b441b40379bba36ec6e08dcd1bd6017441380810436148485d837a802b129c1828271008e017c03f400d802a003401b8de880ff042c49b82b31f92018e1e8824b15320e343fc4037860a011c1378e551ab210fc77d400d801a05d41c68ca319a605d41c68ca304e20c1455486610caa199404781cf094e003400a807f0a26011c02f84690c9211cc0bb8bbb1b5e24dc548806301de3f046af8de71b8e36547db80ed0fe641ec01b8d0f06aa010a01bc03703e202420bbc64908d205d41c68ca304e20c145548661011e073c253801500fe011c02f8daf126e05dc6ac810f00022baa0bbc93708d22aa43308655071a144c02e8bf31bce371c6de8a9100c603bc0418fb701da0da46ca90bb21820854111852f0c2505d604781cf002a0034182804704e2017c37c82db02ea22fc0e380c7208a325422289bf126e056c6f38dc71bee36f4340817685b700341828a9909563dc425387f907a220ca0f9c08301163eda0e7c00d060a09c4023845102f6073c13c824b153203540c680491eb2139427d84f906c10636228818c839f1144006830504e2011c0ba88bf038e035464a818d88e626fc272417b88a2011c02f827116be0c141c68529194642bc55e903508e6334a047c00d060a09c4023805f01ee229c53d837f115232540ba835b08d211cc047818d0a52425a047c047060a00540bd8a7b001a09c464a80f711520d0c45381750cc20d641bf8f5b00be073c1378c691abe343c6f380ef006e36540f8808e839f30b46b38d231c9a03bc01b8d27011d05ee53d8305001a011c1388039192a11cc23480f711520d0c45381750caa0d6473c84a70956005403f851301d605ec37086cf183213940e789db0a7a0fec6f78f3d0c2a05840af8610839f202c40490bb20f63edc6c087551a9905ee1bf8a5c80ff0c140238de104de35646b08e44805b145c373853c802b003425584a7060a09c402f8149002a09e453d824b18263fc454c8f47071a05cc801802d1e3235fc7928ec31d3a3bac07e851701da08941ed89c6805b1be432a805902f6144c03f81cf0ada0c9c85d81f31ad635c40168d7883e73d7c7848eb10dce3dc459041cf9b121a5c780407f8a261e74841917300fe15b4193417b9b0a) (q (ReplayFast.packedGroup 6 0x1433384ac82ab09c418280050152001c25481ab07a20eec0aa4101800e00141828271008e040425481ab029602a45fa83d1192a05563fc8153871a092a0a5c30504e22edc55486f882231c7c0714101800e00141828271008e017c2568c9f0df2229c53d80a917ea126469c40e982621582071c3bb07e9037621f84431b7d0246399871500db153c2a6802a801b2a541fe89b6800f001c60983e7008e0c1482280c70cf61c7c01c800504e2017c05483d102063c3c015849f0102170a003cc13008e0c1482280c70cf61c7c06c80c904fa00e46d2800504e2001c44880a907760f443f583f51ee21ca481f84a90b5a3fac39e873f129614340248343206e0d84415840f0cd6083c660863d175a01b4048800d01ba22ac17e892b1a0e07bc6c740a9808e0acc319848e812324a46d680911a15001e003800f982600141828271001e1c441dd848e801f304c0238305208a031c33d871f00be0fd400780158c6618fc0828176801f011c1829045207e304c063867b0e3e03240628da5000a09c402f848f0e2a0f440898f451e86102409f84990a9a117410084ad0cd6003c0f4874f0b7618b45b58758800f304c0238305208a031c33d871f04fa00e46d2800504e2017c0038667220a1984256848f07760dd47a283d1020e102409f8fab0b75001e04480151826011c1829045018e19ec38f8039000a09c4531804905660d0c1dd8fc907ea001c036863d0cd5024627a8de280db304c0238305208a031c33d871f01b2032413e80391b4a09c47a1863b1bb637a46e38d0f1b4e36546fb8de1012200ec10b851706de01b200acc13008e0c1482280c70cf61c7c06c80c904fa00e46d2800504e2017c0448a630ff219ac0068049056605dc31d863d0c7e0d0c048812300290246276892909ca375c27a8d0a8113304c0238305208a031c33d871f00720014138805f0cc612642478abd07ea001c7a183d0802b304c0238305208a031c33d871f01b2032413e80391b4a0014531866b009218ec31e800d002a1abc275401581ba2394121892e801b343403e8da11bd637046ee8d931bb20dbc02e821705dd00263578f66800b0c14023827100be129c255800d0012369401c8c13208a09f4063867b0e3e00540408fe3000a02240818107020a18cc330804905661be41a18123024e3dc401e84ed012202a406ecdb91b36367c6d4851306de0bf43ed40a9888637246838d8f0dc607bc4a140898012304c0238305208a031c33d84ab1ee23f2448f4005808e0c140049045018e19ec25384ab001a017c1388c13002a00e438f8081000a052404483f4811f052410c8e67044e3812044c4ab1ee240b448f4081a08a031c38491050cd500160a48c13008e0c1482280c70cf61c7c32a83d704fa00e46d2827100be3f8c21480fb020e0414084863b0c661984339804905661be41a18123024e3dc4633803d0d5e001404080890a2e3894045c4431c8d020628985211da6110c72b400589da0204002856d064e1fdc7c4818702a9001602c80051a3e380c72e8e231ca201f410f82fd0ae9001610c817f02a21e543ce907b22e60b641bb800501ba353c6aa82f31a6d020627680d9019202047ed8fff0c2a022429b880b21060bc40458ebf08863902045c08b1c3a061c17e8402811708640c08150811338fc2218ebc81031d7c7ba874f0102022c5834081810222ac549803785fa3b0200ac3c7077624dc1594009801a129c182804704e2017c0b9801500122edc54c88bf038e2c3c55486f907ae111406a8d25031a11a42398477126e2af407d803703520fd40888c6f0296273404486e30dd22f3c7488dc91d6603840e540898df22c1a041c271060a2c3c45f8047164e13f4156403784e2017c006830500122a642228aa9176e1be4692893701f62c3c0e380d5117e11dc0c6836707ae005425584a7011208840418b071b723cd4045808f089a22dc01b408f9e521b94763408b9d7a1b9478d4083888a1be425584a70105022608281b2810338743748b0680ff14cc507400984e2017c004807f08d2296c23b8445143d01fe02f8047060a129c00480630cc2111438f83d70caa005403a8173095609c41598c95079a3f2c80781a9204e0fd4223846508a2114c3998b3322c6131c054900300fe038c044808117b22fbc5f88bdb17d22e44834856903de24ca044c79d210645cc3d98377184232a45d58c0503de0e12040c2bf02ae302c2b58c0c80ff1ccc3988ca7197a2fb4658856d11f5018e38f827114c619ac159863d14b500262538305008e09c402f824b071a0024655863f16fa018a004c305001209c40404063894e09c4182824b071a1fe4004808b008e0acc00a84ab00be3d1c8018a7b0caa003408080630056111c03f4063802a047c031811480ff29ec1828ff104e2011c1598279009213f4125838d0df20354068801500ea0034253805f0056119c232807f025602a40f08ae702f618445838db9006e023c69a8ecf1d8e383475e80891d15023e22080e880ff29ec1828ff104e2092c1c686f906ce09e400a8173001a12ac2538b071b7200dc03f8d6f0dca361a03fc08f01fa110403f4101808e1be425384ab00be0d9c040802b08ce020a045c305008e06a40bb4083839e2c1a040c0470566017c01389d28013129c00a84ab04e20c1402f8f472006092c1c6836701aa) (ReplayFast.packedGroup 6 0xef40ec8ac10d0a1e2c61540b1803e02c2111c59b0f7d088608f821f803e23ba10ec01f051e20c4320809084372cac1094217845607e412e41fd803e22ec0158f4503e711ac7ea41f18ade12f20f7c01f026a2b320f0c10302d5073e572816a8397338c0ca8da6835724c466b8db0834f060c0bf8cee82f70a9c3568ad0822304441e941599916005a0a8c5d919fd052e2ed87b682231c4c2b140fb8156082a077c2a1150d036635a88d0819b04446e84061814a1abc1b2401f803e21ec00f8061019a16bc44a40cd803e01845c081331129018600f806101b21004435887b019a0a8445240d9803e2192065c3bd1021030e09c8b2d14bd018644183ff10c9007e4eb801e80bf0f7473d401f966a3124423801f10ea017c1ff886080bf312406c80cb0186018402f85b9163a1a4a06ccb3518921052054c5e10c4d023e39e8184811704446e740898e2601b4041c337082d02060c281bd0712344a033c38719b5018e355847d0bce224a02cc4770b5a1c9c39e873f0fb900fe38187050b5a1dfa01dc1070aaa290201bc63904e2193200ac5a104a9004637186e91dad003e42f8a231459001e105801703d100160318011060a005454c8007029209c40028b0f18ce123c1e68b13001e12b429281a9155222fc0c48037176e03bc02c803f169200ea01fc305000e018c0d4800f002203bc00a8271176e2c3c55481c7000a2a640a48c67091e04cc09583cd1626047c068808303c200dc45f84ad0a4a06241c580d502f60164308803f1f421d145838b250c2e2cec59e4059854e34945a4836c807700ec17e810a80773acc21f8e28806f00540a5402d83860baa00ac047060a00440318271000a02a408f800f00be00ac24c84ac80230c1400780070292001413884ad193e0222007c30500c60014023827100be12a40d5803918264114063867b01521c7c1e680810396012400786f90fd61aa45a3866106ea056c2a985ba801f011c1828271000a018c0d481ab18264114063867b01520f3425480390e3e02040038149039601241a1865501b203241eb88db04fa017c00886150b3e00240078037002a1acc335863d0c7e3a2427280fb00b200b401d821900ce1e740bf815080cf145c8b982d90a7a1b8c7618d011d9100ee70f8d170076386a016c36f0dce00b4405880d21061f641cf844305fa100415f8e0680b301642218e39034e347472a82fd130901667108e0d1d6e34d40bf84f303de22ba01bc71f00be18ec81b8091006e3d0a00ac0070292018c1388305000a011c0d59045018e19ec0548c130e3e00442cf800f03520f34254803901020fd40e5804904fa002430a80c907ae017c68c8014806f237c17b40158caa05243358d970c7a18fc27280fb002a00dc0458ec4806f146468087f721763e24405815102fe395c71485c91cc1005676584431c9d0046023830504e2001403181a90356304c82280c70cf602a41e684a900721c7c040800702920fd40e580490caa03241eb88db04fa017c0f98361002a01645da8037080a103c68c866b0e1e18f431f8e8901f6004427584e4802340f4033856702b231943ce80111e19019e30880e500ce382472785f91cbd019e45581f11ef901667a69054806f1c7c68c866b1d8a391c7928e8903f9005603181ab0072011c1828271000a06a46099045018e19ec05483cd09521c7c04080070396012413e81f30686195406c80c907ae236c02c805f0d6619ac387863b0c7a18fc00a8e8909d6139407d80670ace184404780e5039e085c10d8517006e087470e8e3d1a360dbc362421d8ace07c60bf8604806f3c8472180371155073e2b781cf1e6e394c0fe8dfa839f2c940e78e3b08863ae20e7c4870fe642ec83d880b0c1613bc6a5406780ce07c43fb90bb1f12202c4bb8159039e08647038df91bfa3ea46ff4067842e086c03387810f3a182c4bb8d148437016475e8d471e2238fc1b7851d04321b12033c2d900ce16f4307808f02b21e5483d860b1a9234cc7d48d44842f3ad471b8f0b03fb0bf4455406785b2019c2258d451d7613d417941f3808e0c14138800500c606ac6099045018e19ec05483cd095200e438f8081000e05241fa81cb00921cf41ab8729001e105c7f541f18a420c9a0e7c9771b1a05620e5c94b1c2e2fd434f882a834f1b943738e5482af1c842c586730e161c4c0ad406384e20c140318a99161e001c0a4815681270e5c1ce89f6807700ec28884f10a6e44b4049418d8d522d1a0c0c5a90bc215920bbcf450ac5056e6258ad482ab28144794111822215bc2b58ee682233ba42b68efe821b2ce45a28b43129a2cc2080ca8107fa266a031c005060a09c4023805f01520f441dd824b071a0442003c005060a09c4023805f000e018c0cf810101520f4408683bb0496274c068838d17c205c2080c19f060a09c4023805f1532056c64a877902a9018e0038005060a09c40808063176e2a645878aa9088a06040d481771b52110c6e4417782ee34942918b4883030c140318a9904e22c3c0abc00502ad05de6d38dd30882371a0abcc6702ab3f242474063800a0c14138804700be02a40ab806303520f44088c7f909322b22031c00502aa12b40038271060a001405480630222092c06a81550cd2198c24c8b511e8606ca031c15704e20c1400280a9000e011c02f8ff100c612644e9415782aa))))) (q (q (q (ReplayFast.packedGroup 6 0x14c26240238272112c01142cf859e0e84185460b88c21c14338422586ca182c1b14061844a0184305c3a1068117ee2fd84e501a6051c305485f87420c3242cc429109f014c242420d84a60832425c29f1119212638985450a860c141e94807900e1e42423cf490fa1210e3ed846b018520de2b3830507a911fe1df856708fe0c9241ac3bb0e3e0b441fb881502ce087a1b4c32506d1133626688769063174c0938304900f11e4233856704fa33a23ecc5430acd00460088f348f0b14cc50642a998f63e6c15446b78d6e19d228bc5b504b21f62165c3b905421ebc1e98739054618cc3cb82cb0a2d01962d280790f0a2ee4403806506d30da4012821e90230a841dc83ce89db16a4276480d88ca1f6a1dcc711077e0f041798c5c86b30d641dc422184423ee23e0ca79036f08e40db47a18556314a151c2a318a5199e2cb87a08c3b08d4211423f8866098411f454b8b5e157c2d7901d02610e8e1d4829914ae2ed4186409d8746027219aca7d164e074419a80d687971f0453741dd83ba18720edc1dd034505961e5854b02ca076c08a41c5838a0c4a1d6c3ad0f89101635285e910fe11dc202870f0cce0dca405cb0b0be62c52404c2f30ec5201e2d2896c8fef268412b463f8d4e13042f384710c7e21223f9c13901861fb61e887e188f2119c19247dd80f209467da812d0b5e21e42a282508fb71f0c14f828f0f75181e303854703ae0aa23ecc07912c11f5e38983c10b9d1f0e1e783d5026a0c922c3c23d0472161a3ddc32503de0f423dbc465093212c23dac3bd1f0e1ecc54b806e8f670ef47c3876d01fd1e760998880883f0efc20f47978e3a34a2079c6a9075203cc5c3409f813e0d7a1b0ccaf12f103c607883608f2b151415f47878bf61efa3c0c2a115151de609887968ed308dc308476587b619b2138c271038d198635286608427010c109475d81920ed23acc383062511b62368c108eaf041c09f427b8e2209ea3a2c4770e891d5613e855c8e8b16a43c8864f0a86151414846cf88ee1a5e03c86ce870b1c8439886350d3e2a1c29186971cd6053414883850716114c1e180808a3b18cc28e429185460a4401546e584fa197a0cfc19f1469193e32786530e1e3e7a370c6370c72159a332c7030e221c24387827b020605ac06882390cc91b5617986528d9f16bc25b46018c02026a362c59d1875197e0988c80880b0064241865f18d6192c38787090e061012333c12514bd162660185970bb6199c2c446978e6218d454840f3853a03cc1b2437d86760df45ab468185e60dcc325467b8d96260233ccfcd0de919ce0b3827a8cc311dc2d786608ccf08f440346658c72071c73740f3a23203cc600409f813e0d82330cc6b0c961c3c31c80e88cbf194c326848306e5098e06480d304c519267ca802a8c8f3e9c083452b9166239404688c689131d442da8bb90f0a1224295852d1edd18fe2928a888c5b3e9c54845558b5e1efc2aa87ce8c3b01b407246198f7e26342ed8dab0d3632940db46178bb21d0a119c23307e1027604e8b228c17263429385fa8c0f151c30345fb8a82176c2fcccd5020a068a010c0c50041172634e86c90de916fe67485610ac6165c2ed86088b3f159c1e845958e822db22bfc0050961154624c85511f1510be217843101ad0bbe00e82ee8aeb0f445b98d028acf04ec2b3424b8786092c0e0456f8ea229947e986268adb1d0439f86f68ad31c3c2bf8c58880b10142b1418d87520632180c2592035079e08281e680eb0584180849f0e1e2ecc62c86030c020b5406b80751921159e093802a8aab119c098454f8e3e0eec1f983f7047205ac0818fc88a7b0f1c63a453782ce0c1228fcaa512ad14761688c348a330a7c80842c787763f2416383ce8a2f0f843dd43d78a920f5a283c06f1f7213f6082813e89f7135445044f9884e31f40e187e089e716543f644ef89be0612276c1390896299a275c23f01ad132636986d501ad131e12484bd811a2e520acc5fb0bd2056225dc53f07ad12761d083a701ad039e0638f6280af039c02b448f845a05ba10dc21b042109460dc81b504a205c2243c2331355113602a8618889704e45964441814e141220fcf3107a500ee0f18e4905621ed200fc01f007505de00f8176882b007c55a4409803e2d720abc01f02ad024600f809080db007c036415b803e056a074c01f01d1101e00f9032880b007c520428d803e0a32098c01f02610a6e00f829a8807007c81443fb803e36ba1f7c01f0cbd0fa600f8cf087cf007c5b243e3803e40521f0c01f08110f6e00f863e87af007c42c439f803e3a221cec01f10950e6600f87c2872f007c25d438b803e20d21c2c01f19550dee00f8aee86ef007c7c74375803e3e321b9c01f0ef10dbe00f8b7886db007c5e94369803e274a1b3c01f11110d6e00f8c2683ab007c0ea4349803e2b121a3c01f15bd0c9e00f8398864b007c564431f803e250218cc01f15790c1600f883085fb007c5df42f7803e305a17ac01f14990bce00f893685e3007c4a742ef803e0bda175c01f10850b6e00f888a84b7007c12d4253803e094a16cc01f098d0b5e00f8f7a858f007c20342bf803e3d4a06bc01f01ad00ae00f802a84fb007c7a2424b84660fd2042c08509721412112c6af014a0d8a044c5df003e07641128787026a0222114c01f00da32d401542258f6a) (q (ReplayFast.packedGroup 6 0x25041848916883f18ec3ab83d107820c940b6849913b20014190437f80620a8406d8afc812f034449781c48063098406d83d5079e3e1c20f830b00621c442198c5d00e6025c18a8311074207341bf8c4913c612e446a8976897310cc13089f512810dfe25b84b90b75025e039804b0e2231747c384330e0e098418a831106fe073425c89e3012e066c39688d502aa2184717409780e60c54188837f1f0e1c4462e87070e2609842dd87290fd21cf439f892f076a1a540108097116e154c302852a8aa710cc4a0885319c112e624f84b081b71dfc147829f01b6079e13e880681b71dfc14f8299051e036c25c841903ce0c242a983d10ace09f423385950ab9154e38983cd0b2a157a0f3c1e707a2159c13e81f308ce231c9038035096512e606d877f053e0a6414785ad0b2e154c39a83bd1f7209f409384b906121be42ab87b506fa0e3c07f455781621b244b844b98aa612e47dc452b84c221842958d208aa71dfc2d682a10866261225cc5970ab2154c3bf83cd0b5a036c14c828f0ace12e43db863e89730a642df40db8efe0a7c14c828f01b6079c1e8812709721cd42b3827d08ce1f3c2ae892b0e7e034439787b5016212b438a849709321c8a25cc77f053e0a3c13e877f0542036c0f383d1051e12e4093816d086609842b384670f9e1574304873f0e5e24044fc8a93113238c477f8593199912e63bf80db03ce0f44093828f106e119c11fc4970959079e1e687e11125036e3bf829f05420a6414785ad0b2e1d4c06d83d1024e154c2ac85570f1e442c03b84a9000a079c39a87430ace08fc35887b50a0a0344269892a847f02c438a860b0e45079e1e881270ea6079c478842d0a0a12e408641e787a2049c3a981e719aa31b42b384df0d61079e1e889e303ce182411f896111ca159a4b0c60908661d4c35889f9152632643a148e58e62190447289708f1f036c1e885570ab2154c09385ad0ea6165c3bf8299051e1e3c2b385bf085a1ed406880d50c2224ac26987748f1f165c06d83d10ab2154c09385ad0efe0a7c14c828f0866159c2df88f10c1225822dfd207006a12c206dc7e10efe0a641de84330b2e0f040b683cd0e2616b413082a113e216fc0a58ca101b627d44a640db8866235406d477f879e0efc3898807079e1c4c388896d0efe1e3c1ea496193f22a4c64b478f8fc21c1c7c3813b0f1e278c39687cf12c12666304894c92c31824130843312c2240244cc60916362a4c44c8dd092db0f3c38883d50ab231742d6896c930b27e44bcc26112ef218460d496d92020ffc54a496193f2253230bc3bd1f7213f43e8458f845a163a06dd20701b622d2216c731085911fe399861688d711ac23f4917886609844308afb13ea245c71949539c5605fc6e5494f9b9a05fc716494d813a253244dc89b1d2d25366e8817f1c6125064a0819502fe33724a0cd9d0306339a47dc3bd064a0be447d44fb8e6211ac27d850e92731a745428184926f009c2ed84df19a924ce3048931813a3382497c0d1018a0ed2495c1e30fa1118e58f8463038124a630486051dfd1b9e70c8e350dce38b248bce190dd238b247dc71111b60c92478c871005523be24c87f891cb132433746598672196246fc59d0f1d0fb681583ed0451236e26a853a918f165c2338497096506263208188917f12ac18948bb80ee0c4a45bcb09037d19a6189866909651afe26e86be91671cfc39e910b09561432458c2bb19c223c201ac4990a4a116c39180350e2922be29288ad88a212b23e1c52509591eee24c83068ccb0d741b286a31fb10a963e18293054a1eea034cfb9002e08146454035800200d405b8a7b00d1198e1dd87571116198a2c7c0b3190a05a2274c58f004e13a21ebc69d0dfd0e665bb83d7005508c6118911482230e64088465b8c661992305c60b0d0e19ba1b8c1a70cb60dc22cfc3250b3d224e5968560860f0c1c190480189aa0da21b8c37119ea195c67b465b834e06540c18d9f0cb6366232ccfef048d0e261c4833887b302c412343718cb20dc20e5c1cb07ba0f646e741cb900239f20d3c1a703951316013801d027d00c626283d4805f00c40178b8c80a7014c02a83d488ff11fc10f401180223cfc76a86e71e650aee15d889291531c4423048a795c6053c53b48a5955a0c744f4489991fe053c5464895863a27b2449cb190bee2ca2446c0d521b9222e1e783d100a23da2331c66307ed22262fa86b90ae10c2e18583d48b571d3c314448382662cb46404361826616aa18fc3a906c1044660e811109060c7a257c6ab0b6a2e4c2398a291ece149488584ae81e739a40794887825a220c09847958a4a12ba2d5c47d0b561fd43ca89f091070f241978881882e1714724444d98c600021a3c347089911be19283ce868f030c237834690f704dc0928372889b1d9c09c844d01851f5e2f086828c8f191c09f478f8e0e1f5c24b83248dc30a846d9460d86fe07322fec6a50c1903ee0b7882513c6031411680fa88972b1c22545ab8f1e1b842fe447f8e2611fa110c3bd0441056639a8158860316ac18047ab8bbe1eaa00ac603002921d62298e0090e31774622446d804e2922206c63708d9019e20680668feb150c3fa44498892091a1b7c73506dd21ae1dd8d028827151c73242e585ca104a432c69f15950d1e1a387c290c32f1c459824d1271112e45689168617) (ReplayFast.packedGroup 6 0x121422a845300520b841ea83cf0e0e1cb439484ab0e7a1cfc1d28311062a19541c68149074e074c36d8f9b13de272c21289410c0a3be467c8ef31dd239cc019805683a70d0c21981eb0da613240de8353084a074c0fc875b034623dc67c8d3f072a37440c18cf883a707ac107894103a608dc3028cf9072a34fa0a4c08110560ed201ac2a9079e0f44147829f024600d414087050e521cf4646857f0ce21b5c07dcd0501aa196201ac3db006901ce06380c90db900d605886d68047008c5dc801300461e042d78afc804701cc6468299077e008c1d48a570da232ba011c013006a008c0398c8d0e260f0438385cf02aa291c4f183bf0e220a642198097000239ac25a80fb061a0e34332820311f103ee3898307176e3d5c40781cb13de272c2ca88dc80e7004c01a80230616097c00980350866025c021807300460f541e7814902461c4c38383bf060e2edc2e780fb02aa07c2154c7130e220a0623087da84bf00d425a4209886627d4102cef11dee097c69e41f1839629da0a4c01300460f541e781230e261c1c2e7815502920c345868be2829f0e0c1da4149886627447788ef71e0234f4278886c806b10cc04b80010d66004c3ed8029004e053c6468299148e1c4c38387110ece11842dd82f309560e9418882cf062a323c15c8393074e1d4c15483490d461d0c10289f514ee00d40a48941120e3db43b8414f802607c43f9814f095617f457e414f80261fcc0a7802906160e920f8c0970026053c36b86410fe616ec62884ab02eb05d41c6875882eb1b743ae81c4829f004c3f985bb05962bf204cc7f10e0e0d3204bc013012e1f6c03c84a4812f025c646870702ea1cb40ba8097191a1c1c523829900261f6c0148c9d08a2030c29484330b46278c0a787290e7a0d8c1af8099040607fc1d084ea82eb025c00987db0052327452b8c8d0e0e1c34523868b053214a44b1875302ea1a8c43b86d682eb0d8c1048742812f004c3ed8451018614a43458097079e0a840f88175095a007407d802901ca114421985bb0e2e1c9414083450697109425c43458d0e207a140c52908661b7436b80c701a20e3426f82650c2227d44a68605124e23620bac68b00261f6c04b83cf05421144061817515f907c600e80290dfa024439884e682eb117422882810e321cc439984e8812f025c00988ad0fb50396347833e812f1c1c00987db08a2030c04b80e5029f14a42dd86110c121fa426f8c7a81cb004c3ed845101860ee42d18afc815f030c57e40978e0e004c3ed84510186009c294868b012e16ec3f4896309621ca403b80430e7e02bc36e86d701a2137c1328bf8815f004c3ed84510962010c00e80fb0e0e030c219832110ee1eec00284df015e03940a788d50c0a226c462414f82ea053c53088f714e229d42998cbe82eb0ffc53640e588660d2c4e889eb1b7e1ba46e640af88660d144e88dd31df63bac7708f0503e2350204bc0130fb6114406185a3099d00d60ba85528027004c42580e518fe088401a80af0a76113c45080970bc610b43da80c70881154e3a48747120617cc42e8a8c815f00d407280130442009c63f83bd1096200426987b501a224aa01ac0e51f0e004c1108c7f077a212c057809700f22cd401a853b8026025c2da8bb8806b125c22c803485031c6447140978026039463f809701ca004c14083899f662bf2072c0e502f6004c0728c8d0e0e0d341c4450788ae125468244cd9f020d7a241c4991a090e2600980e50532277457e437f966a2bf21b4c84b10020dfc1b4828f0c820e22072c81101ca2cd400980e509062bf2212c421084a293a072c013012e039225ccc5f114a2be220fc63d1f26133204bc079156e16e46248419012e29e41319020874b0c54306831086ff1cc41ea83cf025e1c4c383871106fd0e26350853b07120612072c0e50723204457e437f90021a8404040e58866004c09989dd07a20a3c389870707820dc44fc883701ca0dfc2cd846711250dfe5498609192d0dc62d8855f06531cfc39340e58fea176c49b8cd509b22b5a06dc30b1f0d004e0098b3501b60394185c2a115f9085636b8b491e06061c6ea41dd920a238448388191191039606d83cf0e220c2c06fcc5d15f900c63508f668027036c01882a111da00c414f829901b6077400983bd0a0d004e0ee841f06fe3124018829f05420a64147826101b60b84219833f01ca0f447f387130e0e0f0439687e902da1b5c4fa89d91332442c03b8309000a12a44a9894f19aa0e44289832509b2035c10a801302f2062c6ce401380ba2e346b48d7b1ada004c06f40e58866312414f82a1027e13144f184fd021212e44bc874d1892098419480e50c1217441b889c918863f4c0d1437186120c0c1d28c5706e103963a68553037e03943a08b9d1fb5154e2198c4904c2214c670830913f912e61508c4913c610cc13084b883bb107c1bf8031053e0a8414c828f01b6154c1de8fb90c2e118c5a584fd17d6070420b85570e9a1a7464585bf121e07722dfcc4904c217b44e483091261165604e8e5902fe37b22abc0d3091624bc6248fb9098a01c4130886115ee19746dc8afa8aa700c4150843304c227d44bb441f86fe3124018829f0532098406d87171ee23ebc3f48737083e155c1e684fd00de154a2abc3d1078205b44ec800509520c822a9c433054209844f184b993ea))) (q (ReplayFast.packedGroup 6 0x1c03488fd0bae00445834069806a004c00183bd0fe221bc00587db000e3e1c7dc81c103f212647b881550cde0c0c47c400b806a000c00983bd191a005c3ed80070c823ee43f884631f0e0a84147886f05c216ec0348b4b00ee23f416f85d71ffe0c4c04484a9001608bc3e4400b85be3ffc47e85d7001503063208189030a016c705400b813a2bec676800b1bea086472f400b813a3b6c7a08f231d0e3ce4076800a80ef000c7c3828f077a004c3ed8c8d002e190400387f110de00d42dd806916963ee423182a1019607040fc809900ee12a44994077819618241de8c8d002e1f6c7c382a1126601dc19a84db0a6102663048605124e235a034c49916f900d600183bd0e6a004c3ed8c8d002e19044378f87061615245d340078026000c3ed83bd191a005c3208fb90fe2118c7c382a110de1cd401a8c49000e1a743a684190fd232ec3e380690e0a3dfc100841706f20264255807c81331184254807d91ee33844764007806a004c00183bd1f721fc42318f87051e21bc03e8b4b000e032c0e081bb1892001c359860911ee249c1e58a6c80fb00d400980030fb60ef464680170c823e1c39a8717093210a42bf8670806b000c1de80130fe221bc267400789160e3c5e2400380261f6c0038013000600d41d1800300fa11a42fe407d802610cc0038003006a00a419f807d0fe612e203ec0130fe6109201ac257003a009c0148a070d3a19040c283d909be00d4646829907520cb447781cd061900d60558339173e03442b680348007000c23280070006281c00980290066103417c8433018612e4001840d13e901865828895155d01765808afe80670a64030402396fa0172001c029000e10cc00980030046113c22d80c300fa125c24a80330182033c14c8a471f2e0e9404c89e311e612a410a40cf8052000c227845b18ba125c00980070046125401980c1018610cc19f84b8813302641e740c18026030c21240998e0e0e94254872c80fb12640014033803a009c014818503121d043518339018e034405580350c2208a2001c0290026000c04c80c10066323414c8707074a12ac3964033804e00a400182f300660cfc00987f300f90306013802905e602be3f98afc8133009c014800305e6115400987f3000e2df457e40038026000c02083cf191a00cc3f982a100520cfc03ec4330695019606381c480831c4c4544003802600cc22380270052001c21982e108be114422e806513be2df462484b100f205b404c8343191a0a6452387070e521cf439f89f5015e08940ff88b701a20734060804100fa033c14380030515033e3dc87bd10060b74413867d0dc63b92020ceed1dc63bf473b8e830a26010414440c19e123bac73a826b1d0102be013816d088e00a42738c6301aa27bc4a681cd0c0a3ba473f8927058a3c1a04cc43300ca277c0148033067e004c22880c3069501f67318e7103560b12032c01308a2030c22f80de80bb1144061845f0cde23bc5cb866b079e1fc42dd8005060619a2019c01d004e00a400380130c8200cc0c281890e7a1d043518339018e034406a80ab006a08a43088087003a001c0138641006606143518189161a00a419c80d501a21d0400980c7015600d411486110a9a11845cf878908661fcc45f831300ca1f2410489f9160e24040cc86e6806b07a410d897f041d00ce320800700662df462488af0026001c320803316fa129426f8c490c12114401a80c3003a009c21981eb0b7205b403e82990d460f64060830d06a627d402e809d1df23c1c7398e7f0dc60b9203ec609086607ac021842500ba02747748ef91dbe3c1c69f86570dc613d456d405d8c123c247758efb1dc235047828dd300ba148403e80e10922202c15d82270eee1aec17640338026114401a80ae800f004c0038023006617ac3ed844f01321bb4067403380261f6c0098007004614b4014844f08b62114061803301f6052420c87e90e2e1b7c25487588293116c22780de81f724e414c8ba88067001c0148845002600cc067845b004614b424c8f571a0a0c4c39e84a90e5d00ce0038033019f126436b403585422522019c00708b6004c011852d00661a8c2414033800e00a4422845908b6007401384330026008c000852d092e12642838723006601cc7ab87410baa02ac18683cd0435008e22b87da800f004c0038023006a1a9c4068538806b004c3ed8013000e008c01a80cf0dae3ebc39e84650a71033e40680998d32025e3ed864100af0be446d40358866008c00980070bd61d4c21686d7105631ec4fc8035002620340034035802600d415487f0806b004c06182650fb600a4013801d0c7a31440b484610b7605546e7806d125205fc7174023800e004c0118035019e1c043f440358026001c3ed845101861b8457e402380261f6c26a84d3004e14a436d86d7105631ec1c68023006a1c5c20f40358ea62b3c7a8402383d217ac27f8e0b12fe086a003c4330026025c01189df000e1fa43838703191a0f3c1e8828f027224e419f834a8067177c4e581a30a5e1da2003c0230026026401189df0866025c00080130fe600d40298485007a00a4229845500660a6400386d702ea12ac397873d01f5001e14c8faf0e2e19c439e82f5071a2c3404083cd098620ac63d8f9b13de42e44e580068067008c62489df00261fcc04b8433000200d401e816d00a6) (q (ReplayFast.packedGroup 6 0xa47c382a106fd02c60148f87053e0a3c03b806d1f72176c093859f016233fc0aa40b180ee176c0148f87053e0a3c036859f09be068c7d98fb9024e08a47d183bd17d632340588003240e05245938187000a0c0c06d82610332008407780c3034e10546dc40ef92862b740ca89f681b700a47c3829f051e079a03bc077189200a400183bd00ee3e1c1478c8d1f72030414f873502b619042cf82a1109e22043448b1703060c0c00280db0bda1d0c37c875281b7167425b407780ee000c38d834d00523e1c03b8fb9051e0a7c1de8c8d018202c40018b350c121c6c90382a1111607041308005013a338429540b1824e09f40588be5000502ee06d802880ef00a47c382a115fa00a41de8c8d1f0e0a3c903829f1f6606ea014c003017603b403b8003017603b401480ff03a60eec2a387210e66104c4b9814701de062442781c1059a05a43d2869b0aee29643f38583096503b600183bb0e36216c7e1834d0e7e16b4445886b1f920fdc1fa810902e900a605d8003005201de2ed8cb715f900a607f80bb00060eec0ed802901d60a3c150829f01d900a60ed80ff01761c1438185f9028e114462e8afd0e0603fc05d87050bf2076c0a3845118ba0074014879d03ce01dc55f8978828f17e42728c4301a6051c0df407782d23eec068807683b703bc05d80ff03122bf2076c06d01da02420c4c0030a8224dc41840bb800602ec7e2818883a7000c1dd87ad123a1e34166908e831320440c48afc8383000c1dd857480c301846384189800602ec1dd85971f92049c0c4823f043d06260018fc9024e0eec0c440e188ee193a05dc00301c203fc05d89df0e36070442d834d0e6e191c00c886a8383000c5fb80bb81c203ac1508abf0175038600183bb0e6203bc07080ff03823f0c38d85b910b2174c44583f707ea0b34002843701a6073640d84b0838303bc57e80e180062aec1dd80ff026604ec09380b101c21c6c74c80eb051e06ee0f38a930c1209840cc80c31851038639880e08357165c29f87ed0ac1066613088c911d222d426388fe832b2cfc25e4191848e064432084e28327143402580a70a0603245d6418f89fa062e2d28dc481130a3c3fb8089085e136424a877509620b64639418988ce087a0c3c2330381060e14f828f0e620eec390815b07ee190429b41558d3a176c0aa822909be076c365861082eb0b340b440578162015c0154169a0ae31840df4155816213bc0154149881e0fb2021c127027600ac214804282730a3c2e940ff9f92000a07dc3bb1f0e0a3c05787b3059a0fe202fc5a90d8e1d3c02f40ed905217e2075c5d30005001e2f3800681c31c544ae82c904f9037e264866c81bb1e54281400788e2001a067c5670d4213ea065c6c90c7630da061c243049a24ea05dcb4315b22d0405d8b308183138472480af81a20cec2e240ab963e1f4411c81c081331db4047c0ff0b8a10e2044c4670acd020624e830e80ef051c4c6406980d233640ca8d6480d3063c0c58ce680cb01940c5817f1ab501966b281791b39017e7bb825d0c61010e09d8754806b1bf401540138af629e2003c8490ac5000e0038003166a0a840578012806717547c1881a800f004c00185e5000e1d441e787670e1a1c1c49287e915f9001e0038f870542004c437837f0005004606e844300bd002e6ce83dd1c29001e00987db0006004c28b8029000e002c523833f00062cd44fc843300221b5c5a48d7b004e00d40ee816d02f23752005c013000e000c59a89f90fe600a42198011025600d44f1804302f600cc4808b490dae375410a800b02fe12ac71a8efd1dc6080c56c84f51a85010e59a89f908662d2436b89e31baa0cfc45381dc806b001c0018b3513f210cc00886d71692007401488df0b3a3234781833f03ba08540cc858f1c69008e81d9038801737540c18cfa800f000c59a8013006a004400180130fb600740038f9702562a2c12c836900861b0a003c003166a004c3ed80030bca0074005802309be0efc1e082290b7a0a841e6800702da111c33f843303d627e4034806503262402032c01100261f6c00e829911f60f34150800300861b0c312820480870d64055804300c901a66ad8d7300d235dc0c3890080d318543128d751aca03ac288821902fe093c19182450f61002e0018b350772004c3b38afc800f004c3ed801d0e0e1c4c00185e5000e008c545800a80470f3414c83c1043623ec61580ab018a07a2008c013000600441de886f1122008a020c4650d42135429c4011800622440098011006b0f4409c80238ee62bf2008c0130fb6126400883d50542291c00e83c10e26000c44880130bca1fe4190838d004631ec7cd8b85139601040f484651855008e19087f9071a00741e087110e0e1c3438985e50da623ec129820d0d8602ac06281e909be020439e86310b522bf2008c3b90026000c448813915f9002e00987db0006007446f40078c5617fc3ed84571732181a001c01300061cd41de87db191a005c320800700161a740c286fd002200d413f87228023115c011400b8026000c3ed83bd191a005c0038a071f0e0a7c150828f0fe23ee44378035001600445a5806911fa0b7c05588af03120bc4060406980d218243208463038202640fc859502aa1cbc457808e80d307642ef854d09be068a008c0350026000c1de87f110de002c7b88155191a) (ReplayFast.packedGroup 6 0xeec1018fc903f20a4c2e941d3840a2552071c0e303421cb2071c3bb03a6038a104c71b0e521cdc62485d31f920eec1cf82a50e2a147c22984990afd081620088ca84070eec09a81fd07a60ac40b5c957107e09c41fa80d102d504d61dd85d31f9204d4091804912ad08064ac8401119907f679881f983f22c3c5b9895683f30fd41f9900503c107ce38d82d11ee20fc44f38e6f169a19b42bc8c7b02d5070e0e18a3083e30f1c63b41cf8d420324268850881bf1cc438d87eb05a23dc431d8c590a3e2a941e1881509520ecc188828d125e18ec39882d10e3e073c1f88feb01bd07a644f84cc83c7179c28141df85a22d8206fc71f05a2037a0eecb610206255a0edc0030de504a60b087211812169408e812900560f8424b858a83070f140c141d594862342096c5e104b204b41098300833f3f540cf8564829f0b3442f40c18d4617a40968bff204a21e423c84670e1e151413e814f0181074e41f83f682af0f840ab839d086a11320e4c0d101a61b7a0e0cfd7201a34b20ddc27d0a95028e2d4800308e23f5c6968009113a028a0d3c0f9081106662f580a116cd050e05285eb102e050c107419589aa00aa0a1c1050285063e5038841066e00aa0a7c6a3029e086c1aa81bd048e14a4597418b83160752047c333011d062e19b836c831306244d241818bc611c436385a90f22060431882c1224e14120c4c4f912f5061e1de83330f16053c2e2802703c5060e16487ac82eb17dc2e041498ea205220b8c54303e500fe01f805882d3127c2a8415f8a7e16220adc04b03f905561e283fa829f3fec3b784e2829317647b541478e9e299209ccc331a620b445fe831101ee053a070c59b01c104be31a869f037a19ec4df410b8e1e21ec52f41098e1e1c2413d40ff8f0e1efc3e784510bf503ee50e8a1118aa2852077c47b08d20752074c5af01d103b60dc81b5045a05c2075c2630365036e19e825b0df1033e169828316c20dac0af90548187164c27b40c18662112205dc0030175024e049810a8177308c2e940b18ae60fda057c003091902763528b46812f1b044e681b081132b6459884bf168501f60018f7880ef047c097802a80770ef400184e1015e00ea037c685185501b6026835880c3000c1a3405f87fa2a6a02bc00303922a6474240438be2107420540359fee0f3c149859e80670a5c00340218d3e00dc0e4400786e62022001c00700420ef400182d116c23f240818815043d00860018021106a001a014c13b09750086003800307761c7c1688b6107e608e421b838f0a9e146429e8764800f001c01087190e5a001c2d18021800e015c39a83bd1f0e3ee4001871b00423ef43ed8123085217540194021800e015c001871b1f0e0a7c14783bd191a3ee439a8029008600d403780c1020a1774030806d09a60e2c0108196806b00d4003805700061c6c3f58f87053e0ef46468fb90e6a00a4350805f04422004503841100e6228430d850480bf00d400380030fd6015c021871b1f723e1c14f83bd191a1cd44ef8029038221ac445875709fa098418180050212105c6658b170c1222c404e8ced00ed00d60018057006a3ee202bc00713be00a402f85eb00062aec1dd8cc50fd61c6c7e58fc90ba604d4091828f0faa255c04b83030fb6216c36b873d0e6e015c66f86fd0a16080c02e80778c12027476d84431cbd00d6003871b077600a4093813b0266255c164885b0e5a1cdc2ac803480c3001c4ef828f053e01b432283250e29017e00389df0052000c55d83bb0e36010c02f80ed069a216c7e1860904c2222c459807c80bf000c5fb800680872cd4003c003196e010c00380030ba60a7c14783bd0e6a01840ad8fc907c21c8465b802900be19142ea818b09821312030c003196e010c0038003196e0e2401480070006174c1478fc915760ef402f80c10bba0a7c036806f020a087c2698197098a11ac0f380218042110202fc003196e174c1478fc90052033c57e4007800e0e4202bc06d09a61d7c0ff8922800f00a4421839100062aec058800315760eec02b86d71692001c39082b700c20224003c391000e00a409d80eb051e017c438859e80bf001c075828f005204ec09985e700ae2d2436b80770e7a017c5a486d70c122a4c667407783ce1d4c3048a9319a2143a02bc00700ae01dc57e40578052000c55d8127027604e402b4007800e000c1858792800f001c01440b18c7e00a201ac03511410226260802880ef1b8401440338e3615fc4ab4029800601dc38d872d0052000c1dd8cb71f963f2466285d3026a048c14780770b461c6c4ab800510b61cdc42c8033096101de0018029196e010e6628afc805300a439a83bd1f0e3ee4646828f05420a7c03b806d0006010c390815b011201bc32285d5031e00a439a800300861c841de8f87051e0a84044862d071601dc2ed8c02811300a41de80031f0e0a7c14787350086056c39080771f720a8410e812703be105c34888e70e7e216c57e4043808600a47c383bd191a02c4037829f1f7213f400182a1088a2bf2021c0291f0e01dc1de8c8d016201bc0ef830500063ee47d980fb01b6022401480770bb63e1c1de8c8d00060a841478fb90e6a1ac463687530e3616b402140b1800600a47c3829f051e01dc03683bd018602c438d8be5043a19040ef83750862216c39f88b6816302c405d40c38162)))) (q (q (ReplayFast.packedGroup 6 0x2fc394809281bb1c7c31983bb05a61e84048882d020e1f6443a816909610226007808901be04cc57e8089156e00ca044c00f011200cc38f8003026a08240564089801e000c06f88390066003c1dd81dd05a6000c056856705de1cdc136408581120432019c00f01ba3f2c2e98fc9024601440428033001e000c06e8fcb0ba60eec7e4812302d61c6c04280e9052e0bcc2918b4901260ec436b8c8881bb003c06e80e10556037c071800301e200cc093811f01f503c600780dd01d2038c00183b1012603c434f86d716923222078c00f01ba03a407180e101be03cc07882ab052e047c34040f3852e0aac079800308d201dc07dc205132103ce00180930762079c3a98c6d0c122a4c64140f18006196c32540e9854e174a071c0dd001e037c001871b007e0eec22281fc81c3174c00740df9f92003a06ec00f01ba02140078fc902662bf206ec00f010a1c6c0018fc901c6174a042c003010a02b64db8401120102161dd80030e3607e47e4812702d6174a02cc0ad010a1e42027c47b08d2013c179402788ee042c325400f801e016443e8027088a287c0138059001e1ab4042847718d603a2013c027123e016401f81d2817b1c3c38486370e420c64339802a809f059c027829b038d02b63568639052a1942042c70f16c609f203ac0f1013d01661098a3e80373f3c2aa8541003609dc0f44027801e009c02c8c4901f62cda02cca3f1892009a027c72103e1009e01387eb14560164013800f1cd618e459b86a907520a741b2804f0c6e00ac54387eb109a03cc67e846d0df22c145188a0f0d6605d202cc0270fd628fa013c075004e01640894075947e0166222802780b22cd409c802700b3003c05e80591cd21ab403a808514a60d6c2368a0f1456292c51b8a4511a228c435a85f10b810216007884d00b101d600780590d5a02f4529884d06b62fdc2368b0280b328fc05e800f17ee3f0c5198a3d0b22021402c82410a6628340a183de80b328cc51280ad147a17d43a58059083601d451c40bd801e037405e86ad166e0d6c23b81550282287c73587030e121c3c14e814f166e11ec52986ad1f8612ac2668b7f1fb2092c28a840f02290376007884d017b28cc5128861010a02b62c885931f862402042ca25146617d451e81190c42106c4108f4b18aa28e43be8abf00eb037c0f940458bc616a436381811eee073c309400f808a04a4007807500f6247c7da8a1e80eb011400780750b6e02140968a1e810b003c03a80850b6a2e4c51484730f8501d60948179001d0116094800f02f2011403a80e0808b003c094808502f2038439085a102c20fbc0848c1502520214007817901c205843908109017a16842db8919139e0ec4049810f141e02b406e808d13c206cc5d18045020e0512070c129001e02140bc85b701c21d440bf40e18252003c04281790b6e03840bf86a50c5e027423f818396de251c309417f939e024c1d88919095e283c04685b501ba2e82070c085001e04a40bc85b701c21a9404e84811f5903861d88093095e02b64e78919015a038450741798faa247a0b1c2d913460b5a09cc745143d04a600787d5143e02143a2800e810b003c013cb35147d003e0078027010a247c51f80bd143d043e2398b930d561c840b085a502120fbc3284085804e003c48f8a3f010a198450f4085801e287c0078027139e0ec40498a3f123e1e7c2d780851232283c06e80e1811a2e8206ed10b015a06e2042c5af08ee1aac6f990070bce2e4c8ae819f01b9009e0078a37021e1c84042800f01c21a941ad8019004e059c1bd8a1f08ee057a087c00f147e021408781138d9e287a087ca2b0bea28fc4698593049a03ec5fa8523148a23443fe8bc281f711dc50f4085801e021451f851d148a292c1c288d10d6a273c36b80fb123a060c09480e707363d8464440fb9496234435a89cf11a6093407d801704c230ba07dc8d115c22824558900b1339039623b80fa810b003c07089cf149628ac072839b10a2215417f882f0ed60214522871f102a26ec16881390c662ff40ef83f305222b3c08783e4810b1ae43778533141e11cc6d98523050a23441a78085127903ee0858ad281cb19d462a86b317fa2912070c00f147d02f6070859b07dd02c67a7868d01ca2ba202eca690f4d003e222800e80b3187c3fd8b82801f1c6c058895b18921ca439e873702aa003c319894b042a1eba007c0b112b6312438d87290e6e1cf40aa82190e5a164402c87eb04020174007895702d600dc36a40b198921fac02e821317ee1c6c42d873f0e7a05e47f6835b02aa02f400b80b107ea3eec10640b18e7e121c0b181e0801f02c400781d5119628440bf8570817b18d45438fbf0e2a041c089806e8163003c310882114323d2c07d400f8bde075c007405d8e36084c02e86330e5a1ca439e87370f5e252c0bc8761017a337c058851e82f31c6c394873d12961ebc39b863305a20b0c552844f052101760bc82010426216c39e826117ee05541ad844b1f863fb438d814100ba148c31a84ab0e2a043c4ec88ea84331c6c54386350a4608563b08cdf0a3d05e6624817880bb1b5c02e8c2e82f33f0c2c88bf70896050413088cb177a28645088a1d02f22222109cbf7142d083636b805d142228542fa8cce840b10044794029824e00a20eec71f03b906e674c81b884071a7436586f483f3) (q (ReplayFast.packedGroup 6 0x54352875100f603840e48be681c31d447d740c580da060c04e407b8e9e0b5a036c6a50ea2005430086030d4a1d4416b86ff01ee1b12023c6bd11a1007600e85b501750076352875107d21a943a880470de9005631a8f5d013a18d4352801516ea1d8c0a8901e802b18d43528751037a1e243658a8706a200541f388651916176400e4015950e1a9431a81bd06a22ebc06283af0e56005459a84890075005631a807b01c2038c04e806d0f123fec365886507ce005401d406d8c6a1a9404e8baf01d217643c186bf00d903a63a8820317ae138a071c635150e02743b18149110a04ba070c6350d4a038454382a715e62dd43b18149203d03867c387310c6a1a943cd87510e8617640c380030c96007409740dd84e6171a067c29d1cd2001418f40c3800a030c46e8a03152a033c0028a03018623747d98a76819f00144fc8433019e0d8453b40cf800a05ec4ea8a6b14ee01844ee8921240e02345d240c382e600ea029c0c301ba033c001840100a5037e01f89fa81bb001406b89fb01861004002800312c9035e01f803a819f00144ff40c380760014061803f11b103362cc8aa68187001446b40458b521f4c02240bb966a00ee01d80ba814f14340538bc903c50306025810503fe04f205fc00514e20ff450a8003131102d618e80b48163103c84f40a9828204fc0288f8681170afc0a24037806e054a02fca4500be000c4de407380e63d5c04f405f800a017a006c0050019014e45e800507fe25aa027c9b5134e265402786b70cea31544d986b31362228c4ba8c5b000a25aa027c85705d226d44ca89a700a6013c488405390ae0ba442882fb0bea030c12488bd0c46262c29989830d5e401c23885e7022e07da027c9b5134e26542fa804f13062acc2c988bd1316409406080b0809f2d3c4c540478ea2189c3a086ff008e02fc00187510152280453284b5096e146c227805302f61212023c0bf00061d4431387410c5203d40d4808b008e21a41378fc907a23ee412a8cb90e0e10cc17389f90902035c296804f0201022e31480bf000606a41ea403b800600ea027c04f011502fe3a880a9166a287a05ec70f0e22045205cc5bd0c1102de0998b2d06e102d621381ec8163260c4d989b5134e301c4cf40af800a20ca037c2fd02f901b62ec85cd034e2daa02ac42112f9013639e901280770014461403982de05b4062853480670f5c55540278756102200ec01d04e61d440138c8b16d2303c04e803a804f1cec3a08751004e007413980b5168e2dd41be85c9162e00cc2ce83bd16de00e4002884680730ef439d8715000a1c8a019c3bd009a271407b856f096a15f42c08714804f009c00e8c4700721d0401985ed0b662d1c026c147138900ce01f803300a202ba01cc74d016a1cd44928038806700fc2d680af00aa00ca01cc01d04e61d3405a87350f9a00ea013c2730d4e009c0578475009a1414286837916f50076139801d0d4e066405780279eba18d41be401d804e02bc0238055003a09cc01c875106fa12dc2e4869d0b3a01ba01cc027015e014402680390f561cd40238055017201b4551815914be2ffc7fa87050e2627bc80b81cc80db009c05780b9003a1a74023805500da1d3462380b70e5601be33c84b080db009c57e403984e60ce44428b56804f1a940138751183e02d2013c0b90a4609cc01380ef110a02c437c402781721a94139852305e611a402a8027104602f4365806f0e7e177c37f8a69007201b416d820b205e07bc08180bb010e23dc67088ca80df148c17980550c6a1cc40378ffd0de2041c15680bf018a08bc43940bf88460e5c1f588ba817b1bd437c873f00da01bc107811d045e3f7a05dc005144102e600b8b68816f1a7448740b584e60ce44428b690d9a1a7437b40af84e60ad40018a54800310cc00040ad8b5234b2049c49f0e3a3b62048c5810afa09da03bc5b1112e169a01cc27306120d4473c803900ee0ab2044cfb91f3a0aca02ec2171881013e81180cc809303e41db40338ac215943828328805309f42b0400f8bd21a0a002c00f077600cc00280290e161cd41e885d300a2012404482970e661ce43988b93093e1e5c61f894b033a055c17980010b3a0172024c78d1a5e0b541698c6100ee12843d44029800a00cc00780290c660c9c2e940298066003c1dd80050b8600a469782c703b500a6019800f077600142e18721000602b407080df005201440248293054a00ac1cc86630b4631e2024c00f0006001401983bb01be03840288721015e01242b48b60800b00cc00780bb001e00cc0488fc901d21c841dd800301261c242e98051052e001405a804f0ec502d61d880b4800b4114002903f07e502d605f843d088602d405c9127016d024e00780910066174c7e4800300a20a5c05e8326812300cc00780bb011300cc0078003189202b2019c00f000600cc049808901d22fd404887350e6e42146db83810f890246019871f011218cc00783bb012630cc5fa8055052e0244416887507a1024e06f800f0006022407483b100661c7c0718fcb019e1cdc39485d301ba001404980be81bb1cd438f83bb00062d841f98f0f1fd63fe405b40cf81c6037c04480330e3e003c1dd882d019e01dc21485d518720b0c00280dc819f18cc1dd82971f0e033a071c0df001e000c04480e9076200cc38f83bb03ba174c00280dd0e6e) (ReplayFast.packedGroup 6 0x10a012c02b004e0092015c73d0d5e1a840c04027815a00cc0998045014602ba012c0ad0bce3e4402584710f221c4c2d481710066070401a804480130024012802708e23a3c2f380050ac61fd43878545005605dc28680a5002e062c041861d031d00ae2f384711d1e2f7c5ff80a1034a08440e88264804f00240128125026e009c0158031014a010400b40318012179c0128e8f1f21009e2388e8f0bce143405281ff0106005a012c00908e22ffc49f80ad09da00c409280270182020a004c09708e2016c2d480ad008a1e440b886af0012220c2a2802502b5016e01d805b0d56018a02dc05b0076018e8038133147d009609d85e70ace009444180a680b7025c26085e70c12016c5e5808f0ea5016e01480af0bce1b3c02d8062812f01bc3e940378d3e00dc04b409f810206ba00ec0b1013e006c00e809f0b721cb45099001145d02c6518809f8102027c001899e813f027c0148aec813f00fc0018081130d011602280ac804b190c01283370792020c26b8266812f09e47aa40918f8229f2047c17b0119020e1e48082811b033c057408b94060af44af40898112000c51340898102265a00fcc6b026218e4325801f0c99021e0018a1e810b0b7c7ff408187fa030c0298005010202140398a72810b020401f80530b723e64397872d05561cf4383870307a21fc4325811f08d2022a040c0051406037c4ff40758e7e1cba039c0b702661fba014c0290276049c0398543057e11ba014c47702220aac14b806f005101ce23b8cc7007501b65078919011a273a02dc47d0d56194c608852301ca01b40c9404980360072019c88f0075009e2f586a10a721434050819480370ffc0b980528033070c5044001819a00ec00086970a7e0004601873f198e021c05740018a7e30f47da84c108ce006400085e10bb6156c00d8033004e2d541318f848067057401540278a7e165c5a980270002176c00c86a308ce13047b98a9f01e2163424d832d0dba0612013c4c108ce006400085db0036156c29f8c3d0b2e00ac0ae81b308ce14fc61e84c1003200042ed801b00560574065855b0bc21cfc3518fb50b2e098c073898100920ccc02d8185046233ac019802718dd016e7b982af017901263518493032201d41b38f7280371a8c32180488003006435184670a7e30f47da80010b2e1304002883b00b6101c3bc83311a1203c426686cd0de2006c13a842b011e1b0425a85810c31016e41d801908ce101c3bc80190d46119c7da800109820cc468481bd01e2137400d871d00e5012619880f080330064233853f187a012409983e2809311dc02d853f1f6a1304024801908ee30f4000889f099a1cf41348a3e80b71c6451f404988ce14fc32f84670ef2006402d84670a7e30f47da859709821d042ad84cd01e6057404080eb009102063a08fe50682031c280404982ba14fc61e8fb5098213342cb82f70656059404b83650366127412d80488033016c23384770a7e30f47da85970982020417b836d06ee2e2c139835706a20cac443809112361b940dd816500321cfc38c8089153e126c01980848113445437d808481030004233853f187a165c0408277005604c40ae80e9036902067da859701c202040ae812118de172c0f28a9f0456129c0d840818e32119c29f8c3d00560a3414980ae80cf00ac17e8eae80b73ed42cb84c1000a02042c3808900b6223407b405b88ce165c04085870112016c2cb858708ce3ed4260800502620cbc47e88f519c9016e29f8c3d1f6a1304002883b0e82133402d8067070e10ec1978c4f00550246071802a8113165c040858708ce11dc29f8c3d1f6a130400280911076088c3a080b1153e16140ae8b8b0e0e0a341e882b3011209cc7f98813013d02c6111890b0b2e161c29f8c3d1f6a0014307888d03562ee41598a9d01c502462cb8aa708ce0484099828d015d02062cb84a7010208bc0db40818102129c260853f187a132c2338001000a02c4012809110c6100a058c53f187a1922040c00509823ed424d80f501ee127c57a84670a7e30f417e8081037604c4015874102ba045405884cc8103126c24f8477098214fc61e846705fa036c7da84a709960004012832f099a105c39e886304d21b645a4808105c626da07bcff310264464175835c81eb130425384cb08ce165c002822f047a08e43ba81b1110e10ca000c4c1000a1cd439887330e76300c0ce800081e7199c23c802a81e3091c3f281bc81df245412489ae81d3129c2558cb281c709d413982671f39006601280191f4e0dba070c5411fae03fa06bc8bd01ae22e204ec00512de0384002896f013a26b44c787f31f661e740c4891281c30ffc460405988ee016206cc005020103165538692802310fc00840bb89e6057a04ec0bb11820ffc04e40bb900a270a04ec00512dd026e40e87e2809b02fc51b803f1465011623884c10f2216a4022804d0a823fe489385aa80f70364525406f8b5a16bc01d406d8a8206fc0a58bdd1781007646588d3007e233a00ac6eb063620f2009c01d002617643cc80ba8027004c00e862f0175004e00e80150d4a1d440368003029a2dd404e818d075a14bc1c185c70dbe30cc3198bf511220a8c181830908d230c403d8237047a08ec0b1806f13f2250446985b5002501b603686a50ea201ec07080c5002a1a943a880d3013639b405740e180da))) (q (q (ReplayFast.packedGroup 5 0x3a0a009c0070006020400d80d70fe21c1c5ad801f000602040138013005f00cc4b44013803e009c00180810036035c095803101fa1fc41e0871303d6072c1ee800b035a33cc01781fb040e004c05c80151cfd00be017806b1a5500ce3ff89668063001c2dc8d76805b01f41798522804b001c03884590a4a01d40124029886640b41de87d11f7a047c6884027800a000c04f80070836000c53e8b271f720ef40828279005216e400785a30b5a02a40318053003e02e40134029800e3e1c7dc805108362c9c1398a7d020a00a417983730f961cba014c00708362a9c7dc8f87164e09cc0018fb10832007c040804e804f249c040801480470ef402e4021804200e424780688043008c4348064803f2cd4003401d82da278c1e083d2802b000c2fb85f31325004e037801d0a4e279408d400f834202aa006cfb900062bc41de8463016620940484007803e0054019800f004e00dc003800c801f0034019800f005210140198001001a004c3bd80b9141e01b40108bb1126a2fd2014c00f001a00cc0008a2b141e292c02087df006100860198001001a004c3bd805f00422fec0184021801a4024019401f805200cc002803b003e1f74057401580420052014c015006900860308032803f1fcc01940158066000401d808100063ecc09980d912fa015400a80270106321c2c880ef0ffe26ba00ac0330002266c0168914801f0024019400788ee010a000c0cd000a00042cb800f003e00a423b87a30d0621fc67e86a5179a402439f90010c6e18e402880dd00be001c05d836d0029001e0818006803f033400640158062280c4e78a09008e02d2007c0cd001e1f5c006400f80ce165c002853f001e024c4a2853f000a003c0338597012604cc06680ae801f0334006801f019a017c033800100120014014800f1d32016c525895f1406022c0368677002a01ec0108b9a803f019c2cb80cd00fe1a0c7f087412002007c01d407f8006033451f4067819a1e8c006405b809a01fc5254033810e00ca015c02b003a016c0334083804e00dc2af401d837e0072037c1a30039018e0ec801c80b7153400e40598bbe007201bc5db0039008601b8020805300fc014404b80060272022cfc30189010e037855c806b00d451f4041897e17dc04d4035943e016401a85db0e661ab40468094806b007450f808d149600d402c804c806b00d40188a53015d00d650f8c070012283a019c081132100c604089c100062342015c1d70039009e2a0801c804b065c00e400d801a000c51f401981020c5c06b4009801216b444b8950801300ec0049007026600cc0128097000a130400e804d123228245018a2b0032) (ReplayFast.packedGroup 4 0x35c01188670335004600380810006002c20c801f08663ee47c38051010a0b7c47e8073156e047c0088029004a262c15f846916e10046005801f08663ee408f808100063e1c1de80d1046a17147ce802d013205ec027400b800e00442dc80130016000c396870707a22bc425180d32041004e0038ab70023002c04080270006035c4f180210039002e00380030102006c06b800b156e015a005c0070006020400d80d7004e002c01a80070026090400580030102006c06b8073004e007c2c88965036604ac50d8ab7009600c44d486b9002231346ea4013800e000c013801b0102035c005801307a21c1c01780358b72373a017cb5b000d004e00380130016009c6ce80030102006c06b8073003e04ac13180e713ca25946e880070bea286c55b804b0dba00bc04440138102006c009402f8d7224b2009c0070006007c06b8073017d002e00580070006020400d80d700e6009c00f8241005e0f740098591036604ac50d8ab7009600c44d486b90022313474140138026001a018c00304922432017c08112c9002e00f80030102009c005802f000e002c009c0030102006c06b85b90395002e00380130006020400d80d700e6009c4b2800b000e000c00f80810036035c039896507ba009c13180e713ca249c2b58a1b156e012c36e80890d72)) (q (ReplayFast.packedGroup 3 0x244844011800e286c62480070b722adc1a6807917721c0c25b90210a4a113c06a80c901a6071402283b51cd62a3c01e884f01d9003e0408954801b01e412890210192034c022400b80060122004c0050012000c003803f13fd00260048003003e0132004c003000e16b4004803f00160004512400b800e09240fa85f510ae000c20c82e90c461e1451e4003800a001c624800d000e002c2198fb9077a3e1c00f808511fa020401380030b2216e400780d70032008c4338ce1002a004445583ff006500467c38fb900a20ef400f812300b2018c01584171f3a00b400b400d801610cc7dc8f8711fa0204001800d0022) (ReplayFast.packedGroup 1 0x6002c0028011000a002c0018007157216c4000800c8007002c0408003001e002403b80068013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44626 : (runProg 6 (evenMask 217) (s44626,get4 s44626 0) p44626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h94 h96 h100 h104 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u61 := (R u58 (R u57 Z2934 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s44626 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z685,(R Z5323 u26 26),Z685,Z685⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6260,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2432,(R Z7302 u104 104),Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4342,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z856 65),(R Z5479 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z6520,Z1757,Z1757⟩,⟨Z2735,(R Z7603 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4892 u50 50) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z990 28),(R Z5780 u42 42),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1968,Z6892,Z1968,Z1968⟩,⟨(R u121 Z2954 121),(R Z7792 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z553,Z5140,Z553,Z553⟩,⟨(R u71 Z1163 71),Z6008,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2232,(R Z7161 u116 116),Z2232,Z2232⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z719 7),(R Z5382 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6324,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7439 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z291,(R Z4642 u60 60),Z291,Z291⟩,⟨Z905,(R Z5506 u60 60),Z905,Z905⟩,⟨Z1805,(R Z6612 u104 104),Z1805,Z1805⟩,⟨(R u126 Z2806 126),(R Z7676 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z470,(R Z4964 u60 60),Z470,Z470⟩,⟨Z1041,(R Z5814 u60 60),Z1041,Z1041⟩,⟨(R u7 Z1996 7),Z6943,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),(R Z7830 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z576,Z5167,Z576,Z576⟩,⟨Z1209,(R u58 Z6057 58),Z1209,Z1209⟩,⟨Z2275,(R Z7197 u104 104),Z2275,Z2275⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z758,(R Z5408 u26 26),Z758,Z758⟩,⟨(R u32 Z1614 32),Z6392,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2550 121),Z7470,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4765,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z940,Z5577,Z940,Z940⟩,⟨Z1885,(R Z6680 u104 104),Z1885,Z1885⟩,⟨(R u63 Z2839 63),Z7715,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z489,Z5051,Z489,Z489⟩,⟨(R Z1075 u69 69),(R (R Z5855 u50 50) u60 60),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2115 121),(R Z7007 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),(R Z7852 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z606,(R Z5188 u60 60),Z606,Z606⟩,⟨(R u121 Z1271 121),Z6116,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z7243 u104 104),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z807 u96 96),(R Z5454 u42 42),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1706,Z6460,Z1706,Z1706⟩,⟨Z2652,(R Z7488 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),(R Z4824 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z970,(R Z5754 u42 42),Z970,Z970⟩,⟨Z1918,Z6761,Z1918,Z1918⟩,⟨Z2878,(R Z7774 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z529,Z5088,Z529,Z529⟩,⟨(R Z1126 u94 94),(R u58 Z5926 58),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2186 u122 122),Z7059,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3323⟩,⟨⟨(R Z646 u69 69),Z5265,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1367 u25 25) u59 59),Z6188,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R u126 Z2386 126),(R Z7276 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z696,(R (R Z5338 u26 26) u60 60),Z696,Z696⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z6276 u104 104),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R Z2448 u127 127),Z7306,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨Z262,Z4390,Z262,Z262⟩,⟨(R (R Z888 u26 26) u50 50),(R Z5486 u60 60),(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z1779,(R u58 Z6529 58),Z1779,Z1779⟩,⟨Z2752,(R Z7632 u116 116),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z422 65),(R Z4905 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1008,(R Z5790 u50 50),Z1008,Z1008⟩,⟨(R Z1974 u104 104),Z6909,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2958 121),(R Z7796 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z557,(R Z5150 u42 42),Z557,Z557⟩,⟨(R u71 Z1171 71),(R Z6024 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2238,(R Z7168 u116 116),Z2238,Z2238⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z725 7),(R Z5386 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1568 63),(R u58 Z6337 58),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2502 u104 104),Z7443,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R Z295 u69 69),Z4709,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z909,(R Z5542 u42 42),Z909,Z909⟩,⟨(R u100 Z1853 100),Z6640,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2813 126),(R Z7687 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z477,Z4975,Z477,Z477⟩,⟨Z1049,Z5820,Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z6957 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z7836 u104 104),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z583,Z5173,Z583,Z583⟩,⟨Z1221,Z6072,Z1221,Z1221⟩,⟨(R u100 Z2279 100),Z7201,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z774 32),(R (R Z5413 u26 26) u60 60),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1663 1),Z6408,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z7474 u104 104),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z322 71),(R Z4782 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z945,(R Z5709 u42 42),Z945,Z945⟩,⟨Z1895,(R Z6696 u116 116),Z1895,Z1895⟩,⟨Z2852,(R Z7721 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z493,Z5065,Z493,Z493⟩,⟨Z1082,(R Z5864 u60 60),Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z7020 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z620,(R Z5200 u26 26),Z620,Z620⟩,⟨(R u121 Z1279 121),Z6136,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z7247,Z2332,Z2332⟩,Z3506⟩⟩,⟨⟨⟨Z158,Z4174,Z158,Z158⟩,⟨Z811,Z5460,Z811,Z811⟩,⟨(R u100 Z1741 100),(R Z6476 u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2659,(R Z7510 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z342 7),(R Z4857 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z976,(R Z5763 u42 42),Z976,Z976⟩,⟨(R Z1922 u69 69),Z6786,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2897,Z7779,Z2897,Z2897⟩⟩,⟨⟨Z540,Z5095,Z540,Z540⟩,⟨(R u7 Z1132 7),(R u58 Z5950 58),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z7098,Z2194,Z2194⟩,Z3328⟩,⟨⟨(R Z651 u69 69),(R (R Z5271 u42 42) u50 50),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1384,Z6208,Z1384,Z1384⟩,⟨(R u126 Z2393 126),(R (R Z7285 u104 104) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z703 u94 94),(R (R Z5373 u26 26) u42 42),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1495 u94 94),Z6292,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2452 u127 127),(R (R Z7390 u104 104) u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z269,(R Z4562 u42 42),Z269,Z269⟩,⟨Z894,(R Z5495 u50 50),Z894,Z894⟩,⟨(R Z1790 u36 36),Z6580,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2764,Z7642,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),(R Z4915 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5794 u60 60),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z6920,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z7818 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z561,(R (R Z5155 u42 42) u60 60),Z561,Z561⟩,⟨Z1177,Z6036,Z1177,Z1177⟩,⟨Z2242,Z7179,Z2242,Z2242⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z740 71),(R (R Z5395 u26 26) u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,Z6348,Z1591,Z1591⟩,⟨(R Z2506 u104 104),Z7458,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u7 Z303 7),Z4742,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z913,Z5551,Z913,Z913⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6656 u104 104),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2821,(R Z7703 u116 116),Z2821,Z2821⟩⟩,⟨⟨Z481,Z5007,Z481,Z481⟩,⟨Z1056,(R (R Z5826 u50 50) u60 60),Z1056,Z1056⟩,⟨(R Z2024 u104 104),Z6983,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7841,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z594,(R Z5178 u50 50),Z594,Z594⟩,⟨(R Z1230 u96 96),(R u58 Z6089 58),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2284,Z7206,Z2284,Z2284⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z785,Z5422,Z785,Z785⟩,⟨(R u65 Z1692 65),Z6428,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u122 122),(R Z7479 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4795 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z952,(R (R Z5715 u42 42) u60 60),Z952,Z952⟩,⟨Z1900,Z6708,Z1900,Z1900⟩,⟨Z2858,(R (R Z7725 u104 104) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z514,Z5070,Z514,Z514⟩,⟨Z1103,(R u58 Z5878 58),Z1103,Z1103⟩,⟨Z2131,(R (R Z7029 u104 104) u116 116),Z2131,Z2131⟩,(R u126 Z3304 126)⟩,⟨⟨Z628,Z5208,Z628,Z628⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z6152 u104 104),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2344,Z7262,Z2344,Z2344⟩,Z3525⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4278 u26 26),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u65 Z840 65),(R Z5466 u42 42),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1749 100),(R u58 Z6489 58),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2663 u116 116),Z7532,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4865 u42 42),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z981 28),(R Z5769 u42 42),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1928,Z6805,Z1928,Z1928⟩,⟨Z2908,Z7783,Z2908,Z2908⟩⟩,⟨⟨Z545,(R Z5100 u60 60),Z545,Z545⟩,⟨(R u7 Z1141 7),Z5968,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z7126 u116 116),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3353⟩,⟨⟨Z657,Z5287,Z657,Z657⟩,⟨(R Z1388 u92 92),Z6224,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2402,Z7289,Z2402,Z2402⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z710 7),(R (R Z5377 u26 26) u42 42),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1499,Z6308,Z1499,Z1499⟩,⟨Z2461,Z7435,Z2461,Z2461⟩⟩,⟨⟨Z287,Z4594,Z287,Z287⟩,⟨Z901,Z5500,Z901,Z901⟩,⟨(R u100 Z1794 100),Z6592,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2770,Z7659,Z2770,Z2770⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4950 u26 26) u60 60),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1025,Z5799,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6937,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),(R (R Z7825 u104 104) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u28 Z565 28),Z5161,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1195,Z6048,Z1195,Z1195⟩,⟨Z2271,Z7189,Z2271,Z2271⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z748 71),(R (R Z5403 u26 26) u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6368,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2542 121),(R Z7463 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4758 u42 42),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z917,Z5562,Z917,Z917⟩,⟨Z1871,(R Z6668 u116 116),Z1871,Z1871⟩,⟨(R u63 Z2830 63),Z7709,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z485,(R Z5036 u50 50),Z485,Z485⟩,⟨(R Z1070 u69 69),(R (R Z5841 u50 50) u60 60),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2053 u36 36),(R Z6990 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z3197 126),(R Z7847 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z598 u92 92),Z5183,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1234 u96 96),Z6104,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u100 Z2288 100),Z7227,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,Z5426,Z797,Z797⟩,⟨(R u65 Z1700 65),(R Z6444 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z7483,Z2620,Z2620⟩⟩,⟨⟨Z334,(R Z4807 u50 50),Z334,Z334⟩,⟨Z966,(R (R Z5741 u50 50) u60 60),Z966,Z966⟩,⟨Z1908,Z6739,Z1908,Z1908⟩,⟨(R Z2873 u127 127),(R Z7730 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z519,(R Z5081 u26 26),Z519,Z519⟩,⟨Z1114,(R u58 Z5898 58),Z1114,Z1114⟩,⟨Z2177,Z7038,Z2177,Z2177⟩,Z3319⟩,⟨⟨Z635,Z5227,Z635,Z635⟩,⟨(R u28 Z1346 28),Z6172,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2377 126),(R Z7267 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4298 u26 26),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u65 Z849 65),Z5473,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1753 100),Z6508,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2687 u36 36) u50 50) u60 60),(R Z7566 u116 116),(R (R (R Z2687 u36 36) u50 50) u60 60),(R (R (R Z2687 u36 36) u50 50) u60 60)⟩⟩,⟨⟨(R u71 Z368 71),Z4876,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z986,(R (R Z5775 u42 42) u50 50),Z986,Z986⟩,⟨Z1956,Z6853,Z1956,Z1956⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7788 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u28 Z549 28),Z5111,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u7 Z1148 7),Z5984,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,(R Z7143 u116 116),Z2224,Z2224⟩,Z3373⟩,⟨⟨Z679,(R Z5313 u26 26),Z679,Z679⟩,⟨(R Z1392 u92 92),Z6240,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 Z2415 63),Z7296,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z689,(R (R Z5325 u26 26) u60 60),Z689,Z689⟩,⟨(R (R u28 (R Z1418 u26 26) 28) u60 60),Z6264,(R (R u28 (R Z1418 u26 26) 28) u60 60),(R (R u28 (R Z1418 u26 26) 28) u60 60)⟩,⟨Z2434,Z7303,Z2434,Z2434⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4362 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z859,Z5481,Z859,Z859⟩,⟨Z1758,(R u58 Z6521 58),Z1758,Z1758⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z7604,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4898,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z997,(R Z5783 u42 42),Z997,Z997⟩,⟨(R Z1971 u104 104),Z6903,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2955 121),Z7793,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z554 28),(R Z5142 u50 50),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u71 Z1165 71),(R Z6012 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,(R Z7163 u104 104),Z2233,Z2233⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z720 7),(R Z5383 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1558 32),Z6328,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7440,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z292,(R Z4666 u60 60),Z292,Z292⟩,⟨Z906,Z5534,Z906,Z906⟩,⟨Z1817,Z6628,Z1817,Z1817⟩,⟨(R u126 Z2807 126),(R (R Z7680 u104 104) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z472,Z4968,Z472,Z472⟩,⟨Z1044,(R Z5817 u50 50),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z6944 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u127 127),Z7831,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z577,Z5168,Z577,Z577⟩,⟨Z1212,Z6060,Z1212,Z1212⟩,⟨(R u100 Z2276 100),Z7198,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z770 32),(R Z5409 u26 26),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6396 u116 116),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2551 121),Z7471,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4766 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z941,Z5578,Z941,Z941⟩,⟨Z1888,(R (R Z6684 u104 104) u116 116),Z1888,Z1888⟩,⟨(R u63 Z2840 63),(R Z7716 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z490,(R Z5054 u60 60),Z490,Z490⟩,⟨Z1076,(R (R Z5858 u50 50) u60 60),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z7008,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z609,(R Z5190 u60 60),Z609,Z609⟩,⟨(R u121 Z1274 121),Z6120,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z7244,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4022,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z808 u96 96),Z5455,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6464,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2655,Z7492,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),(R Z4849 u42 42),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z973,(R (R Z5759 u42 42) u60 60),Z973,Z973⟩,⟨(R Z1919 u69 69),(R Z6762 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2884,Z7775,Z2884,Z2884⟩⟩,⟨⟨Z531,Z5091,Z531,Z531⟩,⟨(R Z1127 u94 94),(R u58 Z5930 58),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2187 u122 122),(R Z7066 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3324⟩,⟨⟨(R Z647 u69 69),(R Z5266 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1378,Z6192,Z1378,Z1378⟩,⟨(R u126 Z2388 126),(R Z7278 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z699 u94 94),(R (R Z5363 u26 26) u42 42),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6280,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2449,(R Z7341 u116 116),Z2449,Z2449⟩⟩,⟨⟨Z265,Z4393,Z265,Z265⟩,⟨(R (R Z890 u26 26) u50 50),(R Z5488 u50 50),(R (R Z890 u26 26) u50 50),(R (R Z890 u26 26) u50 50)⟩,⟨(R Z1787 u36 36),Z6532,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2757,(R Z7638 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),Z4910,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1017 u92 92),Z5791,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1975,Z6911,Z1975,Z1975⟩,⟨(R u121 Z2959 121),(R Z7801 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z5151 u42 42) u50 50),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u71 Z1172 71),Z6028,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2239,(R Z7172 u116 116),Z2239,Z2239⟩,Z3388⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3799,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z733 71),(R (R Z5388 u26 26) u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1569 63),Z6340,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2503,Z7454,Z2503,Z2503⟩⟩,⟨⟨(R Z296 u69 69),Z4733,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z910,(R Z5543 u42 42),Z910,Z910⟩,⟨(R u100 Z1859 100),Z6644,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2815 126),(R Z7700 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z478,(R Z5002 u42 42),Z478,Z478⟩,⟨Z1051,(R Z5821 u60 60),Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6962,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3120 u92 92) u122 122),Z7837,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨Z587,Z5174,Z587,Z587⟩,⟨Z1224,Z6076,Z1224,Z1224⟩,⟨Z2281,Z7202,Z2281,Z2281⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,(R (R Z5415 u26 26) u60 60),Z776,Z776⟩,⟨(R u1 Z1666 1),Z6416,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7475,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4789 u26 26) u42 42),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z947,(R Z5710 u42 42),Z947,Z947⟩,⟨Z1897,Z6700,Z1897,Z1897⟩,⟨Z2854,Z7722,Z2854,Z2854⟩⟩,⟨⟨Z496,Z5066,Z496,Z496⟩,⟨Z1088,(R Z5866 u60 60),Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z7024,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z621,(R (R Z5202 u26 26) u50 50),Z621,Z621⟩,⟨(R u121 Z1280 121),Z6140,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z7258,Z2334,Z2334⟩,Z3519⟩⟩,⟨⟨⟨Z162,(R Z4182 u60 60),Z162,Z162⟩,⟨(R u1 Z814 1),(R Z5462 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z6480,Z1743,Z1743⟩,⟨(R Z2660 u116 116),Z7513,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4861 u42 42),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z978 28),(R Z5765 u42 42),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1923 u69 69),Z6789,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7780 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z541,(R Z5096 u50 50),Z541,Z541⟩,⟨(R u7 Z1135 7),Z5956,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,(R Z7116 u116 116),Z2196,Z2196⟩,Z3335⟩,⟨⟨Z652,(R Z5274 u42 42),Z652,Z652⟩,⟨Z1385,Z6212,Z1385,Z1385⟩,⟨(R u126 Z2394 126),(R Z7286 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z704 u94 94),(R (R Z5374 u26 26) u42 42),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1496 u94 94),Z6296,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2453 u127 127),(R Z7393 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z270,(R Z4570 u42 42),Z270,Z270⟩,⟨Z895,(R Z5496 u50 50),Z895,Z895⟩,⟨Z1791,(R Z6584 u104 104),Z1791,Z1791⟩,⟨Z2766,(R Z7655 u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z431 65),Z4918,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5796 u50 50),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z6923,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z7819,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z562 28),Z5158,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1182,Z6040,Z1182,Z1182⟩,⟨Z2249,(R Z7183 u104 104),Z2249,Z2249⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z742 71),(R (R Z5397 u26 26) u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6352,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R Z7459 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4745 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z914,Z5552,Z914,Z914⟩,⟨(R (R u100 Z1868 100) u116 116),Z6660,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2825,Z7704,Z2825,Z2825⟩⟩,⟨⟨Z482,Z5021,Z482,Z482⟩,⟨Z1058,Z5828,Z1058,Z1058⟩,⟨Z2044,Z6985,Z2044,Z2044⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7844 u104 104) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z595 u92 92),(R Z5179 u50 50),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1231,Z6092,Z1231,Z1231⟩,⟨(R u100 Z2285 100),Z7220,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z788,Z5423,Z788,Z788⟩,⟨(R u65 Z1694 65),(R Z6432 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7480 u104 104),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4797 u26 26) u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z958,Z5717,Z958,Z958⟩,⟨Z1902,(R Z6712 u116 116),Z1902,Z1902⟩,⟨Z2863,(R Z7726 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z515,(R Z5071 u60 60),Z515,Z515⟩,⟨Z1105,(R u58 Z5886 58),Z1105,Z1105⟩,⟨Z2166,(R Z7030 u104 104),Z2166,Z2166⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z629,Z5211,Z629,Z629⟩,⟨(R (R Z1339 u94 94) u122 122),Z6160,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2345,(R Z7263 u116 116),Z2345,Z2345⟩,Z3528⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4282 u26 26),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u65 Z843 65),(R (R Z5467 u42 42) u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1750 100),Z6492,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2664 u116 116),Z7536,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4866 u42 42) u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z982,(R Z5771 u42 42),Z982,Z982⟩,⟨Z1931,Z6809,Z1931,Z1931⟩,⟨Z2913,Z7784,Z2913,Z2913⟩⟩,⟨⟨Z546,Z5107,Z546,Z546⟩,⟨(R u7 Z1143 7),Z5972,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2219,Z7139,Z2219,Z2219⟩,Z3355⟩,⟨⟨Z663,Z5288,Z663,Z663⟩,⟨(R Z1389 u92 92),(R Z6228 u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2404 63),(R Z7290 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z713 7),(R (R Z5378 u26 26) u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R u58 Z6313 58),Z1553,Z1553⟩,⟨Z2463,Z7436,Z2463,Z2463⟩⟩,⟨⟨Z288,Z4595,Z288,Z288⟩,⟨Z902,(R Z5501 u60 60),Z902,Z902⟩,⟨(R u100 Z1796 100),(R Z6596 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2771,Z7669,Z2771,Z2771⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4952,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1027,(R Z5800 u60 60),Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z6939,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z7826 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u28 Z566 28),(R Z5163 u60 60),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 Z1197 32),(R u58 Z6049 58),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2272,Z7191,Z2272,Z2272⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z749 71),(R (R Z5404 u26 26) u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1605 u127 127),Z6376,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2544 121),Z7465,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4761,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z919,Z5563,Z919,Z919⟩,⟨Z1876,Z6672,Z1876,Z1876⟩,⟨Z2832,Z7712,Z2832,Z2832⟩⟩,⟨⟨Z486,(R Z5040 u60 60),Z486,Z486⟩,⟨(R Z1072 u69 69),Z5844,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2054,Z6991,Z2054,Z2054⟩,⟨(R u126 Z3198 126),(R (R Z7848 u104 104) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,Z5184,Z599,Z599⟩,⟨(R u121 Z1265 121),Z6108,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2291,(R Z7233 u104 104),Z2291,Z2291⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3986 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z799,Z5427,Z799,Z799⟩,⟨(R u65 Z1701 65),Z6448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z7484 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z335 7),Z4809,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z967,Z5744,Z967,Z967⟩,⟨Z1909,Z6749,Z1909,Z1909⟩,⟨(R Z2875 u127 127),Z7731,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z522,(R (R Z5082 u26 26) u50 50),Z522,Z522⟩,⟨Z1115,(R u58 Z5906 58),Z1115,Z1115⟩,⟨Z2180,Z7044,Z2180,Z2180⟩,Z3320⟩,⟨⟨Z637,Z5231,Z637,Z637⟩,⟨(R u28 Z1347 28),Z6176,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2380 126),(R Z7270 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3551⟩⟩,⟨⟨⟨Z188,(R (R Z4306 u26 26) u60 60),Z188,Z188⟩,⟨(R u65 Z851 65),Z5474,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),(R u58 Z6509 58),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2689 u36 36) u50 50),Z7579,(R (R Z2689 u36 36) u50 50),(R (R Z2689 u36 36) u50 50)⟩⟩,⟨⟨Z387,(R Z4877 u50 50),Z387,Z387⟩,⟨(R u28 Z987 28),(R (R Z5776 u42 42) u50 50),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1957,Z6855,Z1957,Z1957⟩,⟨(R Z2928 u104 104),(R (R Z7789 u104 104) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z550,Z5112,Z550,Z550⟩,⟨(R u7 Z1149 7),Z5988,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2225,Z7144,Z2225,Z2225⟩,Z3375⟩,⟨⟨Z680,(R (R Z5317 u26 26) u42 42),Z680,Z680⟩,⟨Z1393,Z6244,Z1393,Z1393⟩,⟨(R u63 Z2418 63),Z7298,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z691,(R Z5332 u26 26),Z691,Z691⟩,⟨Z1447,Z6268,Z1447,Z1447⟩,⟨Z2438,Z7304,Z2438,Z2438⟩⟩,⟨⟨Z247,Z4377,Z247,Z247⟩,⟨Z864,Z5483,Z864,Z864⟩,⟨Z1763,Z6524,Z1763,Z1763⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z7614,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4899 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z999,(R (R Z5784 u42 42) u60 60),Z999,Z999⟩,⟨(R Z1972 u104 104),Z6905,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2956 121),(R Z7794 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z555,Z5145,Z555,Z555⟩,⟨(R u71 Z1167 71),Z6016,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2236,(R (R Z7165 u104 104) u116 116),Z2236,Z2236⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z722 7),(R (R Z5384 u26 26) u50 50),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z6332 u104 104),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2487,Z7441,Z2487,Z2487⟩⟩,⟨⟨Z293,(R (R Z4686 u50 50) u60 60),Z293,Z293⟩,⟨Z907,Z5537,Z907,Z907⟩,⟨(R u100 Z1846 100),Z6632,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2809 126),(R Z7683 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z473,Z4971,Z473,Z473⟩,⟨Z1046,Z5818,Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6950,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3103,(R Z7832 u116 116),Z3103,Z3103⟩⟩,⟨⟨Z579,Z5169,Z579,Z579⟩,⟨Z1215,(R u58 Z6065 58),Z1215,Z1215⟩,⟨(R u100 Z2277 100),Z7199,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z771,(R (R Z5410 u26 26) u60 60),Z771,Z771⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6400,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2556,(R Z7472 u116 116),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z320 71),(R Z4774 u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z942,Z5581,Z942,Z942⟩,⟨Z1893,(R Z6688 u104 104),Z1893,Z1893⟩,⟨(R u63 Z2842 63),Z7717,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z491,Z5062,Z491,Z491⟩,⟨Z1077,(R (R Z5860 u50 50) u60 60),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z7016,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 Z3231 63)⟩,⟨⟨Z615,(R Z5193 u26 26),Z615,Z615⟩,⟨(R u121 Z1276 121),Z6124,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,Z7245,Z2325,Z2325⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4042 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z809 u96 96),Z5456,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1739 100),Z6468,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2657,Z7500,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z340 7),(R Z4853 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z974,(R Z5761 u42 42),Z974,Z974⟩,⟨(R Z1920 u69 69),Z6780,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2885,(R Z7777 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z532,(R Z5092 u42 42),Z532,Z532⟩,⟨(R Z1128 u94 94),(R (R u58 Z5934 58) u104 104),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u122 122),Z7073,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3325⟩,⟨⟨(R Z649 u69 69),(R Z5269 u42 42),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1379,Z6200,Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z7279,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z701 u94 94),(R (R Z5367 u26 26) u50 50),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1484,Z6284,Z1484,Z1484⟩,⟨(R Z2450 u127 127),(R Z7348 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨Z267,Z4405,Z267,Z267⟩,⟨Z891,(R Z5492 u60 60),Z891,Z891⟩,⟨(R Z1788 u36 36),Z6572,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2758,Z7639,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),(R Z4911 u42 42),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5792,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1976 u104 104),(R Z6912 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2960 121),Z7807,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z559,(R Z5153 u42 42),Z559,Z559⟩,⟨(R u71 Z1174 71),(R u58 Z6029 58),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2240,Z7173,Z2240,Z2240⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨(R u71 Z736 71),(R Z5390 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1571 63),(R Z6344 u116 116),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2504 u104 104),(R Z7456 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4735 u26 26),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z911,(R (R Z5545 u42 42) u50 50),Z911,Z911⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6648 u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z7701,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z479,Z5005,Z479,Z479⟩,⟨Z1053,(R Z5824 u50 50),Z1053,Z1053⟩,⟨(R u71 Z2022 71),Z6978,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7838 u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z590,Z5175,Z590,Z590⟩,⟨Z1227,Z6080,Z1227,Z1227⟩,⟨(R u100 Z2282 100),Z7203,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z777 32),Z5420,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1672 1),Z6420,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7477 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4792 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z948,(R (R Z5711 u42 42) u50 50),Z948,Z948⟩,⟨Z1898,(R Z6704 u116 116),Z1898,Z1898⟩,⟨Z2855,(R Z7723 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z499,Z5068,Z499,Z499⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5869 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z7025 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3301 126)⟩,⟨⟨Z623,(R Z5204 u26 26),Z623,Z623⟩,⟨Z1322,Z6144,Z1322,Z1322⟩,⟨Z2336,(R Z7260 u104 104),Z2336,Z2336⟩,Z3521⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4210,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z817 1),(R Z5464 u42 42),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z6484,Z1744,Z1744⟩,⟨(R Z2661 u116 116),Z7518,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4862 u42 42) u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z979 28),(R (R Z5766 u42 42) u60 60),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1924,Z6790,Z1924,Z1924⟩,⟨(R (R Z2900 u54 54) u64 64),Z7781,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z543,Z5098,Z543,Z543⟩,⟨(R u7 Z1137 7),Z5960,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z7119,Z2198,Z2198⟩,Z3351⟩,⟨⟨Z653,(R (R Z5275 u42 42) u60 60),Z653,Z653⟩,⟨Z1386,(R Z6216 u104 104),Z1386,Z1386⟩,⟨Z2396,Z7287,Z2396,Z2396⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z705,(R (R Z5375 u26 26) u42 42),Z705,Z705⟩,⟨(R Z1497 u94 94),Z6300,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z7414,Z2454,Z2454⟩⟩,⟨⟨Z271,(R (R Z4582 u42 42) u60 60),Z271,Z271⟩,⟨Z897,(R (R Z5497 u50 50) u60 60),Z897,Z897⟩,⟨(R u100 Z1792 100),Z6588,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2767,Z7656,Z2767,Z2767⟩⟩,⟨⟨Z436,(R Z4919 u60 60),Z436,Z436⟩,⟨(R (R Z1022 u92 92) u116 116),Z5797,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z6925,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7821 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u28 Z563 28),(R Z5159 u50 50),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 Z1187 32),(R u58 Z6041 58),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2269,(R Z7186 u116 116),Z2269,Z2269⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z745 71),(R Z5399 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6356,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2538 121),Z7460,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4749 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z915,Z5559,Z915,Z915⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R u58 Z6661 58),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2826,Z7705,Z2826,Z2826⟩⟩,⟨⟨Z483,Z5031,Z483,Z483⟩,⟨Z1064,Z5829,Z1064,Z1064⟩,⟨(R Z2051 u36 36),(R Z6987 u104 104),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7845 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),(R Z5180 u50 50),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1232 u96 96),(R Z6096 u116 116),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2286 100),Z7223,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z791,Z5424,Z791,Z791⟩,⟨(R u65 Z1695 65),Z6436,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R (R Z7481 u104 104) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z4799,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z961,(R Z5723 u60 60),Z961,Z961⟩,⟨Z1903,Z6731,Z1903,Z1903⟩,⟨Z2864,(R Z7728 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z517,(R (R Z5078 u26 26) u42 42),Z517,Z517⟩,⟨Z1108,(R u58 Z5890 58),Z1108,Z1108⟩,⟨Z2171,Z7033,Z2171,Z2171⟩,Z3317⟩,⟨⟨Z631,(R Z5220 u60 60),Z631,Z631⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z6164 u116 116),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2346,Z7264,Z2346,Z2346⟩,Z3545⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4286 u26 26),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u65 Z845 65),(R Z5470 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1751 100),Z6500,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2665,(R Z7537 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),Z4868,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z984 28),(R (R Z5772 u42 42) u60 60),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1937,Z6811,Z1937,Z1937⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7785 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z547,(R Z5109 u50 50),Z547,Z547⟩,⟨(R u7 Z1145 7),Z5976,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,(R Z7140 u104 104),Z2220,Z2220⟩,Z3357⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5307,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1390 u92 92),Z6232,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2407 63),Z7291,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z714 7),(R (R Z5379 u26 26) u42 42),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1554 32),Z6316,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2472,Z7437,Z2472,Z2472⟩⟩,⟨⟨Z289,Z4603,Z289,Z289⟩,⟨Z903,Z5503,Z903,Z903⟩,⟨(R u100 Z1797 100),Z6600,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2800 126),(R Z7671 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z467,Z4955,Z467,Z467⟩,⟨Z1032,(R Z5804 u50 50),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z6941 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),(R Z7828 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z573,Z5165,Z573,Z573⟩,⟨(R u32 Z1200 32),Z6052,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u100 Z2273 100),Z7193,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z751 71),(R (R Z5405 u26 26) u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6380,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 Z2547 121),Z7468,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4762 u50 50),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z926,(R Z5564 u60 60),Z926,Z926⟩,⟨Z1877,(R Z6676 u104 104),Z1877,Z1877⟩,⟨(R u63 Z2836 63),(R Z7713 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z487,Z5047,Z487,Z487⟩,⟨(R Z1073 u69 69),(R Z5848 u60 60),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2055 u36 36),Z7005,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z3201 126),(R Z7849 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z602,(R Z5185 u60 60),Z602,Z602⟩,⟨(R u121 Z1268 121),(R u58 Z6109 58),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R Z7236 u116 116),Z2295,Z2295⟩,Z3496⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3990,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z805 u96 96),Z5428,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1703 65),Z6452,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z7485,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),(R Z4811 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z968,(R Z5750 u60 60),Z968,Z968⟩,⟨Z1911,Z6755,Z1911,Z1911⟩,⟨(R Z2876 u127 127),(R Z7732 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z523,(R Z5084 u26 26),Z523,Z523⟩,⟨(R Z1123 u94 94),(R u58 Z5910 58),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u122 122),(R Z7048 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3321⟩,⟨⟨Z641,(R Z5262 u50 50),Z641,Z641⟩,⟨(R u28 Z1349 28),Z6180,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2382 126),(R Z7273 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4313,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z853 65),Z5477,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z6512,Z1755,Z1755⟩,⟨(R (R (R Z2692 u36 36) u50 50) u60 60),Z7601,(R (R (R Z2692 u36 36) u50 50) u60 60),(R (R (R Z2692 u36 36) u50 50) u60 60)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4883 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z988 28),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1959,Z6868,Z1959,Z1959⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7790 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z551,(R Z5113 u60 60),Z551,Z551⟩,⟨(R u71 Z1158 71),Z5996,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,(R Z7153 u104 104),Z2226,Z2226⟩,Z3376⟩,⟨⟨Z682,(R Z5319 u26 26),Z682,Z682⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6248,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2423,Z7299,Z2423,Z2423⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z693,(R Z5336 u26 26),Z693,Z693⟩,⟨Z1461,Z6272,Z1461,Z1461⟩,⟨Z2440,(R Z7305 u116 116),Z2440,Z2440⟩⟩,⟨⟨Z259,Z4389,Z259,Z259⟩,⟨(R (R Z886 u26 26) u50 50),Z5484,(R (R Z886 u26 26) u50 50),(R (R Z886 u26 26) u50 50)⟩,⟨Z1765,(R Z6528 u116 116),Z1765,Z1765⟩,⟨Z2748,Z7631,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z421 65),(R Z4901 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1002,(R (R Z5786 u42 42) u60 60),Z1002,Z1002⟩,⟨(R Z1973 u104 104),Z6906,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2957 121),Z7795,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z556 28),(R Z5149 u42 42),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u71 Z1169 71),Z6020,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2237,(R Z7166 u104 104),Z2237,Z2237⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z723 7),(R Z5385 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1566 63),Z6336,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2501 u104 104),(R Z7442 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R Z294 u69 69),Z4699,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z908,Z5538,Z908,Z908⟩,⟨(R u100 Z1848 100),(R Z6636 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2812 126),Z7684,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z476,(R Z4973 u50 50),Z476,Z476⟩,⟨Z1047,Z5819,Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z6955,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7835 u104 104) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z581,(R Z5172 u50 50),Z581,Z581⟩,⟨Z1220,Z6068,Z1220,Z1220⟩,⟨Z2278,(R Z7200 u116 116),Z2278,Z2278⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z773,(R Z5412 u26 26),Z773,Z773⟩,⟨Z1659,Z6404,Z1659,Z1659⟩,⟨Z2596,Z7473,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z321 71),(R Z4778 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z943,(R Z5582 u60 60),Z943,Z943⟩,⟨Z1894,Z6692,Z1894,Z1894⟩,⟨Z2848,(R Z7718 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z492,Z5064,Z492,Z492⟩,⟨Z1079,Z5863,Z1079,Z1079⟩,⟨(R u121 Z2121 121),(R Z7017 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z618,(R Z5197 u26 26),Z618,Z618⟩,⟨(R u121 Z1277 121),Z6128,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,(R Z7246 u116 116),Z2330,Z2330⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z4171,Z141,Z141⟩,⟨(R Z810 u96 96),Z5459,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1740 100),Z6472,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2658,Z7508,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),Z4856,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z975 28),(R (R Z5762 u42 42) u50 50),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1921 u69 69),Z6784,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2888,Z7778,Z2888,Z2888⟩⟩,⟨⟨Z535,Z5093,Z535,Z535⟩,⟨Z1129,(R u58 Z5942 58),Z1129,Z1129⟩,⟨Z2189,(R Z7080 u116 116),Z2189,Z2189⟩,Z3326⟩,⟨⟨(R Z650 u69 69),(R Z5270 u42 42),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1381,Z6204,Z1381,Z1381⟩,⟨(R u126 Z2391 126),(R Z7281 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z702 u94 94),(R (R Z5371 u26 26) u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1487,(R Z6288 u116 116),Z1487,Z1487⟩,⟨(R Z2451 u127 127),(R Z7381 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z268,(R Z4558 u42 42),Z268,Z268⟩,⟨Z892,(R Z5494 u50 50),Z892,Z892⟩,⟨(R Z1789 u36 36),Z6576,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2761,(R Z7641 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),Z4914,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1019 u116 116),Z5793,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1977,(R Z6915 u116 116),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z7817 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z560 28),(R Z5154 u42 42),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u71 Z1175 71),Z6032,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2241,Z7177,Z2241,Z2241⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z739 71),(R (R Z5391 u26 26) u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R u58 Z6345 58),Z1590,Z1590⟩,⟨(R Z2505 u104 104),Z7457,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R Z298 u69 69),Z4740,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z912,(R (R Z5549 u42 42) u60 60),Z912,Z912⟩,⟨(R (R u100 Z1866 100) u104 104),Z6652,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 Z2818 126),Z7702,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z480,(R Z5006 u50 50),Z480,Z480⟩,⟨Z1054,(R Z5825 u50 50),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R Z6980 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),Z7839,(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z593 u92 92),(R Z5176 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1229 u96 96),(R Z6084 u104 104),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z2283 100),Z7204,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z780,(R Z5421 u42 42),Z780,Z780⟩,⟨(R u65 Z1689 65),Z6424,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7478,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4793 u26 26) u50 50),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z950,(R Z5714 u42 42),Z950,Z950⟩,⟨Z1899,(R u58 Z6705 58),Z1899,Z1899⟩,⟨Z2857,(R Z7724 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z503,Z5069,Z503,Z503⟩,⟨(R (R Z1102 u30 30) u54 54),(R u58 Z5874 58),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z7027 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z625,(R (R Z5206 u26 26) u60 60),Z625,Z625⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6148,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2342,Z7261,Z2342,Z2342⟩,Z3522⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4270 u26 26),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u1 Z823 1),(R Z5465 u42 42),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R Z6488 u116 116),Z1746,Z1746⟩,⟨(R Z2662 u116 116),(R Z7520 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4864 u42 42),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z980,(R (R Z5768 u42 42) u50 50),Z980,Z980⟩,⟨Z1925,(R Z6791 u116 116),Z1925,Z1925⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7782 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z544,Z5099,Z544,Z544⟩,⟨(R u7 Z1139 7),Z5964,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,(R Z7123 u104 104),Z2207,Z2207⟩,Z3352⟩,⟨⟨Z654,(R Z5286 u50 50),Z654,Z654⟩,⟨Z1387,Z6220,Z1387,Z1387⟩,⟨Z2401,(R Z7288 u116 116),Z2401,Z2401⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z707 7),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1498 u94 94),Z6304,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2459,(R Z7421 u116 116),Z2459,Z2459⟩⟩,⟨⟨Z286,Z4590,Z286,Z286⟩,⟨Z899,Z5499,Z899,Z899⟩,⟨(R u100 Z1793 100),(R u58 Z6589 58),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2769,Z7657,Z2769,Z2769⟩⟩,⟨⟨Z440,(R Z4945 u26 26),Z440,Z440⟩,⟨Z1023,Z5798,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6935,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z7822,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z564,Z5160,Z564,Z564⟩,⟨(R u32 Z1193 32),Z6044,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u100 Z2270 100),Z7187,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z746 71),(R (R Z5401 u26 26) u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6360,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z7461,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4751,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z916,Z5561,Z916,Z916⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6664,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u63 Z2827 63),(R Z7707 u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z484,Z5032,Z484,Z484⟩,⟨Z1067,Z5832,Z1067,Z1067⟩,⟨(R Z2052 u36 36),Z6988,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3195 126),(R (R Z7846 u104 104) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z5181 u50 50) u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1233 u96 96),Z6100,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2287,Z7226,Z2287,Z2287⟩,Z3473⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z795,(R Z5425 u50 50),Z795,Z795⟩,⟨(R u65 Z1698 65),Z6440,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z7482 u104 104),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4803 u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z964,Z5725,Z964,Z964⟩,⟨Z1905,Z6733,Z1905,Z1905⟩,⟨(R Z2872 u127 127),Z7729,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z518,(R Z5079 u26 26),Z518,Z518⟩,⟨Z1109,(R u58 Z5894 58),Z1109,Z1109⟩,⟨Z2175,(R Z7036 u116 116),Z2175,Z2175⟩,Z3318⟩,⟨⟨Z632,Z5224,Z632,Z632⟩,⟨Z1341,Z6168,Z1341,Z1341⟩,⟨Z2347,Z7266,Z2347,Z2347⟩,Z3546⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4294 u26 26),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u65 Z847 65),(R (R Z5471 u42 42) u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1752 100),Z6504,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2673,Z7538,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z366 71),Z4869,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z985 28),(R (R Z5774 u42 42) u50 50),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1955,Z6817,Z1955,Z1955⟩,⟨(R Z2926 u116 116),(R Z7787 u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z548,Z5110,Z548,Z548⟩,⟨(R u7 Z1146 7),Z5980,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,Z7141,Z2222,Z2222⟩,Z3372⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5310 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1391 u92 92),Z6236,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2413 63),(R Z7292 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z716 7),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1555 32),Z6320,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7438,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z290,Z4630,Z290,Z290⟩,⟨Z904,(R Z5504 u60 60),Z904,Z904⟩,⟨(R u100 Z1799 100),Z6604,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2803 126),Z7674,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z469,Z4961,Z469,Z469⟩,⟨Z1038,(R Z5812 u60 60),Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z6942,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z7829,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z574,(R Z5166 u50 50),Z574,Z574⟩,⟨Z1205,Z6056,Z1205,Z1205⟩,⟨Z2274,Z7195,Z2274,Z2274⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z754,(R (R (R Z5406 u26 26) u50 50) u60 60),Z754,Z754⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6384 u104 104),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2548 121),(R Z7469 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4764,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z938,(R (R Z5575 u50 50) u60 60),Z938,Z938⟩,⟨Z1879,(R (R u58 Z6677 58) u104 104),Z1879,Z1879⟩,⟨Z2837,Z7714,Z2837,Z2837⟩⟩,⟨⟨Z488,Z5048,Z488,Z488⟩,⟨(R Z1074 u69 69),(R Z5850 u60 60),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2112 121),Z7006,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3202 126),(R Z7851 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z605,Z5187,Z605,Z605⟩,⟨(R u121 Z1270 121),Z6112,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z7239,Z2310,Z2310⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z806,(R Z5429 u60 60),Z806,Z806⟩,⟨(R u65 Z1704 65),(R u58 Z6457 58),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2635 u49 49) u59 59),Z7487,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨(R u7 Z337 7),Z4818,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z969,(R Z5753 u42 42),Z969,Z969⟩,⟨Z1914,Z6760,Z1914,Z1914⟩,⟨(R Z2877 u127 127),Z7773,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z525,(R (R Z5086 u26 26) u60 60),Z525,Z525⟩,⟨(R Z1124 u94 94),(R u58 Z5918 58),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2185 u122 122),(R Z7051 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3322⟩,⟨⟨Z644,Z5263,Z644,Z644⟩,⟨Z1358,Z6184,Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z7274,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4334,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z854 65),Z5478,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R Z6516 u104 104),Z1756,Z1756⟩,⟨Z2719,Z7602,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),(R Z4887 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z989,(R Z5779 u42 42),Z989,Z989⟩,⟨Z1960,(R Z6883 u116 116),Z1960,Z1960⟩,⟨(R (R Z2930 u104 104) u116 116),Z7791,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u28 Z552 28),(R Z5138 u42 42),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u71 Z1161 71),Z6004,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2230,(R Z7156 u116 116),Z2230,Z2230⟩,Z3378⟩,⟨⟨Z683,(R (R Z5321 u26 26) u50 50),Z683,Z683⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6252,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2428,Z7301,Z2428,Z2428⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44626 ok44626)
