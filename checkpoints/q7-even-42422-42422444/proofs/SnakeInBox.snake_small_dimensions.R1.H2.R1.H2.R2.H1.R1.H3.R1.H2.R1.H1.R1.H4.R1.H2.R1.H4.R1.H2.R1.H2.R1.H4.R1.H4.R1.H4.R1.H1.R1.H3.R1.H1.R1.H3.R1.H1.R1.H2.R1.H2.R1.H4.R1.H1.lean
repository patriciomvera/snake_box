import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s27605 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150359765465805717532) (lf 155653) (lf 155653)) (node (lf 810742502000967812) (lf 1103489669972656136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 8781442887394336833544) (lf 48933166964745) (lf 48933166964745)) (lf 2007251)) (node (node (lf 1155211) (lf 963864885774172204) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 1130522263792844822) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695949) (lf 6789077440436839301140) (lf 1695949) (lf 1695949)) (lf 3195149)) (node (node (lf 12013756563) (lf 9150566947541339553850) (lf 12013756563) (lf 12013756563)) (node (lf 12819308723) (lf 1130511270018580522) (lf 12819308723) (lf 12819308723)) (node (lf 5973385289) (lf 738675008263716890) (lf 5973385289) (lf 5973385289)) (lf 3375445)) (node (node (lf 8043492070650799079562) (lf 1117004866230616140) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624272048) (lf 6493884492663606050824) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820014244) (lf 792726999885283370) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 102263642112058))) (node (node (node (lf 1335443) (lf 864776897476165660) (lf 1335443) (lf 1335443)) (node (lf 7046832167) (lf 1130494775330652172) (lf 7046832167) (lf 7046832167)) (node (lf 14564270217) (lf 7969885227341442498568) (lf 14564270217) (lf 14564270217)) (lf 2007221)) (node (node (lf 112711552835717) (lf 7822257255745224917044) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 137999044902938) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 6272640663966070390804) (lf 14295916691) (lf 14295916691)) (lf 3440925)) (node (node (lf 954862087519248530) (lf 918839885556187200) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107989974287171734) (lf 134701986414640) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1558297154224275530) (lf 96764002959392) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457381)) (node (node (lf 10537304204) (lf 981902373625217110) (lf 10537304204) (lf 10537304204)) (node (lf 1613893) (lf 675614713043927048) (lf 1613893) (lf 1613893)) (node (lf 7047274597) (lf 8781541992974418231352) (lf 7047274597) (lf 7047274597)) (lf 1026932874287022156))) (node (node (node (lf 11074084997) (lf 1116978477548781596) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 137998641659924) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 7969660049559096819724) (lf 981897982156300426) (lf 981897982156300426)) (lf 136905775325369)) (node (node (lf 1433739) (lf 963869284760207412) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 16442523680) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109380) (lf 972858890352525332) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3522861)) (node (node (lf 3825475607) (lf 1116998268758081600) (lf 3825475607) (lf 3825475607)) (node (lf 34638576115739) (lf 1103490773510832196) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070927) (lf 8191102056431446442020) (lf 14967070927) (lf 14967070927)) (lf 3219847)) (node (node (lf 14966579351) (lf 1035953265735155812) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 792708304429383688) (lf 117111478853765) (lf 117111478853765)) (lf 15906676941) (lf 1117018060974129252))) (node (node (node (lf 1630343) (lf 864785693971841068) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1130488178931875862) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 7010510422517748121612) (lf 5302214727) (lf 5302214727)) (lf 1040505)) (node (node (lf 9731940489) (lf 864793390150582330) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 1130500274633703462) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 747680008495218710) (lf 118211661586583) (lf 118211661586583)) (lf 3342661)) (node (node (lf 32437673631771) (lf 1035937872975020104) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575611) (lf 1130522267282505802) (lf 12953575611) (lf 12953575611)) (node (lf 15504007363) (lf 999889284209819684) (lf 15504007363) (lf 15504007363)) (lf 1116987274916986924)) (node (node (lf 15235080355) (lf 1103463281693196296) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8781388844198808289288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407076245678) (lf 9060728944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150395794262824747036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682631049348) (lf 1130514566271811592) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 7969822176946659196936) (lf 57729259970569) (lf 57729259970569)) (lf 2023635)) (node (node (lf 1155085) (lf 9150611975841031946284) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1130534358420930582) (lf 1433647) (lf 1433647)) (node (lf 1679505) (lf 7969687075554907602964) (lf 1679505) (lf 1679505)) (lf 3162383)) (node (node (lf 5704491029) (lf 1035930175990972474) (lf 5704491029) (lf 5704491029)) (node (lf 12819308695) (lf 1130525563669954602) (lf 12819308695) (lf 12819308695)) (node (lf 119311441764553) (lf 7231871359099246788634) (lf 119311441764553) (lf 119311441764553)) (lf 3490133)) (node (node (lf 1286173) (lf 9150566961834990714964) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 8781280757807751200776) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 8781478934883053535274) (lf 57731273252903) (lf 57731273252903)) (lf 105562176880704))) (node (node (node (lf 1089541) (lf 954848890426392604) (lf 1089541) (lf 1089541)) (node (lf 3825606693) (lf 1130507969470382092) (lf 3825606693) (lf 3825606693)) (node (lf 50032947060803) (lf 909801898499457032) (lf 50032947060803) (lf 50032947060803)) (lf 8523800663)) (node (node (lf 7527046280383705464964) (lf 864790091615698996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 137999849668640) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 7453232284685629177876) (lf 14698569923) (lf 14698569923)) (lf 3277089)) (node (node (lf 1237015) (lf 963875880890449984) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 1130514569493037112) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126021967331868874) (lf 101162049536032) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3391851)) (node (node (lf 4228128799) (lf 1117010363385987158) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 6789077433839769534472) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 1071957873766760504) (lf 62129454227529) (lf 62129454227529)) (lf 981902375571374166))) (node (node (node (lf 13221601413) (lf 1116978477951549468) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1130496974890811412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 6272586616372495335436) (lf 42336231399437) (lf 42336231399437)) (lf 1121531563521802424)) (node (node (lf 1695879) (lf 9150611980239078457396) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 1130496975964553252) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098997070629994644) (lf 738672804677025814) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3424565)) (node (node (lf 5973155863) (lf 1116998269160849472) (lf 5973155863) (lf 5973155863)) (node (lf 1414162721943142426) (lf 1130522266879852612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245099727) (lf 7969759141945038684196) (lf 122610245099727) (lf 122610245099727)) (lf 136348502523915)) (node (node (lf 4362346513) (lf 125352782200932) (lf 4362346513) (lf 4362346513)) (node (lf 125908377182341) (lf 972852292208558088) (lf 125908377182341) (lf 125908377182341)) (lf 1957999) (lf 126452897808486))) (node (node (node (lf 598025) (lf 7896107278036934131756) (lf 598025) (lf 598025)) (node (lf 1351106279510458404) (lf 1130493676490096662) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 7453250294686092181516) (lf 7449731143) (lf 7449731143)) (lf 991297)) (node (node (lf 1187977) (lf 8486403096093294919738) (lf 1187977) (lf 1187977)) (node (lf 1387139475112869924) (lf 1130511269750145062) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076798002144061571222) (lf 828744801788035094) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260743)) (node (node (lf 50031738724379) (lf 109959619412040) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575583) (lf 134704670769240) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 792724800862027814) (lf 57731139018789) (lf 57731139018789)) (lf 864793387331960839)) (node (node (lf 1351717) (lf 1130488177992351752) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 7231871349203642138632) (lf 127008023044291) (lf 127008023044291)) (lf 62129856913457) (lf 136348502573176)))) (node (node (node (node (lf 1335429) (lf 7822257242551085383708) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 134699302060040) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125765) (lf 7231979435594699227144) (lf 119310502125765) (lf 119310502125765)) (lf 2056371)) (node (node (lf 80999653353768227677749252) (lf 9150620983040286703660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1130496975293464602) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 891794094777696276) (lf 5839167571) (lf 5839167571)) (lf 3293455)) (node (node (lf 117108525670547) (lf 1116994970223247418) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577405079) (lf 1130504673351368752) (lf 16577405079) (lf 16577405079)) (node (lf 136903762043081) (lf 8781415875692177211418) (lf 136903762043081) (lf 136903762043081)) (lf 3440987)) (node (node (lf 18143888187405) (lf 1035944470044786772) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 6493920521460625080328) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 8781478938181588418608) (lf 135805189808295) (lf 135805189808295)) (lf 105562176995392))) (node (node (node (lf 4630585349) (lf 9150548916650155622428) (lf 4630585349) (lf 4630585349)) (node (lf 7046897701) (lf 1130525561656688652) (lf 7046897701) (lf 7046897701)) (node (lf 99739700883462732043010058) (lf 1071931485487693832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2040055)) (node (node (lf 647215) (lf 900818889037381684) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 138001057775648) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 7231952420594004721684) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3457321)) (node (node (lf 14429642899) (lf 9150566950839874437184) (lf 14429642899) (lf 14429642899)) (node (lf 532537) (lf 1130534360702631992) (lf 532537) (lf 532537)) (node (lf 1826911) (lf 999907975236206624) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 6375596059) (lf 1035947768177016922) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 8191029983444245594120) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642313) (lf 7969885260326791331908) (lf 66528037642313) (lf 66528037642313)) (lf 1117010364661170262))) (node (node (node (lf 1105927) (lf 7084387488397454164012) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 1130507970007253012) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980293) (lf 972854491231813644) (lf 13758980293) (lf 13758980293)) (lf 2056429)) (node (node (lf 7600842271574581133446) (lf 98964503085108) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 1130507971080994852) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 891795194289324054) (lf 52232641470535) (lf 52232641470535)) (lf 3359035)) (node (node (lf 3825377289) (lf 9150539933640156676168) (lf 3825377289) (lf 3825377289)) (node (lf 1126004372998013082) (lf 1130514570432561222) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1818840) (lf 7305703376888051138596) (lf 1818840) (lf 1818840)) (lf 954848892238331932)) (node (node (lf 2885984291) (lf 1117019159479058534) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 6272631650169745866760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826572574823) (lf 126452293746699))) (node (node (node (lf 109960357789828) (lf 9150503889449974857772) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292621) (lf 1103483073842315286) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 7969786150348663422988) (lf 1827023) (lf 1827023)) (lf 3227907)) (node (node (lf 1812127763) (lf 918836585679126586) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112755220) (lf 1130522264866586662) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1777753) (lf 8191246163922941165590) (lf 1777753) (lf 1777753)) (lf 3457353)) (node (node (lf 85232590957989897477251082) (lf 9150548943038434689100) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 134706147213416) (lf 1581121) (lf 1581121)) (node (lf 1603338648727093284) (lf 7453313359374526644262) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 963872584167505978)) (node (node (lf 55528894341157) (lf 1130493675550572552) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 8781397851398063046664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 974899) (lf 6862963500321660567580)))) (node (node (node (node (lf 1597575) (lf 9150422815860589019164) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 1130485979237498892) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125705) (lf 7969876220142187741192) (lf 119310502125705) (lf 119310502125705)) (lf 9224480056518695862450)) (node (node (lf 95118293082253) (lf 94566456573996) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1130511268944838682) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 6272631656766815633428) (lf 6107586579) (lf 6107586579)) (lf 3162395)) (node (node (lf 117110136348821) (lf 900825486107148352) (lf 117110136348821) (lf 117110136348821)) (node (lf 855785096216887446) (lf 1130514568956166192) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711885001) (lf 90166933094432) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 86321998758028) (lf 116556689129556) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 7969660047360073564168) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 882806689014251576) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1035937874786959432))) (node (node (node (lf 2483200005) (lf 1026906484061798428) (lf 2483200005) (lf 2483200005)) (node (lf 7046832137) (lf 1130485979774369812) (lf 7046832137) (lf 7046832137)) (node (lf 120410416455883) (lf 6124985642184786214924) (lf 120410416455883) (lf 120410416455883)) (lf 2039929)) (node (node (lf 1302673) (lf 954862084565925940) (lf 1302673) (lf 1302673)) (node (lf 7583703085) (lf 138002265882656) (lf 7583703085) (lf 7583703085)) (node (lf 1531272257522401300) (lf 7969885233938512265236) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309867)) (node (node (lf 1543675913) (lf 1026926276613275712) (lf 1543675913) (lf 1543675913)) (node (lf 16711622837) (lf 1130522266477199422) (lf 16711622837) (lf 16711622837)) (node (lf 12913148743045081579550) (lf 6494001601647080685604) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408249)) (node (node (lf 10671579287) (lf 119855224012890) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 7969687068957837836296) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 999907975907491910) (lf 61030076604459) (lf 61030076604459)) (lf 119855828156506))) (node (node (node (lf 581639) (lf 8043618180232095678508) (lf 581639) (lf 581639)) (node (lf 837765199746654346) (lf 1130525562193559572) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13758931085) (lf 738667311682322444) (lf 13758931085) (lf 13758931085)) (lf 8523735135)) (node (node (lf 3288473613) (lf 7379562422871689527354) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1130525563267301412) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 6493992586751244533782) (lf 122610110881991) (lf 122610110881991)) (lf 3309887)) (node (node (lf 5972959241) (lf 963880279876485192) (lf 5972959241) (lf 5972959241)) (node (lf 11732417495893935505438) (lf 134703462809670) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 8781442902787499622436) (lf 7181492323) (lf 7181492323)) (lf 85771235967004)) (node (node (lf 12013838499) (lf 8456634474) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 7231862342004387381256) (lf 56630687899719) (lf 56630687899719)) (lf 69826438324271) (lf 9329164394))) (node (node (node (lf 106507) (lf 9150539918246993887276) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 1130511268676403222) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 828739304229896204) (lf 16040714443) (lf 16040714443)) (lf 3318163)) (node (node (lf 14161191059) (lf 8043744288718243676218) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 1130534359494672422) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882121) (lf 972862187813208090) (lf 66526426882121) (lf 66526426882121)) (lf 3440973)) (node (node (lf 102814874558611) (lf 1117004865827848268) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 630578716770140168) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260036) (lf 8781478932684030279718) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1035930178205564986)) (node (node (lf 99517413499013) (lf 1130500272620437512) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 6789194527430081380360) (lf 48933166964805) (lf 48933166964805)) (lf 1666396739890462770) (lf 7895981168451274506268))))) (node (node (node (node (node (lf 286739) (lf 774704906270769180) (lf 286739) (lf 286739)) (node (lf 1026919682631049378) (lf 1130511267736879112) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 7231952413996934955016) (lf 57729259986953) (lf 57729259986953)) (lf 2007219)) (node (node (lf 1269899) (lf 9150548925446248644652) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 1130525562327777302) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695945) (lf 7969669061156398088212) (lf 1695945) (lf 1695945)) (lf 3244301)) (node (node (lf 14161240211) (lf 981886981804605498) (lf 14161240211) (lf 14161240211)) (node (lf 12416606375) (lf 1130512369530224682) (lf 12416606375) (lf 12416606375)) (node (lf 8120901717) (lf 6272640667264605274138) (lf 8120901717) (lf 8120901717)) (lf 3391829)) (node (node (lf 8043618172539944263818) (lf 963886876006727764) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953518256) (lf 6789032397843495747592) (lf 12953518256) (lf 12953518256)) (node (lf 1892455) (lf 7231952432688632627242) (lf 1892455) (lf 1892455)) (lf 102263910547514))) (node (node (node (lf 1597587) (lf 864776898818342940) (lf 1597587) (lf 1597587)) (node (lf 3825524745) (lf 1130496974353940492) (lf 3825524745) (lf 3825524745)) (node (lf 972888033719779464) (lf 8191246156226359771144) (lf 972888033719779464) (lf 972888033719779464)) (lf 8523817079)) (node (node (lf 112711552966797) (lf 837768493851426868) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 1130534358689366042) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 6494001592850987663380) (lf 14698602707) (lf 14698602707)) (lf 3490077)) (node (node (lf 954862087049461892) (lf 954868681635692608) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989973884518550) (lf 138000521297968) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1558297154224275482) (lf 882806686598234144) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506533)) (node (node (lf 1302559) (lf 9150566962934502342742) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 6051207670890045292552) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584161895) (lf 909828286778523704) (lf 7584161895) (lf 7584161895)) (lf 1117004867103031372))) (node (node (node (lf 13221568645) (lf 85770363551772) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 1103472078591655956) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 666609717644263436) (lf 981896882577490058) (lf 981896882577490058)) (lf 136905708437720)) (node (node (lf 1695883) (lf 9150566944242804670516) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 16845176864) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109332) (lf 999880488116797460) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3309873)) (node (node (lf 5972959255) (lf 105561572851776) (lf 5972959255) (lf 5972959255)) (node (lf 34638576050203) (lf 1130512371275055172) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 747687705076613156) (lf 14967070879) (lf 14967070879)) (lf 3416479)) (node (node (lf 14966841503) (lf 1035953266137808996) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 828737101985218568) (lf 125907571875973) (lf 125907571875973)) (lf 15906676909) (lf 1117018061242564708))) (node (node (node (lf 1122313) (lf 9150449846254446313516) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 134700240994326) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 7305658327697637818380) (lf 6375989323) (lf 6375989323)) (lf 1040497)) (node (node (lf 11879456909) (lf 864793390553235514) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1103483074916057126) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 792716004769005590) (lf 122609976533143) (lf 122609976533143)) (lf 3162439)) (node (node (lf 50029859676187) (lf 9150620998433449492552) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691405487) (lf 1130525565817438282) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 1071946878650482724) (lf 15504007331) (lf 15504007331)) (lf 864790093830291508)) (node (node (lf 12013887651) (lf 1130484879457419272) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 6494001586253917896712) (lf 127007083520195) (lf 127007083520195)) (lf 16040706222) (lf 8456634379)))) (node (node (node (node (lf 1106053) (lf 810733703289798684) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1103500665089097736) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 8191183105831576469512) (lf 57730333745161) (lf 57730333745161)) (lf 2023603)) (node (node (lf 42333143965709) (lf 1026915281496997932) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719403) (lf 137999044313114) (lf 3288719403) (lf 3288719403)) (node (lf 1646737) (lf 8781343814799604269076) (lf 1646737) (lf 1646737)) (lf 3211535)) (node (node (lf 5704687637) (lf 1035930176393625658) (lf 5704687637) (lf 5704687637)) (node (lf 16577454265) (lf 138000118644778) (lf 16577454265) (lf 16577454265)) (node (lf 136903762043093) (lf 7305658335394219212826) (lf 136903762043093) (lf 136903762043093)) (lf 3539285)) (node (node (lf 18143888236565) (lf 9150611997831264501844) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 5534689829625983565832) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7231952435987167510576) (lf 61029808136231) (lf 61029808136231)) (lf 105560632983563))) (node (node (node (lf 872488965) (lf 9150539909450900865052) (lf 872488965) (lf 872488965)) (node (lf 3288637449) (lf 1130511268005314572) (lf 3288637449) (lf 3288637449)) (node (lf 58829979623499) (lf 8191327221019652587528) (lf 58829979623499) (lf 58829979623499)) (lf 7986798679)) (node (node (lf 7527046286980976582794) (lf 864790092018352180) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 138000118136864) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 747678908983590932) (lf 14698569875) (lf 14698569875)) (lf 3293473)) (node (node (lf 2080563219) (lf 963875881829974080) (lf 2080563219) (lf 2080563219)) (node (lf 466997) (lf 1130525564609478712) (lf 466997) (lf 466997)) (node (lf 1126021967331868826) (lf 891820483057057824) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3457387)) (node (node (lf 6375612447) (lf 1117010363386036310) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 7231799291609604079624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584161893) (lf 7305793463174249873470) (lf 7584161893) (lf 7584161893)) (lf 1026938371845161046))) (node (node (node (lf 11074183301) (lf 7822230229749414133804) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 1130500273425743892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 182524098199620) (lf 7305604284502109274124) (lf 182524098199620) (lf 182524098199620)) (lf 136905573990584)) (node (node (lf 1433759) (lf 1026919679543509044) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 1103478676735262756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 747680004065984534) (lf 1761367) (lf 1761367)) (lf 3473717)) (node (node (lf 2214764553) (lf 9150503904843137646664) (lf 2214764553) (lf 2214764553)) (node (lf 105015911211163) (lf 1130525565414785092) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099679) (lf 765702103586127908) (lf 122610245099679) (lf 122610245099679)) (lf 810733704162213916)) (node (node (lf 10625612834976808796176) (lf 1117018060370149476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167502018) (lf 999873890375434248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856929895) (lf 126453166243942))) (node (node (node (lf 79174032212100) (lf 900814490990870572) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351104630041640972) (lf 1130494776001740822) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 7969759128750899150860) (lf 7449862223) (lf 7449862223)) (lf 925761)) (node (node (lf 1450129) (lf 900822187572265018) (lf 1450129) (lf 1450129)) (node (lf 1387139475112869908) (lf 1130512369261789222) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076770979996205891734) (lf 7305793441184017317910) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293511)) (node (node (lf 50031738740763) (lf 1117002667207360584) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 138003205652568) (lf 12819325103) (lf 12819325103)) (node (lf 1603338648727339076) (lf 7010591501604692099110) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 900822189384204346)) (node (node (lf 3557138469) (lf 134699301470216) (lf 3557138469) (lf 3557138469)) (node (lf 127008023109831) (lf 7305658325498614562824) (lf 127008023109831) (lf 127008023109831)) (lf 7584210993) (lf 136347898544139)))) (node (node (node (node (lf 1597573) (lf 8043618171436002656284) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 137997836943368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 7305766411889671651336) (lf 110514274869385) (lf 110514274869385)) (lf 1859795)) (node (node (lf 81000833945388945089052676) (lf 1035922480751755308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1130500273828397082) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 972858889278324756) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 117110136283283) (lf 102263038017594) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259559) (lf 1130507971886301232) (lf 12819259559) (lf 12819259559)) (node (lf 14564368585) (lf 8191183115727181119514) (lf 14564368585) (lf 14564368585)) (lf 3473755)) (node (node (lf 1279039888305635348) (lf 1035944470984310868) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235326147) (lf 6789068426640514777096) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 1071953475720249392) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 105561572507659))) (node (node (node (lf 1409392645) (lf 8486484144393913319452) (lf 1409392645) (lf 1409392645)) (node (lf 7046733833) (lf 137998105378828) (lf 7046733833) (lf 7046733833)) (node (lf 99740291179273090748661770) (lf 5534689831825006821388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577781975)) (node (node (lf 81605370723245044590002182) (lf 9150503893848021368884) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 138001460477984) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522515988) (lf 7453313349478921994260) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3522857)) (node (node (lf 14429708439) (lf 981890280339488832) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 1130511271360757822) (lf 8120705081) (lf 8120705081)) (node (lf 52232909938767) (lf 108858631045152) (lf 52232909938767) (lf 52232909938767)) (lf 3359091)) (node (node (lf 4228112407) (lf 1035947768579670106) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 675614717875765256) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121098345) (lf 891820485338775620) (lf 8121098345) (lf 8121098345)) (lf 119853881704455))) (node (node (node (lf 73735) (lf 7379535393577343860780) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 1130512368053829652) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906480331) (lf 6125057699778824273932) (lf 15906480331) (lf 15906480331)) (lf 2007277)) (node (node (lf 1187857) (lf 1116991671688364084) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 1130511269615927332) (lf 1482931) (lf 1482931)) (node (lf 65427317907527) (lf 972859988789952534) (lf 65427317907527) (lf 65427317907527)) (lf 3391803)) (node (node (lf 5972860937) (lf 954873080621727816) (lf 5972860937) (lf 5972860937)) (node (lf 1126002723126591642) (lf 1103500669249847366) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859683) (lf 7453277329477995986980) (lf 1859683) (lf 1859683)) (lf 963856091493089308)) (node (node (lf 2886000675) (lf 126452293828710) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 6493992579054663139336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826572574799) (lf 126453166358630))) (node (node (node (lf 109960827576454) (lf 918828890439909420) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304007577771) (lf 1130504671606538262) (lf 130304007577771) (lf 130304007577771)) (node (lf 1958095) (lf 792710507210866700) (lf 1958095) (lf 1958095)) (lf 3252619)) (node (node (lf 10134659219) (lf 918836586081779770) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 1130525563401519142) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603593) (lf 891795196571336726) (lf 48934106603593) (lf 48934106603593)) (lf 3162443)) (node (node (lf 85232590957989897410068490) (lf 963882478899740748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 138004682096744) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497681093) (lf 7969822193439333613606) (lf 130307497681093) (lf 130307497681093)) (lf 981886982408585274)) (node (node (lf 99517413499043) (lf 1130494775062216712) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093574) (lf 6494019600652427411464) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 811091) (lf 7084324429206577840156)))) (node (node (node (node (lf 1204363) (lf 837755301054070812) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 1130488178260787212) (lf 7046750245) (lf 7046750245)) (node (lf 14564270277) (lf 8191237149027105013768) (lf 14564270277) (lf 14564270277)) (lf 2040053)) (node (node (lf 112710479126669) (lf 1116987273641852972) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 1130512368456482842) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 6493992585651732906004) (lf 14430150867) (lf 14430150867)) (lf 3195163)) (node (node (lf 117110136283269) (lf 900825487046672448) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974287270054) (lf 1103500667773452336) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1117012018962530504) (lf 792724797103849504) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3375461)) (node (node (lf 10537353364) (lf 1117009263874408532) (lf 10537353364) (lf 10537353364)) (node (lf 14161633475) (lf 8191020976244990836744) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 8781532985775163473976) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109960223391816))) (node (node (node (lf 4630814725) (lf 9150611967044938924060) (lf 4630814725) (lf 4630814725)) (node (lf 7046897673) (lf 1103466581033435156) (lf 7046897673) (lf 7046897673)) (node (lf 120410282221763) (lf 6493920523659648335884) (lf 120410282221763) (lf 120410282221763)) (lf 8121032761)) (node (node (lf 1433745) (lf 9150539922645040398388) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 134704670638112) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 8191246162823429537812) (lf 119311307530389) (lf 119311307530389)) (lf 3391789)) (node (node (lf 3825393685) (lf 1035933474928508992) (lf 3825393685) (lf 3825393685)) (node (lf 16711688377) (lf 1130525565012131902) (lf 16711688377) (lf 16711688377)) (node (lf 12913288357382577569822) (lf 6789149506826970382372) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3449251)) (node (node (lf 12819095707) (lf 1117012562409291866) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 693629116385280008) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545429098570) (lf 1071965570348154950) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 119856096591962))) (node (node (node (lf 1122439) (lf 837764095804915756) (lf 1122439) (lf 1122439)) (node (lf 837764100167843978) (lf 134700107366420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15906480269) (lf 6272640659568023879692) (lf 15906480269) (lf 15906480269)) (lf 8523735103)) (node (node (lf 2214731785) (lf 7527136375461634375738) (lf 2214731785) (lf 2214731785)) (node (lf 1532083) (lf 134701181108260) (lf 1532083) (lf 1532083)) (node (lf 122610110881943) (lf 6789140491931134230550) (lf 122610110881943) (lf 122610110881943)) (lf 3350935)) (node (node (lf 5973155873) (lf 8486529204579442917448) (lf 5973155873) (lf 5973155873)) (node (lf 96114251527134608856825886) (lf 138001997692998) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 7231952429390097743908) (lf 15504023779) (lf 15504023779)) (lf 1116978478823964700)) (node (node (lf 15235063971) (lf 136347898544234) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 7305649318299359805448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 110621361578709332299202606) (lf 136348502524016))) (node (node (node (lf 221195) (lf 954857687458938924) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 1130512368188047382) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 675621310113693716) (lf 14966972615) (lf 14966972615)) (lf 3350935)) (node (node (lf 10403111059) (lf 963872582355566650) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 1130500274902138922) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973401673) (lf 999883785980084250) (lf 5973401673) (lf 5973401673)) (lf 3457357)) (node (node (lf 120407060603027) (lf 112158642618444) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 6051162634893771505672) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820260004) (lf 1071947978162110502) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 102263641948218)) (node (node (lf 125906229502117) (lf 1103483072902791176) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 7010555456314998652936) (lf 57729259987013) (lf 57729259987013)) (lf 2023669) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 548883) (lf 810733701947621404) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 1103490769484300296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 7305739390291907379208) (lf 57730333745221) (lf 57730333745221)) (lf 2056439)) (node (node (lf 1400971) (lf 963864886713696300) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 134700241584150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679561) (lf 675621314945531924) (lf 1679561) (lf 1679561)) (lf 3293453)) (node (node (lf 1220629) (lf 8486529196882861523002) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 1130514568553513002) (lf 12416606359) (lf 12416606359)) (node (lf 8120901705) (lf 6494001596149522546714) (lf 8120901705) (lf 8120901705)) (lf 3424597)) (node (node (lf 8043618171440365453450) (lf 9150548947436481200212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 7305541231908302716936) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 7305739408983605051434) (lf 61029942616135) (lf 61029942616135)) (lf 1026926277485690944))) (node (node (node (lf 1597603) (lf 8043681221830785957916) (lf 1597603) (lf 1597603)) (node (lf 7046897703) (lf 1130500272888872972) (lf 7046897703) (lf 7046897703)) (node (lf 1663051) (lf 891787499989942280) (lf 1663051) (lf 1663051)) (lf 8121147495)) (node (node (lf 6346382602072256233604) (lf 837768494254080052) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 134701180551200) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 6789149498030877360148) (lf 14430134467) (lf 14430134467)) (lf 3178785)) (node (node (lf 7822230220957683957892) (lf 9150539929242110165056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 1130534360165761072) (lf 1515577) (lf 1515577)) (node (lf 1558297154224209946) (lf 891813885987192864) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3539301)) (node (node (lf 2214846491) (lf 981902374967394390) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 6124994647185017716744) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032807) (lf 972878681561825336) (lf 8121032807) (lf 8121032807)) (lf 963886877550231636))) (node (node (node (lf 10000375941) (lf 1116978477548830748) (lf 10000375941) (lf 10000375941)) (node (lf 58827831861283) (lf 1130493676355878932) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982089117834) (lf 8781316788803793485836) (lf 981897982089117834) (lf 981897982089117834)) (lf 136905708437688)) (node (node (lf 1302663) (lf 1026919678201331764) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 138004682096672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 6125012669280108625942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375413)) (node (node (lf 3825393673) (lf 1116998268758130752) (lf 3825393673) (lf 3825393673)) (node (lf 1414164371814629418) (lf 1130514570298343492) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967038159) (lf 8781397866791225835556) (lf 14967038159) (lf 14967038159)) (lf 3383707)) (node (node (lf 999903581552459926) (lf 9150621013826612281444) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377247941) (lf 882780298318970888) (lf 125908377247941) (lf 125908377247941)) (lf 15906480301) (lf 125353654730852))) (node (node (node (lf 4899020805) (lf 864785694911365164) (lf 4899020805) (lf 4899020805)) (node (lf 24741897609229) (lf 137998775877654) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 7453232280287582666764) (lf 7449731147) (lf 7449731147)) (lf 1040449)) (node (node (lf 1187981) (lf 864793391492759610) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 1130504672680280102) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 7231952421693516349462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211591)) (node (node (lf 32437539397651) (lf 109958679838792) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405471) (lf 138002266128458) (lf 106115691405471) (lf 106115691405471)) (node (lf 1035953273856082082) (lf 6789167522324991524902) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 954862086377865268)) (node (node (lf 15235113123) (lf 1103464381204840456) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 6789149491433807593480) (lf 127007486189767) (lf 127007486189767)) (lf 131407076245678) (lf 9329164400)))) (node (node (node (node (lf 1138821) (lf 7379535384781250838556) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1130522262853320712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532535098123517960) (lf 828737105206640648) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 2056419)) (node (node (lf 42333143932933) (lf 1035922479409578028) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719399) (lf 1130493676758532122) (lf 3288719399) (lf 3288719399)) (node (lf 113263389507728) (lf 828743699054985236) (lf 113263389507728) (lf 113263389507728)) (lf 3244303)) (node (node (lf 46732801187861) (lf 1035930177333149754) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416508055) (lf 1130534359763107882) (lf 12416508055) (lf 12416508055)) (node (lf 14564384969) (lf 7453232287984164061210) (lf 14564384969) (lf 14564384969)) (lf 3359067)) (node (node (lf 18143888236557) (lf 1026937271729553492) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 666607513789169672) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 7453313364872084783152) (lf 127008828350631) (lf 127008828350631)) (lf 1116998270033264704))) (node (node (node (lf 1409359877) (lf 954848891365916700) (lf 1409359877) (lf 1409359877)) (node (lf 7046832165) (lf 1130512367516958732) (lf 7046832165) (lf 7046832165)) (node (lf 58829979639883) (lf 972852293282758664) (lf 58829979639883) (lf 58829979639883)) (lf 16712130791)) (node (node (lf 7527046286980775231620) (lf 9150449850652492824628) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 138000520839200) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 6494019607249497178132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227943)) (node (node (lf 10256777031044682629126) (lf 981890278997311552) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120639541) (lf 134702523285560) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967331803290) (lf 999906875724562464) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3285391)) (node (node (lf 2080595991) (lf 117656200806486) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 7305586267904576503816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032805) (lf 882809987549134910) (lf 8121032805) (lf 8121032805)) (lf 117656804786262))) (node (node (node (lf 13221666949) (lf 9150395803058917769260) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1103483073708097556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 7969687071156861091852) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2056411)) (node (node (lf 1695903) (lf 1035926878798266420) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 1130500274499485732) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 828744798566613014) (lf 52232775720983) (lf 52232775720983)) (lf 3506485)) (node (node (lf 3825475605) (lf 7896161336625625464904) (lf 3825475605) (lf 3825475605)) (node (lf 1126004372998078634) (lf 134703328591940) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1004422578034032798) (lf 6789194542823244169252) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 864776894657298439)) (node (node (lf 1335331) (lf 126451354255462) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 74773770272776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826572574827) (lf 1117019160754192486))) (node (node (node (lf 900799099506311300) (lf 9150485875051465343020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351106279510409228) (lf 1130496975025029142) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695947) (lf 765688909446594572) (lf 1695947) (lf 1695947)) (lf 3187075)) (node (node (lf 1204243) (lf 900822188511789114) (lf 1204243) (lf 1204243)) (node (lf 11363446580124630417428) (lf 1130514568285077542) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061472918) (lf 8191237156723686408214) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3342663)) (node (node (lf 85231410240267290920763402) (lf 9150539935839179931724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 1130534362850115672) (lf 12819325087) (lf 12819325087)) (node (lf 1603338648727339044) (lf 7231952430489609371686) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 918836587893719098)) (node (node (lf 6778363941) (lf 137997836353544) (lf 6778363941) (lf 6778363941)) (node (lf 7896134315035445444742) (lf 8191102041038283653128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 974947) (lf 136348771008632)))) (node (node (node (node (lf 1204359) (lf 837755299711893532) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 1130534357481406472) (lf 3288653861) (lf 3288653861)) (node (lf 14564270279) (lf 855758702970912776) (lf 14564270279) (lf 14564270279)) (lf 1859763)) (node (node (lf 81000834017446539126980612) (lf 94565517049900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1130504671874973722) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 81370840039444) (lf 6107619411) (lf 6107619411)) (lf 3227927)) (node (node (lf 99516339626117) (lf 1116994970625966138) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819259543) (lf 1130511270421233712) (lf 12819259543) (lf 12819259543)) (node (lf 16711885013) (lf 828747000811290650) (lf 16711885013) (lf 16711885013)) (lf 3277151)) (node (node (lf 1279038238836817932) (lf 116555749605460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 7231790284410349322248) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 855785091249979448) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 918844284206678088))) (node (node (node (lf 2483134469) (lf 981870487788011548) (lf 2483134469) (lf 2483134469)) (node (lf 3825606665) (lf 1130534357749841932) (lf 3825606665) (lf 3825606665)) (node (lf 99740291233317385855918090) (lf 666609712812425228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023655)) (node (node (lf 1187979) (lf 918833288486420532) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 138001863180320) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 7969822183543728963604) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3195179)) (node (node (lf 963857191810515078) (lf 8486529200181396406336) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 991289) (lf 1130512370872401982) (lf 991289) (lf 991289)) (node (lf 69825364451415) (lf 118754235842592) (lf 69825364451415) (lf 69825364451415)) (lf 3506547)) (node (node (lf 6375596055) (lf 1035947769519194202) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 693629111553441800) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584161865) (lf 972885278631592004) (lf 7584161865) (lf 7584161865)) (lf 119856096428122))) (node (node (node (lf 188423) (lf 7822257251347178405932) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 1130514567077117972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980237) (lf 6493992581253686394892) (lf 13758980237) (lf 13758980237)) (lf 16779215084)) (node (node (lf 1140957193) (lf 98964503134260) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 1130512369127571492) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 82470351667222) (lf 52232641372183) (lf 52232641372183)) (lf 3211583)) (node (node (lf 5973155861) (lf 963880278936961096) (lf 5973155861) (lf 5973155861)) (node (lf 1564735) (lf 1130522267014070342) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 7969786163542802956324) (lf 6913040483) (lf 6913040483)) (lf 981870490002604060)) (node (node (lf 11208532131) (lf 1117019159881777254) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 6789140484234552836104) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 69826438324327) (lf 136348770959466))) (node (node (node (lf 109960827576452) (lf 7896161321232462676012) (lf 109960827576452) (lf 109960827576452)) (node (lf 95119232770189) (lf 1130507970141470742) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 7231952416195958210572) (lf 13893198023) (lf 13893198023)) (lf 3285391)) (node (node (lf 10403094675) (lf 7896161328929044070458) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 134701315325990) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 972859989864153110) (lf 66526426882133) (lf 66526426882133)) (lf 3195211)) (node (node (lf 102815008792731) (lf 9150566957436944203852) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592289) (lf 5460866824533992112136) (lf 4362592289) (lf 4362592289)) (node (lf 125909316706469) (lf 8191183122324250886182) (lf 125909316706469) (lf 125909316706469)) (lf 981886982677020730)) (node (node (lf 125905692565667) (lf 1130496974085505032) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 6789167505832317108232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 811059) (lf 7379472334386467536924)))) (node (node (node (node (lf 1335435) (lf 7379562406379015110684) (lf 1335435) (lf 1335435)) (node (lf 3825606695) (lf 137998104789004) (lf 3825606695) (lf 3825606695)) (node (lf 13490495625) (lf 882780300735184904) (lf 13490495625) (lf 13490495625)) (lf 2007269)) (node (node (lf 95118293049477) (lf 94566456623148) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1130514567479771162) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 6789140490831622602772) (lf 14698586323) (lf 14698586323)) (lf 3277083)) (node (node (lf 810733704834072708) (lf 918839884616663104) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107989974287270038) (lf 1130522265537675312) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1794139) (lf 828753594659684384) (lf 1794139) (lf 1794139)) (lf 3391845)) (node (node (lf 10537353356) (lf 116556689178708) (lf 10537353356) (lf 10537353356)) (node (lf 15235375299) (lf 666607518621007880) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243941) (lf 8191246182614638837816) (lf 62129454243941) (lf 62129454243941)) (lf 954875280248963148))) (node (node (node (lf 9463472261) (lf 1035913683316555804) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786848186376) (lf 1130488178797658132) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 8043708269824413548682) (lf 6789068428839538032652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66527500640313)) (node (node (lf 1695889) (lf 954862085505450036) (lf 1695889) (lf 1695889)) (node (lf 7583834161) (lf 138003205521440) (lf 7583834161) (lf 7583834161)) (node (lf 117112149942421) (lf 891794097059708948) (lf 117112149942421) (lf 117112149942421)) (lf 3457325)) (node (node (lf 5972877333) (lf 1035933475868033088) (lf 5972877333) (lf 5972877333)) (node (lf 136352328261812) (lf 138001460822078) (lf 136352328261812) (lf 136352328261812)) (node (lf 105785658223678075989245982) (lf 7305658340891777351716) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506553)) (node (node (lf 14966579355) (lf 119855224062042) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 738665108095631368) (lf 125907840344261) (lf 125907840344261)) (lf 1630363545429098538) (lf 1035953267949748324))) (node (node (node (lf 1237127) (lf 9150422824656682041388) (lf 1237127) (lf 1237127)) (node (lf 837765199679471754) (lf 137998642249748) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 6494001588452941152268) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523604031)) (node (node (lf 3288473609) (lf 7896071256936496496698) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 1130534359360454692) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 738672809240461334) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 5973155849) (lf 1026930673720262728) (lf 5973155849) (lf 5973155849)) (node (lf 11732696719620923834398) (lf 1130534361642156102) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15369789635) (lf 7305739405685070168100) (lf 15369789635) (lf 15369789635)) (lf 981879286095626284)) (node (node (lf 11476983971) (lf 136347898544240) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8191093033839028895752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040902862) (lf 136347495825419))) (node (node (node (lf 352267) (lf 8043744281021662281772) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1130514567211335702) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 6124994653782087483412) (lf 16040714439) (lf 16040714439)) (lf 3514795)) (node (node (lf 12013723795) (lf 8486484160886587736122) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 1130504672948715562) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901719) (lf 6125057707475405668378) (lf 8120901719) (lf 8120901719)) (lf 3490125)) (node (node (lf 120409073885339) (lf 1117004865827897420) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953567416) (lf 6124949611188743929864) (lf 12953567416) (lf 12953567416)) (node (lf 1099004218327990436) (lf 6789194546121779052586) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 102263910383674)) (node (node (lf 125905692565637) (lf 1130504670667014152) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 7305703361494888349704) (lf 40136939708425) (lf 40136939708425)) (lf 2056437) (lf 774704904928591900))))) (node (node (node (node (node (lf 548899) (lf 810733702350274588) (lf 548899) (lf 548899)) (node (lf 1026919682161262724) (lf 1130512367248523272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166948361) (lf 7453313342881852227592) (lf 48933166948361) (lf 48933166948361)) (lf 2023651)) (node (node (lf 1663115) (lf 9150566939844758159404) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 137998776467478) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758963857) (lf 7305604288900155785236) (lf 13758963857) (lf 13758963857)) (lf 3326221)) (node (node (lf 3557007381) (lf 9150611983537613340730) (lf 3557007381) (lf 3557007381)) (node (lf 12819308711) (lf 1130522265135022122) (lf 12819308711) (lf 12819308711)) (node (lf 14564384981) (lf 6789149501329412243482) (lf 14564384981) (lf 14564384981)) (lf 3473749)) (node (node (lf 8043618172539877081226) (lf 963886876946251860) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 630578721601978376) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 828755796904312874) (lf 61029942616103) (lf 61029942616103)) (lf 1035933476740448320))) (node (node (node (lf 7158066364012550996100) (lf 954848890023739420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 1130504670935449612) (lf 7046750217) (lf 7046750217)) (node (lf 50033081294923) (lf 8781541966586139164680) (lf 50033081294923) (lf 50033081294923)) (lf 8121147479)) (node (node (lf 7526974222789667537028) (lf 9150422829054728552500) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 137999715434528) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 7305658332095684329492) (lf 14430134419) (lf 14430134419)) (lf 3244321)) (node (node (lf 954862087519248516) (lf 954868682575216704) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362543157) (lf 1130507972423172152) (lf 4362543157) (lf 4362543157)) (node (lf 1558295504352788506) (lf 972878680487821344) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359083)) (node (node (lf 2214846487) (lf 1035945570495938646) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 6493929528659879837704) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274569) (lf 999900279326097464) (lf 7047274569) (lf 7047274569)) (lf 1026937272333533268))) (node (node (node (lf 11074117765) (lf 85770363600924) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1130494775867523092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 6125012663782550487052) (lf 1679437) (lf 1679437)) (lf 1121531563521802424)) (node (node (lf 1433735) (lf 1026919678603984948) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 1130494776941264932) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098995421161226388) (lf 7969687076654419230742) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3391797)) (node (node (lf 5972877321) (lf 105561572900928) (lf 5972877321) (lf 5972877321)) (node (lf 1414164371814629402) (lf 1103500669115629636) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967038111) (lf 6494019616045590200356) (lf 14967038111) (lf 14967038111)) (lf 9060614155)) (node (node (lf 4362346525) (lf 1117018059967430756) (lf 4362346525) (lf 4362346525)) (node (lf 125907840311429) (lf 891787497707929608) (lf 125907840311429) (lf 125907840311429)) (lf 130307430383788) (lf 126453166194790))) (node (node (node (lf 139273) (lf 7822320301741961707564) (lf 139273) (lf 139273)) (node (lf 26941055082509) (lf 1103472078725873686) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 747674510937079820) (lf 6375989319) (lf 6375989319)) (lf 991345)) (node (node (lf 11879456905) (lf 8043681238323460374586) (lf 11879456905) (lf 11879456905)) (node (lf 31339638464533) (lf 1130507971215212582) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 7969822184643240591382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227975)) (node (node (lf 50029725442067) (lf 1117002666804641864) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575599) (lf 1130534361910591562) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 6789194543922755797030) (lf 1876069) (lf 1876069)) (lf 98965375664180)) (node (node (lf 8338730055520019054755) (lf 1130485978969063432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 7010510420318724866056) (lf 127008023060679) (lf 127008023060679)) (lf 131407076245678) (lf 136347898544135)))) (node (node (node (node (lf 1204357) (lf 7527109337371195686940) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1130525561388253192) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 8781478916191355863048) (lf 13490512069) (lf 13490512069)) (lf 2056403)) (node (node (lf 42334217805837) (lf 1035922479812231212) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 1130494776270176282) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 882786895388737556) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 99516339626131) (lf 102263037968442) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577405095) (lf 1103483075587145776) (lf 16577405095) (lf 16577405095)) (node (lf 16711885015) (lf 8781397861293667696666) (lf 16711885015) (lf 16711885015)) (lf 3391835)) (node (node (lf 15944730714125) (lf 1035944469642133588) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 6124985639985762959368) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 828759095439196208) (lf 131407143297191) (lf 131407143297191)) (lf 105561572507655))) (node (node (node (lf 2483101701) (lf 8043744272225569259548) (lf 2483101701) (lf 2483101701)) (node (lf 3825508361) (lf 1130514566540247052) (lf 3825508361) (lf 3825508361)) (node (lf 58829979607107) (lf 999873891047030792) (lf 58829979607107) (lf 58829979607107)) (lf 16712130775)) (node (node (lf 385041) (lf 864790092957876276) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 134702522892320) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 792714905257377812) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 10671546515) (lf 981890279399964736) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 138001058168888) (lf 8120639541) (lf 8120639541)) (node (lf 1126020317460381850) (lf 107759119400992) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309935)) (node (node (lf 4228112411) (lf 1117010363788755030) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 7969669054559328321544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258185) (lf 891817186803892286) (lf 7047258185) (lf 7047258185)) (lf 1117010364392734806))) (node (node (node (lf 13221798021) (lf 810742499382820908) (lf 13221798021) (lf 13221798021)) (node (lf 96218878664867) (lf 1130504671472320532) (lf 96218878664867) (lf 96218878664867)) (node (lf 182524098150412) (lf 891789696731185164) (lf 182524098150412) (lf 182524098150412)) (lf 2056379)) (node (node (lf 1695919) (lf 1116991671688314932) (lf 1695919) (lf 1695919)) (node (lf 105564995944592) (lf 1103483074781839396) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 882787994900365334) (lf 48934106488855) (lf 48934106488855)) (lf 3522869)) (node (node (lf 5972959253) (lf 954873079682203720) (lf 5972959253) (lf 5972959253)) (node (lf 1126004372998078618) (lf 1130534361507938372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827033) (lf 7010555471708161441828) (lf 1827033) (lf 1827033)) (lf 900805696709787676)) (node (node (lf 2617548835) (lf 1117019159479009382) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 6125057697579801018376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129856929871) (lf 126452897923174))) (node (node (node (lf 900799099506311300) (lf 900814491930394668) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 1130500273559961622) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695943) (lf 6789194529629104635916) (lf 1695943) (lf 1695943)) (lf 3195139)) (node (node (lf 1812111379) (lf 8486421110491804434490) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1103500667102363686) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 882787997316579350) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408201)) (node (node (lf 85232590831888008332066826) (lf 954875279644983372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 1130534363252768862) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1603336999258325028) (lf 7305739406784581795878) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 954865384912748602)) (node (node (lf 6778429477) (lf 1103472077786349576) (lf 6778429477) (lf 6778429477)) (node (lf 8486430125394151096454) (lf 747672311913824264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974931) (lf 6641602571436743295004)))) (node (node (node (node (lf 1335431) (lf 837755300114546716) (lf 1335431) (lf 1335431)) (node (lf 3825524773) (lf 1130484879725854732) (lf 3825524773) (lf 3825524773)) (node (lf 13490512009) (lf 7305793433487435923464) (lf 13490512009) (lf 13490512009)) (lf 1728691)) (node (node (lf 81000834017453136398098442) (lf 1116987273641803820) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 1130507970409906202) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 1071938082556870676) (lf 6107586627) (lf 6107586627)) (lf 3277079)) (node (node (lf 117108525670533) (lf 7896107289032050409536) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819161239) (lf 1130512369932877872) (lf 12819161239) (lf 12819161239)) (node (lf 136903762026697) (lf 828752495148040224) (lf 136903762026697) (lf 136903762026697)) (lf 3318163)) (node (node (lf 86322065875085) (lf 1117009263874359380) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 7305577260705321746440) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 8191237175415384080440) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1026930675263766600))) (node (node (node (lf 4630618117) (lf 981870489130188828) (lf 4630618117) (lf 4630618117)) (node (lf 7046897713) (lf 1103464382010146836) (lf 7046897713) (lf 7046897713)) (node (lf 99740291233317385788735498) (lf 6051198665889813790732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023639)) (node (node (lf 1187975) (lf 954862084163272756) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 138001997414432) (lf 4362477613) (lf 4362477613)) (node (lf 1531270608053633044) (lf 828743702276407316) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244331)) (node (node (lf 2214780949) (lf 1026926275673751616) (lf 2214780949) (lf 2214780949)) (node (lf 12953526453) (lf 1130514569895690302) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418639) (lf 6272640672762163413028) (lf 69825364418639) (lf 69825364418639)) (lf 3252619)) (node (node (lf 6375858207) (lf 1117012562409242714) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 6051225685288554807304) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032777) (lf 972886378143219782) (lf 8121032777) (lf 8121032777)) (lf 1117012563684425818))) (node (node (node (lf 319495) (lf 7896044227642150830124) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 1103500665894404116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480325) (lf 7969732107153134878732) (lf 15906480325) (lf 15906480325)) (lf 8523800671)) (node (node (lf 2214731789) (lf 1116991672091082804) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 1130514568150859812) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 6125057705276382412822) (lf 119311441748119) (lf 119311441748119)) (lf 3277119)) (node (node (lf 3825475593) (lf 9150548940839411433544) (lf 3825475593) (lf 3825475593)) (node (lf 69823350956091) (lf 1130525565549002822) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 792723701350400036) (lf 7181475939) (lf 7181475939)) (lf 1035913685531148316)) (node (node (lf 11476967587) (lf 136347495825514) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7010501413119470108680) (lf 1630279) (lf 1630279)) (lf 69826438324303) (lf 8456585227))) (node (node (node (lf 1138699) (lf 954857686519414828) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 1103489670912180246) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 7305739392490930634764) (lf 14966972619) (lf 14966972619)) (lf 3293443)) (node (node (lf 12013707411) (lf 954865383100809274) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 137999850209318) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401685) (lf 891797393312579610) (lf 5973401685) (lf 5973401685)) (lf 3260747)) (node (node (lf 120407194837147) (lf 9150611993433217990732) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953509409) (lf 5682227753418909384712) (lf 35737953509409) (lf 35737953509409)) (node (lf 130307497435301) (lf 828753597881057318) (lf 130307497435301) (lf 130307497435301)) (lf 1026922978950807610)) (node (node (lf 125906229436579) (lf 1103478674856214536) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 7305676339897124077576) (lf 1646665) (lf 1646665)) (lf 679987) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597579) (lf 8043645193033766928412) (lf 1597579) (lf 1597579)) (node (lf 3288653833) (lf 1130493675819008012) (lf 3288653833) (lf 3288653833)) (node (lf 119310502109321) (lf 7453376393276635529224) (lf 119310502109321) (lf 119310502109321)) (lf 2007253)) (node (node (lf 112710479093893) (lf 1116987274044571692) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 1130525562596212762) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 738671709728833556) (lf 14295916739) (lf 14295916739)) (lf 3375389)) (node (node (lf 954848892909928580) (lf 9150503900445091135552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675349635222) (lf 1130525564072607792) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232909840411) (lf 91266444738592) (lf 52232909840411) (lf 52232909840411)) (lf 3424613)) (node (node (lf 86321998758028) (lf 1117009264277127252) (lf 86321998758028) (lf 86321998758028)) (node (lf 8338874188302428700867) (lf 5682272789415183171592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 891813888269008952) (lf 57731273498697) (lf 57731273498697)) (lf 963882479503720524))) (node (node (node (lf 10000343173) (lf 1035913684658733084) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 134700106776596) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 7305577262904345001996) (lf 927853687049044106) (lf 927853687049044106)) (lf 13872496543862660726840)) (node (node (lf 1302667) (lf 9150548929844295155764) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 138003608223776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307415701) (lf 8781559987581718446100) (lf 119311307415701) (lf 119311307415701)) (lf 3506477)) (node (node (lf 2214780937) (lf 105560633327680) (lf 2214780937) (lf 2214780937)) (node (lf 1531963) (lf 1130534361105285182) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 7453232293481722200100) (lf 14967070935) (lf 14967070935)) (lf 3187075)) (node (node (lf 12819095703) (lf 1117012562812010586) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 747672307484590088) (lf 125908377215173) (lf 125908377215173)) (lf 1630361895557480490) (lf 125353386180708))) (node (node (node (lf 1368199) (lf 837764097147093036) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1130534358286712852) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 6789149493632830849036) (lf 1695823) (lf 1695823)) (lf 69826438225983)) (node (node (lf 3288604689) (lf 8043645209526441345082) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 1130496976098770982) (lf 1466515) (lf 1466515)) (node (lf 135804250415255) (lf 6789149499130388987926) (lf 135804250415255) (lf 135804250415255)) (lf 3178821)) (node (node (lf 1269787) (lf 9150611991234194735176) (lf 1269787) (lf 1269787)) (node (lf 11732696719070832476190) (lf 1103500669518282826) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15369789603) (lf 828752498369429540) (lf 15369789603) (lf 15369789603)) (lf 1116987273641295879)) (node (node (lf 12013854883) (lf 1130480481410842632) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 738665112659066888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16040902830) (lf 136348770959472))) (node (node (node (lf 614411) (lf 8486466138791496826924) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 1103500666028621846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 6493929535256949604372) (lf 16040845519) (lf 16040845519)) (lf 3178765)) (node (node (lf 14161207443) (lf 981886980462428218) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296204436) (lf 1130507971483648042) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426865737) (lf 6493992588950267789338) (lf 66526426865737) (lf 66526426865737)) (lf 3539277)) (node (node (lf 6862900449933387776138) (lf 112158642667596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953567408) (lf 6272523563778688778248) (lf 12953567408) (lf 12953567408)) (node (lf 9003074083391570215076) (lf 7969786166841337839658) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116994971498381370)) (node (node (lf 125906229436549) (lf 1130507969201946632) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 792708308187611144) (lf 57730333745223) (lf 57730333745223)) (lf 2007267) (lf 774704905331245084))))))
set_option maxRecDepth 524288 in
private def p27605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18343028593042539662dc8a7c9cab01ec03e8a9084530ab43278e5500be02e40df8e59060e38cc1144e5980be29a45538137027e29144f8804500d5395e01e805f00d5392626a812c8d3b1cb434e4229845227e41178b10845308ac11489fc9c77193c05c8e169c63193c0ee825c9c5b13341838b31062e38c4544403b83a201f422c8455169e2d9c01d8389001119d601e806e899b133456e8e2d1c922be410c8a15007a3772266ce2d1c92133413b8047164a38ec0628e5715f2087c33a4e579c7606fc5448ac5060e05045984e5586de394e18383829c9f0ab418f4e3b958a38ec0638e531c9e2852729ce3b055a2be471684cd04ee394610f8b249c9f38b40238e4900d538ee71684cd04ee011c724864f06de0e0c71d8ddd142938b626686511c5a021405f8e51050938b62668e4b158a194471682851ca206fc544813f026e393a728c4cd1c962b14151864f06de0de4598814d02ae393e52f8a15009637aa726c7410d3538b651a84cd1c962b1406b8e2d054601e412f864f0c9a09bc12e8add004200940ee803515f21fe4551818d012219fc33686991c9a0dbc06681c3037e11145b78a8916ce03c428f816e9c9b2b742668e4b06f2085c5984e4b8ca2193c1418287010a0aa47224e49899a194432780b5017202ec1b782c301ca0a0c723c2871c8b075c12e4e438d3639063a0868a899b13345988ac51c8206fc0a08a889c831334562875d166205340ab8a5f142a00fc0358e198c9e386271fc64f0c9a38f604181829c5338a40c6808114691d76308860500ba017c18f44cd899a016c50a8e3b15891336327875d099a2c941bc836f110b02e416244cd9c6e2c34266826115ba098c51a8ac5110a285471dc3091c5f04fc5444885808e21f6070806a8ff306ec70a475d817638dc58684cd05462c941308add04c628d41848a89008e2b1409f867580d62852266c6750eba0cdc33a875d06f22c94266820315ba08541838af88ebb1334598875d04062b741188b728ebb2cc426686110bfa0be417d804b040a075457c821d044628546f58b248ceb19d4327875d06dd19d633a87f911091d7605d80c7055a0a8c57c8b25043e085450a8add008201aa33ac64d0eba38bc30786050172070c0df81bb16de2a2455180f10cea2d9c6f48b5d09de135443e4e398e8a1cca442c64d0c1e18140e181bf03762dbc5448aa30a3e2d9c6f48b5d09de13544424e378c9e082604282089c6b11542204de5810e37923fcc64d0c1e181405c80bf019a070c0df81bb16de2a8c56285350a3e38a45b38de9088213bc3fc8455033938ce01e806a8e531d0c3944e3182822b1237bc64f0c9a1bda104c2a904b1080e1018011041138be5628e2d8346193c32681a5034e2a8c5448e2b81061bde07d81868ceb2a8c5628e291c4a01ec326851f0ff605bc0ce819b0d3a01140548675088e1bdc218838908b22d3a714c1890316063452f8a351c4f01140524e258c9a119c2318e2396ba37a45b3486d80b601c2266c6510c1a17f4266886d142a016c4488071083e15e2436c86d099a194430686050bfa15ec2bc8645009e0c2419c8a890402008409c8a5f097e048a710c05f055a07541094e198176039c70bc38306dd2246328860d0bfa0104021857e90db1334328860d0bfa15ec2bc886d1122106c330886e9123013c7108b730c1a18142018b5d1ba61654183831716620514544486d8c1a17f4328857b0af2013c5b986051c2e21b46e785a7142a224411d8595060e2cc270bc7610c9a221c44b83bd0766385a266c6510c1a18142fe8b6d099a38642bd85790c862dcc027886d081638866e78a149c3f004c01282009c3b010c6e74e1b81c201ba709ce13113d3866328864d0c1a18142fe85790c860ef41d98897110e1d8470bc871088610ac5b34e138cc6226a266cb6d099a0c247094e158c9e193443fc083030d133670a8b6d0ca2183c30686050bfa2a242bc8b730b2a1334267cdd309d51336326887f099a133c5b78b5d038611ec2a6487f8b4a21fa70acb6d060e384e598863d16e53816307860507de0fc423d84e88777187c1dd84c08e7b381436841df83be078430c467d8cfa1cf2708c1690325383e39c86c78e861b1a706c62105a60bea705c6310c360cec3234e0983b2009a703c047040938163a286c48e1b124c25947058e761c1234fc70d0e8a1a7a701c61b0c8938063808dff8e8a1c326fec61b0c8537ee19d837c8d93193c1a7835105c2095a350c6a10e761b226fcc4950a4537de01080230ac9026e04d819c9beb18342ff86549be70a9c12b44f389e637c624884b09bdf003c01183cc9bdb0d3c1a9808503ae0aa412b4deb80b6039c0354de9810e11d41ca844486a7193c1a946978e5a1a5a0edc2d505f107660ec81db0c31139e31984e700c211d41f74de780c211d41f64de588ee11126f1c2f70239378607c84ac9bbf181c30984e88c9318b43244ddd80b601aa6edc0f3023d376632789148c97186c3254dd7854a1792276c4ed0c12139a6eaca090a3e283a21ec087071e10f26e9c46f00c2103c1c683ee9ba3016c237841707dd373e02d80e9083a01b221ec45108da10f26e6c46f082e0fb26e5c1ff03ee009a6e4c60f0c0219526e3c2ab04b11c763a1871c9b8b183c3008dc38b8a19526e0c42b0a4d36fe241848b01a136f624f84a1004d) (q (ReplayFast.packedGroup 6 0x2a54448c23b1541210e35c87170d0920e607182770589209e33189428c8b020407182771cb901c60388a8d107204143278f0313d2016c448804110fa01ac50b80bb01722084421881506de0d5c54b42e7951e089c5504071907204142fe861103d20bf432282e7152a0cf403889e904322a3c186813914c101c608285fd0c1e016c44888270986131c28b804300e1224602d819f1cee21f2322c5fd020a18440f482fd1072193c45188d1115219141ab8a97060e2a3c10d8aa09073041477f8f01067620e446788b7118a2a8241ccf0313d2041408388b7151a07bc773805b01ce066c0358891107122de78189e91e02041477f8ee3116d3c160ee82a704b922de45b8deb06fd3c0e0a58a8a916f04142fe860f009e011c263819f104e22dc0848804904f041c08588269e03041477f8a950656191654a85fd0c0a0cd432288ce9dff17f4308833705f53bb6541865f1dda2a2233bc6b900121c5c33b4efd8d961ac639886b09df729bc11c8a869df3003c01e8ef78342061277ac65f1dda2b12779c72d0d1d2af655e8a6502b2279a55ec147028627b2540ca81157a04fc5064ef1827e2a2a777c0b9018a3982776c37f1dd70a94774c4730bc519f633e87088307020c326864f030e060c010800f01ea080413b81a0883310645704ee795263b961168aa08e1f1d0c38748c58bfa183432885ad0af62312771ca3d151604dc1848a609dc31a440594edf952e1bdc53a4edd94c23a5c51c4edb94e61bdc54a47038e861c0a76cc2d105d50d1e16883469daf039c7304ed5888a2cda769c25d15fd3b4633589d89d9f199c4ec4ecd85a20ba2765cb3708ca2cfa764c661119d3b1e33489da8def06e437b4ec58106193432780f5032e0612761c13f02722902760ca910b722a72522c2b50452291410e823715ed291615a8229148a2b941108b2e9c3302e470c4ebd80823af26eacdd513d139260788e16944f11cc06841b580aa2c245818a27036a3922759c13f13e929165228eb3060e3ae44f98ebf84722bda75cc03f1d793a6e23384631d353ace184830714d62aa409b8a469d2f03d43fc4e27817202fc7134a179d2e3acc50b818b14353ace0c8818d14793a5e5208a8b031e2872522ceb31d7a00fc0208e9706120854522813714d13ad609b89e29d433aa45554e9f85ee0802746ce8d14c20694532466d856a19b2569c2490fe702cc72086b48cdb38b420c830900ae0a4474f80df1d6a3ae43f9807f01661a24336867f1d7e00a401e80410086392c71b8e8b042a287c569844901293a2e7508e8b14453afe75a8ebd80b63a623f9ceb51d6e1fcc20c4e9384422d923f9c2290c0a18342cd805b1c5a1934074806b001a004c01e80411c963a543f98e931d7711b42224eb98c9a183c302845f08d611a475b8b57038615342a784ea9d6f016c074841700e5386e234846508be016c7488e75145e105c01e8e1a9d6b1064759c21f0442284a758c13f14c13abe09f8a7c9d5b04fc53d4eab8c9a2c146f48b029d5304fc5364e9f88323a7c10f89ec9d4f19342208e91088e00ac0494ea583a6162c1064e939d262b5a751c215043e27c2750c26704c62b2274fc05b1d2e3a66074806a9d2f010410a8aa688330c2420c4e5f81661a24339c66d083f1a940e54419845219cc20f8a6b0832069c55446738c9e01dc03d807d151e2b7c0dd8e5e883f034c06e89f300b63a6220cc22914d601547168e9d052202cc34686730dce2aa402a8e9d027e04dc0a189f3148e2bc402d803f00e2106420f8ddd15d62ba405c80bd15ee0e1c74b858507c13a76326846508d23a6e5768de915d5385e02a80b31c2e04b274cc0dd01b227cc7198a209d2f193426584d50a9a2bca368c7450da13a562c3858b16b53a4e12f82611c6e2c12748c64d010e37a42208455145927362c289cc9d1f037c06e89ec9283250433089429d1b069c0d68a8a9d17098450f4e8995da162c5a846818e821a02743ce3514413a163268a8f153a162c6f48a9a9d0728b44468a309c7315b42fc8e390e35196632c89b89d03039472ec0470149224e20b806c911b11ec72e47f3911a224c2e687f29cff06940c680b3012639f6344873f0cfd39ee327890d0b9a242273cc05d00da39de01e803f033d38d62368e349ceb11942348b508cf71bb4059867b0d2539ce3398e718d1a02ca737c7370dcd39b602b805915d539ae0e6825c9cd32c5c733c58b07160f8271ac0810c9a38d2732c38b09aa0f8272ec64d1cb9397e70a82a90042097272ec4e30a99293e326846508d2225658c8de9162d223e2dc838b0a3e10da37bc0830ded1fce44788950baa227233ccde916ad08a61148e4b1c6e0c1c33c87f2944f03b407887f915211fce57e8aab062e0504536467984520c1c72582ad00be193c33c838306de0c5c05c81bb033a289c3f98a731562397409b806b007e293a3f9c2631cbe29945308377031a1fca72fc13b028229047308e5e944f289c50e814114310afe15f80b29cc701ac01f8041148919e618386789cc300fc0354b11810e1b0e23680d08cf32c445568317028229ba114c30704520ab471d86c3037e19e272fc14513d93976558813f13f9385e34a87370d1919e6023805f1c2e01ac33c89fd046e284a70bcaad14de050458846c3855a193c70b4679846a08e459742bf8d220afc33c86c29cb7) (ReplayFast.packedGroup 6 0x39d45ae846116cd3cf659d81c114e93cee34480b29e7338d459b4eb380c62c240e08eb314d93c6611c8b0a9df72cec0e08e25827e29d2428c37306862142593c30d164d2d2e798828f15fd0006796800095b319342318467166e2a1e6f48b3480032a1c0df800100cb019414d829d15cd019657c8299167d000679e8a87037e3ce406580bf0c9e019457c8ac5167e2dbc0008b0d04ba075c10c8adc8003082c551807b0346014c71280b30d161d0435a869b019a02e405f864d0686074c123825f1c5205b40b880010a3e2d9c22084471cfe2b3671a8a3480cb3cf454381bf1e72082c326806515e62cec54f8acd16120d0c56c846508d219e633c8b6295b32b3458481d304162a7c03d81a3019a02fc029864d01661a2c34687410e6e1ad4373824d0b722d8c6f4844516ae0e141c7858b1e322d2a566c0cb017e193c12e81d704322b62032cf3d150e06fc0d180530c9a11ac77d837f00ca3d2c03d80b30d1a1cdc3738f3b159a2aa45738aed15c2197c7a64acd8196087c10c8acc9e9b0dcc28f89329e97082c7a440659df6082c0328f49951e087c5494efb88d63cf410581a3019a02fc029864d1df61a145478f491caa2a4476080b30b7237a4222868d1d0a2a6c1c2838f0e6e2a643738f189e93082c788cef104322a3277dc0651df62aa410c8f109df711ac79e81a300a601ec059868d0e6e1b9c0328f3b0d1e1cb438a86890e7e19fc54381bf019602fc3278f4b0cbe3d2428f8b0504b23c0c12f8efb145d3d2e03d80cb017e193c57f82591e06097c77d8a289e93068c29d4f478cbe147c29d4f438c9a2bfc582865f0a3e26d279dc0cd019602fc029864d0c9e10942228025070a0e3c12e8b0115be3d04755406588d63cf40d1805300f602cc347872d0dae1a3439b86e70d121cfc33f8a87037e033405f864d1e7637a42208445088e0e141c78e351e863d140328a2d031a3a9a7a2c07b15d22884018818d0125019603d80530b160f7403283fd1cfe28aa7a1c05315522adc55a8f418b163c6279dc1a30c9a3c941ba8f3b166d0dd632f834306ea0d6a792c64d0c9e3c945594f3f8b7223fa79eca87037e3ce410580cb0c9a193c06d80dd01aa2a2c5598abf158a2ab450e8f031c6a2aac792cab9068616e428f88fe950f3c945438a6a9e77147c32cc5b90cb12a1e1138a869e7307040e18f378c2218141914f138c9a11942348f129e6b16e457f4f2f83862aca792cf25027e3cba799c25f048d3cbe1138ac29e5b033406585e29e43087c78ec2271645378e0258de29da7032c05f864f039a074c7694b398a9e2ce277dc02b031a0242520cb0d1de22b72462c5e71649082e1058efb1e4a03340658ef51e5a2904462846b0bc63892520c07d00f201fc51188cf9c6a2c12462cef51df63c7477d81bb0dee068c05f80530c9a193c7908145119e04fc5588ab31e5e290414a802b01ea02cc0c2868903121cfc33f809104be09944628aa69e4303547904f31852a0a2c5894f2f943a3b145204f2182be1a1406680cb01b6287471a8f21157123160ea88c51d3d3cb677d81bd1e2d3cae06680cb08c211945ab8b6f1e53163c2f34f278b722d8a792c13f15513a6e3268e9a9e470a745864f218b72178c5624f1f827e2ae278ec13f15553c6e09f8ac49e330ff41ee4f0f8b06084a77dc6f71df61bdc0de8a831e1e06ec53a820b14d63bd4536829514ca036c0d1805300fa02cc347872d0dae03340658f190bc62a2278cc1a30172032c32f835d06e20b32105c1bb0dee1844302820b06453c5e09f8abe9e2b11ac7124f13957237a455b4f1195563bc45534f0f8c9a118c2338a7d1bd229ea722c13f1565390600480b31c8219ba35cc7170d712b363278acd15f602147224f0d86fe0cf2785cf0b15453bc60eb8ef09e170d0c5864f09888a2c62783c1d705053c1614f8ade8ddb1b6c3764f038102193c13882589cfb39f40594f018d1602ca721c3430166390c0b64eff95f60d0c5894ef5810a1aaa778c64f010a09bc12d48cf8272233a55ec30706fd2a0655e8a809ddb19844e44ee7809607541004ee3868605b276ec0db01aa2ab4553864514393b5e1a182469d87193c0dd82a306dd3ac677980b29cbb3854718c0f503412316041864d0c9e003c02580471ded1f5e14f825c8d57193c782468580e21bdc041864d0c22181432788c506e2397406580cd034606ec0de83231c62019c75887d70d0a052c09f8a391dbe29b407a8295030a0d740c486d90e2e1aac0e5468580a61bdc041864d0c9e29945598abf155604e414a8a4106ba03d436c81850e2e062434886850166118c2338ea715713ac60dd81bd1d622acc77a8abe9d631bdc0dd81bd027e3bb476f4e5d947a01c2369c7430da528f670a80f50dee3b0c51c88cf82962992462c0710dee1844302864f118a0c7418f81bb055a0dba462c07100c61bdc04185fd0c9a184430686050ca2193c55e8a81116e233c0a5813f14723b744628a6e919f1bdc0318abd1502020c2fe864d0c22183430286510c9e2ab4532813914823a5c462cec501ea0c8c0c382a1017238c4162828503aa0bdc0258207024612fc2bc48b784722b0c09f8a8680e322dc5498a8b00e227a411a821f152a2a3c1868eb080e301c475c8a3c916f01c451e82e71147016c76b42e793d222dc173830d114522de7788a609147))) (q (q (ReplayFast.packedGroup 6 0x2c0c7948a6882db05b414a8297166a3ca459f416d9dea2bfc5818f291c5d00ee01d8a590382070c2e7820b00023bd472a81a3019a032c029864d01661a2c3a0869b0d6a092c6f48f2906ee109c0b6800301e2093472c8a88884f29641bb81c30a620d0c77d8ab286ef000477a83771555092e53d8b03166a03c4771403b94b207042198e23007602c67898ac48077000477a85cf14d20afc1058e55019a02e4029818d007611947488eae80770634058816702d2193c5398e29146a10b4213825f04ee23c41258add00761adc39b867094d33aac2328b0c886729640e081c300023bd47118433147338bc7ab443394b2070471181690312173c15f820b00023bd472a81a3017202fc029864d01661a2c3a0869b0d6a1bd478b8a531bd228e45628f2f157210bc2dc84330496111c047825f0156287251cc1690312070415f820b00023bd472a818b031a04fc51c8a190c8a29a2529c189156e062c0c68a53145a19147138e5b15a93c5e0008ef51d41296652c8f2b1e2e2a0a795ca590c9a147c7568de91d5e2ae2756c5cf164d388e00085cf019a032c7948b279d5a2ada52cc0010b9e29e477a888f041639540d180530c9a06fc5158343052a02cc52c868b0e821a6c35a8f2d02da000c123824d04be2c9c5ab8b6f1bd23c9a593c20b00023bd472a81a300a602cc347872d0dae173c15f80b90196147c539865f1e960d6a53cc0cd019619342f18f1516ae3cac45b4a598312000477a85cf111e06fc51582950686082c72a81a300a61934059868b0d1e1d0439686b50dae3cb453c8b5716de2afc6f4818b031a2d8c52c8a310b72389c12f824a94f328ac14a83430c9a147c539865f06b6071c55b8de91e4929ce3268e229457193459a8b3b1bd2147c59b488f9d56147c58445cf8416000477a8e550346014c7968b270b9e2a8c5488f4d052e02ca2e7ca2b1e5a000477a864d0c9e173c53c88ff111e070c57f8b3f1ea616e459b488f8c9a173c3278a7911fe240c4478f2d07ae082c3068605038a38b42ea859311f9173e2e7888f14562c9c796820b00023bd472a81a300a629e453980b31eb20f5c32686050c1e13bc0e28f511c5929ce4478a2b0416000477a8e5503461a2c3a0869b02de03c453a8a7314c929e64478a2b164e3cb410580011dea39540d1805314f202cc7aa8f5983863d5e57f8297167d3d560008ef504160714558ce2d052e3a8253cca2b14f214c40e18efb1e5d29e64478001041607141838ab1027e223c5938001019a032c06280bf0c9a2a0c28f8a7d088a2cc41c78a78911f28ac5938f2d0416000477a8e550346014c09481bf1e7a2bfc59f829701661a2c3a086f51ea6223c59b4f538416000477a8e55164e068c0298a2b1e5a2cfc57f82970166033406580c5017e19342228b31071e2cca2e7c1650b9d3d4614b8a6d161213544d085d91349173e2e781bf00020c1c462cab1027e23122e7c18914562c9c79682bf0416000477a8e550346014c57f8b3f15660a5c0c5818d01662944514868b0c8a389c3a08ad104be19bc35a85ce9e9f197c1af4f4d964e3cb4000820b019a032c06280bf0c9a3d1c2228b31071e2a62799c65f0a753b56223844094d329b450c8a691c4e396e0e88f329457082c0008ef51caa2c9c0d180531e5a38bc059868f0e5a1c545158f471cb62c345828ed51555396e7968a2b1e8e082c0008ef51caa2c9c0d180531c5e02cc34587410d6a0d0c72d824704be3d3272dcf2d00020f5c06580c5039a396a7a6cf2d14563d1c1a1820b00023bd472a8b270346014c71780b30d1e1cb436b82bf0172032c162837106b13d2e1b882c49e8f000477a820b1e471a14787cec115453c265178a350a3e10de2dc84369dab0ddc759cf4716110dde0008ef506ed3aa6326865f0a3e20da717c2951e4528ae5938f2d0416000477a8e550346033406580c5017e014c3268441088a114471a844714562c34580829d166202ca515cb270416000477a8e550346032c0628053052a02cc5988a99145600ac73f8ab496631a3439b86e7070a009402983fd1e1e0f72593cf2d08d2119c5b781c11c5e2b12591c307037e2ac6558814514c92b0e7978abe94e70c1c462c15714e50afe15f88c5162606fc556813f14dd231615f80cd0196231452785e3164920360c6880c918b000477a82bf15f6082c5498343019a032c326864f118a2c5c6f48b191e522c944a1c5b90cb6243a217c295068600140038173085e0932462c20b00023bd472a82bf15f60a540d1805301661a3439b86e7019a02fc3268b23080623141ee838507163c22462c0cd0196160c2c288c4857f0afc11c8ac2916f37a45b145d38cca26e22e7c0011dea2bfc1058e55019a02fc029864d005e07440048249070a16e476a42bf8002033406585e304520afc2e78373167e17a459e45cf8002033406585e304520dfc15f8ef51696174c2e78001046a2cc41868e2e8b9f082c0008ef51caa068c02985cf01661a3c39686d7046a0d741ac85cd00e20d0c57e830d116d174e0008235164d173e2e785d312850afe00080cd0196178c114837f1dea193c15f82b7128e238c49f8241161a2bfc32f8eb286ef070475442bf80023bd406680cb0bc608a45a5837f0416068c02983771caa193c15f894711c624fc2eb8f0b167d0dde1bb837300022c9e5938e249ceb) (ReplayFast.packedGroup 6 0x3d14554488f8bd60dd2361caa902ae2b92057c0870c9a02ba2edcb230c0a19341ba8de90c1a166c04b864f06861b0c32f85da8e5f1cbc05946c3966217ae3268087000202be23680eb118a111204bc097015e3bd457f83171d4102be04b80af0bd60aa414f8ae7043e2c4a2f5c0af06ea021c326864f1e2d0eb62e685d11cf605a441e41b59c5a2cfa057c0970c9a0dd46f48b231e2a06c403d8053161a2b7c57f829b036a1b0c73980ae836b025c57f82a31c8902be34a81b5044629b41848afc812f0dd40438b231e2a06c403d80530c9a19442f580cf051211042228447004a004c1c2838f012e3bd4150888f16022bec01883fd01ba02bc05980890d120a0c39f867f0dbe02541d68e8b0ace081204bc375010e19342f580cf088a0094144864f154e0a7c12d80971cb738d472d409784be2c8c302864d06ea37a4306859b1e2a06c43278b310cbe38d404b85db921e24342e58912812f01ec02980b30d121cfc33f80870c9a11042238169012e3a9c5108a250b16176a598ce5115f12a9e5918b0d154e035405745eb86ea021c5918f15036201ec029864d0d8617ac02f8ef5111e38bc059843d08da2c0459884448d87021c000864f01a60354057825d002e1b0a2f5cb2306aa01943268375010e3c540d8807b00a6193c05986890e7e19fc2f58aa71e2f09740128eba965300ac04a4aa78cbe2c8c78a807b03620d54032805301661a2439f867f0c0a19341ba8de90c1a166c043864f111e2b7c2c5890d02d202bc236802b1daa024a2f5c08700f619343278b0d04b2097412f802503ae110c56e844708aa00bc04a8a3486eb147c1ba85eb166e0ab41518ab48bd72c8c28f8b670bd62c141ba82891e2a06c403d80530f02019c05947818cbe0d0c0d8872f8d1e1a4639686d706bd17ae5918f1500f606c41ba828900a6147c14f8b1901ba03043558aed16ce0aa459b865f0bb6161c5b245db81661a4438b872f0bd6176a1bacb230a3e2d9c78a81b100f600040298f17160a0a5c7928781166e3ce4059868f0e5a1b5c59483748f032c1432783430cbe1e0c3c080d101d62a9a792cb230a3e2d9c78b8b05052e3c540d8807b00a63c940598f3981b62ae2792cb230a3e3c5c58280010c9e3ce47928b369e731a3c39686d716ce0a5c0d883430cbe0d6c1b88f2b16320dcc55c4f2b817a0b32793c58516c93c6e5b3860d0c0a193c78d4f178a3e3c5a78dc59b1d1224321bac0010c9e2bb41ba8b371e360dba1bac29703620dd455c4f178c9e021478b4f2586de3c6c5768b29862e0c1c35b814516513c6e111821f16520de458c4f178d56097457681d704322b5a23cc4790bc52c8e5918ee9054a0abc58f8efb843e2bca771c23916792c8e77482af054a0a2406780c10a3e06c403d864d164637a42208e3508a211141c28e5b0bba160c7568edd95d63abe10f8b169d5b014c2338e731cb1396e06e80d51449396602986e707ba0ff4574821f1629391657d8e29843e2b7a591c2af054a2ad658c821f15d919de327808504ba005c33b4aa796322c141aa86510c9e039455c837f14f728bc1418a7984c6214233bc6510c9e021412c825d01a2075c33b4a5987b623c62658134919f39f404848c58032034233bc0e5050d173e327808505560974012864d08f21112105c4730c1a181404286ab055600ee2cb85e68003032c066820b007603540008a1b1c6a178c7a344278c1e18141eb84ef0c9a2bfc5368b09161a135432f89a486ef38d451842bf967628a428f8f38815f2c24511851f119d000601d80db00022c8c01d80db01aa287471a8ab900023bd45558f2d158a16e4326864f156602bc1a1838911fe2ad4214845911e102be01d80db01aa287471a8ab900023bd45558f2d158a16e406e8aad015e082c72a86110c0a2acc7928343157e070453280f1057e3b74553819b03aa09dc0238e9f06390afe029802f03a219dc126403b8002082c06680cb0c9a173c01d8a9b1bd23ca47a3416d868605ca01dc03b0b9e082c0008ef51caa068c06680cb00a6193432788c5038607040b68a59057e109c6f4837714f21a6c3a0868b14f602ca53cc16f02e203c41a18a74857f296446281c1038600ec2e780cd0c9a193c53c82bf14a637a453dc4331d960d0c48188ff0bae3c6a529cab71cea063474842bf94f2296406580cd0002173c46281c302da070401d82bf04163bd472a81a30172014c32680b30d161d0434d86b50dea29ec5298de91c4e03c40b983431c89389e53a8a7d156310bc21b4a53966a0d0c5294a7986ee231252cc0cb019a00044628f29084d23162e780011dea03340658f2d118a05b40df8ab0918b3cb400082bf0b9e29e401d820b1dea39540d180530166296418381bf11892966347872d0e2a1a2c3a086f50d6a1a6c72a81a30c9a389c0b8816f000a29641a18b35167e37a421b8b3694b31a3c396871514b1389e0d180b9017e19340c48a5914f6389c59a8ab31bd2062c0c68b3714a228a42dc8045086a111c0534e278c9a193c1a18a53120623fc6f48e238cbe3c9a53dcac5167e38a41a1825f02e6000c1234a5995fe2c247998b0c8d271a4c05949438686193c4a146b79506147c53e40b196de147c539403b8b9e000406680cb0c9a29640e181c102da00ec2138de91e5210cc09f80b088672a242328a7c884f0704756424b9dea)) (q (ReplayFast.packedGroup 6 0x15342658b071e4e0f7a583c4010a9e2d82574c471012d2076574881d16ce0abc774481d805e0a5403d81af00a602cc34687370dce1a2c3a086b50d36025c000864d085e2c1c06782af103a1532574cae9156a00bc14a807b035e014c059868d0e6e1b9c34587410d6a1a6c04b80010c9a10bc238854d09960f6c20184010a9e2daa574cae905422c1c7748b66960f00bc14a807b035e014c059868d0e6e1b9c34587410d6a1a6c04b842f03992ba61eb80970c1a18145748b6708fe2c06152803a95d300bc14a807b035e014c059868d0e6e1b9c34587410d6a1a6c04b80010c9a10bc23881cd0a9a0a9440ec4cb1cb60f6a2e7c40116d9073600080530c9a11c42a684cb07b60f8420085830bce3962017c1af012e01ec326864f005e021c6f48477088a00940e684330d56173c12e829f1dba11a45984433810e193423b8445071e1104212835502be3aac580846907fa2c3471a8479090a288c0ce82a515560dfc0c68afb06e620720e6c64d000211dc2a684cb010e11141c78385004a37a41aa80530c9e073435585cf04ba019414f80b30d1a1cdc3738b311dba014c1ed83e107fa162c57441cd8c9a11dc0438445070a10940298eab039a1b9c39b868d01660a2423c8e2e805f025c00085eb1ca200bc73a8465111a3c7c219402f9ca20a740d7809700f60004029864d01661a3439b86e7005e3bd4582890d1606223423d8a6d0a9a13640a38b06921b3bd41c58471039b0004029864d0a9a132c1ed8401121900be728829d035e025c756802f039a025c7578af180021934575888d08f629ac2a684d9028e2bc2757c355000218443028eaf1dab22341914e87963a051c53741cd853a06bc55a807b00a602cc34687370dce0004326838b039a2b8415f80cf0a9a132c1ed8401145b153c57842bf810a193c12e81d704562b1a0e6c38b00a602cc34687370dce00043268e86805f021403d80530166025c000864f053e3bc42ed825904ba097c00b81cd057e287c0178b50943f11ec1adc0eb01a100be34587410cde1a2439f867f00f6014c56a8a2d005e0d6a15fc07b00a602cc34587410cde1a2439f867f143e00bc10c8aed14420e2c15f4a1f8d161d0433786890e7e19fc03d805315ae287c1c5802b057f0afc0484ead853a01ec0d7805301661a3439b86e7000219345828adf1d5a2c0c446847b1ce739cc5364ead8002014c326838b1d0f162c1f084cb08e21532728c0970bd62c3404286ab15f229047284e738a9a03c42658e169cb7100472cc54f16d9290658680850d562be410c8a408bd711fc2f58e45855e178a2f5c64d000211fc2a68429164617ac594888d09b219dc59fcb07028e29b2594c48704162c0a243c3d708c2121a591c28f05322b822f5c001085206bc03d805301661a3439b86e70bd63b74326847f0a9a132c0d7807b111a19dc7248a6c8cef0aac33b45eb8c9a000423f854d0996014c2f5838b07c20f6c2c184010bce0aac486c54f160d17ae1eb848784162c12214c47f049b0a942f140979646025c126842906ee2cec1bac3750bd50dde1bb807b035e121a1bbc0d506ed121e5b782970c9a37a45ab8469010e014c05986890e7e19fc2438b1f1c6a11b43488a30890f19346f48b6f16ae11a414b805301661a3439b86ad090e243257bc2a1015d24365b7829716ae014c7528af28853025c1268b09010e1aac579842900020a7c057424d812e093406d8abe91db2bcc5b7860d0c0a193c5ab859b111f162c48445db853e3c0a126c09716c6093459d85db0bd72bcc1838b2b02ae2afa2edc09706eb10a4000864f05460dbc1bc822316550936591809716de093477a894316110936591809716de119403d81af00a60a74059868b0e821ad45798375161216e41a181d304990dd604b8af316462dbc232807b035e014c14e80b306ea10a610f8b1e86eb021434587410cde1a2439f867f012e01ec029864f053e3c0c12c825d1462097c0e6802b06b72ca40488429057f059c0044097964600041ba80970bb60d6c2f580d5057e0ab405782288bd7025c59183750bb60d6c0da8297010e3c540d8807b00a6193405986890e7e19fc2f582291626243415f469184c6223a2f5c3750bb6121e15085ea86b706c403d834306b60a8472d835b05420a5478a805301662bdc347865f0d210d6e033829500be08fc3268de9010e3c5400080530ca2193c059868f0e5a1b5c2f58af70cbe0d6c71a843d08da0a0c22080d11226217c24382bb162a23b41fe8b1695ef3c5414a805301661a2439f867f164a021c3268acd121b098c236888f9daa2ca22edc09706ea2c8c2ed888f121a035415f82a31cb524365918375012e176c44781b5010e19340678445071e0e141448de91e2a06c403d805301661a3439b86e7121a0a8c76e8ead0b162b8420c823515c9243659181b500a628ac5738f411665223e043864d019e11141c78385051218146f4860d0b363c540d8807b00a6193c1a1888f016603547488acd0cbe24342c58e86911f0a240d8868f0e5a1b5c7a7888e954f2bac462c58515ed223e347872d0dae1a3439b86e71e2a014c5ae8b4f06be0ff429a83da8bb70dd400085db015e396a2edc0971646176c0da82970c9a0dd46f480871e2a06c403d805301661a24346873f0e6e19fc4478edd1c6a10f42368441088a111c1c28e590b16) (ReplayFast.packedGroup 6 0x19341068f1516de11a423288b71459083622f824c812f083423881af00f6014c000842900ca02cc34687370dce025c4298290812f1934000854d0996014c72d854f0b9e025a106c02f00021934327820d049a10bc5798af90cbe03ac48187b90f7603441a18f04885f06bc03d8053041a093403280b30d1e1cb438a802f0c9a193c46283d71bd210bc539834311fe388c4814a7380c200045398b0901d62ad2539c1af005e3cca4d9c18d1d5110be0d7807b00a602cc34587410dea1ad434d802f0c9a193c5208a7301d60d0c0e9842f08621dd40b88247088e023c0c4825f015628d2462c02f0c9a1834302859b145a2ce42c583df936226d42e689b2841b11cc032820d08de0f7a106c02f0c9a183430283d70b3608345798af90d5b197c46289b4841b06bc03d805301661a3439b86ad019e030c017864d0c9e2ce42c588fd136a0d0c32f8b091cd6083259cc02f0c9a193c5b78a4115d70d0c574c65d12052b563a086f4956b021414f80d09503021c2204a2d8c9a18343028b5716ba166c32f89b51372172c4de490b81c6034232cc65915fd14f632f853c87bf00bc326864f16ae2bac5ae865f12060d0c5818ef104322b52069caf90b122dca04bc3d707b60f7c1c2838b16923a245b3403b9452176c57f402f8002193c04b802f0076034c06d80dd01aa2acc5568a1d05460dbc040837908e2242a01dc03b012e0004148c0630a9e0a444468a8085232adc0ac8b5482c706d415880010c9e0dbc031854f07060c24540403b812e00bc0b1803b04522ce40ac8ab28077058c574802f012e01ec029803b036a11a442982910dce1cdc34680b3034a2ab410f8aa88077025c574802f0076100459c87f58562178a01dcae907ae058c01d8a2d08c21934017815f0ca20eb406082b105562c4c59b8aff1c6a11045148283033a2acc242818d04c61fd21d6c3d7075900ee3068605051200ea516c3d7012e2ba4017860d0c0a28b42008b39056200ea516c16307ae025c326800115d21534265807b00a628b4059868d0e6e1b9c1ed838507162d2455a4a2d805e06941d682b115650eb630686050075058e1eb864d012e0004574854d005e01ec02986050c1e058c57b8e59036a39d43718297169e02cc51683ad166d2d3e0af81a51d1a0c5c5594a2d87160a8402f84cb0002014c34687370dce0f842c18213003a1dee075881a8dc73bd4326854d0c0a183c57f83ad8a9e0c5c275416387ae2ba4017809700f600040298167036a11a451688530dce1cdc34680b3034a058c55c8ab3054602ba0b1c02f07ae2ba40b381b508d201ec0008a2d00a6025c42986e70e6e1a34059816302d60694371873f0cfe057c32784250ef60eb4044802b012610ac0ce881490a711a41eb864d00021534265805310a60e141c58b491d122c1c1ef4b498c9a2c060438444945b193c1448297053601941b78adf06f20214075890b8eba0342429c4690c9a00042a684cb00a60f6c1f084010b1628b240ec64f1cf6242a148c29105362b82017c097000218443028355005e034c06d80dd01aa2ab450e8081103a11c440d8ed5156d207601780db01aa287404080dd155a0eb41a180d300022ba440d8e350ef5206e02f82a101a11dee1eb860d0c0a193c0b3859b15722b1455485b9111d0eb655585db1439059e3068605160100be04b80010c9a1944327802f047e0d0c3bd84251bd211dc0b3881d075a2bdc58b8e911c8a3ab4044826314e6175c141885e875b021c326809708ee11146f48001003208fc0af86510c9e0eb45b08b171d2202241318283156e06740c687f0875b193423b8de9084a057c30686050c9e29cc2cd8e910112294c0ce8817075a206a40ec167012e1dec017834308d2207415d880d855e11e215dc0870c9a11dc222838f003200042208343047e0d54328864f16c238d42a7848505060dfc4068acd11d6214c15d88d8959b10041fe8b48901b057c0ce864f162a289455683fd10192076043864d012e11dc222838f0882057c3278b4f08aa2b341fe8485158a067440641678c9a025c000877b08ee15342658087088a0e3c1c28441088e37a40178295035e01ec02980b30d121a3439f87370cfe1b9c40e8b430062059c5788af7162e3a44131809482cf1dec043864d012e11dc222838f1bd200041c2854d099600bc14a807b035e014c05986890e7e1a3439b86e7103a2d0c018868b0e8219bc33f81d30012059c753481d80a60f6c20083fd0a9e2d223bdc0970002193440e845f0a9a2d6c3bd8b51111a13645b58a7c9dbb0abc794477b812e00bc40e8b5b08be0d0c232842d0ef6391472d4eaf89b22a023bdc64f0efa1dec000845f06aa18443028eaf16c23b5473a4eaf86aa000430886051daa3ab61aa864f162e2adc1bf8e2f86e623825b0c60d0c0a0a942f38a1f0b2d2d6e230854f157205645b0481d805e025c000864d103a2d6c4a18b51111a11ec53e854d09b22dae0a38b6096b7207404b8b6b1cb638bc1578f291cb22c5c11c8b5a9cb719340008b6b0a9a2d7472884d9028e2db272cc2a10bc538be326809700022dac2a684cb005e0a545788e491ca23c841528e2e9ca32d744468a889c9306bc03d8e489c5f2dac1aa80010c2218142f18ed516b92dae23d847f16b92076017829500f606bc02980b30d1a1cdc37380970002193440e894315d2)))) (q (q (ReplayFast.packedGroup 6 0x19341bb81b50d862cdc0438e3508da1a445144377857e092c1ad807b00a605b404b820b1dea2d2c059868d0e6e1b9c34587410dea1ad434d802f00021934327834311fe240c3ba817302e2001400180ef0312091c12f826304c2109c29e84290baa0ddc1f084cb0a9914f652f8a3515ba012c35644278c9e193401783430eea240c03d80bd08e211b41bb8f090cbe029452f804b15b90afe125835b00f6014c0b6809704163bd45a580b30d1e1cb438a802f000219345868aff084e0afc2ec853d0a9a1ee432f8b0b0bd226f229ecb0d005e132c45b853d0f71109e11a8afc857f0afc1058ef504960d6c0b68097169600bc0008ef500f619341868e73084d0afe1058ef515fe092c586835b00f6014c0b68097169602cc347872d0e2a1a2c3a086f5005e11c4799837684970d6c03d805302da025c1058ef5169602cc34587410d6a1a6c1258ee3055e017c017807b0002193432783430eea05cc001824704c611cc06880e5047228ca125cef51e31082e0b686e3057e082c017865915f22bc41258af2857f082c0b683d7057e1ed41a186e28f6b1814306859b012e00bc326864f11fe240c47e85d516611ab607280a4857f05b4371802f0416181430683d70b360d6c03d805300ca02cc34687370dce05b4326865915f22b7c15f88530d5a2bca15fc0cf057d196610f816c84170d6c0b680970cb23cc410546e3843e2b9a32cc47302da025c32c8e2886b706bc0d28ab2841700bc03d80530c9a193c059868b0e821a6c35a821f15ce0d0c3ba817302e2000c0c4824704be098c1308a211d022b1a0b6c09702da08a478e8ae082db025c017807b00a62c4c0d7820b164a0a74059868b0e821a6c35a86f502da2c5c3b9835b1dea2ac457d435b88de2c4c592802f0dc62c7c125c65f0c9a26e43068605137a172c2ca89b482db025c58981af00f6014c1058b25053a02cc34687370dce1a2c3a086f5005e0d6c77a8afb049605b420083770a9e2c721adcb2506b611c4429420b88e6391404b8473162606bc017807b0002014c326864f164602cc34587410d36082c58b86770dc63bfc5748b1e8417025c58981af005e01ec1eb820b15f63bfc125817302e210041fe80ed01de062458e8b151496013425f811e8ee7193444a4419846a087c20c8ae48dc70004326854d09c613647434659800219da1adc3d70c0a18342cd864d16262b845928b1f049b197c2c589b4849701ec02980971e6202cc34687370dce1a2c3a0869b047e00bc000864d0c9e3bfc3b9817301da001407883db11e229ba0b6cb1308522c9204bc02f0002193404b805f1dea0a840b6845f049a092c2f1835b036a03ac06887bb0bae1ed21adcf15005e0004326864f0f720d0c2178775143d093622f82a107ae02bc1268e7482db025c32c809705423bd402f802f02be0004326816d06b60c5c37185e31c5a3a8407580af01a202043da819d0b721d5455c818d145d1b8e2378b2686b705b404b82a11dea017c01780010bb2178c47388c506b61b8a473c1b501d602bc47380d086b71934327835a8dc719345868aff0cbe03ac3dd80d08bb311c423981cd06ea176421487b88bb311bc59a44298c9a193c1a1865f12050dd6239846f16b907362378b0282db025c017807b000219341eb816d06aa0c5c2ec824d1c5a10a407881cd06ea153437184cb052e385a2ecc16d012e0c5c01784731c5a10a40e6847106e907361eb86050c1e14c427781cc885305b404b800105420c5c77a802f00f6014c53680af052e29f405986c315aa1a2a0e6c07b0c9a03c426a89a1134a176470b416d812e0a8477a802f00f600040298a2d049a28e4059868b0d1a1d0439b86f50dce2904486816d06ee2bdc2148b0707161b0c0e6490d80f6014c04b8ef5054228b41268a390166017c01780010c9a193c486835b86861dd41ad4a2d812e3bd403d8053145a11cc51c80b314a611c459d4a538d161d0437a8473012e3bd42388376945b025c1508ef5005e01ec000805308e628e4059868b0e821bd45168a4195fe06d405786c3166d28b603d8053016600bc326864f15d62436347872d0e2a00bc7998a4091cf0f7c59b48c585423bd402f802f0002193432787b90a9a396c57b88b7068623fc3ba85b9143e2d4245bcb0309c6136459f47b98c9a193c5ab8b0916de37a41a18f3f16c505b634687370dce1a2c3a086f50d36025c77a802f00f60004029864d06ee15342658af707b610a4002816c86ef00bc03d8b6f16120ddc5b186c3871610da32cc1af169d10a634687370dce3bd44868b04841b06bc0d88b3a812f025c32782a300020dbc1bc86c30002025c151864f06de0de41138223165d025e017864d012e083422f824d1d960a44543420d812e00bc000820d16762acc238824d05222cd44468e24841b025c075802f000219340d8820d049a06d41488b3500c237a459b83df01a20a7c32c43df8c9a021479a87b4852306d4573864d0c1a18141eb858b0b360f7a106c09715ce01ec029846d08de11cc59b8b3500ca06d41c5858b01661a3439b86e707ba100c59e4097805e00043088605012e083421482910b9f3b54217c64d08be00bc0af8e75010e110471a843d0a9e12140ce8b4314a62d5420388248523193422f8001005e057c32783d708d239d40438441015e10f42a78485053e2b3478588e6841b) (q (ReplayFast.packedGroup 6 0x23b2125c6050c1a166c28f85d901a6019c2dc81b481a7193432783430852034c47e42298002193430686050c9e27cc4ff8a09142a0d0c2dc88ff1baa22342cd888f140d06de586860d0c0a2c0c2cd835b1e85058e5828eeb161a119456f8057000227d40738a9100ba00b472a8aab02c606dc05980d71c66288a0e6c03d01ce017403741b7961a119456f80570c9a1a3439b86e7036e22342a68b0309960e2c1ad83e0836f1a3c3968715161a11947598afe82c72c343068605039a11c4237835b1612166c7a14075808601d2077c03d10f900b6016829505262b9a016c2bf15fd001e23f81668003058c0168001062e0c1c0038a95028a298206ecec306f20c7a000c163036e00b400380010c22181432782a306de0de418f81290dee224476d402d800e00b412540af88be118476e8b34805b02bc003802d0452017c77a8173101a03740d483df0dee2a2a06ec64d1bd2021c00380010c9e03741ba8a9a81bb193404380010c9e03bc06e8375830e008c75d40dd800e0004029864d1526298472a8aa301ba11a4059868d0e6e1b9c2368b49070a0e3c54c83fd07b6132c26a854d153d03be003800100a61bdc5498e551546037423480b30d1a1cdc373846d1692008c1c2838f15320ff452c402d805a08a477a80ef06e90eb620c8a8882c7000451e402d800e0004326864f08e600b4114805f055e3b7454d80831c7e061c06880f502c508a60578377036f001c7a4402d88e60004326864f0452020c71f8187002a03d401682af01a2058e07281a0805b11cc11486f707be02bc0b1864d0c9e020c000818701ea0eb4155802d036d0f7e0d981a914c9058e06d80dd155900b61c5846100fe2c8c326864f010600040c380f50dee014c059868b0e8219bc0b1802d14d604e4523402d8c9a193c0418001030e03d4076805303a60024016821f149508a605780071526001c11c8aa082e73cc45a58afa815f001c000864d0c9e02bc54b8edf010608a2057ceeb000202bc1ef8ef5054205cc21943df815e001c000864d0c9e109c21780871bd2111454d8023030d03be326864f010600040c380f50dee0f7c0db864d0c9e020c000818701ea1bdc00386850b7203ba1efc64d0c9e020c000818701ea1bdc1ef44279dd6019405780070002014c326864f084e1534265842f084a021c222802500460e1470a8aa3151e3a1423483e10dd61c5c35787d7000e014c7528a90885f00047758a3d085d109e3028eeb0c1a0f5c2cd8065015e001c00080530c9a025c2138425010e11140118385071e385454c8aa3153e3a141fe84690cbe0f743e886e70e6e1a3405980d51c6a286a213c6051dd602bc30884270c0a18341eb859b000e00045518a8f153e0dd4075865f0b16021414f87cf01a1109e37b832282e71934327817286eb001c79140af800e1a1400080cf084e3bd421a8375039a16e4057846f16a110d606780c91dd63bd4219864d0c9e030c00081870042084c306860507ae164a219c0070d0a000455180af1d81109e0678001015e3bac06780c300021934327842f0dee061c01080f504ba109a217c0070d0a2a8c5478f111d81109e003868501de0f7c2dc81b6883316e453643df951204e452f41b7836e29f21bbc6f71e6d0d6e586858b15bd03be0778a6c857f0a6456f424b9dbe2a5c326864f01060004114c18701ea04e45284173810638fc0c3801501ea05cc06841b7827229520b9c0e30341058e37b8a6d0c9a193c0418001030e03d4077c1391491025e0d981b715061bdc54f406795ce06d4326860d0c0a166c59a802f8b1626c2003c067012e001c01780ef1c5a08a40b6821f1d3903be0178007012e000432785c905620dbc23c8e5306aa058c077821f1d362bca077cb1908c62c7a017c007012e00bc326864f01de05cc0b6824b068623fc48185d706fe2b1415dc37311bd092e00381731e2a193476581b5167637a4234842e82e7001c0b982af08be178a0b9c00708be0004031864d049605cc56c8b3b166a15342718eae82e7092c0b980ef012e00bc000864d0c221814327834305760dfc46f832306e6223455b42bb85763bec0b942bb800e05cc10f8e9a849705cc077800708be00bc0af864d08c2119c1258b3b166e2acc0438e35087a11042a78485033a28a4566818d1049092e003846708c2025c017834304960aec5ad424b847e1934328864f16c638d41418a3104c621620b9c00708be391404b8b1301de001c00086110c0a05cc58b877308c63b5458f4173800e025c230846716320aec58f40ef800e025c00086110c0a03bc78a816d02e611a42328a69010a1aac2e7820b8c9a19e20b9cb0d010a1aac10f8af882db293c59240ef800e025c00080ef15fe05b4755842508c617ac584416d88ce121c2198b0881df117c33b4007812e05b400380ef04521062077c007012e000432782b106de394c0b686591d7d001e0b68097005e01ec00080530c9a0d6c1058ef5169602cc34587410d361ad437a824b057e0ddc07781b5166a37a459b83df0b7210dc21a8005000e111c0b782490312097c1318a2901ca02aa077c5d916960d6c03d864d0c9e0d0c47f877502e605c400180ef01e20624123825f04c60984748853d1c4e10a42dc87b9111a2d421bbc2bf04960d6c03d805302da025c1058ef5169602cc34587410dea1a2439f867f005e) (ReplayFast.packedGroup 6 0x450a89ed00ce283a0e9c37f16462b84556816d164a015c0948b1f03a6015c0d7807b0c9a289406b80b30d1a1cdc37381c9019e15342658e4914de223473441c9810a19443278e4704b104a659181af00f6193428f865f1266072429d80b31de61c52019c02d06fe01b4159824703660aec02d8033010203841144033805a01b41bf82470ca2193c141819d06b604a4016837f164600ca1adcb2315be015c10542bb8002193c50a89f513da16e41a18e2e848f2bec4a18b2480db00b403680850556193c12e81d7002e00443068605057602e406685e707be091c1ad43df802e0044000860d0c0a091c4fc42bb8ca20214155864f04b209740eb8287002e004415d887d06b7000475189f2857700044fc80e1144d01b6016806d15da3a4c58c406d80da184430281b30493070419142479126165a094caa914f22882036c02d00da2c141a180011412016c58c837f15720dcc0e280e1007a00ec23f806f0c1a181420b81288077193432788df11ca0004504805b16c614d446e803b0aa107165828b190ca2193c53d406d805a2c8c0d7807b00021934327837f038a27cc56f8ae11552016c074834306e6037c3b488e111be10ac21688db01661a2439f84850d4a072c0c5818d148e2884022806c838b00b41bf8473164619340d9854d099600cc0e28343048e01941244291890a01ba124c54f0002193432789ed141a3a3c1b988e111be10ac21688db1c92116424289e71406236444683f9140d091e0168b2306fe00cc0e9c00100ca27e20e2c00100ca27d2019c057035e01ec328864f05060674105834303a600cc0e28249143a098c06c885b048e10b43f9424984920d0c0e286510c9e0dcc42888e11d1610ac02088db1b9e1172124c0010c9e27b453c89de80670d0c02b807b0002193432789f9155a289402d80e901ae06343f8881510260994215842d1cfe00cc731420b835e01ec3268afb14462aac0c680d906e607360e58821103e1aa42168eb0836f1a3c05941b3805a0dfc0d180650ca2193c141819d03660d0c0db81c50a3e2afc53c8a30838b193432788df10b20dcc1318a1c836f19343278aad144a2c7c0c6851f102506ce3268afb14462aac584818d06e6147c40f41a38002193432789f513f227b46ea8343057504a62cb85dc80cb00f402d887c80771434036402d8c9e00b405f80cb034600ec54b8a9d151e01fc02b82991dd60afc5518ef10bb6096412e8465151a286c12f8011006a019404b80d71515019600089e90892373c54c403b805a032c05f80010c1a1814327803b025227fc775806515fe097401285951ba101960948eeb1d9606d4032802d15ce3b4c59b800113fe00ec0d180b9018a16e40d981c51e5e105c33a8057000227fc03d8a2901ae02cc34587410d6a01bc124804104ca2b420d9c0b90382058a0b3c0411bd504a6094803b00023adc50441298c2218141918eeb00760f5c01680b9019602fc32781c101a6105c73c8129002200f412e80b0825302e4062806e816319343278129068602c43dc842910260d6c56240b18c9e147c0588abf146216e40c6881482532c345118aab13662c22069c001142a375450789ed085227d42ed819d00cf26cc4ef403b80f600b40d180cd1cda059c73a806501a62cdc57381b5166a3b4c1c5858b025229d407880670b722bfc01d8ef115a200d4004866f0e821a2c37280b31cca035c56140678c0a2b9c0668167036a2cd42c5800113fe18342cd864f00ce24240b4883d1dde066a094cae7019a059c0da8b350b161814306859b0c9a04a479e8ab30a3e019c2dc8aff0076176c0c6819d1065034e302802d0c22034c19180cd02ce2d9c74486050c1a166c32681c116c6197c78d89b5068605a4582883f0bb60672069c6050c220c8c01680cd02ce032c05f864f0382073406981b3036e2c22016c02d00020a444ff402d8c9e00b4042829f04ba005c105837581d611bc0684291805a0214327829f036706cc12e424d8cce26f2105c64f005a021414f825d002e082c125c0eb045311c4068420b9dd6193c0168085053e09740e681b381ce06ca0e6c6050c1a166c000864d13e628545038dd5049a283a0d9c01702d7004403540979cfa0252016c60d0c0a193c0168097057e06bc0d6820d166e2b9c57f81b514ea22342dc859b166a019c2c5816b1211025e1058a970366025c0e68a60841706bc0d6820d14ea0736446800682c700044ff83d700c21934515841700de00fc01e8e77142e20d2016c6110c0a0c8c0b18eeb057e092c148888d07ae08a4073802d0c9a082c59b8ab3145606d42dc84171cf2073441a818d1451082e44683d7057e39541ba894315da2ae410580571e2a1e0420b80b3039a035c5174375868622341eb80e70c9a193c56280b1082e39e40e6881306b7063451a42918c0a18342cd822901ce0174327835b166e2b9c59a81b50522162c2dc890902d220f473b806a86b71814306859b06860d6c5768b5116ce162c40e435b86861814306859b0c9a193c069854d09b60d6c2dc89091d2a2a9a1adc6050c1a166c326864f15f22d745b68b7307fe162447e890911d210ac24288ee81a70d0c32780d30b72243c32f88ec81a71814306859b16ba2dbc28f80d2857f3c3c038424b9dd6058c238846f04962cdc5b18b670686197c78d424b84962cec5b783430b72))) (q (q (ReplayFast.packedGroup 6 0xde41b780b9018a02cc719864f005a0a8c1bc836f017203b416240b3825200b432782a306f20dbc0e180010c9a37540594173800227b4038864d033a277c0c68834825300e4016864f05460de41b781c30172031405f83091d1a01fc094816f9de2176c71b81a304be0044035800113d227b46ea89f113be03c401a818d01ae02440b7867f0e7e1a62094c64f005a0a8c1bc836f017201b416280c51c6603b632880d382ce0a12036c00113ea16e47758a14807300b432782a306f20dbc0e183090c9a298435b806d007202ce2e9892c80db00b4184864f05460de41b781c314c21adc532864d0bb6067450c818d103e199441b40399dd60eb2016c02d000202cc01c80d31dea0dfc016806d0dee00044fc89e713da0dcc75a800113ea27e43288ec501ea277c1418e1504c606f4432865d141d02ce4ff806d80da05cc02d806b10fa02e4094406d81ea3bbc70a403981a6017c0168001007201b44ff4039805a1bdc3088605063a034c02f802d007201b6073806c807700ec584403981a60a8477a805f005a000450489f51dd6285407582cd08ca0a5400086f713ce01544f681a900fe00e4059813701ae278c76289de80731a3c39686d70d161d04337829500021bdc4f3805513da06a403f80830c9a193c1b8833706ba197c50781bd143e061c0c18a0701da03d44f8838b13c6074401c80088347193c3eb4173807e020c326864f1df104a60d08e3e81a70ddc016406d81061934327806b1c66003c01f8ef6805b01b4016800113d23af45498ee5151900b6036802d1dea02be77582be80db00b477a8e5500be0004328806d01a627fc59b8b1315fe02bc0da85b901d204a4037803f008200f473b82811d16285c3fe4129836a2c4c00089ff0c1a181420b8b3d0b262cd42f489cc815f2c4c55980df034a00044ff8ef502e60abc0d980af166a01641c580b30d1a1cdc37384730bce160c59e83dd07f6387459940d380da0dfc0168ef50002034c5048ab9038a00f410540d3805a01b41bf80d3025207341a181a30417017c74c41d383aa08120e6c0e906fe3bd40b9805f15f62c345558373039a105c33a8aab033a0d6c51141cd9dea2bec555837301be11940d78e551606016405986890e7e1a940e68081048d073602c819d041504a6016806d06fe034c0d78ef502e6395402f82af036611cc07485e70b0604a41a18e9903471934328864f007e00f473b8043142e117440988150856203a094cafb15562ca45818b0b01be01641c580b30d1a1cdc37383dd045a0fdc0948ac881a73bd400089f903460aec058c2af08fe178a036c02d1dea017c00085fd0c1a181432882a101623bac03689ff166e2bfc0da85b9039a2cd42c98b3d0426161400881d51b9e2b442bd8b330ad22702036ceeb016200b41508ef500be00042fe860d0c0a1944327806d14122c145b38343039a2d442c98b650426161400881d51b9e2b5c2bd8b450ad22412036ceeb005a01b406941cd81ce105c037800d0026287c2a38dcc82c70f9c27540d39dea000450a894313e902c60168ef51caa017c000864d041a02c44ff8b3715fe2acc59d80e708c6147c77581b5147216e43d98163166a1b0c37a87410d1602cc06b8e33145102c60588b631dd62d9c32f802d1dea2c1455c8001141219440e68167145e06741428ad7031a099440140b1805a3bac06980e705423bd402f860d0c0a07340ce80b107ae164c0b58212839b039c72b41b388fa3b72036c16701ce0a8477a805f0ca20b247198284806702146e3402d805a00cc5478a9304422a82019c033005a01b4573416d80b604a6020806e80db2c4c1108b3c80cf11ec2cd403380da00b459186110c0a0dfc019806715da2c6455c805706e6037c0e6824916c5019e01986110c0a0924016837f00da06cc0338ae1155a05b45928b1f00ae04a201dc5b916dd00ce016837f00da2c8c0d7807b000200cc5048aed16322d9c55c805706e6037c01d808503a6022412386a90e5a1a3c70d80b283a72c6455c80df00f628bc0ce818d104620842eb8e5e839b2ae45b381af00f619343278f150cbe02cc49988e50d1205a4339403b96322ae41b980011412016c1bf82b3160a07141a18081007a0384114803a806700b41bf806d0066074c03381cd0522000403289ec8523021459181af00f600041b980df05222be44f98e9d048e1aa4396868f01660154736888d14d50a4606f8373010a06bc03d80570522119405986890e7e1a9412381af00f6037c02b846501661a3439b86e700021934238854d099639244f3888d1cce281a148c05701be0dcc04281af00f600043268a1508e2153426582470d4e1aa439b872d0d2a1a3c05984611ca203c4096424781c200f402d81cb03120a4405341cd8a622c8c0d7807b0c9a06740e480cf0a9a132c0e68aa9158a3c4c50e805701b202cc724868d14ca1cdc44686e71cce2ada0e6c1af00f60dcc06f8247144206343a681cc848f06bc03d8057039a063451a84651c9202cc50c868d1d061cdc1c5858b0dce0f820e6c64d0399019e016837f00da019c03280010c9a28544f68dd5141e0dcc32f893280cf0dfc0ce81c9018e02ec033837307be091c02b878f0cbe2bca033c19d00ce2b1455f8ea90833398450b43df86e6091c232812914620d6e0c6865b1045091e3268b6f146a147c0c6881e80cf) (ReplayFast.packedGroup 6 0xb223dac6210ca919f633e84b2857f18bc15f47b3831e31423d0c67b07b51e5615381dd04251e0615087808f1f078c0f286188f030754109407f80fe118c28847739a1a11246844769847208746bb40d981b2037c5bc434b83760d2c0bf475d853e095a11ac29f04de075c12a421d843a2ffc1118d68843b08dc10e823517dd1d66330866713a51d56333874d8cc225a23a2c7430e8a198c33289448e8b277433589488e87199c3308669128d1cde02e87368d83128c36047418aae15ba39fc73f0f2a0e9c3d0473f87520e8c3cb473b8c5e143c6fe473780c213b2218c51f08611cd602581228e67013c01347318ac21cbe31a86188dfb11d437e472d8c620ce415f42cf81c602a2163c2cf01760b1a395c36105b60aca393c0a303411c8639085b30b562322390c8d30b5a231a38fc24b070515562aa856c8e33155471c47178c62380a38ac4a307e5049e07a817e8243049c00781208e1312741a846fd872a0f7a37dc64d0ca90f562af81f5084d0f2e1e5801307a91bd607280a88de7132417446f18a7e1542375c49d07e91b9e16a83528dc71c0c38e856b0be612c2370c49d06991b7631b831c8db70efc1ae46d98c26109c1eb804f07220f3236bc49b07e91b3e1e283748d871cf476c46c182fa0fca35ec55f004d1aee2af855d004d1ade24e83ec8d6b046417e446988d21c4a359c2d1069116fe2ab85be8a4f124c29346af801e0802356c049014d0d7e1a1835e8d570bdc02582068d531a0437243598c421874103402f851e0dcc770802f06b11a9e01e80a68bc30a9423985e08d4b1524351c4a307d91a6e0dc80fb02fd1a662e2845c8d2b02f405d85e28d23128c29f83ec8d1f0b24346c0cf09191a2e21080728d130de41b746858a3a15321ccc5650c310e5e1cc83970c3119e603e82951c8519de2c283cc8b9f09ec2e7467580e209a2339c2d305f119c602e81bf01a119be010811c8cb700346ee4659882e01ba324c2db06a5191e1b280d084970a8c0e1824a8777142424d83ba8c870e1c1ed40d3837e017406945f9838615322f5c2d1068917a623782468bb702ec05c836e8bb3076410245d78c3619522e9c46f0071173e22d80a88b93039422c80a88b0b0e4c1c8861884fb09f432a4435807e37720e5c4350395160619081348aff01046ee457d81e6378a190c63706350c6618c860b0641025e03c809689cf139c274457b80fa3b5a2bcc0611c0914f63278dec8a7700046ea453380963a7a297c0bb1c75025603c809487bb01641ee409180f202421edc05907b50f8602c83e082e301ec0b8412d80aa04b2218c07f0861024e03c809280d7186c035452d80ba3982295c73b0e3d14a63a186ba80131cdc00445118e7e3cea266c73f0de5132636e86ce898f1b7436044c58dba1aca261c7190e11130638c86fc890f1c6435144798e621caa234c7310df5111639886f088871cc4390442f8e8a10ba220c7450e4d10fe36d86e0886f1cb438a44358e5a1aa2219c7350bf110be39985f8801319c4004442d810a37ca214c61b0c9102b604080ac8153020405444278c3a15ea17ec62105f91096043843e8833021c221421380be084a12ec08504b90956042825484af021412b4259810a096212dc08504b50d3e327834e87eb187c26143f38c9a14aa1f8c64d0a590fbe326852e87db193429443df80c20fba039c05b00e5029e04080a6814b020405240ab810202aa09ac05d02690f5e30e8578875b18742c043778c3a15f21bac61d0afd0d7630f84c886b7187c26243518c3e13021a6c61f098d01be02d806e85f7188417d42ff8c420bfa17cc62105f10afe30d86468577193c1a842b38c9e0d320c0c083030105fe041817e830b020c0c2429180c20fc2124c06107e5091e03083ec800f109400341a3810a068a0edc62103b508361ca8de68417000450a41cd8002283a0e2c001141906d60008a08836700045034187800227f20c1c00113f105ce00089f482df00044f9416b800227b2094c00113cd03be00089e281db00044ef40dd8002284a069c2b1144d02ce13580af8d9601c639886bc80db170432a406b8a2218bc321403b8a6a14cc397403980c20fd2017c7170db1001e01686110c0a001c37b80dc800f00e43ae802f01ce001c042816b0345001e01780e7005a0a8c302861100720c7c0df875d00760674003806b1cc2285c059406b80e20674073875d0bfa19343088e6105f6285c40288350a3e0cac595403b8eba03ba003c02d0c0a184401c831f037e1d74151860d033a00ec44680070b3638b415f85b915be2aac5118b03031a162c3ab824a807702bc016802f054600e43ae806b033a039c326803b0a3e10643aa403b8186178c01d406b805a01ac55585b91dd61332035c02d005e18143088039063e06fc3ae806b00721d7401780e7033a1934328864f00da398450b88130482034c3fd406d95be2bf41128b0a80d70a8c07380d108be01fc28f842b15e62c2451880570526035c73f802900d500be01c800113fa27cc0178ef1042e27c2017c02d054618143088039063e06fc3ae806d01da0204775824b005a38b400089f30546193430686051baa0dd4503859b005d03b6016800113da27a4151819d13be05cc0c68dd501671d641254039805a0a8c03f864f06f20c241b78e8d017e031405c81c3007205bc327802d0546)) (q (ReplayFast.packedGroup 6 0x18402d8051178e016c036cbc500b60fec5e640518e921e9c030805b00a2283c602405193e61d243d383f900c2016c39f806d182e018402d81b307ee01445c280d90ca9014602d8061036606ac1fb80d7006e195406480c7016e018402d8051002e123422385c508a6095c60f8bf708c60a4c04b826305922ff2036ca070f4e1d241fc806d0a2a141c03f89fd09aa1ebc2d887ac80ff0fdc3a483f90f4a03640d5805d00b62ecc5c380d700fd036606480b708b61232036c7a70e92016c0368b9507f62e72036c9f30e921e9c02d80150016048c17b806d07f6086c5ec406d8e920fe402e805b00da13545d9406d8f4e1d2402d8c1d07ee281c3d3874907f227cc036851b002a002c09182f3023e1e9423381ab018e031405b8017070e1ea42e2845b08a61d1c12b819d0d2221fc15983e101b20de416540d980b60144376869301b2035c5c046ed851a287a1f0c4670192031c02d86ed07c2160c2c585e518611ea61fb80c9016e12323d2c3f90f3e1d2439f86548f3f14c406480c500c2017402d8019002a183c302864d02522d2470a84ef09aa14ec3d4473f80b6005400586210c3e048c4f0407f940e1e9c3a483f909aa01b44f9805b14222e7406e865500fe141c3d786670f5901fe02d8c1d006e14c41fb80150016146c091811f14420bdc0c483770e7e031c05b805b00a2111c2e2845301260b24614867f17fe0a3403f406d80b6186c2878515183a03743d283a707461eac036879e943f0a4c5f949fd80ba016c5d583fb176527ce3a487a700c2017c02d8beb17d20fec5f7474993e610244fe806100ba33cc09f8d328e8f1d1c333874893e701843d389fd00ba27ca4fec40307fa1e9c4fe83fd0f4e100c09f8d2e941304fc67749fd80ba33ba3d3ca1f140e0fdc00c80150016282425f87a707a2048c17b84270c1a27f2504c3f71426016c0778a088f5b141c3d64a2180c20174309860709dd287e1fb8a1300b6061c5044a198e1613241784a0d81ba1952503c3f90a6215421fcca0707f228645064a1d83e20bc440a857094330fdc1fe84011432284c5a34a198802100c1fe800107ee19542028db4941b281c1fc800107ee01845068b531b6e10245048db0941b0fe4205840700020fdc0308db316b2282632a8405819202dc22b848c87ff115c32a43f987ee032405b848d140e2824030805b07f2283461043f980c2016c1fc8c17080a30921fcc05b07f20ffc60e4a09940e282450c83f708ae286e509865494330324062806100ba183c302864d09d615323cec05b0f3a060a50bc4450819284e00c800b0c3e18741e84a0980b601846118c2b07fe30ba503ca0707ee018402d80190016284c2a781cd184630bc1fd8a0893fb12fc4fe4a099412306a4fec9fd0f4f12fc50b479d8192017c02d80191692001e00381b48e7f1cfc3ce83a50f4d284e50983fd081201842a78db89427284c5034a178032002c1e885c10799282625f8a08942700041fb80190016284c25f83d1079a285630e806c9427017450949f393e633aa509c54f19da04fc6964a0f981a0fec6014a0d98320fec6164a0987a20f342e089fc940f281c02d8061172e32ec65e840b0a9e32e2503ca0708061004660854f1985281e02d8b9b00b6281c1ff8b9c940f016c2a78b989407156c21349ff8c26181c27549b393662fba4fec01500161ed409149f999ca04fc69149f593ea33dc0c78c4e93eb06440c58c4a93e704fc69549f180c201746688139192127b60f78ecc93d327a45bc818f176927a60c8818b16ed26e602e805b13711aa6354809293cf18c419d8e0293c7170c32a48ff8c620ce447f45998bc616624e6cba102922f0a4dcc9b5137227344efcb9302822e2a4e6c05d00b605344e0c137175126e602e89b500b62e845c6813b178526d64da8157027e052c64049b5936a32340a28c7a936b04e40a88ccc936708545ff49b18d8e0baa4d2c589171d26861108bd292872efc1108bc0925b089c11c8d1a921b042c76c86cd09861fca484ccaf1722089c65149058fa23b62481c21f0432353247fc05f00ba0b4c18f48fd8b860eb2478c55b0b2d239e01e88e691df348410f8d1e825b06b4078812c91db0e7430c48e9832e049a352c4390d49239e070806e8e6f143439b8dbe91c306740d080f510fd237e09a832291bb193c32a48db8936236631b86188ba7174c21148c7807e21b2462c6311bf922de1d384b90e0e1c2c22184c90ade17d4176456b8aae15aa3f8c5ef0be21fc244ac4a307da1bf427742b19c5a0ac42ef4893833a066c02280a89123156c1eb488f8c6e1392446c2d902260bf243ec5cb0ab216ea42dc3b30786009a42cc0490159214e6cd8c0f07fa3682428cbe51ada0ff46b7483f8b461f32379c5570ada1bcc392483d810202142e181fb050920de6c38c7904c6363a41ac1ed0ae120ce043808307e120963168e02857f143c15f4821898612c2219c4c308651f9633087e4903f144c1a8481d8ada205622186ca82c718cc0b148138a0e1b5a32dc0b50cb5203e0f68d00901b0ad41aa837e900b07b43fec5570ad91fee2d5856c8f9f09042de476588561482285c50b0c5f18bc6fe4751810e020c3e7474b8e96042408387648e971d2c08587508fe7124427b84b28fe312cc3ebc2eb0fa3132438547cf893a0fba3ddc081010606723dcc0c1016a) (ReplayFast.packedGroup 6 0x19ac331891b0b530e9c2d48a8c925f29f44974aa3817a153204dc17d069e0d8c1b2809a925f2a8c1b5836d01360fc61f884398cca19ac4de43f19266198c497409b959205f454b809b002e034421c854107e1252e1d3894a8b3f0e9c2cf8a8c963b124c24a8984959b122424080d0958f075c70347418e820ba2456c6330c3213562b084d4864f0c9c4a441e5959205f429e8a9706a610140f24331866222b23d9c5090dad07960be835303ca00941a783650d82128c2a483ef159a026c212467f85aa0b8c3958361066e10143d98637158d1336266867e95f31f4425b4a9995f21b1240ac1f116311d1e51c87468e8320543a0482194721d02234c469089514e64108746886710cc25b4437836e10dc29c47b385b62a643d9452188561482171c02105c5027e04f81a0963307bc4274b178c622c5619c8e028b7b155c2de4b13815e0bc2586c5af151916fe25b8a390ad5149e21583a907f2149c383815f08f216fc1a94b0b8c9e2a5c1a98021004a12b43c74af1802200845784b0983362c1e0ce8b05808a048a46dc10b11b51f5e08587d696071bd40ce4aff894a372a57ec47715012bee252861895f337fc2914af79bfe2b62579c1ff05f92bc6091819a95db216c1eb4aeb880a0c1c159487d885621f2574c3c306ed29ce0858a7295cf11dc21244f3874613ca570c55b14b12b7e0eb875c95bb156c1bb4a5987ce296256cc4931b812b5e008802507991cbe30e855b0e5d2b566f484e495a30ae413446c9817e1b22566c01703ce094c0684ac98106007454b4ac794d20d840ba813506312b16159837f15870a7c07182c8916316cc2db88b086670ccc4574abf8106021415d42e382f22a5a170c2e105c6009a0cfc0830102067a55cc55f03cd2ade06780bd0591293e527845c95670f143d4c38f0849145e28b87a891bf0d8416d88de956307ac1744aad841e2aae2cb859508fa091a364c0cb03861b22519c5c114652aa630e85c111b92a9e0ec82008a4312542904aa38c620b6c159834f080a05d40bc88de94eb1cac1b08a7495430e3c20c4a9f82be29a22aac8150aa92a76011801302392a6e31a85630c312a6620282b2952b184c3048a94952f0d4c1a782a904ad2a56107859a952718cc30c4a9194f21d02547c04f00960d32546c56b104320843914a8b8752149a544c10b09651b8e1d486e2950f17ec2ff85928b7f08fc2df47d78fae12e2541c5bf047e1caa53ec2db0e560d84318833b080a0c6a53dc8b50cc222ca35ec3ad084e0f1c35e4a79902a0bc253bc635063d223e251888e94eb10143d94a738fae1eba537c63307ce1392536c5191bf929ae1928e0291db011c056439b873623b2226c08f089929a616d8361069d299607280a6923f247c332898094c3322c64b818d1889297e0f7855494b318cc2c94a558c9e0b6c3984a53872a11d42124a5186da0aca290c5350a41293e2368b009263293c33286611261293e4998669137d292e52486630cc2266a524c99d0cce267a153ca490cca0a9a524c9270cd2267a4a0c9410cca3b1a523c29f04b929060118013024528f60098206927f19a449f473d894a009a2f5c73d0bd528e62618722946b184c30384e494670ef44484a31837203ec0c049958e721b1c38182eb0bee12ca4c7c98f132928be07582cc931f17444c749918b9a17544c84a2d894e1862293c4931452149a515ca19096d28a670084b0944b17ec32a4a2385860a1a510cab506fd287e359873d1d99248e50f89270cc6248a50fc6650cd626724c9c5cb1325286e33589ac904f209c3328ed0904f209c49f4a13877a0dd2507c3c7140f07f41ba49fd93fa198c33089d693fb3b3c4ed47e18fc2198c33387e88fc31f8433087da915722ac331866b115d22ae46a8665115524b6330866711a924963cf89038cc6199c46b48ef9d92234246dca1909710a9e330892483bb0774153825c8f3f235433088d28f3b02ec05c825d004205fa3b4c2ab0bc519e603187688b9f06bc33c457b925a23ba1afc29506bd14be1118902851b187c46d41b5852a15ea0d9c0e50b9d05be071852e819319343278185004638f40668b01037600b2062c64f002e031c12e8015018a385472a805d00b604a417380f100c206cc00c864d01922c040da84610f3a017c0b7828d0f3e07342a684cb035a3a3c70b49f385aa0aca4f8c46d15010fc60be83f08ff711b421247938cc619ac3c947b385b60c6a3d7c10b0fe51eb60f787fa8f5714241a847a986a218246fe47a78042003c10347a585aa0d3a055c0e501551d266d18da90b72361a3a3c3a90e81062e0c587b319f118ae31586270c5227520aac15517151cfe31a855b0b251bb62d985a312c51a9e2da85b312bd1a4e07086a68bbf075c10245dd893a0fca2d8c1bd024d13562b18026885b0e342f4440583ba10b2165c5dd019e177a0c8c2a1042501b65cc81451905014602882cb07ee01b41fe84030322017402d81290caa1014677419180ba284c53b406d80ba016c02881290596279432a83f7080a27f2028c0510272064402882cb00b604dc03643f9892612c20c8c19107ee10141fb8a1b00b605aa0c8c13700a1062e0c8818b18990f862048b40859701441f0810513e20b2a1f0c05102960b2a179c68101210b2e02d806100ba2eb40288137178d03661eb807f8c260d32028c7490f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a43454bc18b860f5a170c2e105652c0e07d8b02977f00fc091447588ea0e5401c4ba78406074c5d2c2d3066e012c17d465981d619624d8c10b136115062a0846d07d92e6e08c8e0c9733184c1f983ef073a2b9a5cbcdbd06a114de29b81b6972b129c2754b85866e38325bcc3370ce52b566f28ad48b17162c2c38d9e96ef065c0c0422981d2016c0e1822896df11841c583da96db052c09f8c7e8e8307bc3a04b6b877e170c4484b67827204dc5e64b658c2a181c18f4b6385a210ba5b0c05f00ba016c5d28ce1199608cc0a58cd705ee31f25afc5c300fe0dd25aec3bf11210d7e0d7835e941f171450746cf8b821b3a1eac5c307a926de32789b6805f06a40174b5b85860b040684b578b8623725aac1071db12d4638e8570969f144c2a84b4b809a0f32350ce110d423b625a2c06d196a302409c8ce696870a1c14282c104b9288e395836104de0dfa04cc09914451176040808708b92d0609884eb12ea13a259fc131063d038607080a8967b15741dc83d695072a0c1d64b3b829604dc5d34b39892612da59bc1c306dd2cd631a859696671274250887e966306840ce80f50e692cbe026812295f70b7c43f47cf8c1a0f5a315c63715f5108e31584228ab317542ac87ce96570c4430c4269848209a2594c04b040127064da8bc313822e4a593c8dd15e21952592c3b9093e0d32516c63314590d4e041808506a52c7e3268b1e96472c8c6bf8c7104ca3552591cb2304c2099c6354b2398ae098c6a44b1f90ce2362510ca21030513fe05a80c1058905ee0bd84fe91b3128c46c4b1d8caa39740ce4b0d853e09521a2c24106892c2e021886c960706e409a4885819622120a8c1d704b501b6036815102762eba36cc6d90c312bfe0dd887e943f090450f46af80421aba578c0c5033a068404189b701ea3a5c026802d071e009a564c4190aba0e3c1ba4ac5958a324c5cc813f19052b165518baf0296334a551c13702722f22546c60d084d2a0e1e6855d084d29f6154825c948b29140c14a21948a00b24dbc0250042193443f87f9019a26a65a4802c934f0c7c18d81bf0269267e6c18bf507fa3612498c61d0b0218744988afe85c3185c30a82e0932f02e45514985855a084a4bac47b07bd25c669a8c2d027e33d249fc93f113d160616988d88633160418c496b82ee0fca297c63510ce186210ac21517aa14bc69d494b83d63b324a4c31f128303fc30c493f93b6090448a49318c6e28b2497c10f004d0b6616b82d9004d219e16e892e8b9301242e4432789be135c30c4237864e198411b4215842a219a497c2df004d0abe15782128bdf17bc258491f85a60bf2462c88d05fa0b5c0134215845608545f248b78c3a109c306865490eb30346c7821f1aed21a631b84a705be1862199cdbd004e04441fa43298c2e0c6a193c33306520c9c46b433392920cbc457432986520cca433cd670a5e2fe2198c04d079a048c1698584846f0cac198421d843a08ec11b822517c51be607b80f90c310b8e1718d67044e2fe233ac0990339191e068809911c113fe25583f2884718944d343638cc2244a171c22104722f92030c3630c8d0066005801900b601841e984228137026c27884ff0cea0b8a27fc745013613c4462439f873e140427b895689f7266c27b89aa89eb13ec27f84f510d113ee43a84f910cd0e7e4c284fb12a1026e327809b0c3e19542e3839f0e560d841bf829f09120b2233ac64f0c3e19542a884570cea0d4424e849b0df1209e311862713592086333893e8e2704fc673439f873e1d1237cc8270aa10e7e462809b0a2a1d12170c39f05c11b061c682908cff2f5466d813f1a2d16a639c863e8137026c171c2db0cfe0b8c395836106fe0a7c12b8ac50ad7004409181a08a570f9c286842281371d0c04d45278cd2199c430409b85b6026a225c3a912950fe608588b683cb25a433289188137026c39d89fd0136079439d82a707f224c453e85270cc625f21fcc09b03ca1cec153864f132e25b44c4842b07f225441d2844b0df214ac2d7856a87f3143424185c715022d7c32a42a78a7e1b020f2c09b0e7627f4153874503ca292c2428523092614e41d385a907f21b2644d81f111a50a9e3a2864f0f6a2b243f084890902116c0ce8175054e2b3229cc96b0cc6259a291ca7d137d0fe641083f8854f0d8c51082b28137026c36482a70e26247c29c89a912f2276c4db8491075214d425887011bfe2a7c2914539926219fc546815f125e149c1d48887134614e4461492f92ea25c44598b1d0a6a24ba498c9bf0a4e260248fc09b0d920a9c0be8a688e27026c36482a7132e25b4534815f02fa262458e842b1b821c4c23c8a82854f0a9c4cf89311282149c48f4a8d95e22a5a4cfc17d152e00440be8b028d93193c2e385d68b3f18c45364539892207c429c409b8b3e026a33ac1750d91026e4fe8745133e026c58e86750cc626aa33ac5350cc6226c33f892503e21cac5348361047e057c1bf8523056a19d4389409b813629f633189ba933f26bc4cf89dd092216a4242896a925f24bc3d74a298c5a29b22cfca7d0b3d209e240854c8b3f167c413492f9c02148a2cfc92f1246124c514862d090a2a3458586651232167c49d4b0b92d2167c4e94a299246124c28e861b1616057c5368a8d161a199449489190a6a0e9c5148522961b25a41d38b0c951b) (q (ReplayFast.packedGroup 6 0x219c36e477382661db631b84e88ed71dac3fb810b0fdd1dae083810910951d9e4fc8157028a333a3b1c61d0c420754103474f827e2aba36dc61b0c420cf411b8a4c8477186c310833d046e27ea118c2311abe35dc10c8c0c846308c4113821b17a908c669d823317c908be1178d4304762f3a117c22f04622fba344c6890db62e041108b7c8db7089c11c8c5c8d1331cc6228b86843b087417188748af715ec4a18bcc8d07042c084880a8b331a2c05741618436089c5f0414d921205345ce821f195505360b08221171d02be4d9814d015e16620a6c9b3045a08cc10d8be2827726d44e0814d171a04ec5d0407581ce01d233dc0e700e5196e24d8a92833f04640cf45758bc61cfa27fc6610fb112ce33387e4889f1704227445d89260424259438b810e02040428083011e31a4624842b02d21df20c5c18b189d002600486670715113e1e2845c87171f940044357877e1eaa15dc5130db506663ba876d08561df20c7c00d003a081a0b2c51307e905861138239194500e613282631935002600480c3003e1d5c39d8247145200e2095c08f089d00260cc80c1016a00244f3812b162e0b3404b412b8c62279c58a80b501820b1411d82330472014c043808100ee0034042801d010608040958d4d1aa633fc6a88c551a8e084c186830708c20e2c20180d50b0633646a783dd035a0a5433d412b818202d4006801d058a0804057c227047208cc69c409781020034042801d04fe0d5c10340098f760024316877e80131f540cc823b046608e411380c1003a0024109876716fd02564a580af04d100263ad81990576025404b80090102006c04280831a06316c69b818f1bc6328204bc0870102006c0418d3f18ca34340c78de319510256040801b0106318c6858d3d031e378c653400983320aec19f80c1017e020404184030012317462383430d123182004c38b08c216e412282410486014c05f80770036020c06a802b02c2343c6828cfd02ca025c04a86831cde00245b7812b099604d46624165810e020c223877319ca15d459a85e082c305840b28e408577014c043808100ee02140418d7118be341c6b78d6501aa00ac0b0816508c20e2c12182451c81066615d801d0182084c040801b001a020c3b186310cb629b46268e030672048c3b581990e9e13fa3b5c7cb0b6a1e623a7c081010627a44d2874e85770aec3b3cbdb0e7d1d8e41f87de8eaf1f7c33187ec8e9f27d461f4357810202141ab46498f7a19245bd826117011926131826517a513fe3ab85a70e9d0d5e2e182828577196c15d80c1017e18b427f87cd0fa61de44f3836f0f0e0d5c31880c1001a007458a8213040e2f9c10d8bd689ff18b415d84ff0b12168406080bf003a1f0c3e2877713ce0dbc3c2835704262f9a316c085010619222ccc9a1179d0aee31a859905760c1c3164599818603042cc462d9c062dfa1e8c4bf07a10aee5bf862d1c06020c04282bb13ce0ce45e887670ec61ddc2d78a290ed51d8e006801d040e021404183570f0a2edc3b14767801a0074103808501061f143c18767176f07bc5db4bd1801a00741038bd7018202d411682cd17f52ede5db834317a12dfe5bf87c28dcf021404186e696ff16ac3ef47bd96fe2f441338bf289ff1ef427f87d5010a2fdc0438c1f0b72309c5edc0c30182178a27fc62d1c06020406080b5001a021400e89e70672081c5ed84ff059a09fa27fc4ff045a2ff23dec7bd19ce1c5c060800d003a084c5f5821b17b60ce41034ce78b421f0a672c01f001a1e8c1e9842b0ea21eda3dec7bd0b561f2a35ec5c10d7933862e083d680ff0f1403f86ce99b7008c254868787de1a1c1f64a078b860f245034cd7850a038c0534cd18abe07d43674b578c3a2d5a65dc61d0c4232ea665c1670705330e66188ba998f198446a4cc3875222ca660c81b0b2932ee13b8202997317d4174445588aa0394236848c8e6f1cdc0684c9781ca116435647378a8a1cda415c82b021620223a5c1050c3e18840cf874a992716ac4cd4c918c6a0c8a1a4c2d104820d22646c61f0ca916c61f785b107d9322e2e18e1e9913170c0fd8a02990f170c2134bad878a0d424d9cbad13662f7a5d6cbad043e08646ab4bad9a8608ac6b4491f923e0cf202ac05300aa01645d64c85835a06945d04c8383aa1aaa070c03d01c131fe02386f498fb26a41c7802c98e3204c2838c6b809a0d4262bc4950ec931462e083ac8f57126c3d543298c120ca2155c2ab04b9085610e8214989b14546fe4c3f989a30fa627cc41191206346494c4d9922063464349c393863132464c1eb03da23224e1c5a50b5a16cc4e14aa780822a9a626cc4d138e168c4e24c4d8b4216ac4e84c4b8b5e271a622c21f18cd2ebe17b83828e271c4c5d78143028230225d7c7131752056c5d7471382b2055c3894c2b84260c3c0ef47ff8cce1ffa3d4c6610cce211a313c4510f5113e60ec86aa865b13e431385b7065a18fc7078ab0984304fc6424b8b82862e2a60dc8130a9e07041fa84a10269306628e8180982f0f3c011811c97f303241734bf5866e0df25ecc0eb091910b6207842c97732f645dc4be9871611841ee4bd982b2050c5cf4bb9977204fc6634b91817203342464b6d8a2a382a3d4c46d0f512cee55a872a8d0f06f40bf414d829a1a1a4efcb6d16762e42343c9b513bd10fe21f86868d17) (ReplayFast.packedGroup 6 0x17402d813702962eca028c717064a0144320879b00be016c06380b7059a02bc0fd859f0679190600c805f00b6031c05b82cd015e1c5c32081fb018a0cf2320c789057a017c02d80c7016e0b34057871700ba005c35589df0af5006602f805b018e02dc16680af0e2e0c940288789002e170c2e286ab029a19043cb87bf00320af43e085b31389190600b871700be016c06380b7059a02bc355832500a21e243e482bd0f361fa400cca6d0c1219041fa80188f93016c06380b7059a017c0a68717064a01444e285ab0b4216b43cd87c914521f6a4e2c05d00b62ffc09c8ce291bf185c1a648958a7e22523f4c6690fb51e4605185c5050d1d9e3b38c028e2f1c5c3f48788818b03142eb41418ece2eac0a08bc48f131e44331878881f71a6c07d81b911bd258e5d289c50b5e258a5d2c5a70b42257a06cc5c1078a03624b3c1030335257626382688d4f259c2d686a70b6e25724b3cba51896259a5d2c5ab0d4d276e5d78b848fa3276c08687d086df02fc373836e856f227415b8946951710ac5454b9f856e0af444d49cb8a260d724e3cdbd06991b564e58663138d0d7e0d7835f06861b54726817091e7199c4794b938cc22e3e333897e8957193430c84a9895612a4013410187c6040401342f385e61b925c0c4bf02412dfe6428bb5034e2e7a51ac613146a294c1f649ff93fe377a58cc1ed16311a0e41586610d06292a4c3c8490cc62112442c9ab0cc626ba01cc03902b50a2e0df837d110901f603e828b1ce125ae4c3896a96ef3bf411e4b75872e166a3f4c6650cd21fa23b9c5470ee520b6341882d020e22f24ffc97513fd2bb61ea8aec8dbb030443386dc88c701ec28f8463086d1b7631b8e4f0db911962328e169143041c08488a0920b126c1a848bb920a1c32415c82b0212041c45d4b458a0e1bc24d0cc9516ce3352452c2d11341205e47b8817021a229214cc6910a7e12145a2429585320a546b24b4589461c5434d84e69657106c6e989fe8fa31f441774af18c16180c30886170f79278e16f89e28cb7187c32d443b8876336a563c64f15e1026e2b3809a8cf3087c33c422f8bfe08ba4e0c11b13812b0e1388ac2954709d456344238c72108a4a4c49b18e124c60dc8e2a9217181430682cb0b2e11f43268de90fea00b2064ce1501ea03240628083004626a40d082a312150cc66f7833091b30b7c4a4402f81be00ba40ac2e5102919e615a8678827b04f455145818c421602311c64d11b1108e3118422873f24c41cf4517877e145a54dc2dd15352c560258e08845f181c30a860d045d2b4e08b811109a902c62ad88f10162164a549c20f03cd1c7e38f837c94f3171464648ef8ab61b3a272c3e70c66126c27248d18b8a2372454c8ef11a219944f388a893b7043425c49cf937a05a44234987930e27442ea89d6930f17342e889ce92d727544ee85cb13b5249e31984ea9047249c08688228a97152c4b5494d8a06261a498c50509fa140c4a647ad80fa2b4a1e8c04d07a1192e2ad8a928aab07bc53c87ac863b07bc2d0855505e10ab618e831f055a1f6221fcd1d19be04fc5f243938a2a192a182c49b0dae0d4402683cf07260e3c1c684eb06120c14016828c87570b4c4984037806e0eac21f8092960307c438e86c7044732e42b641498292165210bc223042d2bee54e85651bee004408e4af3877a3142414c477105106160bf8185037a0fb21cbc397048d2ba60088021023d2a5607a819c94cb0bdc39a443188c610c2526c19d008a066a2dfc3a90b7d1cf607c873c944f1aec0fd883e830303d40c04231808a2992053c045014d08be1cb8290844b12ac2548dca844708c4112822e842f08c41178223042e2f7a2a1c54312d527e6010800f040927d635d837682c305846bd8d63043230c20b0c16117e208cc6a249e99a82089c5ee474187521d024f1ca690e560d8407d8795064527361bb861505f9270630b8af2936b156c57449b3974a2de24d2cd951b0e0d0c68a49a183de1bca45cc3e711e120a61c78b00900f1014648426384c60424085880684c720a408388b884c3098c6398c5904c231b24a1c845020e234a4a0c1bd10fd242616d8afa80db2d1403689091902054c5d44909828e04f45c948758c3a278a3f7c5c5091911a6215846918ad1dde02f87ee8e271c4c3bb484b89362eb241fc5c306e9043e087819a83f307e408d82fc814b039405241558c9e32320a4c6150c0e0c6a036c06d029205740aa480b81ea2dda131c2631b0209946ab426384ce098c6a547f785aa0bf23f7c1d50e651f966e1848c8fb3077c1094799808221b22c8c0eb0f31040608081030b211f4e28e8b008f9b0d3c12e45918b1a164430c47cb85ba2a5454d47c585be03fc5954799854a289a3c1c0e900e5056e0ad8c390f322dd462187c50f0630ea3e2cc4302b6088461c47998f32310a3dec78f04b91e660ad82271871056e3de8c350f322dd41868c3d02b61f123decc330f961ef23e2c68b18811e663cc8c33186a055c3e247998f321ef23e5cc330f3330d434587988f8b0c3461e40fd81fa25023decb75027e30d23ccc143188114460d4828f0a211e1e03e82951ce11cce2c287328f0b070409a47838436059c61b46c38d860d1a3bec2f91c1a1de6025811e8eef1ddc5e48d27028a334a3bbc9cd028e05746664775828e054c0ac8c7a8dbb))) (q (q (ReplayFast.packedGroup 6 0x24be32886190df2259a08cc50d1305016e08c805b069a07fc49742cf84ee0b3a272c50909c927064d684951379260e251853f14dd259627e850313051eb62dc87ac918b04643d9476589261d923bcc2f905f627e43bc42d785ae231245cc633117102762e18791050e0274541492f83ee167a484c9cf122523ae30f892e91b710ac120808f18d122c602481a0911f04840ad486b8b9206823f4ca4518f91ebe33289368f0b03cc3c2479b87720cca3cac55b00122cf41eb8aab041e16da385c90906451bb61db8ce08c7b1e545da463b8df2047a2c0c047009606822bac49b0c3a00242ad8a9b10d216042ba462b804e1aec31545d38222045c3f445758aea16de1dc8bae8aeb156c56e83d7191615d22d9c3c519c116960af8348865f18e45254225848205a468842218d22294c44741c5956a08840e282250dda0bf615d83bf0a26207c24f85d3091610d2112cab5044207142ad8009044a194417e82d30e5e127c4e084a106da19041078ad315590bf655a8221038a08942e1865117a20aec1df881f15ba185c7738ad2844b2ad42ad86350012280c5ae8b3d16b60f5c59d8aab0e2e0f141078b11175e106401685b7060e32240c3832f1161071655a861d001218dc1ab849b0a0e204c4a486ed175a0d442ad83b90f3614bc550802d118e071431e8aed060e28a2110c2210b66169456642218e160b4c55a8639001218d431d86510e5e08845e98ad3041e0bf4112874d07c637845c287448e9b084439f83318906178a17ec55b0c3a002456e89b505fa16142558de0844332242ad800906620eac5cb82208c772ad45e8870b140607fc0fb8b610ab618d475e863b156a187431c8745170a0cdc0c386f88b6f193c0a881730b6616dc4b288eb048221aa385c5b30b4a2b3455a8639066a236c32885c3124a16dc2d986390e9a292c55a8bd30e1607a433089ad021628643d7470b956a2f4c281855b0c3a002456e89b507420ecc38b852f02162b4c247820f096a1b8c385810309922a5c76c836291b716cc6638ab51406156c0f483350c72292c1eb83a10a06236a5e9c63507ce1cfc47884831c892f462d985b70e99092e1be824b0aa12b4e2ad86350c3a23c42ca83e515a502c656e841b15ba154420780b0979f0ddc309835090b7170c42d4bc9819602e41644bb781761ab25dac21305420a025d4c2a112c303ac16446ed8b6e18e437685a512c12b4e31a8f2d0fea02dc6484aad8ab618d4004842715ba19441e483b9155a0db2198c55b0c6a18742138add0ce62de432885c10662247a2bac61d00120f5c3288ad2844318d42ba8e1f04422ea25d7c55b07920db25d4c73f11e22e9610885e28aeb156c31a8aab048e08442ba4b9788de11cc39f4b5b801e0f245ad8b3d0c3a00241eb86130c1a181c5694b758936141c3b94b6180121b8c35d83d6968318dc5a04b5b80120eb421383c90d752cee3cc8b0b07592c7e320855d075527fe2ae89fe92a30ec419944778bba11dc2d8454b8946152a2d6c5ad0b6e254258ac2d3066e2de45d3831a8b6312742d8480785b60d84534872b1462201a588c61f0c9a127430c4007800e29121b6c61f0b3e14ba1b5c36b06da034257cc2d3061204d407982fa944f046c513458d8c2616342774aed8c3e0fd457488c7030e14ba574cc6b07e924164a48507079e2412569c8670699253627e894c872f11bc1cb4acd8cc2274a55ac5ad13e92a6619b8b9a9453242c2ca488f8a7e223a2dec5bd1db1289e0898026829318d415182a5029127d63338eec93bf2c0c19149c7841e2cd24e2c8d9134d26e61b480d0894b12943ed495f81ea047a37ec49315f23b62276c5071209139e283855087d313b427383e90df91d56051819c8a731d5429c471f8f761c7c2a8495d8f1e096a4adca31064525462d2895a8e373b6424a85bd82d22a62220c71b088216f2497c49b0fb523fe2cf83f48d1b02ec3464145985a051467a48df8c26185c5ba48c595d20bf2456c51b16d1002e00589c68957002c255410180160402254c00b0951219e0058b148dbb002c36e485b80162bb2421c00b15a51c7e005871e8fd3002c4fa4225801608923f0c00b144d1cf6005873c89ab002c26a47db801622b23e4c00b16211cce00587328b23002c2c8473780161cda297c00b0a5d1aee00586ba8f83002c59d47bf80162e5a170c00b05c11ed60058b5a8f37002c58f43ab80160eaa030c00b00c10cce005833285b3002c16c479780162b323c4c00b11891c5e00588668c8f002c32346bd80161af2371c00b10b51ad60058ab48497002c12546418016372a068c00b01a116a60058dbe804f002c013459f801636f22bdc5c50f69112e005859107050b1637185a8844318841698396829b05343fe41d18b8a028c142414d92ba1c9208ac169011e065207ec9510896257a01ac03504ca074404888430369031e0058115125d03160798134816f03f409a405f820a2e1202ec8df05f9016e08c88df0d69006600c82fc80a304fc09b89e0802f14647054015811e09b2005c7e100a2005c47f80150016048c4dc40178676005a028cb6d002d006630b83f4802f016c05b80c700320b1402f80170e2e02bc299814d0016080402e857b13be04dc2cf822116c1006638b80c7016e017c02d8017059a02bc00c864100a21aac3df814d018a1f6c2d6857b0b3f) (ReplayFast.packedGroup 6 0x29a440384050c4603ec648409d951a0c3c04e847787061eec1bf830106c20c2c1838209116e11dc2b9c3770c26174c1a644778ca218741e4857303cd0c3e1148383038a0c944c8809d0ff2108c31f87390da618e45da830f1162199c33089fd124a244c4848348861f2ed404e88b7132211dc3a8849d164a0d342b98b0b07921c5c588830f015d22c631f87390d8e1984401885f16aa213a44acac900591fe640989490936141c54e8b41023908a62e1828104520a1a33bc36114f908a633b82290c0e321a33bc5c3075a0f5452842298e5609442e189e30c5a0d8416d861d0c7a256c4b28049075902760e286390cee0e0c3dd837f06ce0c2c184809d0ff2225428d8551045225c23fcc38306fe0c1c1b4836111c2038405746778cee1fe45da83770c0e187432885c30c26257405581c517851fe61d68677932218746f78bb707060dfc584830106162cbc3fc88b10ced2ede56b8bd10b862eda5e8c85915ae07145da825b178709844404bb7850229445dac36106fd2ebe31c8667124a292c13189948f37281c3cd4b5f907e22345af4bad8caa387406e4b9f877e2b725b3c10d132b1fc44ca863e96b7170c5014b4b81ce0a1a546c5c3151a21d223bca9d08ed2556333850509fa255259ec1bd01a12c8e31b861909d62b7e184802c85cf0b9c053825d817609724adc95b069d263e330898e94a32d0c5db825c931f140c4c749e98f820dfa4a7c5050a06253a4c9c0ed0e891cf6065873c8de3143437849538cc214142818952932318e45bc874485671d741bc82b2931f199c4ce498b8cc2292c2818667133a0b145c9496d93d208cc10d8bec929b199c489467d8cc2292c4a6867d0c7d25a627e89ac873316141cc49658d7612aa0f3c1e70c31007e00e801f0ac9246e2d5884483cf079c2cf48eb819a1092431c06502ce0a0a420c27306fd1cf605c873c8fff2e7c4a28b9f0ffd110622087fc876f0edc628439983b20e62419c5ab12f920be2d589d69033324c4c542cf808e0b3a3ffc2b910c51f8648885ab120d1ef616085a88f5f124c248882e85b3199c47b41f983f20be40f982d880ff246c03f47799a32337409f8bde8e7b0b241bf46f7823623aa13fcd9f0fc2366207ec27f01f918ee1d0881e89d3009c39e80f309d1095e01c8c9883032a5c0c080cb04ae29422f2c54301a113ee4b284fa8b6316c42f28c11080636aa2f2c40907f6304a2c6c83309520fca0c5cbc30316348a1ffc3ff1322263a288c0bb017a17921ffc99d13262662173ccd7050109fe13f82e713150d9633187ae85cf0e8c1d3897684ff0e941d3896c834f1d84120877e834b19ac332896883170ff4692415d82b20574694417392d60ac20a2c17506ca1e92076c14501d904263de827e81db188419b80ed16f226cc3dd838306fa0da41b381090ca22c743cb82ce82130e0c5bc86210caa09e43ff40ed866e042415f81730c220be40c5833702e6042415f80ec831707ec55a4173866e0e0c19b81090c420df41b481730c6e0b4c4d98b8516f21884288863b152a006c18f87810ab616340d285450f6905ce27683ff0a0e28b2076c64f0c220be40a88173031603b45fc816b031a03740e288411002090440c41a585a61de2094c1a5034e0b9c37b8128956b1a9c06e4a2d8aa203ac238848c93ff2204709445388a619524d0c9a113fd283628f8c28934326840a58c2093ff27fc5ce44a5945a12940134a099a5e282460e410993ce04245064a998aee1952084c1091532146a506c109066e1c7a4ffcb671765042619b8ab502121ffe1c1837d01d61fde15182c8831719141c1410996f204240c581fb0c420e4c2d680dd0caa09e41c142d985b227fa0c5c38303f6188413c88250d4e28320a2c337156904260a288e7021218e41cf851b118e1e6443680730fee0b5c00780bb0172039c12e817f031609fc59187fe828b042431c851b073e071419b8adf028a3692440c6670cc22272389cdf1110104264f38109064a146c56f8ab50e252b7e1698a9484df09bc56f4b3b8d1e0e0a576c4710aa11a3e075868e95a71ed413f4acd8cc6260255fc9ab137614d44ee4ab5918e1e6417f4a278b8232324ffca2705f5042608484f10e5a0e7a084c9e70a720cdc08489e70a3616d46d2410993ce146c19b899b108a042465a88c713fd05360f6814c955712444d64a9585f20bec0258dda8b1336846bc85891b51088628682209507193443a40a58d761c5c146407f80fe113c1e285c1164a293c023800b19a2029226ac73109aa14ba537c10d05e1291e2f984b68f130214040828480bb2c9402e83c90f11246e1e286e08033272c0b281f300311df60fd83bf0ef9246648c8663123528a617485f10c7d27fe0348c08883f037c20f4983850a291c143496391ce231c0d0488d822e044435d483d820e0bc23f0c8c707fa30323bec88d0fc220fc30a81f88ddb156c4ff4149854205222c6c6070b1916b62d689628d7b1bb435e405b833e016a376c55d0dd9068e328828703460a12288c2d30ef90b8655f82e081bf037c28847e1907a1f8242bcdf110ad109e2e0842691eb140c27e88f48143004c050804d149d16c66d78c1507fa36b223bc5b1084a03340938476905311cc24644bd8c32161425e8b4a86df03041b744ef805a37a441484ee82cb0f041d88a270b3e05924b3ca950341)) (q (ReplayFast.packedGroup 6 0x7ec4c848158572200a213c4270001201e4ac866112ae25644f38665122d200e0f5809486cb0d944e447f98cd624823eac63106791f2e0d0819d01ea2efa0a3c143028e2f322cfc59f07f610245e3405b877e016a3bac5c114250b3606582cc827b2b143ba87cb027a053c5d047cb8eea2e2c5c642cd81720b32163c279058d167e69584031789033e0678f2a834b069448c435b8b3e0d6a3dfc06503411ea663b8b8307fa31d202cc05300b23012156c2ad1ab51e761e28c5080cf11fc03347958f52261a233cd6f08ce35d20d3c1a70fa90eae706804b03ee07741d5476b938603723abc6351c061d123a3cb03033908964b582cb1c26261c36989fd044a148a3a0c7410e4a207a128c25103c5077630e86130c1a157431b871703ba009a109c1310d5a1b7410947418b86157c0fa83748e4b184c503859e8d5b18dc3564237864a380c11b4723877e207a385c50710950cd6566897c865726dc584426786560cd41338756842f01bc10b47099dd2164a195c32b04ce1d12195c32b064a03b432d837c8def044c37b46598c6a1962379c879021a2002195c26706562492375c32b11a5099e3188a6a8073056c01c82671959050619281408da7245433189108d5b0b7c59f469587361062311c5090c451a4e1b4837c8cfb1d1c270462395d2188a32dc36706d216a232cca7701e6269a131c82d0cc6098a319c08501020a0a311c9510f7d17e620d8da48be31214076445788ae1164593409f822e027a2f7c57510cd17965208b2f149d174e3028a248aeb009451e457384fa2cc22b6c49d072110ee1018220853310ec14c44fd890e065204bc097130513861d484b689b31d0c19a822089930fd45748c1706a113160df8af883c7158c0f1424b8c9a37a4016847b0386153426c864f05462cdc1bc824b0012003432c80dc8983193424289f1005a120c2fc446396ba1e52080c083020106c60d8846288ef18cc2ba444d973e2ab2225c7bb0895108e65d8654865b198441642c5858a0672187c8e104f61952162c1a101ea2bfa110c1c5061e0b14196836d044219840f7863908450c3e110832d0c722e4c52589fd061e1d02211c94d05a21bcc4fe43918f7615042f2436d82aa0b9e1b088410e550b165bc81c504421984162832d102a0db44398b010e720b9c39284c905d20bc42f881050c7e204c27e897286db1984110832d102a2de416281c507220db458087390cce108c39284c905d20bc42f881050c7e13c4435835c86db20540e2836d0e4a13142648ecd10be0d843958a6902ea0dfc15a829f047a03ec034886e86db07141b6439196f2088433082c5065a20540e2839116021ce433384770e461c9426084c905d20bc42f881050c7e13c41ae86eb0742211c4de844d0856276223bc1c5084715c42b683a10bda13b41e6c9690c7d0e4640a81c510060db439284c910790db63fe8898865b2de44964301838a1ff445442c5838a0c0440a82c512de0b9c39284c902160bc2173c7fd12f50b161808815038a18e416282e70e4a1324174830f8be2262a162c1c510f60ea4162857085cf20d440282e68603071445e884f116a0ea441a82c58e46130c28183a90bde0b12110c66100020882173c3a913310ab65ea83fd1ab9096e1f3850d124d08a61d485708443199c4e4420980c227a20eec131055902c616d89df069d025e02282e68067208c45740018e8600040198635016100ce04b800100660efc0ee85c316ae2d7c00e808116850776000809703ba079e1b3836901f50776000803306fe025c1df87b90ae505be309888d069900ce546803306d20d9c04b800101f71eec2d4403393220714019837d064a108c31c80fb124a042c52540fb8c72198433e86671556292a019c37f012e00045e486370442122c5d4803311260296498870a812f00044c8809706ce0da407d83bf0576207c250816e812f025c278800101f60efc1ab881f0e12184c41f80a481f7263c04bc0011322025c1df82bb103e128407d836706d205be08e800d0b5103ee0008097077e207c309883f0a261c241ab80a586fe2adc5e4854d169d00ce316872b053e2f242d44001800213c45168032813b0f241dc80a4806702740198a8d08ed00ce01985c3140608a2019c001132202745da89551026252427687f9023a006c019409d92a600065468000812f07144c88335175d000634781c50c3a02742ad80010b862eb441f40018002027404b830e80672c2c1e483b90c6a156c30e871716222a8451085b70066078a04bc6350ab618741c187bb06fe0c041b08369060e082458888e101c2138432881e70e5e2ccc52640498a361542000c09d0ab6264430e80fb0b860a04143883f012e1a4c3568049017a096c1dc8ab30e2e0cb40ee879d0c6a02f434a859b048e196c0008183005a05bc1848b7f0cd90cb6327825106d9096e56b83cd14a20e4452a40fb8c3a02742ad80fb04b626442e986510066188c27686390cc2199c49288810a7226b448982d10659188e2ad81e30ca212cc2db45d38ab60dd458584e18c3a195437d8ac914410c3e0e289910c720cd44968a4b0216265212dc61d013a156c07d830f15b9078e16e8a92806718d4104840504b60964019895d03c6033c3e58c9109c2237a187c9910242071456b88591616096c130876b193e32bc1158b9c81f718d416d83610e56) (ReplayFast.packedGroup 6 0xe6579800100d601e401c803717922adc6eb877b02c101ee03d807d186208ac6b1407d847208b45f0407b9b2630041198d5880f301ac57980370b860f54643855b0c7a0004039c96b0596058201bc06b1d7a2bcc00080370073021404080390b860a1201cc009010202143dc82610ec100de20e80371d7a01ac30e837715ba23f4309860d0c2a181c2ae855f06ae00e448f833d007e10d4063862b026202ec4af8c2b152e176c19140399d7a0d5c57988fd01c201ac0008add06ee157c2ae861301d2377421a800f139a0684415803905922f2414f8ab70f8210940bf8687044900e61bf867706d20d8401c817f059625ac5308800806f099c01b406387061fdc1be40379d7a2bcc000806b00c610741bb8add11fa157c1578191130a0dec01b406380ca3af4579800100d6000c0748ddd1c3a0d5c01f89cd034220ac64e821b196d014e2c5858880771a0c65b403792d61ffc6c8403581760a94660403188b61fbc37a402f8a3a10f2001c0031a3900ae090811d01f20d42002c18f0bdd000e26d800317ca001466f8137086a3292002c00317ca0014652814f1ae6108426d8072800b000c5f284db0a59000e031814b02b210fc6528d7301e6001400184dd026a196406684150491000e002806302b235cc23e8d750296329421f80f301b635bc23380791a0e00ac0018035095e12fc2ee8d6d10a200c41c3802f023a2a740228c5f031a024c01b8d71088e1062017c031037e35ac683807b0356036c02987a505f207a40178645051608d462f825f052a0634467402f870e00c403d81ab01b6014c0318d67051e037c73886df1cde0b8c1d783db07ba13442698719068200ba01aca950241000e0df80cb08ce35d40d580db00a6000c17c81891ad6341c03d837d033a20e46b38373083d000e0df834f0312032c6ba81ab01e6036c031825710a2000c5838d071aea06740c481bf1ad6032c0d580db00a6018c01a803b04ea018c0eb821504e20a2a01ac513100d000e03188511ada35ac68384671ade014c5718ae50996135c26f817118be000c3c787cc805701e403181591ae611f423380051aea06ac0a58ca5087e03cc06d805309b62b8c57281350c6e132c26b83270056317c04080450d7600d458285090bde085a01ac0811ade2b8c57282f903b22a8c2ec82770e6635946b38d6d10a2095403e402b95ca2b8c0798135064e135c31b8d0708ce35bc6ba81ab01b600ac0c680351a0e0be405380091aed00d601580f3026a132c03d805309b6095c1068d6d0c86024c73780351ae1029e5718ae503b2219c399839d1ada024c6b8407980c605646b9847d08ce00146ba81ab0296329421f80f301b6014c26d808303722c0c18c84cb014e317c03c80b7031228c41a5851d1aca10dc14b80d31af1029e04188e9032e202c1b586a5014d02de58184d7099635bc0798063005602dc6b881b504ae08346b68b6f08921aa20dac4cb0c6e020c6b78ae315ca0be40ec804b163e1ccc2ec8d6d10a2097c1798642816f2c0c26b8637010603cc5718ae50736219c17c80791606132c0dc80f300a6136c12b820d1ada190c73780359ce20a243e4400580c605646b9847d1aea06ac0a58ca5087e03cc06d805309b62b8c57286170c1618540028c5f00f200ac18a82db05ba0b4c6b582571ada083401a8d6f08ce02dc0da8d07126206e458187c90d4506d66ba81ab01b606340da40b781960a2405b8e71099609567378642836b057c6b5802b1aea014c0da82550077359414a803a84ab01e412a82ab04be35e4048829d1cf900d60798ae315ca137409a8b03017e341c0c680931ae20e5423a88670b2a34ec15580351ac9083607982571ada00ac03183f710a2137410685e9160635c454e8d070312024a0dacd071ad605c46b6804d097e048c17a82d51a7600d45788d6482e335ac015807900a6136c32186e51cde1a047388091051e097c1648d66800b018c0ac8d7308fa35d40d5814b194a10fc06d805302e219e2001cd6f00f6359414a85cf0f0e3b8400280031cde1ae40da83db04be172442841718372341c03d81bf1ad6032c02280811aea06ac07982db05ba0b4c38b8133023a048c1c281890b1a12fc13a8d65052a0d0c01d88f90a3e35c41ca8d6f08ce21443d0403b868601ec01d834300f605c41af869d0a6d09d612a827104ea085233cc04501021854305847d087e03cc5718ae5016e0c5416d82dd05a6072426584dd1ad623a409183851ade119c68384bf00f621441ed8e6f0f0e39c46b2829d055635e223ecd1d08fa2f9226dc0e917ca03ac33c8d6688fb10fc0a584db0f0a3292228ca5d14b619521dec5950b2e11f43b443219d7a061a141c0751429072638b832080eb183450785c307ae0ef422c845100de01d405d81c9050511462288007805a001c1838267030d212e2e1861d0146370c3068ac707ad16062b784c3148d1336076850d0aa211c4266457385a2099c5584381866e2de41378380899b03b40a2848b041110c64e8866313a90e2630e83750ca21862195c7a70b020e241958206871315cc10140938712112421884cd0125095e25f8b2e807300e412b466f802219ba420c6bb19c11bce379884c907f080c41a8ada907b16041004835906a23240f7884c906b232444443b7876e0002315c61d0c5517ae2f58ed883cb14e44f381e49047)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c046c9e70fd6198c3ee408783023692042c72b06c20e02040c1c504ce18fc51485ed103901ce0c9869f1bf101161b389b8804b3c1c143401f8f6a0e0a003c49b003e001c28484ed004a01cc31b84cf0c6e099c02240738c6e099c0b180459d7a08aa012c0070332086c00f84ed0a1218dc24d861f0732058c0988025118a00141fa4025803e187c0cc821b000e13b431b849b03b214241cc816302621ccc00480b504ce204c2be857f0bf2057460640078c3e126c31b81990436007c003850b004a0e6427640258b5a1e6406e40078332001c30f8637003e126c0ec821b04ce2a3c10380ed004a0d3437b84f90102021c3a8862d06de1a640424025800e187c31b801f0936076410d8a8f040e0664398857b079d001e133801f000e066410d80450f32061c01286ab1025011624d8a8f0c1a099c30f84ed008a26a45a4850716460892022c64d0c1a18dc13380bd02da061c2cb8307061a13ba003c4ed0c9a37a45858006803f007c2858744803f01143d980a704360664060828d003e2de40228509077618dc24d861f15f602343c7872b00e6152c5cc8a3511d2152456940738182029c0cc828d008a1eac595861f018218dc02281990936029c10d828d003e2de457d808d0f1e1cac0f0850b04ce24c433a852d0776088403940c196f2011428483bb09361944326878907ea0d445748aa103ba00b404c836906ce1cda053c0450a120eec0cc82670936187c0b183e709ca029c306864d07ea2bf4591802d044e386429640a7808a142424d81630262066430f87b3014e2ba426a40a7808a142424d8163026604c45bc800d018203ec08e40459026086c0cc86370936187c0228651051a029c0ef80cf0aca161427640a7814e033e02285c50436126c0cc86510c3e1cc448240a7814e231c05740a7808a142c2e28267118e01cc11080ce808b029c008804503463232053c14709da1e2410d81990c6e126c25f84eb0eda0e3423d8975079e029c12589a905020aa40e18796814f126c30f828d09aa210c05341478f12086c0cc863704ce126c30f813109da12fc0268147045616141e780270f1e074464b828484571934113838f15a9089e56f8186843721d428383570c1a281c03a864d0c9e170c0cc82670936187c36b835107722a84016821b044a2c8c184830707d61db412581c30c66392c11886470f36093c0fa8ab8843700b4133849b0c3e086c112c1871c3201ba10dc02d0c1a2c8c184857883bb029c08e419989da252416e82df0332020401383b1076a184404e82d30c6e126c28384c9060a1c7c15f87448333252416f82db05a6126c283877310262d14470811c828f239c5a5806e814f04c431b80a7028e103c5ca41478a1a029e01180a707a204c4007886d028e18bc353414792e2051c0ee40a7801e21b4253813105be008c31b82670c3a066436e86ad030e029c3ec41998c3a003c436813105be008c00d80210c6e06640908b81078a2e5427486ed14a612f41258a2083330ce44c940858012021c0428083134a06646d1421787860ecc38b861d07ce156c0b884a481772af41c1404386ba010c47f40b7816e02ec5bd822718a502ee11980ba842b0484106c0650f9507765d9815919a907563c180ee839307bc1d482ed0d961b342218580836b1e9c53241b18a2220a20d7c2b900290606333866112d103de010811101ee06020d6cccf178a04e4647414182821d9a0cbca170e0d065603a8a26832307bc5a840d58b3e035200cc513003104b623b812c831b3af4501417f877e1d020b8c563138d05be1fb827e825b18d423140f986c21cac1b6837f0eba094c4b040f187662242046c49b0c45022e21581690d421b0c76c81a90d961b1436684791bfe1b442438dc10a4a1acc0ca85f3092e12641218245011a022c2dd846b1c81033e0678bd881d30ae4070c1eb16ee2ac206fca1116b20ff45a640db943212d206acd331a5e0ff45e640d384ce0bc2065c6cf000100ae1df82bb0a26012c01540c7860e00b205dc21b16f902de62c8c6704322e1a053c61d0c95024e58c888b03d6232a03ec835159d01ee19e831a80f318a4248843280ef023c00a8195090e1afa035c5b3078a113c0b740599056223a018c19d149a0394018405781c21f2a029c8e70f9500ee48d883a807300e402c8267000601ac45c81c50862161c01b821d044e1784607403980ae016401b821d00a600e4008802507aa072455b82a301d619c201cc05300b21ab445c8039007607f40ee885a8077099c02c88b900a600dc0c38039075601ac01d405780b2099c01b8187117200e402983ab0d5a18dc0358b65063e216c16e803b8402012c41e83570075014e02c8267000600dc2658083010a01dc0408087001231e46068d871b46345406a829300a601ec6748da9035a03c42324053806e016445c826700f2000c04280091b0e0a4c606808118f203540418d15010e368c02b84cb00f6014c27181b11b4d01ee06180c100b222e42f34079810e002404287c7043a17843a44059806e132c1fb80790b060f9c133805900f6020c0428081010e002463c8c0d1b0e368c6cf8d1501aa2fa423086e91cde1a5c0968ce9062e36540d7878680f7187403c855b0072075401b8267030e21a4371852a80f300e4710878100d60dec3a2403997a62bcc000806b12d600dc01c82cb00f5) (ReplayFast.packedGroup 6 0x18fc312882713a6023452580ad125a0cdc08b40ad82161fc2046c2db0c9e187c24d88131292001c5a280f70fb5009e16d83530e56193c0c086370a06267430f849b102625242768007168a16143c780f7004d022e32a819b136e20f2043c08d011501b604681b6808f02347804039810e156c0368bc1015a05441eb88250ca200e40e280091466187431a82670182083c75e874d07c6294c2c7804701fe0df4189831702021904773813a82031be417d86ae808f0f8c02388ed004e0404087820081ff1ffc1638d8b1afa36346c88c6f089216e44bc40c18ab601b401c83d70ca22f0404380090c3a18d446c88f10b2a0f941f187f50bc619041948149154e0872056c55b00da18d45e08a750ead01b61d9803900120f0c38b86350c3a156c0368171010e099c75e81870e5e15dc5b080ff0df204ea036c2670c6a021c75e8187076600e400483c30e2e1cbc10b855b0c3a104403687771389021e01c80090ab6187431a8add140626d41d986510a5e021c208841300da1b8c10783bd03c5021e046803900122b745018651076618742ad89b50a5e1c5c6438673173e20940e28a330c6a099c0b88b350dc612ac20281030df224bc34a8a97015a0304043875f10e2225c40086f3110e022c42e408784ce20ac0f58c9c807300e404384730ab6057201cc2670072021c5198a531b46163c519855b082a105c207842915ba2f046cc8c7f18f2112410e87a317921642043c03904ce28cc2ad86350b2a1cfc5298415081e10a456e8bc1175231fc20288370e92225a036c0ff0df201b201cc03915c2059a01cc0390ab62cd41088330807300e4133808682cf099c39f8087882a021a0b1c2b705720af4432415d8c6a2cd45d2859282ab2c5c4c9414789c613742a84145875207bc13381c90bea17dc2b78a3909c104760f58a1e80eb170c03a8894822f0dec0ed826f13e5027e0f581ae813314043eb407384ce0fe2037c0690b5e10340c886ee80c3230c4d18901121a262202ecc4d0faa0e4a021c043049a26fa021c9e70085014e133823c808710e4499403f838a20aa009cccb00ba01944f383830586014c70e8ddd00220034009803f05fe01842e281a10442010c4158059196e3274658872103de1fec4bb84491965010e289804280c30194142838305863774008867706f9017633d838280a7059c70e88fc80631dd4000401d88e22cf2005c00b122200743cf805d169e055402980cd02ea00c2029c00b12220d841bf80eb0016244400e879f00ba15442838155169e0dfc3e0848108de11b404f81a1022e12fc17082730d1d00763dd80ed028a122c241820880171544005805d0f3e03b4286848500c2014a005c01d00e604140d0819b01ca002a00ec5510a0e0cfc00e809880172d3c2a88507067e047400e800b166601ba08ec01d00a601845a78b9080170cfc47088e910fe0084007833f11c22afc4dd89ab0f7600744be80610016275c1d08468813f03e4030c0e50aa21eec28d8483013e2444030837f0f8203860ba8a68813f01743cf8b85020a01cc5fa4053867e06844b3810500e60dfc1be80eb013e014c5328b790f3d027e0d08551169e12ec07d806f8a82123200ec55109121214076851b0f3e027c03780e10342041400e40e188aa116c35b8c8d157e073202ec99b0216014e029801d1221014e4cd805313560b942a884f100ba26ec38687050e2229a455f815f1bf101760be805c80e71f7c00e879f0cb603b202ec17b1611014e02985510a1a03b43cf801d06c22442029c4e713361544278837f01d6014c48882a713761c343808dff14d21cac0af81750d6a275c56c848112f9014e2a8850d01da1e7c00ec55109e20b4417287df04ce0174273850d1336014c0f288bb13761a8c2a5871508aa11b40af8b31003a1b0c1aa837f056a03ac3da881b113601a44b680e080bb099c76c86cd09861b143688dff00ba01cc4d587df06aa0da41b383470f2e057c4be85dd13762afc62b89d680e70b9419f837f056a026403989d70d66200c0af8755113502661bf80eb169e187c3478b91091a0b04236856d005a0c3a039c0eb0c3e115c4eb824111360b0404c80a30b8a212c2b68575149d0076298855104ce3b6436189dd0d8a1b341aa865f0da2130c1bf86b301d61a2c00e8abf0c9a017430f8b4f0d6e15b422982c10d1d01764d587f3133500762a884f105ca1f7c273850d1336079445d806913761a8c2a5845508da1ed42c88b311712226c1328be0803300642988b4e803305a428e8007003a2d3c4cb8513003210d40828785177201cc442401d80b6020c05f80c3033e1fb43a886e70efe1d6c3db8169003a001c3d8854d0a6a099c68983370f1a071c67d401d8f860024006801d01061d84102880e80b71df402d805d0ea21b9c22787610eb61edc3d181a7071501761df805d02261c8c24f84bb0c822f3a02ec3bf00ba07dc0ff851306b503ee5c888e081331e442e28dc51096028c24280990e4e0b0433d896707222ad453c85e4819f168452f40c783d62b42060c8a91166202446188a711b6213205ac0b505ee19bc02582010b861f3c43a40b585ee048430f8a9d00561e641e28a990c9a02d420c80c6816b181430680dd121607142ca896b041502ce1818aea811b023433086670fc5029e0f580b2811b029c04687930fc5029e332808d0f16)) (q (ReplayFast.packedGroup 6 0x3dc03d861b0816100c009403f8816101c5a6403b801a03dc03d861b0c3e0e7c28d8035968e10245b4401b81be006c1f08a0480370fec2018a008027146c5a9400d802602fc00d800d00f6187c310874b1bd604d40918a3f13c204fc51b403380961d8a009c03300260714560817b00f6194c09a80c5001e11446f5814b142100ce30f80130c42194c0e2803302420cb422840338c420714560861f00662c240dc817a80670714560812f02f5004e01f807d059a00cc13380350076004c1be81bf021d00ee30e861b0c3e2064310872113860b3403d860306f200ec6488051042a04840c680e100c208cc4f54061828e018411989e480c3186c085861f0c4218040a188bb0a860182028c61d0c36187c40c86210e42042c51f8a37028601443458a568077186c310861d0c3e2064390810b0bf6180418681b9038204bc0588b0907e61f84090803b147605a4030407d8c36188430f8653158205d454281b9025e2c24090882b08a100fe30d80330c3a188401f883501ce034406789c3022d00fe03e803f01cf186c31082a105820cf40a8403f8c3600cc03d861d0bfa187c329862101a2039c21187a70afe1cd45988135007e20ac0ae40e78c3a186c56d89c3019f0f942c88a8680fb00d4019c61b0c42099c03d861d017202f407381490586033c019807d106a2a944f7816d0296031452140338c42187401981c515b5052607380b904ce01ec30d8621067a2abc11d814b021e031436d41478c3a186c310890703de229a01dc61d0c3600ea01ac61d0bfe17ec30d8bc9156e0b240a48035138501ee133807a819f1874310818f0f6a080a03dc1670bf601ec06785ff028e165a03dc16700f6033c2fd8603063e0de4648418d8c3a06344f289eb13de320c028418d8c3a05b45318aa50272320c51f416d8c3a187c310814b027e28dc0da8a66821f043c538416782ce0c340b68ac102f72a140bac653027e04dc50888a308a105b630d8167061a033c30e860104b61a9a0b3c0cf00f618742ff861b165a00243538a590d26164203ec61d0c361884101807c82bb278409f8a3e807f186c30f8621150a00fc51b407b8bf6180c30d8621145e0a8c150807a82a317ec30182a30635033e30e861b1386033c08b41498c3a186c310883e822f186c165896b16e1043e3a789fa819f07141658b710eb21874310810f0baa172c4e488d5004e1ce438e80ce821f186c4fe4103906a290a080c033106903fe133890c81ef06944f3853881e30a0c541887506fe0b3c03a40dd9c622502065c7bb0f69024e6118cf1027e34c202bc663127900ce3308092806300cc31a803104be03043a140318066193c30e855b0c6a0b6c30c8031019618b402b8724806300c4065c6350066149c060c0dd14e900c6019864f142a00c202bc1f504a100c631a855b0066187416d864f0062170c36c4033830203042e0855b01fe099c01387390d8e032c76681e906ea0e8402b884b00661c0c0f586670e2621da065c0570182212c2e080330ab6009c39c8703019607a41ba83a101e2215c42a40f1819607ac07f40cb80660b6401387390d8e099c07f870300ae030442582e90bee170430e84b10742314401387390d8e099c178810505ca022a060c0ff004e1ce43638267018200040f48ecd11e5030607f8267004e1ce4363800103d23b3401980310e06199c47b88fb09e6079202bc03301fe0b9401387390d8e099c060800103d23b3402b40c1806600c407f80c1019607ac14184f4819703fc01980c10196199c0f5828310ed032e2e0855b018207a41ba83c707420edc07f80270e721c0c0e2826716ce156c30e84b11be2123c3d787530c9a14ba060c03301fe099c01387390d8e3b34172805785e2199c40b403381fe156c0658267004e1ce436381e91d9a199c1b1403181fe156c01387390d8e099c019803103d20bc408282ba80670304334855b006207a401c8a3301fe0b9431a80270e721b1c13380570c9e0b6c39780dd1c3e1abc256853d02fa0bc4330803281bb0b6c1b080f680af099c01387390d8e07a476688f504ce009c39c86c703d20b9438181c50d5e0ba453285f7151207a41728ecd05e22284408805703362c0c4d040c181fe099c01387390d8e156c01881e91d9a1c0c5b58bc107420604060862d0ee237c43b740c1838a170c0c680dd0ab603c401881f501822dac01c861d0a5e216c2548de10f8a07144d040ff925a055401c83370e8503de57580b0818307f45078000811b085c44840278e86199c0e282670cc2009c04640ad902602064a481dd09d9009e0e282670cc2199c0608881004e18e407b8337125a03fc31f8081015a27d44ce870b06ae00045a2881318fe03ec05a40ff8cce18e42818505133a14e41ab83bb087503de3308667096618dc060863901fe13c428185050e3e267429c8813129213b41ab8483091603dc0ee40ff838a099c3308667096618dc060863f0c4a274c07f892d015a26742838813129213b438f81dc81ff03b401c8483091603de0228b148183009c33381c504ce03dc1be838306d20d9c16184b3008a030400384810b521f2411082cf02aa253c34888e1175d03de33381c504ce18e419b892d0182001c525810b0a061fc431f40c1904e060431f408d904e0f32040c1f10101009e31c874505b6199c0e282670cc218e41b08353004e) (ReplayFast.packedGroup 6 0x104489894b04d21e7c15a89da8147198400f800103d218e401387390cce2e4c44089fd0e8a14a4423808f04d608fc120872b1225007e00f89f480eb15fc12e886280db1e7426c40438a1a04243788551099a14cc242819b0dea037200fc267003e071401387390e3a01b426c81e90ffa208200fc1c5004e1ce438e806d09b207a43fe80a300ea127c30b8043003e13fc057c33703f1007e0e280270e721c7403684d903d2007a03ac06d09b2009c39c871d038a01d40f485710742028c1d2881f01ed028616983370c6a0c84050401f8d8e007a052c6e10049028e19780270e721c740e2806d00ea08a40f484d880eb2e4c036c07500da009c39c86c713da01b40f781c5004e1ce438e87fd0cc2243a048c119004901d601d804280db24b402ac48502a9010e0218880808b0fb40124043838a009c39c871d0cc2199c40289d8806b2de419b82d306f62e9c4fc8bc9063100a62ee8024803f088c180401d874603da001c0030b8621d44258a8300fa007407d80f111ce05ac094801f04ee0e0c0c1866d06ce3ba200fca8d000500760018a83109621d42e18017003a280c000817300e9007600187bb02fe21d40fd8b3100ca09dc00e40038006019475c81a0800b1eec0224003800600140f3837e803b29141bf40058006005c16080050c0a18343b5801d082a1c2200ec7bb0aa21ef42a384c0800b0b0416187bb00a209ec0ce8005003a1542002c0030582014413d819d000a00940af81a112ce09e400b804f09e21434289874700520c9411083370daa095c00f8a09021a1de2014c1a112ce0df416281db04ce095c33f810d0281007e40c882f151620ca002c7bb02ee16a2001c96304ce000c002833b12c6000c00f80bb156a028c057401f8006258c13d8ab500a100161c1818704f60142001c0ed009e2e440018967033a38540d087bb01f223845998541003e1ed41bf830b06ce001407040038f76013c0768b910342259c133896301ee06241b883cb0246290400880a51c16143c2a785e9026a015400180bb1bf619dc19d80cb0b22267c3d4818b006a214c22f829701ae06ac0e5806c8007013c4b180ed034229040528e0b0a1e17a43dd8b9112ce04d402a80f707961fec2a780f3017e099c12f802907060ab43d4801f0896062c01a8853000609cc06b845f0356086414d81cf133e1eb46034029809e258c07681a114820294705850f0bd21eec5c88967026a015407b83cb024600a4079825f031203542cc80b7019616441bc80d708be05842d88091053a06a402140a5809e03b413380f304420f2c0ce8b9112ce258c35380fd141236641888309026a0c3404c80a506fe128c2a080ca821b07a411086d503de330a084c50d0e3d0266173807c809f17c4027406f821a1b0a034c1f305ad00ce03480f680371464287851509e2099c0378099006626b400d8491121a036c48981eb0c9e21d444e403389e2146407b806f0066272204cc0f7074625fa037c51901ee01bc1d189e70ff101be278806f021617dc25a8707088a043a037c09904ce146407b851509e222f42da806901d21034037887b0dde263436385c305d207a45ad85d715060ffc56482b100590266133851901ee143c27880990211043e28c80f709e216d4034840c821303dc45a88c10b6a01a40cb84f2820707c4178408b9252198c495400d801a022a079c00d0655039e0068396800b003400240e1801a042206fc00d12b9034600685d8819f00343f240c5801a370a05fc00d163902c60068a9a8147003413e40a1801a186203ec00d11b901ee16989b316f20cdc0e98a7680e722fc083883080c3031409a84a1069901460068654809f00342e2803b0e4e370c05187550df602844db82071305009601289e707e1011e2e688a880871a04023404186c20df41bf82db0e5629a419b82b3158605e407c856a807f0e9c07b4025804a148a01dc00d11a100d66cb8c0b07fa3672019c1ef00e5009633080428027016c0aa400d802618743298621001a0104101835903ae218a006c00d020a009430d861f0c4220ac3df8012801b004c30f8621042a194c0068033050e009430e861b0c42040a012c61f0c4200943308035105900963298035004a071422840358c3e004c310820c8067019400940258c3e1884090401b82162672009c0250026006c11c80248027004c00d800d04662b2a012c01b001a27dc009822d13dd006e00d8a111582055c09f8b2d06122a1200dc00d0bf6188400d8b2d06f608da00dc00d0c3618847864013804a004c01a801b001a18742ff85fb0c3618844e18597060e3c3200dc0330036004c30f8415141600ec52b8a6501e629fc09f8aba807700ec09c8a7e8077003458d830d043e2bba019c013007600cc4f0814f13d500ee30e861f0c4206d40ac8153147d00d60098653142200d42288139150a0c34006804f164100d60068b210c3a320c02740338c3a187c31081b4803703dc00d80f7001a1874310846f00762844590803f006a15d41ef824709ba2a14019858f009f087c57a40338bfe17ec3298595006604e4228403b8c3a186c3534025809e003430e861f0ca61884101857506b20f4c22c80248027099c4fd8b2d001a08e4587400d8026003430e861b0cf61a9c5084013802601ec216803a8027003407b807b0c36187c0098b59080222b2009c61f001a))) (q (q (ReplayFast.packedGroup 6 0x44c0348b7900be0554284872d0e8901a613380d11bc60c8202fc50b102602b4088805f000e13b45ba84e702f217240be819c80bf204c02f808080cb1ecc0aa4063869227f2030c26703d60bc45258af70d89017e03e802b016e171a02cc55115da1a12015c0b700a9005e00b815a8043005c02c401180ae170c030805f00561e240bf806300ae170c0288283000600142e182cb028e27f40c08135085632fc04b8011004201a4092405182e60142031cb5700ad00ae511800500ae07ec001805f005604840fa85c300ea018a014c14f0051018602b85c3000a018405e805f0afe030c0bf800303f60484031c0ef00a10186546805680bf05240c580570b8604d41658b7300a1015e00089c304ce052402b8267000a0c744924057826a0b2c19b8da8802f005c3ca402f805e29a40bb8794805f27f41338005010a29a40af802f00ae24940f589fe80af012c53d806d0f3e0ae403b404b85e21b3400b84fc805f1cac11f8173000a28540008159005e1214353402f8aae1104025802f0061012652586cd0986117201ec0a301e203740ab8a1c805f07c440e8102805303ec065871b021d005e4ff808f028d00360c4801d097100160068004801f14c4004c76513f9001600480ed000a098a006c0050012041400b8b850d05001608281a10f76000c0cd80e502ba001471a8e15005a003c0548797090a0a8c4738a20800b04140d080290676001408281a10006014422d8c7f01ca02a4032800d0b92066c004800b00922c0c4d0802f000226d42d18148801b000c0cd815d0342172407285510a1a143c22a8041001a014422d80a9001e05f40ba8044801b068447380ed0006194455a800d075900be017803d026e2f142b48bbc807b2e8c2b48baa805f04140a58139035a15a46644005820a153c00240158d4e04046b14005800a0dfc0d0819b037a2bb40648051036600f400780e50f8204f40be8179160500160d080e515da0012004c10516da0024083801500be03aa014c38300a2038c13d8062802b204c0d088e703362c0c09d4009821204145b681070f0600540148009134100a6083805f16da0414409834d0c12183c30b802701ce00a401781a1191a03e422d819b17222cca017c0730a6a015a014c09300522ec409b8bca805304140c6814b035900560848107020a1e0c4098b03061200a4017860f002a0d32017c10510262c0c083878316da00bc03080b9019a033c39e402f805200240178033185e28345dd4109820a153c1ae85511c3a306c09e4107820a272c0b0805f16da03ae09f866300af028c083809a802b189c29d400980120f041e486a68013002470e83c5077e015c5cb848d01d61fa409684770aee1132004c0010b56000402b80090d4e103c00a816502a5005602b8001081e0054084826700120e84095816582e20592095c79f13fa04fc548410981c2000c0844015890a03f420783b108361074000805700120e842e480f303da005407d817106650056095808f0dfe131c00a82b504721a240e98b7a821319940844057831e0efc4e18b6d00ae0d945b685a30cd624d202bc1910cd616745b6805683232db40c885a11275064633285a113a5063e0c78b6d0316060c4e986651275063e0c5814881ef103407b418d87fa03da0c5c5a701ed062628080f6830f0f6407b41838b6a03da0c0c51d150105f628e887e804b0fcc012417b87de00920bcc53f004905de0be802482eb128c01241738c9a0092057c2d3015d013602681dc8057016c015416f84ce15520b6c267114905ae133880282cf099c40a4161800621aa02dc51700b505760dd873c81d3099c074408d8b8602320acc1e916f2040206cc267090a03dc1e285c1075a036405a816e82af0e9407b41538ace07bc390415181ba028c0a28a488003000436a40138002004a039c00100e50066000801880170004005405b8002016a0a7c0010dd50166000805882930004218414780020cd20a1c0010da5050600086c8827f00044a14135800225aa097c001127d04a60008dd8824700043ad411d80021f7a08cc0010fd9045e00087e6821f00044d5410d800222fa084c001128903f6000897c81f7000442240f38002226a078c001113d038600089dc81bb00044c040d78002245206ac001135d032e0008910817f00043bf40a38002235a04dc001109101fe000888280db000442640558002026c55486d48097000444d88970b9a227a023c001110900c600088d7008e1e7a013c49d0049008e19b8038803f008400780230425000600080550096007c3dd8026803f00c400f80010b821abc6fa8426804f18e400f8031004e249400087390d8e170402582670d7a07a417881050019012e0188001003e028c0368485078a01fc227815500961abc42040a38062000400f85c10cc2071413386390cce22044fe807d122601544928baf023a13c40c08299139d00c60008283003d000600f80010c9a21d40514001803e028c4118025000207a43308639004e1ce439480bf00622e3c065879f115221f446640cb804a009c39c870f0d8e099c76686690cce251c4ec89c112262a7c6e040bf803e000405181e9003e086c01387390d8e208c33082670c7202fc3338925149629bc42340bf8c7202de0018744814718e44ff801f0cc2000405180270e721b1c29481e904ce18e433389fd0e8a) (ReplayFast.packedGroup 6 0x99c2ab816f000f000400480cb02da07bc353863b1521000e002800d0012001c008800b124a000c00980150a6a198c01440158026002c001800913fa00344928005022e038404d80d704ce01a40438001032a0372009c099001727fc00980410012003c006801513fa249400581e911de0402005c267000a0bc436286d102860b440058094802b00540a34013802a051c004800f000e18d4060826700221254002801703d61e540a182f10b7a1b2c29a86b10026038200bc00d1249004e0f584850572060c0094015802a2f241b4837e802b00241338005001a001c02c8513002e006423f801f0002080c353801502ae2874018401f802e002400380590a26006455b800f0c6a156c05d80668033111c55b800d001e18d41338011000a008423784730ab602ec2cd40178012001c22380590a26007c00c800d001e18d4060826700220014342868f0d1a1234072802100461abc0be819d016a005a011c0090a26001c00786350182096401986488043000410181010d4e358429a803c803f1a2c02c40198012001c02c8513167500460048007008d003e00880570012001c17e80570292003400480070316003c16581351ac6006411786c106ed00660a4818b0012001c6dd8187021a07ac03f400f8292062c0068009000e387c1488019030e0434007810e8033001465e88c700663092007c009000e003470f829100ae05240c5800f000a07a400c81490012001c078807f0ba2061c0d88dba8033099c15c82f10d961ac4009c03300a5003e004806b01b1003600480ed00b6001c00f83370012099c076805b001a127c00789c3059604d46d4400f96f21584050400d866e00245cd8085170a03b424280af001a020c05f801902450036013801280131d14004800d001e168c2d5814900460002007c00d0042002400780f105721d145bc89b3004a00ac0068745066e03b401c8134804b1d14006833716f2008413380ed001e009455b802d007207dc0428dd7161a04bc6c4402d801e00243a2800d16f226cc01080f1057200ae00085df0e56035c0a689fc804b1d1400683370042099c004800f01e20ae46c7400d801a240c004400f8012198c012800f149203743a2800d124a322400080090b5603b4002802b0b7e27f2015c4930922024406a402580221d12010c6630011003e3a2800d0be22492006c00d0012198c0948745000a003c06e8a15000227f42ab816e801f099c004800f13fe00843ca8745000a07ac589809e801f0034004866302521d1400282e5002203140a88a4b0002099c2e1800e801b0b4401082e500121d14341812104ce292c175866314e61b3408c80d50986009407880110056051c0a8800d000200dc077808c8057031424281d4804b0084172868304ce002416882eb0d9601c43318795013e03742428033030603a2010c74500061d14004866313fe001413381eb05720bc43658071018e09b4044819d025e057c3a28005005605dc4fe8061028d002e4068344801300245258745000a00843cf803505061704079807d0196009450a800b1bea37244fe85d30c2205cc120814f121a1bf42f5810f07420d542a28389005a387c3e940258e8a00843cf8a4b01f6099c2e0807d01960a0c07980051db21b14368890d021e010c0ba817913fa169401240438da205a40314035801200843cf8745000a292c0008035008603ec02280cb007603cc13384fb005e01240814045821e1e7c0a7890c808700043cf8005009e015413380f30282032c4fe8241012a20342f54035800200843cf8745000a292c02f80cb006a002c13381790dfa121401f403580421e7c3a28a4b00be032c1688057000203ec01a8173012205e4062803f008a050427887d0806b03ec3a28a4b00be032c010879f092605a401a826701c21974037403581f61e7c002814f0b7900862f88744803f00d402b400994961d14002804300121fcc08740098e8a01d40048021009604743a2801f01d9010e025874500ea002401080ed023a013400fcb79170a0cdc4d981f70086007c08f404d8e0237fc3838479009605243a280750012038407e810f00ee0084079802f019615644fe404b8e8a01d40048023804603b2010cc890021002603a8745000a292c3cf80090022170c0a7800f80a2124c501889103d20e8451540098f3e1d140028a4b01fa03cc00485f504ce29cc175810f0d8a1b340268dff090e130c065800d00da04543ca800f00150026079879f03d61e7c3a2800500120b44065804104ce29a407d815f0095002607e8a4b004200743cf8745000a038417786c51bfe01e4087804d00da032c2498b630cae002203cc4910c5210ba036c50d02f21542010c79f0e8a00140708a4b00da0bbc03c86cd021e130c59c8179001602ac010406d8bee01b425b4035806a131403d40758e8a000400280fd1496051403a879e80ef14844fe40758002001402b80ed00ea27f433e81e916f101d624884930122043a039c9fd02ce2492036c267143101160ba8025008a1a6c1f44065814e15ca009c01300c901a62d5816c80cb05ec573802480bf01f4173804d809a01043a2404d8c6e0b6c3a28a6914ea0d840598323026204cc60c802e802703d40c288eb024d001e285805f09da0f144a48013000e204c02686f502221eec563809c80bf18dc003849b00be055403288c50236)) (q (ReplayFast.packedGroup 4 0x60058001000e00840018023092213dc3148029005a0034008801503d6034c01786c50742007401f801f00322aa4670800f0aa62d8a008c00b001a001c014802d0042000c01184f70922004400c8b5701fe003a008c00b004207bc01f802e801b198c00040078cca000600180010026008c01480108003002c01082e50cd6286c24884f701fe00a4489802b005a0004019803b113a001c0f580d3005e1b2c1d0803f0d62272402985c111220032008c00b00420b94016802b002e17d41688025000205bc5548010802f002c0c18033004213dc00d80e90dde005c01880250076009c00e80f68063002c07f8020805f099c06d401b84ce26c2000c01b0001001e0038162805b29b4000402b9bfa0002014c6310001009e0038920804b001c4724023800e022a010c0071245007e003891c8033001c49b4017800e219200ac00710c1004e00389468023001c49c400f800e238a006c1830316274a005c0070002001402e40099156001e4f38000800b2c5c00040038e7600063a2800101320004001802e80030024001802702e60014007800d0002002c4fe82670c6a02c406f80f3023a1e7c065800702d6090439185b7056a019401980a501122ca446386488017003400089ff00e6050a000c0090006009c0b98005001a249443a89fd0002) (ReplayFast.packedGroup 0 0x500160024000810b0041000600080050011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27605 : (runProg 6 (evenMask 217) (s27605,get4 s27605 0) p27605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27605 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4935,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z911 u84 84),Z5998,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1827,Z6838,Z1827,Z1827⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5282 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),Z6220,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z7043,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3373⟩,⟨⟨(R u65 Z430 65),Z5564,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1368 91),Z6464,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u12 Z2257 12),(R Z7318 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3707⟩,⟨⟨Z647,(R Z5752 u127 127),Z647,Z647⟩,⟨(R (R Z1657 u80 80) u128 128),Z6720,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2612 u116 116),(R Z7641 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4987 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z977 20),Z6052,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1862 104),Z6865,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z292,Z5330,Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z6288 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z7095,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3454⟩,⟨⟨(R Z489 u76 76),(R Z5607 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1392 91),(R Z6526 u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7442 u80 80) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3780⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5792 u117 117),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1712,(R Z6749 u80 80),Z1712,Z1712⟩,⟨(R u20 Z2670 20),Z7753,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5052 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R Z6112 u80 80),Z1032,Z1032⟩,⟨(R Z1921 u117 117),Z6897,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3107⟩,⟨⟨(R u71 Z325 71),(R Z5389 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R (R Z6342 u80 80) u116 116),Z1210,Z1210⟩,⟨(R Z2183 u110 110),(R Z7168 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3534⟩,⟨⟨(R u12 Z552 12),(R Z5648 u117 117),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1459,Z6602,Z1459,Z1459⟩,⟨(R u112 Z2429 112),Z7498,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3868⟩,⟨⟨(R u71 Z749 71),(R Z5853 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,(R Z6782 u80 80),Z1753,Z1753⟩,(R u126 Z2815 126),Z4686⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5244 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z6172,Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6962,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u71 Z361 71),(R Z5517 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z6408,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R Z7225 u116 116),Z2230,Z2230⟩,Z3641⟩,⟨⟨Z602,(R Z5699 u120 120),Z602,Z602⟩,⟨(R u91 Z1580 91),Z6660,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2547 121),(R Z7564 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4248⟩,⟨⟨(R u65 Z853 65),Z5958,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6805,Z1791,Z1791⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4726 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4950,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z916 u84 84),Z6008,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1834,Z6844,Z1834,Z1834⟩,(R u121 Z2956 121)⟩,⟨⟨Z247,Z5301,Z247,Z247⟩,⟨Z1129,Z6232,Z1129,Z1129⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7064,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3382⟩,⟨⟨(R u12 Z453 12),(R Z5577 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1373 91),Z6484,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2270,Z7324,Z2270,Z2270⟩,Z3713⟩,⟨⟨Z652,Z5766,Z652,Z652⟩,⟨(R u1 Z1666 1),Z6730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z7651,Z2623,Z2623⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5018 u120 120),Z35,Z35⟩,⟨(R u20 Z981 20),Z6068,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1876,(R Z6872 u116 116),Z1876,Z1876⟩,(R u57 Z3030 57)⟩,⟨⟨Z296,(R Z5348 u117 117),Z296,Z296⟩,⟨(R u71 Z1169 71),(R Z6300 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z7101,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472⟩,⟨⟨Z493,(R Z5622 u120 120),Z493,Z493⟩,⟨Z1407,Z6548,Z1407,Z1407⟩,⟨(R Z2342 u110 110),(R (R Z7451 u80 80) u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3803⟩,⟨⟨(R u7 Z713 7),(R Z5812 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,Z6754,Z1729,Z1729⟩,⟨Z2678,(R Z7768 u116 116),Z2678,Z2678⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5056 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,Z6124,Z1046,Z1046⟩,⟨Z1931,Z6920,Z1931,Z1931⟩,(R Z3121 u116 116)⟩,⟨⟨(R u71 Z329 71),Z5406,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6356,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2188 u110 110),(R Z7188 u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3566⟩,⟨⟨(R u12 Z556 12),(R Z5652 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6616,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2438,Z7508,Z2438,Z2438⟩,Z3967⟩,⟨⟨(R u12 Z775 12),(R (R Z5861 u120 120) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1758,(R Z6789 u80 80),Z1758,Z1758⟩,Z2825,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5249,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6180,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6976,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5527,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6420,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2238,(R Z7255 u116 116),Z2238,Z2238⟩,Z3647⟩,⟨⟨Z609,(R (R Z5706 u120 120) u127 127),Z609,Z609⟩,⟨(R u91 Z1585 91),(R Z6694 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2576,(R Z7586 u116 116),Z2576,Z2576⟩,Z4369⟩,⟨⟨Z864,Z5968,Z864,Z864⟩,⟨Z1805,Z6810,Z1805,Z1805⟩,Z2885,(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4969,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R Z6022 u116 116),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1846,Z6848,Z1846,Z1846⟩,(R u121 Z2960 121)⟩,⟨⟨Z268,Z5305,Z268,Z268⟩,⟨(R u7 Z1139 7),Z6248,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z7075 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388⟩,⟨⟨Z473,(R Z5584 u120 120),Z473,Z473⟩,⟨(R u91 Z1377 91),Z6496,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2276,Z7342,Z2276,Z2276⟩,Z3737⟩,⟨⟨Z663,(R Z5780 u120 120),Z663,Z663⟩,⟨(R u65 Z1694 65),Z6737,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z7696,Z2659,Z2659⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5027,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z985 20),Z6092,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1893,(R Z6883 u116 116),Z1893,Z1893⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u7 Z316 7),(R Z5360 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z6312 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7129,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3512⟩,⟨⟨(R u91 Z535 91),Z5630,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z6568,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2401,(R Z7471 u80 80),Z2401,Z2401⟩,Z3830⟩,⟨⟨(R u7 Z720 7),(R Z5828 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,Z6761,Z1740,Z1740⟩,⟨Z2683,Z7799,Z2683,Z2683⟩,Z4616⟩⟩,⟨⟨⟨Z88,Z5222,Z88,Z88⟩,⟨Z1054,Z6136,Z1054,Z1054⟩,⟨(R u104 Z1951 104),(R Z6942 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z333 71),(R (R Z5414 u117 117) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z6368,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,(R Z7195 u80 80),Z2200,Z2200⟩,Z3589⟩,⟨⟨(R u12 Z560 12),Z5670,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R Z1497 u94 94),Z6632,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z7515,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z4084⟩,⟨⟨(R u1 Z817 1),(R Z5866 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,Z6794,Z1762,Z1762⟩,Z2830,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5266,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1105,Z6194,Z1105,Z1105⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6988,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3321⟩,⟨⟨(R u1 Z398 1),(R Z5538 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6436,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2242,Z7275,Z2242,Z2242⟩,Z3656⟩,⟨⟨Z623,Z5723,Z623,Z623⟩,⟨Z1606,(R Z6710 u116 116),Z1606,Z1606⟩,⟨(R (R Z2586 u54 54) u58 58),Z7591,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4388⟩,⟨⟨Z882,Z5976,Z882,Z882⟩,⟨Z1815,Z6817,Z1815,Z1815⟩,(R u57 Z2941 57),Z4923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4977,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),Z6036,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1853,Z6859,Z1853,Z1853⟩,(R u121 Z2964 121)⟩,⟨⟨Z287,(R (R Z5309 u117 117) u127 127),Z287,Z287⟩,⟨(R u7 Z1146 7),Z6264,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),Z7083,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3441⟩,⟨⟨Z485,(R Z5595 u120 120),Z485,Z485⟩,⟨(R u91 Z1388 91),Z6512,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2285 112),(R (R Z7409 u80 80) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3763⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5785 u117 117) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),Z6744,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),(R Z7746 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5043 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z989 20),Z6104,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1899,Z6888,Z1899,Z1899⟩,Z3071⟩,⟨⟨(R u71 Z320 71),(R Z5379 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1195 20),(R Z6328 u80 80),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7154,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3524⟩,⟨⟨(R u12 Z548 12),(R Z5642 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1424 91),Z6588,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2423 u48 48),Z7490,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3859⟩,⟨⟨(R u71 Z742 71),(R (R Z5834 u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z6775,Z1746,Z1746⟩,⟨Z2735,(R Z7830 u116 116),Z2735,Z2735⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5227,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1073 u117 117),Z6160,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1963 104),(R Z6957 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u64 Z3219 64)⟩,⟨⟨(R u7 Z337 7),Z5509,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),Z6392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z7204,Z2220,Z2220⟩,Z3611⟩,⟨⟨(R u12 Z564 12),(R Z5679 u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1574 u27 27),(R Z6646 u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2518 57),Z7521,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z6798,Z1773,Z1773⟩,Z2840,(R (R Z4720 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5275,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z6204,Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R Z6999 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326⟩,⟨⟨(R u65 Z422 65),Z5551,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),Z6448,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2250,(R Z7303 u80 80),Z2250,Z2250⟩,Z3674⟩,⟨⟨Z631,(R Z5748 u117 117),Z631,Z631⟩,⟨Z1637,(R Z6716 u80 80),Z1637,Z1637⟩,⟨(R Z2607 u116 116),Z7596,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4404⟩,⟨⟨Z907,Z5988,Z907,Z907⟩,⟨Z1820,Z6829,Z1820,Z1820⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4936 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z912 u84 84),Z6000,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1828,Z6840,Z1828,Z1828⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5283,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z6224,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z7049,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3375⟩,⟨⟨(R u65 Z431 65),(R Z5565 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),Z6468,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u12 Z2258 12),Z7320,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3708⟩,⟨⟨Z649,(R Z5758 u120 120),Z649,Z649⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6721,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2613,Z7644,Z2613,Z2613⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4990 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z978 20),Z6056,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1868 u116 116),Z6866,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u57 Z3019 57)⟩,⟨⟨Z293,(R Z5336 u117 117),Z293,Z293⟩,⟨(R u71 Z1163 71),Z6292,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z7096,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3456⟩,⟨⟨(R Z490 u76 76),(R Z5614 u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1393 91),(R Z6528 u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7445 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3782⟩,⟨⟨Z705,Z5794,Z705,Z705⟩,⟨Z1723,Z6750,Z1723,Z1723⟩,⟨(R u20 Z2673 20),(R Z7757 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5053 u117 117) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z6114,Z1038,Z1038⟩,⟨(R Z1922 u117 117),(R Z6899 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u71 Z326 71),Z5395,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R (R Z6344 u80 80) u116 116),Z1222,Z1222⟩,⟨(R Z2185 u110 110),(R Z7170 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3550⟩,⟨⟨(R u12 Z553 12),(R (R Z5649 u117 117) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1461,Z6604,Z1461,Z1461⟩,⟨(R u112 Z2431 112),(R Z7499 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3875⟩,⟨⟨(R u71 Z751 71),(R Z5854 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,(R Z6783 u80 80),Z1754,Z1754⟩,(R u126 Z2816 126),Z4688⟩⟩,⟨⟨⟨Z141,Z5245,Z141,Z141⟩,⟨Z1079,(R Z6174 u80 80),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6964,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u71 Z363 71),(R Z5518 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z6410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z7246 u116 116),Z2233,Z2233⟩,Z3642⟩,⟨⟨Z603,Z5700,Z603,Z603⟩,⟨Z1581,Z6664,Z1581,Z1581⟩,⟨(R u121 Z2548 121),(R Z7566 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4264⟩,⟨⟨(R u65 Z854 65),Z5960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z6807,Z1794,Z1794⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4727 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4951 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z6014,Z917,Z917⟩,⟨Z1838,Z6845,Z1838,Z1838⟩,(R u121 Z2957 121)⟩,⟨⟨Z262,(R Z5302 u127 127),Z262,Z262⟩,⟨(R u7 Z1132 7),(R Z6236 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z7067,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3384⟩,⟨⟨(R u12 Z456 12),(R Z5578 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1374 91),(R Z6488 u116 116),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2271,Z7325,Z2271,Z2271⟩,Z3715⟩,⟨⟨Z653,Z5777,Z653,Z653⟩,⟨(R u1 Z1672 1),Z6731,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7689,Z2632,Z2632⟩,(R Z4459 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5019,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z982 20),Z6072,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1879,Z6878,Z1879,Z1879⟩,(R u57 Z3032 57)⟩,⟨⟨Z297,(R Z5349 u120 120),Z297,Z297⟩,⟨(R u71 Z1171 71),(R Z6304 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R Z7105 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3473⟩,⟨⟨(R u12 Z494 12),(R Z5624 u127 127),(R u12 Z494 12),(R u12 Z494 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z6560,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R Z2344 u110 110),(R Z7461 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3806⟩,⟨⟨(R u7 Z714 7),(R Z5814 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,Z6756,Z1734,Z1734⟩,⟨(R u20 Z2679 20),Z7769,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z4598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5198,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,Z6128,Z1047,Z1047⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6925,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z5407 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),Z6358,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2189,(R Z7189 u80 80),Z2189,Z2189⟩,Z3568⟩,⟨⟨(R u12 Z557 12),Z5661,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1487,Z6620,Z1487,Z1487⟩,⟨Z2440,(R Z7510 u116 116),Z2440,Z2440⟩,Z4060⟩,⟨⟨(R Z782 u48 48),(R Z5862 u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1759,(R Z6790 u80 80),Z1759,Z1759⟩,Z2826,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5255 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6184,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6978,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5529 u120 120),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6424,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2239,Z7265,Z2239,Z2239⟩,Z3649⟩,⟨⟨Z615,(R Z5707 u127 127),Z615,Z615⟩,⟨(R u91 Z1590 91),(R Z6696 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7588,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4376⟩,⟨⟨(R u20 Z875 20),(R Z5970 u80 80),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1808,Z6811,Z1808,Z1808⟩,(R u64 Z2887 64),(R Z4731 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4971,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z6024 u116 116),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z6849,Z1848,Z1848⟩,(R u121 Z2961 121)⟩,⟨⟨Z269,(R Z5306 u127 127),Z269,Z269⟩,⟨(R u7 Z1141 7),Z6252,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z7078 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨Z476,(R (R Z5585 u120 120) u127 127),Z476,Z476⟩,⟨(R u91 Z1378 91),Z6500,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 Z2279 112),Z7359,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3738⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5782 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z6738,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R Z7732 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5031,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z986 20),(R Z6096 u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1894,Z6884,Z1894,Z1894⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z317 7),Z5371,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,(R Z6316 u80 80),Z1177,Z1177⟩,⟨(R (R Z2159 u46 46) u58 58),Z7131,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3515⟩,⟨⟨(R u91 Z538 91),(R Z5631 u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u20 Z1412 20),Z6572,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2412,(R (R Z7472 u80 80) u116 116),Z2412,Z2412⟩,Z3833⟩,⟨⟨(R u7 Z722 7),(R Z5829 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R Z6762 u116 116),Z1741,Z1741⟩,⟨(R u20 Z2684 20),(R Z7801 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,Z6144,Z1060,Z1060⟩,⟨(R u104 Z1953 104),Z6946,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u126 Z3204 126)⟩,⟨⟨Z334,(R Z5415 u120 120),Z334,Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6372,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2206,(R Z7198 u80 80),Z2206,Z2206⟩,Z3591⟩,⟨⟨(R u12 Z561 12),(R Z5671 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1498 u94 94),Z6638,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2507,Z7516,Z2507,Z2507⟩,Z4088⟩,⟨⟨(R u1 Z823 1),(R (R Z5867 u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z6795,Z1763,Z1763⟩,Z2833,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5267 u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1106,Z6196,Z1106,Z1106⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6990 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3322⟩,⟨⟨(R u65 Z415 65),(R Z5539 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z6440,Z1317,Z1317⟩,⟨Z2244,(R Z7276 u116 116),Z2244,Z2244⟩,Z3661⟩,⟨⟨Z625,(R Z5724 u127 127),Z625,Z625⟩,⟨Z1614,(R Z6712 u116 116),Z1614,Z1614⟩,⟨Z2592,Z7593,Z2592,Z2592⟩,Z4390⟩,⟨⟨Z895,Z5980,Z895,Z895⟩,⟨Z1816,Z6818,Z1816,Z1816⟩,(R u57 Z2945 57),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4978 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),Z6040,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z1855 104),Z6860,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z288,(R Z5310 u120 120),Z288,Z288⟩,⟨(R u7 Z1148 7),Z6268,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z7084,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3443⟩,⟨⟨Z486,(R Z5597 u127 127),Z486,Z486⟩,⟨(R u91 Z1389 91),Z6518,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2292 u76 76),(R Z7412 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3775⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5786 u120 120),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z6745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z7747,Z2665,Z2665⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5045,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z990 20),Z6106,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1902,Z6890,Z1902,Z1902⟩,(R u64 Z3089 64)⟩,⟨⟨(R u71 Z321 71),Z5380,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R Z6334 u80 80),Z1197,Z1197⟩,⟨Z2166,Z7155,Z2166,Z2166⟩,Z3528⟩,⟨⟨(R u12 Z549 12),(R Z5644 u120 120),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u91 Z1427 91),Z6592,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2425 u48 48),Z7491,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3861⟩,⟨⟨(R u71 Z745 71),(R Z5835 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,(R Z6777 u116 116),Z1749,Z1749⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7832 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5231 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1074 u117 117),(R Z6162 u116 116),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z1966 104),Z6959,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u7 Z339 7),Z5510,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6394 u116 116),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2222,Z7205,Z2222,Z2222⟩,Z3613⟩,⟨⟨(R u12 Z565 12),Z5693,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1577,(R Z6648 u116 116),Z1577,Z1577⟩,⟨(R u121 Z2535 121),Z7523,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4116⟩,⟨⟨(R u65 Z847 65),(R (R Z5871 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z6799,Z1787,Z1787⟩,Z2850,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5276 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z6208,Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z7038 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3328⟩,⟨⟨(R u65 Z424 65),(R Z5556 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),Z6452,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u12 Z2251 12),(R Z7304 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3675⟩,⟨⟨Z632,(R (R Z5749 u117 117) u127 127),Z632,Z632⟩,⟨(R (R Z1654 u94 94) u128 128),Z6717,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2608 u116 116),(R Z7632 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4406 u117 117)⟩,⟨⟨Z908,Z5990,Z908,Z908⟩,⟨Z1821,Z6830,Z1821,Z1821⟩,(R u121 Z2949 121),Z4929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4948 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z6002,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1832,Z6841,Z1832,Z1832⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5284 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R Z6226 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z7051 u116 116),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3378⟩,⟨⟨Z440,Z5572,Z440,Z440⟩,⟨(R u91 Z1370 91),Z6472,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u12 Z2262 12),Z7321,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3710⟩,⟨⟨Z650,Z5759,Z650,Z650⟩,⟨Z1659,Z6724,Z1659,Z1659⟩,⟨Z2619,Z7645,Z2619,Z2619⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4994,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z979 20),Z6060,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1871,(R Z6867 u116 116),Z1871,Z1871⟩,(R u57 Z3020 57)⟩,⟨⟨Z294,(R Z5337 u120 120),Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z6294 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z7097,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3469⟩,⟨⟨Z491,Z5615,Z491,Z491⟩,⟨Z1394,Z6532,Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7446 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3783⟩,⟨⟨(R u7 Z707 7),(R Z5795 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,Z6751,Z1724,Z1724⟩,⟨(R u20 Z2675 20),(R Z7764 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5054 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,Z6116,Z1041,Z1041⟩,⟨(R Z1923 u117 117),Z6900,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 Z327 71),(R Z5404 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z6348 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,Z7175,Z2186,Z2186⟩,Z3563⟩,⟨⟨(R u12 Z554 12),(R Z5650 u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6608,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 Z2432 112),Z7500,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3881⟩,⟨⟨(R Z754 u80 80),Z5855,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1755,(R Z6785 u80 80),Z1755,Z1755⟩,(R u126 Z2818 126),(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z5246 u127 127),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1082,(R Z6176 u80 80),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6965,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5520 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1288,Z6412,Z1288,Z1288⟩,⟨Z2236,Z7249,Z2236,Z2236⟩,Z3644⟩,⟨⟨Z605,(R (R Z5702 u117 117) u120 120),Z605,Z605⟩,⟨Z1582,(R Z6668 u116 116),Z1582,Z1582⟩,⟨(R Z2556 u117 117),Z7568,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4276⟩,⟨⟨(R u65 Z856 65),Z5962,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z6808,Z1797,Z1797⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4728 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4967,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z943 u27 27),Z6016,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1844 u40 40),(R Z6846 u116 116),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u121 Z2958 121)⟩,⟨⟨Z265,(R Z5303 u117 117),Z265,Z265⟩,⟨(R u7 Z1135 7),Z6240,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z7072 u80 80),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,Z3385⟩,⟨⟨Z459,(R Z5580 u127 127),Z459,Z459⟩,⟨(R u91 Z1375 91),Z6492,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 Z2273 112),Z7326,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3733⟩,⟨⟨Z654,(R Z5778 u127 127),Z654,Z654⟩,⟨(R u65 Z1689 65),(R Z6733 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z7691,Z2655,Z2655⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5020 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z983 20),Z6076,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1885,(R Z6879 u116 116),Z1885,Z1885⟩,(R u121 Z3046 121)⟩,⟨⟨Z298,Z5350,Z298,Z298⟩,⟨(R u71 Z1172 71),(R Z6308 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,Z7107,Z2131,Z2131⟩,Z3501⟩,⟨⟨(R Z519 u27 27),(R Z5628 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u20 Z1409 20),(R Z6562 u116 116),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2345 u110 110),(R Z7465 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3823⟩,⟨⟨(R u7 Z716 7),(R (R Z5815 u120 120) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z6757,Z1735,Z1735⟩,⟨(R u20 Z2681 20),(R Z7774 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5206,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z6130,Z1049,Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),Z6928,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z331 71),(R Z5411 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6360,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2196,(R Z7192 u80 80),Z2196,Z2196⟩,Z3569⟩,⟨⟨(R u12 Z558 12),Z5663,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R Z1495 u94 94),(R Z6622 u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2453 u127 127),Z7512,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z4069⟩,⟨⟨Z811,(R (R Z5863 u117 117) u120 120),Z811,Z811⟩,⟨Z1760,(R (R Z6791 u80 80) u116 116),Z1760,Z1760⟩,Z2827,Z4704⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5256,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6188,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6980 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3318⟩,⟨⟨Z387,(R Z5531 u127 127),Z387,Z387⟩,⟨(R Z1312 u58 58),Z6428,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2240,Z7269,Z2240,Z2240⟩,Z3651⟩,⟨⟨Z620,Z5715,Z620,Z620⟩,⟨(R u91 Z1591 91),Z6700,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7589,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z4380⟩,⟨⟨(R u20 Z877 20),(R Z5972 u80 80),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1813,Z6815,Z1813,Z1813⟩,(R u57 Z2939 57),(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4975 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),Z6028,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z1849 104),(R Z6854 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u121 Z2962 121)⟩,⟨⟨Z270,(R (R Z5307 u117 117) u120 120),Z270,Z270⟩,⟨(R u7 Z1143 7),Z6256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R Z7080 u80 80) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425⟩,⟨⟨Z483,(R Z5586 u127 127),Z483,Z483⟩,⟨(R u91 Z1379 91),Z6504,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2280 112),(R Z7360 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3754⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5783 u117 117) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z6740,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R Z7739 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5032 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z987 20),Z6100,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1895,(R Z6886 u80 80),Z1895,Z1895⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z318 71),(R Z5372 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z6320 u80 80),Z1182,Z1182⟩,⟨(R Z2160 u58 58),Z7133,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3519⟩,⟨⟨(R Z541 u76 76),Z5638,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z6576,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2413,(R (R Z7484 u80 80) u116 116),Z2413,Z2413⟩,Z3840⟩,⟨⟨(R u7 Z723 7),(R Z5831 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z6764 u80 80),Z1743,Z1743⟩,⟨(R u20 Z2685 20),(R Z7813 u116 116),(R u20 Z2685 20),(R u20 Z2685 20)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5225,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,Z6148,Z1070,Z1070⟩,⟨(R u104 Z1954 104),Z6948,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u7 Z335 7),(R (R Z5416 u120 120) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),Z6376,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R (R Z7200 u80 80) u116 116),Z2207,Z2207⟩,Z3608⟩,⟨⟨(R u12 Z562 12),(R Z5677 u120 120),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1553,Z6640,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7518,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4092⟩,⟨⟨(R u65 Z840 65),(R Z5868 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z6796,Z1764,Z1764⟩,Z2836,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5268,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1108,Z6200,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6993,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3324⟩,⟨⟨(R u65 Z418 65),Z5542,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,(R Z6442 u116 116),Z1322,Z1322⟩,⟨Z2245,(R Z7288 u116 116),Z2245,Z2245⟩,Z3663⟩,⟨⟨Z628,Z5730,Z628,Z628⟩,⟨(R u64 Z1616 64),Z6713,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2596,Z7594,Z2596,Z2596⟩,Z4392⟩,⟨⟨Z897,Z5984,Z897,Z897⟩,⟨Z1817,Z6819,Z1817,Z1817⟩,(R u57 Z2946 57),Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4979,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z975 20),(R Z6044 u80 80),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u104 Z1857 104),(R Z6861 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z290,(R (R Z5311 u120 120) u127 127),Z290,Z290⟩,⟨(R u7 Z1149 7),Z6272,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z7085,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3446⟩,⟨⟨(R Z487 u76 76),(R Z5605 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1390 91),Z6520,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2295,(R Z7413 u80 80),Z2295,Z2295⟩,Z3776⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5787 u120 120) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z6746 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2667,Z7751,Z2667,Z2667⟩,Z4514⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5047 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z996 20),Z6108,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1919,Z6891,Z1919,Z1919⟩,Z3091⟩,⟨⟨(R u71 Z322 71),(R Z5381 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1200 20),(R Z6336 u80 80),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2171,(R Z7156 u116 116),Z2171,Z2171⟩,Z3531⟩,⟨⟨(R u12 Z550 12),(R Z5646 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z6596 u116 116),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2427,Z7494,Z2427,Z2427⟩,Z3863⟩,⟨⟨(R u71 Z746 71),(R (R Z5836 u120 120) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R Z6779 u80 80),Z1750,Z1750⟩,(R (R Z2741 u54 54) u61 61),Z4676⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5233,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1075 u117 117),(R Z6164 u116 116),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1975 u110 110),Z6960,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u7 Z340 7),Z5512,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6400,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2224,(R Z7213 u116 116),Z2224,Z2224⟩,Z3620⟩,⟨⟨(R u12 Z566 12),(R Z5695 u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1578 u27 27),Z6652,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2541 121),Z7524,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4224⟩,⟨⟨(R u65 Z849 65),(R (R Z5872 u120 120) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z6803,Z1788,Z1788⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5277,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,Z6212,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z7040,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3337⟩,⟨⟨(R u65 Z427 65),Z5561,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),Z6456,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u12 Z2252 12),Z7307,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3677⟩,⟨⟨Z635,(R Z5750 u120 120),Z635,Z635⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6718,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2610 u116 116),Z7633,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4408 u117 117)⟩,⟨⟨Z909,Z5992,Z909,Z909⟩,⟨Z1822,Z6832,Z1822,Z1822⟩,(R u121 Z2950 121),(R Z4933 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4949 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z914 u84 84),Z6004,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1833,Z6842,Z1833,Z1833⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5290,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),(R Z6228 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2069 104),Z7061,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3380⟩,⟨⟨(R u12 Z452 12),Z5575,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1372 91),Z6480,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2269 112),Z7322,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3712⟩,⟨⟨Z651,(R Z5760 u127 127),Z651,Z651⟩,⟨(R u1 Z1663 1),(R Z6729 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R Z7650 u116 116),Z2620,Z2620⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5017 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z980 20),Z6064,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1873,Z6868,Z1873,Z1873⟩,(R u57 Z3021 57)⟩,⟨⟨Z295,Z5338,Z295,Z295⟩,⟨(R u71 Z1167 71),(R Z6296 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z7100,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471⟩,⟨⟨(R Z492 u76 76),(R Z5616 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u20 Z1405 20),Z6536,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7449 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3801⟩,⟨⟨(R u7 Z710 7),(R Z5810 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z6753,Z1726,Z1726⟩,⟨(R u20 Z2676 20),(R Z7766 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4566⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5055 u120 120) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z6120,Z1044,Z1044⟩,⟨Z1924,Z6919,Z1924,Z1924⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z5405 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6352,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),Z7184,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3564⟩,⟨⟨(R u12 Z555 12),(R (R Z5651 u120 120) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6614,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2434 112),Z7501,(R u112 Z2434 112),(R u112 Z2434 112)⟩,(R Z3963 u120 120)⟩,⟨⟨(R u12 Z770 12),(R Z5860 u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1757,(R Z6786 u80 80),Z1757,Z1757⟩,(R (R Z2821 u117 117) u120 120),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z5248,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1088,Z6178,Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z6969 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 Z366 71),Z5524,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1302,Z6416,Z1302,Z1302⟩,⟨Z2237,Z7253,Z2237,Z2237⟩,Z3645⟩,⟨⟨Z606,(R Z5705 u120 120),Z606,Z606⟩,⟨(R u91 Z1584 91),Z6672,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2560,Z7578,Z2560,Z2560⟩,(R Z4312 u127 127)⟩,⟨⟨Z859,Z5964,Z859,Z859⟩,⟨Z1799,Z6809,Z1799,Z1799⟩,(R (R Z2877 u117 117) u127 127),(R Z4729 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4968,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),Z6020,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z1845 104),Z6847,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 Z2959 121)⟩,⟨⟨Z267,(R Z5304 u120 120),Z267,Z267⟩,⟨(R u7 Z1137 7),Z6244,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z7074 u80 80),Z2083,Z2083⟩,Z3386⟩,⟨⟨Z472,(R (R Z5583 u117 117) u127 127),Z472,Z472⟩,⟨(R u91 Z1376 91),Z6494,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u112 Z2274 112),Z7331,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3735⟩,⟨⟨Z657,(R Z5779 u117 117),Z657,Z657⟩,⟨(R u65 Z1692 65),Z6735,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z7695 u116 116),Z2658,Z2658⟩,(R Z4465 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5021,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z984 20),Z6080,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1888,(R Z6881 u116 116),Z1888,Z1888⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z305 7),(R Z5351 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R Z6310 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z7126 u116 116),Z2136,Z2136⟩,Z3505⟩,⟨⟨(R u91 Z531 91),(R Z5629 u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u12 Z1410 12),(R Z6564 u116 116),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2346 u110 110),(R (R Z7466 u80 80) u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3824⟩,⟨⟨(R u7 Z719 7),(R Z5816 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1736,Z6760,Z1736,Z1736⟩,⟨(R u20 Z2682 20),(R Z7780 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5207 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1050,Z6132,Z1050,Z1050⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6939 u80 80),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z332 71),(R Z5413 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6362,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2198,(R Z7194 u80 80),Z2198,Z2198⟩,Z3570⟩,⟨⟨(R u12 Z559 12),(R Z5669 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1496 u94 94),Z6628,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7513,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z4076⟩,⟨⟨(R u1 Z814 1),(R Z5864 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z6793,Z1761,Z1761⟩,Z2828,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5257 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,Z6192,Z1103,Z1103⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6982,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3319⟩,⟨⟨(R u1 Z392 1),Z5537,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6434,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2241,(R Z7270 u116 116),Z2241,Z2241⟩,Z3653⟩,⟨⟨Z621,(R Z5716 u127 127),Z621,Z621⟩,⟨(R Z1603 u127 127),Z6708,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7590,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4384⟩,⟨⟨(R u20 Z879 20),Z5974,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1814,(R Z6816 u116 116),Z1814,Z1814⟩,(R u57 Z2940 57),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4976 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z972 20),Z6032,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 Z1851 104),Z6856,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2963 121)⟩,⟨⟨Z271,(R Z5308 u117 117),Z271,Z271⟩,⟨(R u7 Z1145 7),Z6260,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),(R Z7081 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3427⟩,⟨⟨Z484,Z5589,Z484,Z484⟩,⟨(R u91 Z1384 91),Z6508,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2282,(R Z7401 u80 80),Z2282,Z2282⟩,Z3756⟩,⟨⟨Z683,(R Z5784 u117 117),Z683,Z683⟩,⟨(R u65 Z1700 65),Z6741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),Z7745,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5035 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z988 20),Z6102,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1897,Z6887,Z1897,Z1897⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u71 Z319 71),(R Z5378 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1193 20),(R Z6324 u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7135 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3521⟩,⟨⟨(R u12 Z547 12),(R Z5640 u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1421 91),Z6580,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,Z7489,Z2418,Z2418⟩,Z3854⟩,⟨⟨(R u7 Z725 7),(R Z5833 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z6765,Z1744,Z1744⟩,⟨(R u20 Z2686 20),(R Z7828 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5226,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z6154,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1962 104),Z6955,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u64 Z3217 64)⟩,⟨⟨(R u7 Z336 7),(R Z5417 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),Z6380,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z7202,Z2219,Z2219⟩,Z3610⟩,⟨⟨(R u12 Z563 12),Z5678,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1557,Z6644,Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R Z7520 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4104⟩,⟨⟨(R u65 Z843 65),(R (R Z5869 u117 117) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6797,Z1765,Z1765⟩,Z2839,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z5274 u120 120),Z194,Z194⟩,⟨Z1114,Z6202,Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6994,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3325⟩,⟨⟨(R u65 Z421 65),(R Z5548 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R Z6444 u116 116),Z1328,Z1328⟩,⟨(R u12 Z2246 12),(R Z7300 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3666⟩,⟨⟨Z629,Z5741,Z629,Z629⟩,⟨Z1623,Z6715,Z1623,Z1623⟩,⟨Z2605,(R Z7595 u116 116),Z2605,Z2605⟩,Z4400⟩,⟨⟨Z899,Z5986,Z899,Z899⟩,⟨Z1818,Z6822,Z1818,Z1818⟩,(R u57 Z2947 57),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4983,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z976 20),Z6048,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1859,Z6863,Z1859,Z1859⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z291,(R Z5312 u127 127),Z291,Z291⟩,⟨(R u71 Z1158 71),Z6284,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R Z7093 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3451⟩,⟨⟨(R Z488 u76 76),Z5606,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1391 91),Z6524,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2310,(R (R Z7421 u80 80) u116 116),Z2310,Z2310⟩,Z3778⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5788 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1706,Z6748,Z1706,Z1706⟩,⟨Z2669,(R Z7752 u116 116),Z2669,Z2669⟩,Z4518⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5050 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z6110 u80 80),Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z6894,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u71 Z324 71),Z5388,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1206,(R Z6340 u80 80),Z1206,Z1206⟩,⟨Z2177,Z7162,Z2177,Z2177⟩,Z3533⟩,⟨⟨(R u12 Z551 12),(R (R Z5647 u117 117) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1447,Z6600,Z1447,Z1447⟩,⟨(R u112 Z2428 112),Z7495,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3866⟩,⟨⟨(R u71 Z748 71),(R Z5837 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,(R Z6780 u80 80),Z1752,Z1752⟩,(R (R Z2744 u54 54) u61 61),(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5234 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z6168,Z1076,Z1076⟩,⟨Z1977,Z6961,Z1977,Z1977⟩,Z3231⟩,⟨⟨(R u7 Z342 7),Z5513,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6404,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2225,Z7217,Z2225,Z2225⟩,Z3632⟩,⟨⟨Z599,Z5696,Z599,Z599⟩,⟨(R Z1579 u27 27),Z6658,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2542 121),(R Z7529 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4245⟩,⟨⟨(R u65 Z851 65),Z5956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z6804 u116 116),Z1790,Z1790⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5280,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),Z6218,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),Z7042,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372⟩,⟨⟨(R u65 Z428 65),(R Z5562 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u94 94),Z6460,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2256,Z7309,Z2256,Z2256⟩,Z3679⟩,⟨⟨Z646,(R (R Z5751 u120 120) u127 127),Z646,Z646⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6719,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2611,Z7639,Z2611,Z2611⟩,Z4416⟩,⟨⟨Z910,Z5996,Z910,Z910⟩,⟨Z1826,(R Z6837 u116 116),Z1826,Z1826⟩,(R u121 Z2951 121),(R Z4934 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27605 ok27605)
