import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 6789149501329412243482) (lf 57349)) (node (lf 15235063971) (lf 8486529180390187106332) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 136353669906516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 134705073422430) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 221195) (lf 10470088732) (lf 999889284209819684) (lf 221195)) (node (lf 783720904639398026) (lf 9150666019036560490540) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756131049668) (lf 1103475376321282056) (lf 129756131049668) (lf 129756131049668)) (node (lf 7584161873) (lf 7969822176946659196936) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403094675) (lf 1080973869248479243) (lf 972885278631592004) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 981884781439172662) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232775721031) (lf 137998776270870) (lf 52232775721031) (lf 52232775721031)) (node (lf 211114286514272) (lf 738667309400621068) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 50031738707987) (lf 126453166194790) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 9150548940839411433544) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126021967331803290) (lf 1130507971483648042) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424565) (lf 6789149498030877360148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335429) (lf 3424615) (lf 882795691481792544) (lf 1335429)) (node (lf 125906229436579) (lf 9150395803058917769260) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745221) (lf 136353804124246) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 6789068426640514777096) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293049477) (lf 1116987274916986924) (lf 909818389160575014) (lf 95118293049477)) (node (lf 15906218149) (lf 9150503893848021368884) (lf 15906218149) (lf 15906218149)) (node (lf 14966972619) (lf 1103463281961631756) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 972852292208951304) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 1008922871206674443) (lf 972888577166475338) (lf 14295408787)) (node (lf 34638307581975) (lf 8043681238323460374586) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1130522264061280282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 765688907835981836) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 16107044875) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860289795624386718) (lf 1080973869248757832) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245099679) (lf 138001057972280) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277119) (lf 1071938082557460500) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 118753162035232) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 7896107278036934131756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 9150621011627589025888) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161865) (lf 828737101985218568) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187975) (lf 12080734260) (lf 828755796904312874) (lf 1187975)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1130522263121756172) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256632915856606773254) (lf 14362402902) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 9150548933142830039098) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987498056) (lf 16845176864) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211543) (lf 909804095912099852) (lf 3211543) (lf 3211543))) (node (node (lf 10537304204) (lf 7527091322972686172188) (lf 10537304204) (lf 10537304204)) (node (lf 55530505183301) (lf 9150593979034708475980) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101313240) (lf 134703328395332) (lf 15101313240) (lf 15101313240)) (node (lf 3457353) (lf 6789149499130388987926) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 774704907143184412) (lf 828752496758816804) (lf 13221798021)) (node (lf 7046733833) (lf 8855401020266358947884) (lf 7046733833) (lf 7046733833)) (node (lf 981897982156300426) (lf 136354743648356) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856929871) (lf 7231871349203642138632) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 1026922976333217799) (lf 101162049732664) (lf 2214731789)) (node (lf 3557187619) (lf 8265042165009354391606) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 137998641971220) (lf 1744981) (lf 1744981)) (node (lf 8120901689) (lf 693631313126834188) (lf 8120901689) (lf 8120901689))) (node (node (lf 14564139159) (lf 123152416636939) (lf 14564139159) (lf 14564139159)) (node (lf 136901614297269) (lf 136351925076026) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930377) (lf 1103503965503078436) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326241) (lf 7231817312605183361044) (lf 3326241) (lf 3326241))) (node (node (lf 14966579351) (lf 918820093004709916) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 9150566961834990714964) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139264581) (lf 138002265931850) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391829) (lf 909809595080851478) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548869) (lf 3244383) (lf 7231889373497756303386) (lf 548869)) (node (lf 12013887651) (lf 8855473069064303984668) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 8412724221582542372950) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798918) (lf 138004682096744) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269899) (lf 837764092583575563) (lf 7010591501604692099110) (lf 1269899)) (node (lf 1417261) (lf 8264961099116549947444) (lf 1417261) (lf 1417261)) (node (lf 129756131000460) (lf 1130507969201946632) (lf 129756131000460) (lf 129756131000460)) (node (lf 974931) (lf 855758700689211400) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 1008918476045942860) (lf 999910174259494982) (lf 12013723795)) (node (lf 99517816152213) (lf 9150593966940080570422) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1130534358420930582) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 8191093036038052151308) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 131948912394251) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 8486511190180933402696) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 138000118366250) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 828743702276407316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3457387) (lf 999900278654697504) (lf 1335431)) (node (lf 125906229436549) (lf 8043600165833586163756) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 125358956118106) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161895) (lf 666607518621007880) (lf 7584161895) (lf 7584161895))) (node (node (lf 6346382602072256233604) (lf 900818886352863243) (lf 91266445000742) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9150539922645040398388) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 1130488178260787212) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056403) (lf 8191327221019652587528) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 1080980466318344203) (lf 122052770775120) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 109963645616186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 134701180551200) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 828739304229896204) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 16644137080) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 131954818023496) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 138001058168888) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178821) (lf 693636811356061718) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 6272640672762163413028) (lf 4630618117)) (node (lf 1035923583015338118) (lf 9150485875051465343020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 15033253984) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 999873890375434248) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302667) (lf 1008906381149601846) (lf 8191327239711350259754) (lf 1302667)) (node (lf 16040583343) (lf 1116991671688314932) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 1130485979774369812) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 1035947770391609434) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 981886980462428218) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1103475378200330276) (lf 14564384981) (lf 14564384981)) (node (lf 3162395) (lf 8781559983183671934988) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 7379535384781250838556) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 125358016593996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843416) (lf 134703328591940) (lf 1843416) (lf 1843416)) (node (lf 3342667) (lf 7231952421693516349462) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 900805696709787676) (lf 882795691616272420) (lf 188423)) (node (lf 1400875) (lf 9150566939844758159404) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 136354877866086) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 8191102041038283653128) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436088337) (lf 102263910383674) (lf 1071957873766760504) (lf 5436088337)) (node (lf 12148170915) (lf 112162400469046) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 1130525562193559572) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437720) (lf 738667307118886924) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14564139145) (lf 1117015861950873696) (lf 14564139145) (lf 14564139145)) (node (lf 1515701) (lf 112163608428616) (lf 1515701) (lf 1515701)) (node (lf 9150593986187843240136) (lf 1130496976098770982) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3457321) (lf 8781343814799604269076) (lf 3457321) (lf 3457321))) (node (node (lf 10625756950164884652048) (lf 116558702215196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 1008922871877861460) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134550210374361710628) (lf 138002266128458) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3539285) (lf 738675003700281370) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 8191183115727181119514) (lf 548875)) (node (lf 6778298403) (lf 131951865233436) (lf 6778298403) (lf 6778298403)) (node (lf 57729796874311) (lf 9150593984532266614870) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 6124949611188743929864) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42333143965709) (lf 981879286095626284) (lf 828753596270444582) (lf 42333143965709)) (node (lf 1351104630041640972) (lf 9150404814656219037748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 1130514566271811592) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 7969876220142187741192) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 1080976068271767563) (lf 6979977286) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1035927976967716918) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 1130494776270176282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 7453232280287582666764) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 868359) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179320012783646) (lf 123158724870216) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12913153249393756454942) (lf 1103500667370799146) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277113) (lf 882786896194338836) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3285391) (lf 107756837699616) (lf 1597579)) (node (lf 1026919682161262724) (lf 100067101294636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527523827993837576) (lf 14630600794) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642341) (lf 7231799291609604079624) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046286980775231620) (lf 1008905281906409524) (lf 91266445082662) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 9150566944242804670516) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192777) (lf 1130494775330652172) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 14295408773) (lf 14228217940) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 9150503897146556252218) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 138001057775648) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 882782497476739084) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635340) (lf 8412490002516081475612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161584323) (lf 116561923440716) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1130514569895690302) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342661) (lf 82468741054486) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 747687705076613156) (lf 10000343173)) (node (lf 3825524773) (lf 112161729380396) (lf 3825524773) (lf 3825524773)) (node (lf 99740291233317385855918090) (lf 1035953265735155812) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 7231862342004387381256) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433735) (lf 12214919222) (lf 882806689014251576) (lf 1433735)) (node (lf 1417361) (lf 136351522422836) (lf 1417361) (lf 1417361)) (node (lf 14295916739) (lf 1130493676355878932) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 675616915288408076) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429708439) (lf 1080983766665396314) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 123157785346106) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 1130507971080994852) (lf 136903762043081) (lf 136903762043081)) (node (lf 3440925) (lf 972854492306014220) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 9150422815860589019164) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 9150666036628746534988) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024035) (lf 16442327110) (lf 6913024035) (lf 6913024035)) (node (lf 3490125) (lf 855766399552307222) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 1008892087766876188) (lf 8191237164420267802660) (lf 1237127)) (node (lf 58827831894059) (lf 9150593961442522431532) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104516) (lf 136355548954736) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957436235950) (lf 765686708141637640) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 1116994971498381370) (lf 107757508804676) (lf 1204243)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 1130493676490096662) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 882782497342226444) (lf 2056411) (lf 2056411))) (node (node (lf 972878684649324680) (lf 15033524320) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1531963) (lf 8486457146985404858440) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 137999849930790) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375405) (lf 828743699054985236) (lf 3375405) (lf 3375405))) (node (node (lf 1297089471455658000) (lf 117658213859356) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8412670170696942895236) (lf 8486529211176512684116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 138003608223824) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178841) (lf 855768595756744730) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 972862187813601306) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 7527082324569524437036) (lf 6778429477) (lf 6778429477)) (node (lf 57729259986953) (lf 126458199326806) (lf 57729259986953) (lf 57729259986953)) (node (lf 135255434215590) (lf 630578719991365640) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 81000833945388945089052676) (lf 94565113888779) (lf 8781478932684030279718) (lf 81000833945388945089052676)) (node (lf 15906218155) (lf 102266661453876) (lf 15906218155) (lf 15906218155)) (node (lf 7449731147) (lf 1130525561388253192) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 999873890375745544) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046450943836164) (lf 13690830859) (lf 1071978764487606342) (lf 10182981046450943836164)) (node (lf 34638441930775) (lf 131953610063926) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881943) (lf 1130511268944838682) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 6789167508031340363788) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 1117024658043895920) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 9150611991234194735176) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195679) (lf 1130534359763107882) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473723) (lf 972858889278717972) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 122052099489824) (lf 7158066364012550996100)) (node (lf 3691307043) (lf 837764095804915756) (lf 3691307043) (lf 3691307043)) (node (lf 13490487432) (lf 1026943867457142880) (lf 13490487432) (lf 13490487432)) (node (lf 8121032805) (lf 693629111553441800) (lf 8121032805) (lf 8121032805))) (node (node (lf 647199) (lf 1116991672695062580) (lf 999890383721447462) (lf 647199)) (node (lf 1433767) (lf 123157382692916) (lf 1433767) (lf 1433767)) (node (lf 101553901350691461298487312) (lf 1130511268005314572) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 6124985642184786214924) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 117654858416139) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841239) (lf 9150539925943575281722) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 138002265882656) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 76971183226892) (lf 3227925) (lf 3227925))) (node (node (lf 86321998758028) (lf 8412526031313100505116) (lf 86321998758028) (lf 86321998758028)) (node (lf 1017928978064244931) (lf 9150566957436944203852) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6510338081) (lf 138001460822078) (lf 6510338081) (lf 6510338081)) (node (lf 3260743) (lf 6789140491931134230550) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 3178881) (lf 765702101975515172) (lf 11074117765)) (node (lf 7046897703) (lf 9150539918246993887276) (lf 7046897703) (lf 7046897703)) (node (lf 120410282221763) (lf 1117018059967381604) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 738665112659066888) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695919) (lf 963872580610506763) (lf 101162049650744) (lf 1695919)) (node (lf 131953073684624) (lf 8486340043499488362550) (lf 131953073684624) (lf 131953073684624)) (node (lf 14430134419) (lf 1103486372243030036) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929))) (node (node (lf 12416376981) (lf 14630871130) (lf 12416376981) (lf 12416376981)) (node (lf 8120639541) (lf 126456320278586) (lf 8120639541) (lf 8120639541)) (node (lf 15101272277) (lf 1130514568150859812) (lf 15101272277) (lf 15101272277)) (node (lf 3178785) (lf 6051225691885624573972) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 109961632350236) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 8412679184486756958292) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 138003608223814) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 999881586957139990) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490069641) (lf 1080949679992307723) (lf 90166933372964) (lf 13490069641)) (node (lf 90068884532267570048622602) (lf 126455380754476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 137997836353544) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407076245678) (lf 7010591485112017682440) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570207763) (lf 981894679258415176) (lf 7969903274725300846660) (lf 5570207763)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 1130507970141470742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16779215084) (lf 6125057699778824273932) (lf 16779215084) (lf 16779215084))) (node (node (lf 32437539397651) (lf 1117018060974129252) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414162721943142426) (lf 116561655005256) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 1130525563401519142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506477) (lf 972858889278324756) (lf 3506477) (lf 3506477))) (node (node (lf 6644097059) (lf 8412724189696705167388) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 126458065109076) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074083391570215076) (lf 1103503968992739416) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359067) (lf 972862187813208090) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 747682207518474266) (lf 90117)) (node (lf 11476983971) (lf 9150611967044938924060) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 8265123247394833252438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 138003608305758) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 352267) (lf 10470121500) (lf 1071946878650482724) (lf 352267)) (node (lf 837765199746654346) (lf 131952938975276) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 112713499443340) (lf 1130496974085505032) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194349) (lf 8191183105831576469512) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 13422878792) (lf 999906876395864132) (lf 12013707411)) (node (lf 1387137825643986964) (lf 8855419040162426601526) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 1130522263792844822) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 1080990363735162982) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998013082) (lf 117661166649416) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126020317460381850) (lf 1103489672254357546) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473717) (lf 747678908983590932) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597573) (lf 3359083) (lf 828753594659684384) (lf 1597573)) (node (lf 99517413499013) (lf 98967589650476) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 8412724223781565628506) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 7231790284410349322248) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112710479093893) (lf 11543830572) (lf 91264834388006) (lf 112710479093893)) (node (lf 15906218125) (lf 112162266251316) (lf 15906218125) (lf 15906218125)) (node (lf 16040714443) (lf 1130484879725854732) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 999873890375827464) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 1008922874092453972) (lf 1071967769371410506) (lf 99516339626131)) (node (lf 65425170161703) (lf 8412616119798322495546) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108004270019068054) (lf 1130525562596212762) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244301) (lf 8191120057635816423436) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 16107266160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564857) (lf 1117002666804592712) (lf 1564857) (lf 1564857)) (node (lf 1008928926708973774) (lf 1130522266074546232) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309887) (lf 693636808134836246) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 6979977248) (lf 4630585349)) (node (lf 127005875298467) (lf 8265042159511796252716) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 126458870415456) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032777) (lf 882780298318970888) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302673) (lf 918834388870463542) (lf 882798992432857130) (lf 1302673)) (node (lf 16040452267) (lf 8855473082258443518004) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 1130525561656688652) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 666609715362562060) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777031044682629126) (lf 1008926169741606923) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 117660227125306) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 138004682096672) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 7969903243938975268876) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 819740901202378780) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 123158993305676) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101313240) (lf 138001863278660) (lf 15101313240) (lf 15101313240)) (node (lf 3490121) (lf 747680006213517334) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7231862348606289805445) (lf 810733704162213916) (lf 828752498369429540) (lf 7231862348606289805445)) (node (lf 7046897673) (lf 9150548925446248644652) (lf 7046897673) (lf 7046897673)) (node (lf 981896882577490058) (lf 15435907174) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856897071) (lf 747672309632122888) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957261) (lf 1026922976333217803) (lf 1071957873766563896) (lf 5435957261)) (node (lf 3959873587) (lf 9150485880549023481910) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 1130514567077117972) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 7453178237092054122508) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416360585) (lf 123154631311456) (lf 12416360585) (lf 12416360585)) (node (lf 1515703) (lf 8265060189303468556360) (lf 1515703) (lf 1515703)) (node (lf 15101272265) (lf 1130525563267301412) (lf 15101272265) (lf 15101272265)) (node (lf 3227943) (lf 693635711173345300) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 9150503880653881835548) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 119860995244116) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 1130522267282505802) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 82470352060438) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155655) (lf 3277151) (lf 7453250302382673575962) (lf 155655)) (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 8486511197877514797142) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798886) (lf 5460866824533992112136) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1400971) (lf 837764098019508268) (lf 7231952430489609371686) (lf 1400971)) (node (lf 24741897609229) (lf 8412535051706494795828) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1130511267736879112) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 855758702970912776) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 112157300195339) (lf 111057654333510) (lf 14161207443)) (node (lf 101716973625493) (lf 123157516910646) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317907479) (lf 134700509429786) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227907) (lf 8781388846397831544844) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 131950724382826) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148511) (lf 1008916274808094792) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909938767) (lf 1130514568553513002) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424567) (lf 855765298430066708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3506539) (lf 101162049536032) (lf 1597575)) (node (lf 810742502000967812) (lf 8412535047308448284716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874249) (lf 1035947768177016922) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 675614713043927048) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7526974222789667537028) (lf 954862082686615563) (lf 8191264187117543702566) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 137998104789004) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 972852293282758664) (lf 2056371) (lf 2056371))) (node (node (lf 12147990677) (lf 1080980468130512980) (lf 130849266532432) (lf 12147990677)) (node (lf 93696104703966975552176150) (lf 7822338323837052616762) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 137999715434528) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 8781478918390379118604) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 6641602571436743295004) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 136352864600136) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 1130534360702631992) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195205) (lf 693636812966674454) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 9150666047623862812768) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 74773770272776) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433739) (lf 1008906381418037302) (lf 855785091249979448) (lf 1433739)) (node (lf 1433773) (lf 12080463924) (lf 1433773) (lf 1433773)) (node (lf 6107586579) (lf 1103466581033435156) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 119853881704459) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 9150566947541339553850) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 1130496975964553252) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195163) (lf 972854491232206860) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 7527109337371195686940) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115943860034904068) (lf 126457528238156) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 138001863475268) (lf 6913040483) (lf 6913040483)) (node (lf 3375437) (lf 8191183113528157863958) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 918820095219302428) (lf 7453367401470543560740) (lf 319495)) (node (lf 32438747504683) (lf 119858310889516) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 1117024657037197418) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058063) (lf 747672311913824264) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940489) (lf 1080966172666970123) (lf 104458973921342) (lf 9731940489)) (node (lf 12148170899) (lf 8265096208204882935862) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 1130534358286712852) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437688) (lf 747674506507845644) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101165137297544) (lf 1117015860944044043) (lf 101165137297544) (lf 101165137297544)) (node (lf 16711622837) (lf 7896161336625625464904) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1103483074916057126) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 738671705165398036) (lf 3522857) (lf 3522857))) (node (node (lf 1297089471455674396) (lf 8043744272225569259548) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 8412670172896167502018) (lf 8855446078252865290324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603336999258325028) (lf 1130534361910591562) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408215) (lf 747682203089240090) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 828747000811290650) (lf 286739)) (node (lf 55528894275619) (lf 136349911810076) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 123159664394326) (lf 44535120453641) (lf 44535120453641)) (node (lf 135255904018658) (lf 6789032397843495747592) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 42333143932933) (lf 1026915279751708683) (lf 7969822193439333613606) (lf 42333143932933)) (node (lf 164929764360204) (lf 100067638165556) (lf 164929764360204) (lf 164929764360204)) (node (lf 7449747535) (lf 137997836746760) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 882780300735184904) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 1117004866834595916) (lf 130849266335814) (lf 1220629)) (node (lf 1098979476296204436) (lf 126456051843126) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110882003) (lf 1130496975293464602) (lf 122610110882003) (lf 122610110882003)) (node (lf 3383707) (lf 8191102043237306908684) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 1106026) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179319744348190) (lf 8486529204579442917448) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12913148743045081579550) (lf 1130522265135022122) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3359035) (lf 81369229738004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3309935) (lf 107757508788256) (lf 1335443)) (node (lf 8412526040113556504708) (lf 7822257251347178405932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877768) (lf 131956025983066) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227529) (lf 675614715594063880) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 253969) (lf 1026919680415924276) (lf 1071947978161913894) (lf 253969)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 1130496974353940492) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056518695862450) (lf 5682263784414951669772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295670933) (lf 1008923973335646294) (lf 14295670933) (lf 14295670933)) (node (lf 101717107859607) (lf 112162668904506) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 138001460477984) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 7969876222341210996748) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 9150359765465805717532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 9150548943038434689100) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 138001460625470) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 82470351667222) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 6789167521225479897124) (lf 11074084997)) (node (lf 2617548809) (lf 7896161321232462676012) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233317385788735498) (lf 8855473108646722584676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 738665110377365512) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695879) (lf 900822184887795723) (lf 101160439038008) (lf 1695879)) (node (lf 1974445) (lf 7379535399074901999670) (lf 1974445) (lf 1974445)) (node (lf 14295916691) (lf 1103473178103300116) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 8191029985643268849676) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1117012563684425818) (lf 14429905047) (lf 14429905047)) (node (lf 3825655861) (lf 9150611983537613340730) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 1103489671851704356) (lf 14564384969) (lf 14564384969)) (node (lf 3473693) (lf 1071933684510949388) (lf 3473693) (lf 3473693))) (node (node (lf 4228112407) (lf 102265050841116) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 131955086458956) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459491) (lf 16844980294) (lf 7181459491) (lf 7181459491)) (node (lf 3539277) (lf 882787995034877974) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1368199) (lf 1026906486276390940) (lf 882795693897973796) (lf 1368199)) (node (lf 58827831861283) (lf 123156845821996) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495239061920104460) (lf 1130480481410842632) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317645164718) (lf 7453250292487068925960) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1543675923) (lf 12483354682) (lf 972885277557702724) (lf 1543675923)) (node (lf 12550824099) (lf 8043744286519220420662) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 1130494776001740822) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 76970511826956) (lf 2056379) (lf 2056379))) (node (node (lf 118759605059720) (lf 125351439925259) (lf 118759605059720) (lf 118759605059720)) (node (lf 34638576050203) (lf 954873079279550536) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 1130514568285077542) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391789) (lf 882786895388737556) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 8486484144393913319452) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260036) (lf 16442523728) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227993) (lf 882790193923620890) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 84669375315994) (lf 1106053)) (node (lf 55528894341157) (lf 8264952087519248678956) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 1117010363385987158) (lf 48933703852101) (lf 48933703852101)) (node (lf 135255904018598) (lf 630578721601978376) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 81000834017446539126980612) (lf 1080958476085461003) (lf 855775195645329446) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 8265042163909842763828) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 134699302060040) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 74773770584072) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645083369476) (lf 13691347020) (lf 130849266532422) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 136351656640566) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 137999044624410) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260681) (lf 7231889365801174908940) (lf 3260681) (lf 3260681))) (node (node (lf 6862900449933387776138) (lf 1117024657037197323) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 125357748158536) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162959) (lf 1130507972423172152) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506491) (lf 81370840432660) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3424627) (lf 6979895328) (lf 1089541)) (node (lf 3691372583) (lf 9150422824656682041388) (lf 3691372583) (lf 3691372583)) (node (lf 14497161352) (lf 9150612004428334268512) (lf 14497161352) (lf 14497161352)) (node (lf 7047258185) (lf 693629114103578632) (lf 7047258185) (lf 7047258185))) (node (node (lf 647215) (lf 1116991672963498036) (lf 1071947978162110502) (lf 647215)) (node (lf 1564847) (lf 8486529193584326639668) (lf 1564847) (lf 1564847)) (node (lf 101553901350691461298454544) (lf 137998105100300) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 6272559594774731063308) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 1080981567373705302) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 116560715481146) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 16844980256) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 999876089399001100) (lf 3277077) (lf 3277077))) (node (node (lf 10537353364) (lf 8486313007608072929308) (lf 10537353364) (lf 10537353364)) (node (lf 1613893) (lf 119860458373196) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 1130534361105285182) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 7231862349700968775702) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 112159246352395) (lf 8191120070829955956772) (lf 13221601413)) (node (lf 7046750217) (lf 116559775957036) (lf 7046750217) (lf 7046750217)) (node (lf 120410416439491) (lf 15301689444) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080994217999302828) (lf 6272640657369000624136) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7600842271574581133446) (lf 981886982677020730) (lf 1071957873766481976) (lf 7600842271574581133446)) (node (lf 1466419) (lf 837769593363054646) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1130507970007253012) (lf 14698569923) (lf 14698569923)) (node (lf 8121147481) (lf 6272586616372495335436) (lf 8121147481) (lf 8121147481))) (node (node (lf 14563860629) (lf 1026943867054456839) (lf 14563860629) (lf 14563860629)) (node (lf 1405189058262908980) (lf 1116994970223198266) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 136903762026697) (lf 134701180911652) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211553) (lf 6125012668180596998164) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 8043699236229295472668) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 963886875604074580) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 16442523718) (lf 15504007363) (lf 15504007363)) (node (lf 3260753) (lf 82470351978518) (lf 3260753) (lf 3260753)))) (node (node (node (lf 900799099506311300) (lf 1080949681804935196) (lf 8191264186018032074788) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 1080958476085968940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1103472077786349576) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 7231952413996934955016) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 1026930675532202056) (lf 909834883848290372) (lf 1812127763)) (node (lf 31339638464533) (lf 9150548930943806783542) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 1130511268676403222) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 991345) (lf 6272631652368769122316) (lf 991345) (lf 991345))) (node (node (lf 50029725442067) (lf 1117018061242564708) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276699) (lf 8265105225299742343240) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 137999850209318) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 1071938082556870676) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 8855446047466539712540) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1117009263874359380) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 1130525566756962392) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391835) (lf 84669374922778) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 6789167515727921758234) (lf 155653)) (node (lf 12013854883) (lf 125354795368476) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 9150566962934502342742) (lf 1646665) (lf 1646665)) (node (lf 61029808365639) (lf 1130534363252768862) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 614411) (lf 819749699509993516) (lf 6789167522324991524902) (lf 614411)) (node (lf 837764100167843978) (lf 136350985551916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129756131049612) (lf 1103483072902791176) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175186156) (lf 828737105206640648) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161191059) (lf 13422911560) (lf 1071964470836527172) (lf 14161191059)) (node (lf 1387139475112755220) (lf 9150566945342316298294) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106488855) (lf 1130525562327777302) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 738667310071709708) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 15436144742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126002723126591642) (lf 119860189937736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956382669815962) (lf 1130511270018580522) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506485) (lf 828743699994705940) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1138823) (lf 3391851) (lf 91264834125856) (lf 1138823)) (node (lf 125906229502117) (lf 6863008545114027376684) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 8855446081551400173658) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274597) (lf 666607516339306504) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552835717) (lf 11543085067) (lf 972868784883286054) (lf 112711552835717)) (node (lf 130303739076749) (lf 8265096207105371308084) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1130485979237498892) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 74773770665992) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 1035944471856726100) (lf 118754235842640) (lf 117108525670547)) (node (lf 65424633159703) (lf 8486403096093294919738) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621101206) (lf 137999044902938) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3260685) (lf 7231952416195958210572) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (node (lf 1556664) (lf 13422641224) (lf 1556664) (lf 1556664)) (node (lf 8265145767599913156766) (lf 1130525564609478712) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3350935) (lf 6272586621870053474326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 118754235842592) (lf 1409392645)) (node (lf 127005875364007) (lf 8486403088396713525292) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829040083011) (lf 1080987063388291168) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076604459) (lf 74771488571400) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 954863185889493046) (lf 93465468256298) (lf 1433745)) (node (lf 12819226791) (lf 9150620987438333214772) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 134699570495500) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238822162438) (lf 1008926172627337306) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 8265123232001670463546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 1103473179177041956) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 8191264172823892541452) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 9150404801462079504412) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 8486529206778466173004) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843422) (lf 1103503967650562116) (lf 1843422) (lf 1843422)) (node (lf 3162443) (lf 7969741119849947774998) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 819740903416971292) (lf 8781478931584518651940) (lf 1105927)) (node (lf 1333122668064718884) (lf 117659287601196) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 981897982089117834) (lf 9150666050922397696102) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833871) (lf 7453232278088559411208) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731785) (lf 1035930178205564986) (lf 972878681561825336) (lf 2214731785)) (node (lf 12282405043) (lf 109963377180726) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 137998642053140) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543862660726840) (lf 7969687071156861091852) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563844233) (lf 1080987063388209159) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 8486421118188385828936) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 134701181108260) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 7453178241490100633620) (lf 3260711) (lf 3260711))) (node (node (lf 999903581552459926) (lf 112160655638556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 8412724220483030745172) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339076) (lf 1103503968053215306) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473749) (lf 972859989864153110) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 765696604417376282) (lf 155659)) (node (lf 8338730055520019054755) (lf 1116978477548781596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1008923971389489238) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214755541699262988326) (lf 5682227753418909384712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1663115) (lf 900814492802809900) (lf 828753595599355942) (lf 1663115)) (node (lf 164929764409380) (lf 819754095341912116) (lf 164929764409380) (lf 164929764409380)) (node (lf 5436465227) (lf 134699301781512) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 882780298453483528) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 112159515033676) (lf 1071967769371164742) (lf 12013756563)) (node (lf 1098979476296319140) (lf 8486529194683838267446) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426780905495) (lf 137999044313114) (lf 65426780905495) (lf 65426780905495)) (node (lf 3252619) (lf 6789149493632830849036) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 136347495776267) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 8855446071655795523656) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756520526) (lf 134701583564842) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178809) (lf 855765300040679444) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 3539307) (lf 1071957873766367264) (lf 1204363)) (node (lf 1026919682631049378) (lf 8486322023603420708908) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745161) (lf 126458467762266) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032807) (lf 6124994647185017716744) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046280383705464964) (lf 963869282075574283) (lf 909818391173873702) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 9150548929844295155764) (lf 4228243499) (lf 4228243499)) (node (lf 62127843418185) (lf 1103472078054785036) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 999873891047030792) (lf 1859795) (lf 1859795))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 999917871512141912) (lf 14295474325)) (node (lf 101717107957927) (lf 7896125300132025040954) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 137999849668640) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 855760900383555596) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 6715389547731715719196) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 8486457149184428113996) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 1130511271360757822) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227973) (lf 8781343815899115896854) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 7231871364596804927524) (lf 4630814725)) (node (lf 1035927981531652230) (lf 8855355984270085161004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 131956428636256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 6125057697579801018376) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 882806686732550200) (lf 1695883)) (node (lf 16174669997) (lf 9150666023434607001652) (lf 16174669997) (lf 16174669997)) (node (lf 14430150867) (lf 1130488178797658132) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 666609717644263436) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 119856096428122) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 119859250413626) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930391) (lf 1103483074781839396) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244315) (lf 999876089399083020) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 8043618171436002656284) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 1117004865827848268) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 1130534361507938372) (lf 7181475939) (lf 7181475939)) (node (lf 3440973) (lf 828744801788035094) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 963856091493089308) (lf 882795692287361060) (lf 581639)) (node (lf 58827026571307) (lf 8412724198492798189612) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336231399437) (lf 16107044970) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 8781397851398063046664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187981) (lf 1080966174479351866) (lf 104460584534078) (lf 1187981)) (node (lf 12550856883) (lf 8855392018564662329398) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 1130488178931875862) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 765688905285763084) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118757323341960) (lf 15033491552) (lf 118757323341960) (lf 118757323341960)) (node (lf 16711622837) (lf 8265096218100487585864) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 1130504672680280102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 747678904554356756) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164884652048) (lf 8265105201110486532124) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7822338331541218279556) (lf 9150593983432754987092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603338648727093284) (lf 138003205521488) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424599) (lf 765696601867157530) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 999883785980395546) (lf 548883)) (node (lf 3557138469) (lf 6715425585324827770924) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745223) (lf 9150611998930776129622) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 630578719320277000) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217805837) (lf 1026915282369413164) (lf 8191183122324250886182) (lf 42334217805837)) (node (lf 11611234469) (lf 8855274923874838855732) (lf 11611234469) (lf 11611234469)) (node (lf 5302214727) (lf 1130522262853320712) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 74772159971336) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 1117004867103031372) (lf 118754235842630) (lf 46732801187861)) (node (lf 1499191) (lf 1116992771199942710) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1130504671874973722) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 747674510937079820) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 868363) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 1026930673317609544) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195735) (lf 1130525563669954602) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391803) (lf 81370840350740) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3482023) (lf 107759119400992) (lf 1597587)) (node (lf 1026919682631049348) (lf 7896044227642150830124) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502109321) (lf 136354072559706) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161893) (lf 675614716265152520) (lf 7584161893) (lf 7584161893))) (node (node (lf 385041) (lf 1035926879670681652) (lf 8191327237512327004198) (lf 385041)) (node (lf 7449600047) (lf 8412724202890844700724) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 1130504670935449612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 666609712812425228) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626117) (lf 1008923970718318603) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 7896161328929044070458) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 138001863180320) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178773) (lf 882782499758440460) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305586188) (lf 94568469331996) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 117661435084876) (lf 14161633475) (lf 14161633475)) (node (lf 6510338129) (lf 1130522266477199422) (lf 6510338129) (lf 6510338129)) (node (lf 3211591) (lf 1071939182068498454) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 7010528450110397169700) (lf 13221568645)) (node (lf 7046750245) (lf 8412670155297269645356) (lf 7046750245) (lf 7046750245)) (node (lf 113813212455107) (lf 9150621013826612281444) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 738665111048454152) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 900822189384204346) (lf 972878680487936056) (lf 1433759)) (node (lf 16174653585) (lf 7527109351664846848054) (lf 16174653585) (lf 16174653585)) (node (lf 14698602707) (lf 1130494775867523092) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 675616916899020812) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 14630838362) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 134701180829732) (lf 16711885015) (lf 16711885015)) (node (lf 3490077) (lf 675621313334919188) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 8265042150715703230492) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 136353133035596) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 138003205521478) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 882787995705966614) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 1035913685531148316) (lf 8781532974780047196196) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 9150611975841031946284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 1130485978969063432) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436039342) (lf 765686710423339016) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1812111379) (lf 12483387450) (lf 999906875724578884) (lf 1812111379)) (node (lf 12550824083) (lf 8265105215404137693238) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 1130496975025029142) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056429) (lf 909804095509102604) (lf 2056429) (lf 2056429))) (node (node (lf 118759605043336) (lf 125353654567012) (lf 118759605043336) (lf 118759605043336)) (node (lf 1414164371814629418) (lf 8855392028460266979400) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 137999850012710) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440941) (lf 81368558338068) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 9150566931048665137180) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 125358553464916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099008066820260004) (lf 16845176912) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277145) (lf 84667093221402) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 972862188887408666) (lf 1138821)) (node (lf 99517413499043) (lf 8412526040109193527340) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874309) (lf 14362165334) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846502) (lf 5682263782215928414216) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017453136398098442) (lf 1080958477897957420) (lf 882796791127900198) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 9150485879449511854132) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 137997836943368) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 909801896888844296) (lf 2007219) (lf 2007219))) (node (node (lf 10537312403) (lf 963886874261880843) (lf 999910174259544138) (lf 10537312403)) (node (lf 34638307680295) (lf 7822320309438543102010) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101266) (lf 1130514567479771162) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3326217) (lf 765688907164893196) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 1117024658312331376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 9150620998433449492552) (lf 12819292335) (lf 12819292335)) (node (lf 123710025162911) (lf 138001057890360) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522875) (lf 1071938082557263892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3506547) (lf 111056043720736) (lf 872488965)) (node (lf 6912663591) (lf 102266124582956) (lf 6912663591) (lf 6912663591)) (node (lf 118760746287240) (lf 125359358771296) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642313) (lf 693629116385280008) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723245044590002182) (lf 12080701492) (lf 7453313361573549899818) (lf 81605370723245044590002182)) (node (lf 1958063) (lf 8855464075059188760628) (lf 1958063) (lf 1958063)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 6789068428839538032652) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 1080981565829988363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 8265105217603160948794) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 138003205521440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326229) (lf 76972793839628) (lf 3326229) (lf 3326229))) (node (node (lf 10537353356) (lf 9150395794262824747036) (lf 10537353356) (lf 10537353356)) (node (lf 46734143692867) (lf 8412724216084984234060) (lf 46734143692867) (lf 46734143692867)) (node (lf 6510288929) (lf 134703328313412) (lf 6510288929) (lf 6510288929)) (node (lf 3342663) (lf 8191093041535610290198) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 131950455947275) (lf 7231952429390097743908) (lf 11074183301)) (node (lf 3825508361) (lf 8265105209906579554348) (lf 3825508361) (lf 3825508361)) (node (lf 8043708269824413548682) (lf 9150666049822886068324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 6789149491433807593480) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1008908577555300359) (lf 909828286778523704) (lf 1187857)) (node (lf 3691421747) (lf 9150422830154240180278) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1130511268542185492) (lf 14698569875) (lf 14698569875)) (node (lf 8121032793) (lf 6789095450437302304780) (lf 8121032793) (lf 8121032793))) (node (node (lf 12416376969) (lf 1026943867054456843) (lf 12416376969) (lf 12416376969)) (node (lf 12416639157) (lf 12483117114) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 137999715794980) (lf 14564368585) (lf 14564368585)) (node (lf 3244321) (lf 6272586620770541846548) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 8265060165114212745244) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 9150548947436481200212) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 16845176902) (lf 15504007331) (lf 15504007331)) (node (lf 3342673) (lf 909809593470238742) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138699) (lf 1116978478555529244) (lf 90166933454884) (lf 1138699)) (node (lf 102815948431523) (lf 1116987273641803820) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 1130493675550572552) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913489) (lf 828737102924939272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422740499) (lf 109958276907019) (lf 972885277557784644) (lf 3422740499)) (node (lf 1387139475112869924) (lf 117659958689846) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1098997070629994644) (lf 137998776188950) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 991329) (lf 6789140486433576091660) (lf 991329) (lf 991329))) (node (node (lf 50031738724379) (lf 15301640203) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 8412679177889687191624) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868874) (lf 1130534359494672422) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375413) (lf 6789140490831622602772) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 9150593952646429409308) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 14227947604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 138003205652568) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 1071941381091754010) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 7010528444612839030810) (lf 286725)) (node (lf 15235080355) (lf 1035913683316555804) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 119861129461846) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 134706147213416) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 837764092583575559) (lf 765703203097755686) (lf 1155211)) (node (lf 837765199679471754) (lf 7896026217641687826484) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 1130504670667014152) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 8781478916191355863048) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 981896878281670732) (lf 111056043720774) (lf 10403111059)) (node (lf 101716973740197) (lf 119858981978166) (lf 101716973740197) (lf 101716973740197)) (node (lf 47834326425623) (lf 137998776467478) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 7969732107153134878732) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 15435874315) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 8412724213885960978504) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 134701583482922) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 828743700665794580) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204359) (lf 3441003) (lf 91266444738592) (lf 1204359)) (node (lf 125905692565637) (lf 7896026213243641315372) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 123159932829786) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243913) (lf 666607517010395144) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552966797) (lf 11543863340) (lf 999890383050162214) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 8412670159695316156468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783569098) (lf 1103466580496564236) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056419) (lf 1071931485487497224) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 116555346771979) (lf 1071975465952673872) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 9150485882748046737466) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 1130534358689366042) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326221) (lf 8191183108030599725068) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 16643981323) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 9150666034429723279432) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973726) (lf 134702523285560) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 130849266532384) (lf 2483134469)) (node (lf 819750800901554310) (lf 8855337969871575646252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 1117015860944126048) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 74772159660040) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695889) (lf 963870384875814966) (lf 909820590197129258) (lf 1695889)) (node (lf 16040452263) (lf 126455917625396) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 1130534357749841932) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 666609716033650700) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044239291965446) (lf 1026940571136852058) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 8412697184591615311930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 1130494776941264932) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326231) (lf 909804097522712588) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 100066027552796) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 9150611993433217990732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101313240) (lf 1130525565414785092) (lf 15101313240) (lf 15101313240)) (node (lf 3195211) (lf 747680008495218710) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 837755301926486044) (lf 855774096133701668) (lf 73735)) (node (lf 1333122668064702472) (lf 8855419034664868462636) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1679437) (lf 131956831289446) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 747672310303211528) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957257) (lf 102261695397895) (lf 999900279326097464) (lf 5435957257)) (node (lf 12550840499) (lf 8486421108292781178934) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 1103503964429336596) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 8781343810401557757964) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139157) (lf 1080987063388209163) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 9150503904843137646664) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1130534359360454692) (lf 16711885001) (lf 16711885001)) (node (lf 3309863) (lf 7969687075554907602964) (lf 3309863) (lf 3309863))) (node (node (lf 1297054836638056464) (lf 9150539909450900865052) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907840311429) (lf 8486511196778003169364) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339044) (lf 1130525565817438282) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490133) (lf 999881587628425238) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 765696606027989018) (lf 286731)) (node (lf 1351717) (lf 10469851164) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 8855446079352376918102) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 630578716770140168) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 918828887084204043) (lf 7453313359374526644262) (lf 1155085)) (node (lf 164929764409356) (lf 8855256909476329340980) (lf 164929764409356) (lf 164929764409356)) (node (lf 5436465223) (lf 137997836664840) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 882780299124572168) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 1080976069815566412) (lf 118753162035270) (lf 14161240211)) (node (lf 1098979476296319124) (lf 125356540198966) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151174) (lf 1130493676758532122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 7231871351402665394188) (lf 3285391) (lf 3285391))) (node (node (lf 120407194837147) (lf 136348770959466) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179320012849182) (lf 9150593976835685220424) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 105784551419033653416149022) (lf 138000118448170) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227961) (lf 882786895523250196) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335435) (lf 3211631) (lf 104460584468512) (lf 1335435)) (node (lf 1026915284114751620) (lf 9150404810258172526636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 1117012562409242714) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274569) (lf 6789077433839769534472) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046286980976582794) (lf 981883684142137396) (lf 8781559997477323096102) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 117659824472116) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 1130493675819008012) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 1071931485487693832) (lf 1859763) (lf 1859763))) (node (node (lf 12147925125) (lf 14228185172) (lf 1071978764487688286) (lf 12147925125)) (node (lf 105015777091751) (lf 8855355991966666555450) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 138000118136864) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 855760901994168332) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635348) (lf 8264916049926136627228) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624713411) (lf 9150539935839179931724) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 138001460543550) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 855766396733489174) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 8191102056431446442020) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 9150503889449974857772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 136354475212896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 6789140484234552836104) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302663) (lf 1116992772475125814) (lf 882806687403638840) (lf 1302663)) (node (lf 1974447) (lf 131953475846196) (lf 1974447) (lf 1974447)) (node (lf 14698586323) (lf 137998641659924) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 8781316788803793485836) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282224791) (lf 1080983764853276683) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 9150593969139103825978) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 1130504672546062372) (lf 15101272279) (lf 15101272279)) (node (lf 3277083) (lf 76972793921548) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 8855274910680699322396) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 13691076684) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 138002265882694) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 855766397941694486) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 981870490002604060) (lf 7969876235535350530084) (lf 1122439)) (node (lf 58827831877675) (lf 8855446056262632734764) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 16643981418) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436235982) (lf 6789167505832317108232) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187977) (lf 1116994971229945914) (lf 104460584615998) (lf 1187977)) (node (lf 12282388643) (lf 9150539923744552026166) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522401300) (lf 137998775877654) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905573990584) (lf 828739301008474124) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 118759605059732) (lf 15033171979) (lf 118759605059732) (lf 118759605059732)) (node (lf 2039993) (lf 8412670170690432434248) (lf 2039993) (lf 2039993)) (node (lf 1558297154224275530) (lf 1130507971215212582) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 765693303332274196) (lf 3244331) (lf 3244331))) (node (node (lf 1297089471455674384) (lf 9150548916650155622428) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8412634141899923931268) (lf 123159530176596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 134705073340496) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 828746997589868570) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 84669375234074) (lf 548899)) (node (lf 6778363941) (lf 6862999537914772619308) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964745) (lf 125358687682646) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857387704486) (lf 7453115184498247565320) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 80999653353768227677749252) (lf 1035922481624170540) (lf 828753597881057318) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 9150422829054728552500) (lf 11611234445) (lf 11611234445)) (node (lf 6375989323) (lf 1103503963624030216) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 972852292208869384) (lf 2056437) (lf 2056437))) (node (node (lf 10182836931262867980292) (lf 13691314252) (lf 122052770775110) (lf 10182836931262867980292)) (node (lf 34638441930791) (lf 12214681654) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653084887) (lf 1130507970409906202) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211529) (lf 8781397853597086302220) (lf 3211529) (lf 3211529))) (node (node (lf 120409073901723) (lf 1138794) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 8855464086054305038408) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195727) (lf 138000118644778) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440955) (lf 909808493958610964) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3359091) (lf 5369282592) (lf 1597603)) (node (lf 1368103) (lf 8412553061706957799468) (lf 1368103) (lf 1368103)) (node (lf 14497161412) (lf 8486529217773582450784) (lf 14497161412) (lf 14497161412)) (node (lf 66527500738633) (lf 675614717875765256) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 1080962875944468532) (lf 972868785957175334) (lf 647185)) (node (lf 1433771) (lf 9150593965840568942644) (lf 1433771) (lf 1433771)) (node (lf 101553901283135817486237712) (lf 1130507969470382092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007269) (lf 6051198665889813790732) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 1035945571099918422) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 8855392020763685584954) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 16844898336) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 909804095509413900) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 7527082315773431414812) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8265123241897275113548) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 1130525565012131902) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 6272631657866327261206) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 7453250307880231714852) (lf 10000375941)) (node (lf 3825524745) (lf 8855392013067104190508) (lf 3825524745) (lf 3825524745)) (node (lf 120410416455883) (lf 1080989262411546724) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 8191093033839028895752) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 954865381221548043) (lf 999900278654812216) (lf 1695903)) (node (lf 1974417) (lf 8412553067204515938358) (lf 1974417) (lf 1974417)) (node (lf 14430134467) (lf 1130496974890811412) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 6051225687487578062860) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10134659209) (lf 14630469643) (lf 10134659209) (lf 10134659209)) (node (lf 8120639543) (lf 1035930175990972474) (lf 8120639543) (lf 8120639543)) (node (lf 123709622493385) (lf 137999715713060) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522845) (lf 693635708623208468) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 9150485866255372320796) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 8265105231896812109908) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 134705073340486) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 82468741365782) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 85771235967004) (lf 90165322760228) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 125355869110316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920055308) (lf 1130488177992351752) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080995317645164718) (lf 8781415865796572561416) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3422724115) (lf 918844284475113544) (lf 107759119417412) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 8412679167994082541622) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098997070630109332) (lf 1130504671606538262) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007277) (lf 972854491231813644) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 1080989262411497483) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 9150539933640156676168) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066907) (lf 1130522264866586662) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 909808493555613716) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 119857237147676) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 8855473099850629562452) (lf 47833655337027) (lf 47833655337027)) (node (lf 1099004218327990436) (lf 138004682096720) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342681) (lf 909811792090497050) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 765702099425329184) (lf 1204357)) (node (lf 125905692565667) (lf 8486313016404165951532) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 131955757547606) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 666607513789169672) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112710479126669) (lf 1116987274648551468) (lf 882796791798988838) (lf 112710479126669)) (node (lf 11611185293) (lf 109963242962996) (lf 11611185293) (lf 11611185293)) (node (lf 7449862223) (lf 1130534357481406472) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 909801898499457032) (lf 2056439) (lf 2056439))) (node (node (lf 12147925139) (lf 981901276328181844) (lf 111057654382666) (lf 12147925139)) (node (lf 30239992635415) (lf 7896107285733515526202) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917878962176150) (lf 137999044706330) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 16107233392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292319) (lf 126457259802696) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099727) (lf 1130514569493037112) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244351) (lf 8191327227616722354196) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3539315) (lf 111057654333472) (lf 1409359877)) (node (lf 30239724199971) (lf 7822320301741961707564) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 1035951066711900256) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 747672307484590088) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187979) (lf 12080021515) (lf 8191183124523274141738) (lf 1187979)) (node (lf 11745452199) (lf 9150611980239078457396) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 137998105182220) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1117010364392734806) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8855401027962940342330) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438565960) (lf 138003608223776) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162391) (lf 1071933684510670860) (lf 3162391) (lf 3162391))) (node (node (lf 86321998758028) (lf 98966515908636) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412161093) (lf 8855446073854818779212) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 138001863196740) (lf 6510223393) (lf 6510223393)) (node (lf 3424585) (lf 738672809240461334) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 136348502523915) (lf 7453313358275015016484) (lf 13221666949)) (node (lf 7046897701) (lf 8412679162496524402732) (lf 7046897701) (lf 7046897701)) (node (lf 927853687049044106) (lf 131956697071716) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929895) (lf 7010510420318724866056) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 1008908580441292858) (lf 972878680488017976) (lf 1140957193)) (node (lf 3959857203) (lf 102266795671606) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 134700107087892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032761) (lf 7231817308207136849932) (lf 8121032761) (lf 8121032761))) (node (node (lf 14563860617) (lf 1035951068658057312) (lf 14563860617) (lf 14563860617)) (node (lf 12416639157) (lf 131953878499386) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 1103500666968145956) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 6789095454835348815892) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 8486421093999130017820) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 117661971955796) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 138004682096710) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 8191264178321450680342) (lf 3375445) (lf 3375445)))) (node (node (node (lf 106507) (lf 1116978478823964700) (lf 8191327236412815376420) (lf 106507)) (node (lf 102816082649251) (lf 11543593004) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886822541) (lf 1130494775062216712) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211025) (lf 828737103596027912) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 109960491778120) (lf 107759119499332) (lf 10134659219)) (node (lf 1387139475112869908) (lf 8486484158687564480566) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1761367) (lf 1130514567211335702) (lf 1761367) (lf 1761367)) (node (lf 925793) (lf 7231862344203410636812) (lf 925793) (lf 925793))) (node (node (lf 50031738740763) (lf 15301959780) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078634) (lf 963880278534307912) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021967331868826) (lf 1130504672948715562) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3391797) (lf 7231862348601457147924) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 123155772080156) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 131955623329876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 1130534362850115672) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 6272640667264605274138) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p41549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x344a8ffc8510e7d47f605e8dff9bfe1c528fcc509029147ce1628073065e091a3a7c8310e9d47863798203050d36ae0d281e6800300041d18dab1ace097c7044a4d8002359c6be82551c111c3e5268d4284d71c3c3a281408003000414f826a913b091c18a81408e13055c6754705839a0502000c70501920002382ccc71a86038415d807f23f236648f08001019e078c0ef81db1c0a342469381bd035203ec0348a25113a475c05e82ab1afa091c18a81410e821c243a5818304e2283a000c26b1a860aec66382890de60e8418a8001034a06a48ef8d268003038444e807f03ce1d643ad87050e121cfc390809700020014022803d028233ac64f81571a11478637a826b23f20a9c6cc8cc71a86038444e82bb00fe47cc014803303f647546be8d2700d60aac0d491ed198e09ac6a1803323aa349c0d491f91b321bd415381fb1afa0aac035803701c2227403f86f101ae078c0ef84651c0a34246f58a2501f615b48f051fb90a61d2a8fcc26b05761bcc14a8287006647546b3826b0512331c0238d4301c2227403f8d270352025c8fbc7210e1247d63ad81e6a3e70b4413551f1891a37da8a6c4670de211ec6ef8dcd1bee01b424783a9080e479470284a10b5216b42d784ff229947be42887b2a3cb123c03681d1017a1ca439687050e1a1f543db84b50b120ff28f0c185017a470e3a5888590a61caa135c885238a36646a1889d2386030c0f181df03b638146848d27144a291c526806901061bcc8eb80bd04d609b45ae51d781f601a48eb51c39a8647841d191db23860cf46be8dab23ca03bc12b8c9ea3cb47146cc888510ce0e8c8ed91c3067a35f4155806b1a8622744d7808323ca0aec8f648678de6021c04481bd10ee09bc43351ed81b6122c8f5c1e723d302f48f3cdff0eb147968e18d4301c203946638c9f010e013c8dc80a923c7055c0dd51c3a3b60c546a1889d1a1201a48e181410e7e1c143ac91e1149a079a8f0c1a523be349c52381a901da331a8efc6f30de24776044819e948f291c0d48087198d476e37991d985760e824d7c6ab0d3e01c4039834b135d475e394872b0e5a1c14384870d0eb21d2c3a181e9030a16240a151d583b646f28e9c74510621d928e8c1e7022e473e3ad91c990a61cda442d1c9110a29dc37986ab0d3e1a5c15d83a1239e0d746d5830d061e017411781fb1afa0d2c12b8157193d473e1168a230432359a8e6c3690459472e42b8836a3931aa434f81e303be38146848ddf0a4e142453251c58de6470604591c0a38703c407d91c4a2bb02348ae482590aa20928dcc6f30de246e28e0c2c1050508b61168021046922760e186f30de207140e38d271a1202248dc4885913a26bc44251b9820e068a6ffc8510e5129360748df6948f06940d381a919d6331c514c0570151289624d8dde935f1bcc06780d10741221615d8a4d113a285437983a103c6076c4428c9f23820e8c6d54885948e01ec4428d431a4e38140b481631bfe170c67581bb0b66069c4d748858dea1a9c34b8885238617ca50ac6f3135b030c06283a0910b36ac37986f10d561a5c1ac8357110a28945148a15061e047c09589ad034246e28e0c25d04ae359c6be8a7b80e60b14533c1fb048d293634f869707461baa44ec89d0d3e1a5c1b386ea948f1bd4353869700a601542fc489d8dea1a9c34b85f32392472c52386851139291e31f8e08913b1bc4523889d14f6299c1ed83d1238229328e5c6431c11472635386970dea17d42f98061238629247048df70856453c64f51c391421bc45348a7d07b60f448e151c7804600dc11551c5a37a349a8e1ca4f2383118c2238deaa37f03bc16c51bd8de61bc48ddc089034546e60be8d26a36f1ae41ec84f4a33346643c951b5840a081c35951b38d6a156c37451b182a60d2a8d7c17d035d46b6422877f90aa1dfa8d4c6bb235146ae36283fb0a1d46a6172830ea34f03642d551a58d9e1ad41b286eca347458401c51a18256467a3c4c8570f11467e35a82e706da0c3a8cec12d0375466e35c84cd0a9204b427b519990ae1df241dc4c109d51fe641d86928fc721243f147138e261fe42b751978aca17223cdc801101e1e6a8cac7df2327215c3fc519182fa0de28c7c6b50dd1463634987fd109220ea8c5c6f307020e0c17982808ea31d443c0c8490f0146261b783a4a30f0b5c16780daa30b027c0de51838d4e1a6437c5181857e0a028bfc65507c612028bec6b709e945ee2969179897e13a28bbc01f006a0fb28bac1ff03fa0e128b9c381070a45c604581fd05820a028b7d16f1d42104474b516fa2da3a9420a8e94870b1bcc1c2516d884e103c74d516b828645a63dc916790621d128b2c2e70619458e06680d3007145860ff82010d65457e0468c9922bb1284232515b8d0a0af48acc4a501b5455e24684b8a2ab00d41d883b3027a0c24359480590a220128a9c6f316c11bbe35a86eea2a31bcc5ae514f80de03bc03d514d87fa12d48a5c7b3229321443ea4525823e087401c451f8a4a1a8c28f45a7992215b464c45a38b4e035c2d151478452088401c51458d52450e34d86f8a2830b0c141481390aa204a89fc6590df144f635886a303b2076c1a4513b888e15d289cc6ad0d46186430982c7048d44de26884d3007144d62c49133898a15ba217c531095610ba898c4ad09622f02217c3fb085d) (ReplayFast.packedGroup 6 0xf401f8cd10e22328a960c07710621c6a95fc09700ee4af692a8722a57703ec0a052b986e609d295bc6fd17214ad626285890ae14ace2c48c3ca56301cc94852af810609d2956c66b25571bd434252a9a37a04040e0529b81121bc4379801f00ba016494d52a7856e0a1a220c6f308814a9611a82fb00ea0d8c949d1b90d561a7c0b5926906911e5642a87949bf7019c07281c703ce0504666d20b0eb90bee17d8ccd0d3e1aa46fd816502ae34846868ced2526348c94ec52313231bc44c852938d3e1aa49494dfb98ee37ec94ac3a31a2a098c692523d8f6e0ffa8f0c4ff0b46348a6fdc2350d561a7c6fd8363069137ee17d92971999264e3ee87a50e4d26462e485a28cd3057463b42fb846a0d8c08986691a2a06ec17d8d0f0e221e4e9338a0e8e23021c076829f247919a608986ab0d2e0c3c565458b8e221f72220c203057e0a1a11acdfb046a06ec3c98a0f0de230c46668387074a1a5c3548369159604545fe84f70ab2152462485a3183a162469142358f2645446fd8441162e46e404489930d2e1bc43558389132a162c4c880d501ae0774682823519e609348f09291048e17f467a831119e200dc0f98acb042a119453f827719fe0b4c3b684970cea214c3348d08846b46e42c589910186022437886f3252a06840e08769237202241c383a50d2e1a9c37a8059053e02b41b4836f18de08d42f983db1a0e190c5d25295818646e46648089003e062c3b48a0f035a329414f80a8932346e42c58387074a264c8de8033105e33cc3b48369033d1da667882551a0d162e1c383a513260c842c591bd00661da4417c2b9048d1da61b4836f1596067c6378d47042a29fc16992808b170c8404489930de21bcc06a858b0382283c0d08033048e33540d68cb08b17077406180d5064246e404489930d2e1bc435586a70dea1bcc2c58a0f034200cc00f8247015202ac66a829f0622351c5658219022a316c5fe83e30bf1162e1908991132a0e1c1d281c9034a1da466a929d1af203cc0b48c7f01ca079c2c5875d2416050a3b4c32105c60e1c1d2835113261a5c35586a70dea4a441888acb105e29fc10a82fd0f060dbc63788350ed2099431c9294905f264c948832105c60b4c636882f18b6086431a82fd04ca1e0c951c8350ed120be34b86a70dea17d2220cdfb0f2645444c986970de21aac3798b17071230c44cb89951a1a46e467783211a5a0ae412691e12522091c2fe8d2f062234ac019803703e62b2c10a81a1034629fc13b81c101ae0b4c053876d08ca19d45e788531a72350c2208669905e19a2950d27718dd37fe05e8dff00ed4a7e00f804f253707040d04dfb8f261bc4379929b011246e408081a1237a07746fd458b8de20e2461885890b1647a68f481ec9bf70e1c1d286f10d3e1aa4096836f02ce14842e18c3117fa31bc60e8c490a5e16246fd529d8b861a7c354852119e634b46bc8d770a0616cc606529b8f260e1c94c8c7713264a6c12b825d25394a6e68a816725354a7668792911a214a6e6908d0d1a3e17242dd8c48a533058c1d2529782b20e92948c2b914cd1e4e8a88793162d067e04486f10de6068c0cf8033003e0404948822aa52716cc28185870a42170c6065291853e07023fdc8550ff51e4e17186970d4e1bd49488c6f06ae4a4c56583770f26215c3be82fd041e086494ac5f518b54a4e1b486970d564a4a948c9970de230c434b86ab0d3e1bcc948835106a61bb456585550aca0c3c60e85a31892047c09585890342348a949cd9b1a2a49a418752918de60dbc6cd8d15251f076c8ec48479092211a946cd17237233e2945ccf7237234523f0c8550fc14a2616f82fea50f0b7c1bb528588ca36c2941c2871b014a0637d8c6ca4ff0b7c17e527d9b6212646dd527981121bcc93c527b83b60e8293cc285050600cc06a91bca4ef1bf462451b983b246e2939c0890de21bcc939527581121bc4379803d007e32dc66d9273820206dc0d047378e6e214c38b52719a26191468e45a78b4e31da937c0fb24a1485e25285a8a3f301a46ca8d89242e07548fc526d893635c2198c6f303be0cc41d0526b81d648ca934c10123a928a606180c91451499e93392691946069c6545269835a06a46665267999e34340d58caaa4c71bcc9315265861608aa931c3630741498669c81c719fd492e9258ced038a33ba92fc1c31a5e07140e38d13237233d292ec0bd110a1db292dc1f70c0e090292cc8410ec5495e3ae925590821c62929c6451ae5494603480bd24120522927c8570f25493606b83a0a497071c0e68d0ca49335cc923c6071b9d49164298720a48734443038d1aa483179c8e5c6932396204291fc65f186148f602c80a8a477214c3b65207a40e1d8a91cc1c5035202f404c92378e52214438f523580b602b2919c087009e02a2918c6f316b148be24c849d1b9d48b63de8711817a1c44399470d8e1a48ae39680bca45302f41ff872d244f21043db522580d601b46b85223894216b2910c3ad0a12100a90fc60707fd48760198286a43719141d6856d08a546e604491b8a43301a4135521781e203ec8ea8d12a42b00140a0521381f609aa908c70d0e860502907c0690281483690480bc84d709ac05e520b90821d0a904c743240f2104396426b84d61cba902d2051a4607546765205839a074468252038c8a33fa900c0810106)) (q (ReplayFast.packedGroup 6 0x1d0c3ad8077028614c40f7530da60a32c42228d1101ca070c06a806725f20dcc9728d68a60b1114688808101ca070c06a80c900ce1bcc0d481e725f21d7c1b988311ad21c941418289007a025a97cc0fb01024a6c0c152f1827e11140f280e50386035403386f10642345c04080fb25e206940dd81bd03ce015c3ae875f25ca21044188d810e321d0c39787db0556050c05e84ff0b4616bc97c807707f236ba97cc0c301aa032402080431aa236b414f80ad05b2119c23d867b1b66455c6d852f186424a0c96c92db007a010465b87111aa14b6e2228d1701f6020407280d70192019c37880770e2a21443818019074e11946d883ad1b5d4a0e06a80c90de607cc0fb9282a5b336cc2098daea5371bc43a6874b1082214c3a1875b028607a4939c4ff0b5e168a936c1670b91299e01e8a66999f17f433c4a678352025a332cd99259e359a222c1c301ae035406486f10de60774222866514ce333c6bc8d2d24da35a493c8287051200cc01b81a108ca06946b98085260a4b6c0f38dfb0ebe4b644188cd50e4a49cc04b8cb0999f19940ee91b925aa4be494d9303199d4a6e34f86a9010634bc6c485090a4e17146c785b71269333e97c866503ba46e466792d51a5e1a7c35485c51b1e149c6c485b70a12304a667d2fb14ce19940ed81c300ce333c002927502820ab49064ccfa5f64be4533866503b6070c06b80d5019e032403386f10de6333c0d08033006a03c423281410e8a20c439787b9017a0ab41248db10bfa48846d74ccfa5f219940bb92a503ba076c8dc81c300ce1a7c37986a925364bec66780bd055a09c469985c51b66149c6d792ed8b6e142459e4ccf94ce19940e180670e521cb442888410eb21d0c0a080f325e232ac9398ccea53706940bb92a503b6070c033808f01be0704986828904da0a2c05e872910a21d6497683a503f64a6c932530d81be4be4533866503b6070c03380970e461c8442088530e861cac0a380bd0a124c2e1568daea5f34b54533866503ba076c0e180671b6e34fc6ca80e501060ab497c80bd0e521cb442888410eb21d0c97852f983ba37642478df094cf4be40ee8315088a35e45338d6304c2380a97cc4450386035c06a80c90de21bcc97c92db1a5a4c149368d6924f20a1c1448033006e068423281a51ae602148fa88530e42025c9728cb0a4db1114982926d03b635bc96d81c300ce020c15680bd0e52214438a8d7b00ee10ac6ba5305807a00fc658927319a94be697c93038922126c6e952f983b64c1497c82611b714be698292d525f24c0a984c2b51b314be697c87b710821cb40e1806701060ab4983d2fb01794c1697c87b710821cb418a81db0386019c53393051aa234ac04182ad01ca02f2982d2d514ce352a97cd2f925aa0c540ed81c301ae035406780c900ce1bc43798247006600dc0d08465034a34e46d88d8b01ca020c15691eaa60709846cb4a6781aa033c53352f9862a199406a80cf00ce091c12681fb0bfa48846d5cd5704c23772332cdab062a199297ac40d07fd4bce2fe82489b5746e40ee8d0525e6076c67c844519e64b5467a82ad19de03940e18067010602f439788310f4236aa977c5b7097536ae0e183928ccb46e42228cf3019e4a4467882611a0d11160bb92a503ba076c8dc81c301aa032403386f10d561a7c3798237069e36ac3328cef19f2341407282b125e64bd497780bd194a1ca4395803d10a2214c38f870704a633c49678cf503ee11140d081a5012e09bc56f47a3893e2892332c25304b64bec6d581dd0386035c06a80c900ce1bcc97c82b10cca4c0c6a58d6325ca0a1c65781f300fe1e8c1c95303a59e365a980c72f25ff20c43d052fd9a5e4b3c69552fb81ca039c69d46659b5605dc95281dd0386035c06a80670cca20c43a2875f1a824bc60e180c900ce1bc437992f0a5f336ac0bb92a503ba076c0e180d701aa032403386f10de634cc6a880e5259e360433288310e8a1d7c978c14103ce03c49784dab83b636ac190825b1b714bde2db91e7817a479c0f74daba3724bbc652803d03ba341497981db19f20ac467780e50386019c06a92f5017a1cac42987070e5221443ac871f02ee4a9406486f10de608e42228dab034111168dc8cef01ae0324378803501e204042328019199233fc22281ad01314bbe8dc81dd1a0a4bcc0ed8cf9056233bc07281c300ce035497a80bd0e5221443ac825319e24bbc38852f5810601fc67a92e519494bce24d8cfca5e306940d052ef834a46e40e181e719dd4bb60e181e71a55199615581f701061cbc3b280bd048217f43328679144a3812947c6f3251d4bae905874c910b006405e88850e0d1e8e3cf87a3108220343b18731048202f42fe849f144a4ba615e8678a5cf4b9c69352cf83fa4b3a973c3731b311eb642087ac8f7b1e943de52e5810e1bcc14b8282a5c746b493f5237a46e02f214dc05905364b860fe822aa5bf1cac05e51c386e602f48e18182a29302f425d91490e514b7615e86848e6f00fc03380e5034e01dc39b8116a5b7039469652d981ea03cc68891b919e54b5e0e191df24954b560458440a5a70f448a352d1834a06a43888cb4a59f1bcc045829505094b3692b81e6a583019c6968cb101ca079c01e92c10ebd47ce0fd91f2a5970174964c1fb04554b1e353869f0c314b161b98182a57f019c06f92bea587) (q (ReplayFast.packedGroup 6 0xdc033840d25e60ffa97acb23250b12742478df69647061c96a84450386035c064806700ea1a5c37886a70dea1bcc942849b092a123c6f88d8f1a3e37d46f081e303c2106423084651a7636cc68083af06e610e42f98dc309124be459181a50bc61c446ae528581ae035433a867b0cf217f40c3844525aa48040e180c900ce1bc494292f51b2e37d41568413017a4cbc39684b71082119c3db846107fe0eb46f452f5a50a035c06a86790bfa11140c392d50192019c378841925ea4ccc1ff83a7075a119469c5333a402070c3db88410e5a02f4998c2ad1a5d4bd603380c901ae070c0c392d5088a480406a86790bfa4a1420c932f0cea19ec3789331266612ec2d792f50f6e1ee442088310e5a1d1405e82ad1a2636540f085a319ea13fc07d8142a5eb019c378840107fe13fc1d685a325e94cce9989285088a061c96a81c300ce37c46c78d1f03c20dcc680826125f235740d281a90e2232fa998c0670192035c0e1818725aa111490080d50cf217f49428419265e0e1c33a867b019e161c0f292ef04c2098c6ae8da106664a42997c6f10fb21f7442087a50f6e1ccc1ff80bd074e0eb4156929588ca362a8a4c5b722914a162229285252a345a942c0d701aa19e42fe81c3250a36e46fa81df03c6104c68393311c054a169428d330746098c69852dba60a34fa942c41901ae035433a867b0cf217f40e180670de24a142c381e3263236cc07d92db07fe1ecc3dc885110621f543a284bb24e6050a96dc009002e4b6a942d2851b6e0e8c1318da4a50b106406b80d50cea19ec33c85fd0386019c94281df265e4cc607d932aa50b035c06486f11b6616dc25d87d910821edc1ff83a7075a4a12997c44503ca0e8c1318cf6a65b49543ec532b80ce14240a1916908014ca63228b5ca64f0ab41b98015002e0624225827aa5eb035c06480670de2379c2328dd9074e0ebc97a53258a124942991c18725aa3604222920101ae032403386f1008207d400c8277074e1914942531fa45e377c24a8deaa63336dc0f08cf8a6271ca405e418794ce061a6e6c4130975299e06b80d5258e19e2330c3731689061e33081df030e289651282b3056a35ba512cd7d056236ea0c3d2fb0cc2077c98980d501921bcc5338d7d1a8636ec70281871b320a1c0fe82531acd061e2228d270102070c0338a25017a1cac429876d0e96035c06180c90de20dcc0fb82750512291c0c18187002a15b46f5846108ca377c23383af1b9a10348f28df694cf4bec33081df262611145338d791b6e348c98c8d9506e64c7c24e8dd8a63f4c646ca81f7088a348c04081c301ae032403386f1017a1cac396885310821db43db827b0c8a379c2328dd9074e0ebc30392f5a5ea371a98cc0d501921bcc14392fd83fa094c6b14a67893e4bec22281c301ae032403386f114ce4a9468892fd240249c405e84650e5a490c68d83a7075e210468c87b725e94bf6222921fa59e094c6874a67a43e299c696825325f9299e24f92fb0386019c04080bd0e5a21043db921f26321cbc418880b0e52214438f844501aa0324379931f264615b46c5828325ca0a245338cbca647070c2c885b71b1e111406a86f125ca4b3c0de89f703524c861298caea63f1bc46b98d690ada4b940de8cb1035227da98cc0d701aa032403386f10de6119401b83a7075e0a1c6c28d69262a362290fd2fb0d4e1a7c30e921ea62b181c97a521f8192035c378866103be127c0e18067010202f439788310f424c5423283a70e5a21043db93191a5a34ec69b8413243d4c6698986610b8a032437880d703be127c0e18067010202f439788310f424c5423084670e5221443ea86f326320dcc5ac8b510b6e4c766e9931b8c0e35d298ccdb31b5e16dc20984b4a62b070c3789317262a36c298bc37307214c4637886f31a6634e41b986450ada2d22330c66126214c562b6864518614c4e33081e1262333cc12d8d068edf1a9c34f86f30c3a2d5a330c6ab0d3e04fc330876f26220e1c1a79312a6034c0405e5313888a343412983210de64bf41b98adea623198469986610ede4c3e12b83a31a614c160f18d329073215441c8692a60707dc1b992d9851209d28ebc8410e864aea3b7cd2d0cc319843b783a31ada098c6bd4cb58922374a581c28914511dbe3b7831b03c60e8c6d28b0304a6353a581c4451a2a020407281c300ce4b3c9688d7f23ae0aac98180bc8edf11143b78257074634523b7c0fb1bf606940d4825307461dbc12b8cb48edf1c4412b8d4e8cc3039422281c300ce1dbc3308d1701f64aec6fd873f034a06a442892d9196e1c5403b871100823542330c1c30ede4c1406a80c900ce1bcc158825304b619841418b0301f64aec6fd8743034a06a4420879f071a0dcc65987111a952c0e2228d248cc34c143b7813f0d561a7c1a7844501ae0354353866105a619d469392430c3a2c4a330c1c301ca0ac412980d701aa019c378808101f64aec6fd87450e8620c4420872f0f3e0b4c05e838d0cea0dcc0be86651602198458153058ede04fc22281e5038603540338d111ade4aec9828743196221043cf92e51ad24c3615692f186e60e323b7c13f088a079407281c301aa019c9788d111ade020407d83191ada4c14658930d034a069c66a8a2905124b946b482ad06e61c446a38167008207d46bb82750ede1db442088530e32) (ReplayFast.packedGroup 6 0x234251846108ca119c01b83a7075e122499e93491b1e0b0c143534981024796073841323c94cf6154933581da036a999c6f31b16022c22082c326170a1c6b981fd260b094c6ac52f9a5aa363a222ce050a1234220bcc6a90d3e149c3789334800f4bec222800702f2346a97ac37303114b660048076945336bc1b98a28a58b06940d48cb30e2209746a5529b8de21bcc90dc373169936ae39980bc99ef0dcc0f2c6f32651061e682856d19fd05e60bc81e503c2078c0038445030e4b5490081c300ce34dc67e8cf701f64a6a67dd30b25aa362267bccfd1b1236bc07d92c499d3377c2498dd299b721043854cb5a6124d22514c1a51a6e069c0d48ce119761c4451492d91aad07960d280071a6e06a465d87111b5505e60bc844503ca0e8c0038ddd04c636720bcc187000e2c0c96a81789647019c05e872f10621e841c84b03996a37620bccd8903be36bc15684452402070c03380bd0e5e20c43d08daf055a4c5a003c445030e4b5490081c300ce2c8c97a80071a4e344c58182af0179001e37881790de62d340bc921b000e070c0338cdb19d2078c98292f919f133a690d92f5164611140c392d52402070c03381e5000233a405e82af266603ec67a4ce999b633a407d8cfa99b7486c97a8b2302f6336c0f1933319ed05e60bc921b000e4bd45918445030e4b5490081c300ce4d3c9a980bd26961bc434f86a90a4e079499e8000a6a7486c0038445030e4b5490081c30e521cac42888530eb21d2c0c280fb19f233bc0f18d0503d216dc680534f82f2486c00392f5164611140c392d52402070c033818119d202f4999934b83c64d266c082af1b754cce0c392d5088a070c06b80c900ce1bc40f28001055e33d46ca85090ada4c446c5874508ca20c41d383af0f720ff42068d8499d31cb442087430e5221443ac921b000e070c0f38ce899f7486c97a818701ae035406780c90de234142b68cff08ca4ccc1d78cfaa437001c97a8b23088a061c96a92010386019c09f81df263236046dd82af017a1cac42987c72692486c6d85349888a061c96a920125ea070c0338007164636ec6c082af017a035c06a80cf01921bc49a1c46526660ebc6d6417982fa05e466d81e31646336c00081df030e4b54378869f0d52149c67b933d855e4cd667a8d95264714246034cf799b6077c0c383a3034a001c97a844525aa48040e18067017a1cb4420874319d206a467b93110a12369469accc30e2209746b14cf799ee3294388825d19e133a60e1806725b633bc66ec5090285336e0d2800725ea2c8c222818725aa48040e180671b0236ec69982af034e06a405e8cdb196e1cac3888a2910a6354414487070eda4c8a003d2f5164611140c392d52402070c0339309017a001c58145938de21bcc5a6837319ea3654284859296074bd45918187088a035c06a80cf01921bc499e846526660ebc68c4007888a061c96a920125ea070c0338b23261202f439488510eb2001c5818007088a061c96a920125ea070c0338b23261202f439588530e960dcc0c1801501f64d2420b84131bda34040ad80f519c92c0e99a8d2e800f11140c392d524024bd40e1806716464c2405e872b10a61db43a580c301aa033c06481a5000e2c0c9338cb906e64d2c0c4801301ea09d466e828900b602a265ccd2f034e335a581c007034a11140c392d524024bd40e1806716464c2405e872f10621e8439588530eda1d2c06180c916060dcc9a181891a6a00540098cb904ea0a240549349082632fa581c1a5088a061c96a920125ea070c0338b23261202f439488510e2a363c6978413035232cc3888d4b008201da003c1a5088a061c96a920125ea070c0338b23261202f439788310f421cac429876d02fa4d0c69a8ce9000e01049618d4b195e2c0c13a4ce9888a061c96a920125ea070c0338b23261202f439488510e2a33a42d7934f1a76104c03b535188ce12d29a7c445030e4b5490092f50386019c591930923cd33a60c392d5088a4804591930925ea070c03380bd0e56214c3b6817d0e5a210439788310f424d0c69a817b034a1d0c3788ce903c2168c27f934f26a2050c6775351834e4c44664534f888a061c96a920103864c4467a8ca519e228a496cc1f525b14c4603381429a6b06a46978d2b03ea0a2c13a4ce996464bd4222818725aa48040e18067261202f439788310f4205f49a1817b034a1cac429876d0e0e0e1c06b80cf01921a5c37886f50d52079469a81a7035233a407f8cb902b64c449a784f507a6119401c848503e628a400c8289075a09d46c5534f81fe1a5c355813d02b20c32674c6f319ca33a49a6c5b716a14c4606b80c301921bc423080ab197a15b46614cb9830e4b54591930925ea111490081c301aa033c02f8057269632e269ac18725aa2c8c984838725ea111490081c301ae035406780c90de2350c6978d3f26964c4469a83af08c94d0e0c392d52612070c06a80cf03f64d0c1235349888a061c96a920125ea070c0338b23261202f439788310f421cb442087b701aa033c9a4534b80ce02f439788310f421cb442087b7081a0ea49a4c3ff268f17f49a2c24d26870c541c653418042092299fc6a90b0e1a7c29386f10de62d345a1856d0a1233fa99ec18725aa111499dd2a5267349c469353378c8a114a99ac1c303cd4c261569308a6671cb442087b7074e)))) (q (q (ReplayFast.packedGroup 6 0x16dc69b473183ce34b2333c731101a20cc15786070ccd4c7618a83a0a3f30abc00380670de635d46d981f70c0e0e8418a824083db07b469b4dbb804a1a7c353861d0662074404086f306e60ab46dd8b5923f2039c98e51f98f46019c05e87290e5e214441887d50f420e54379869f0d4e18745ac87a32692181c8fc8d74a69308f46b851f98de62d7432f91e58c0e104c9778d2c9b7736ec8a6c0e71bed36ee6be82ad0d3e1a9c30e87a300ce02f439788310f42359e3798b59047a0e52198c0070d3e1bcc3548d6706624b546c48d81058a0e8418a833d19ea149c69780fb0a1237ec0be8b4286630cc415b8331004a359c38688df011a1bcc8a6828703fa36ec51282b31a8e0e8c12e8d6c9b771bc404686f3050e00dc231846703fa0a0c14487a303a2020403380bd0e52214438f91e48e1b00046dd43319ace00943d181d10102019c6cc8d691b020acc8fc914d0e1a0cc28fcc0251b3235a41598d8911be023437880d908c2119423383a726910cc63a180070de60e8418a91f904ae33d41988d7e9acf359c15b88df011a1bc46b380d908ca0e9c2308467055236249a4d3491b1d359e012914d267a359a1c8d2d526120e4299ed2d51b1e1e8c04081d100ce4c2405e8731101a20cc39788310f42366433385fd00e60e4e12683150725199e33f8666a29b037c0738d8f25ca32fa6b3c025070e289437888df011a1e8c0e8808100ce1bcc05e872910a21c7c6b3914d05060a1c144803703fa118c23391e5a5ca479491ac03d0135282e32f8a0aa3cb4c84658514d804a1e8c04081d1070e289403380bd0e6220344198d891ad2181c333867f1b1d359e0468081000e1bc43798d9905060a1c144803703fa118c6b38467229a010404d8cc69b8f37ac353869f0de6479246fc0250ada1e8c0e8808100ce378407388df055202f439788310f420adc6c58dc7057636c28f2c61d24922d6246fc56d1bc2039c0128deb0f460744040800700ce1bcc8f28d8b055e02f4396872f108220c43a187a111be4c5c6d883a1062a48d298bc3731bc21bcc2e2934d1a71237e6b988df1b3f367c6d851e58de647926cfc2570746367a6e3c56d1bd6237e0e882af262d009637888df004a0234251846108ca376423383a7075e371c2068df1057a123c07386750cf219ec2fe84b722964da2012c2bd11be37c4012933d1b2a4d9c33c85fd11be379c00386f326d636dc1d093591bb24d8e2468067075a4d8a9b5c6790bfa1234073808100ce0ab405e872b0e5a214c420874b0eda1edc9938dd926d3019c9b1c41307fd4cf646f86f301164cf2012c8df1bce37c401293631b6d4d9e0e28d3ea6c7237c1d1935f9b4a098c7015359862a379c24680e70102019c3db87b9108220c43968745017a0aac6bc9235867a4aec0c3402591be376420983ad018e033424680e7004a020403381cf26ae365415680bd0e521cac396885110a621043ea876d0f6e0ffc2fe86710cf612dc233844708d211ac13c8dc719860a2491a53578de64cf622092fc91bf0af446f530b83a2020403380e709224d2405e8dbf0e52107c42892958faa12da46fc0070de21bd499e88df011a4c2a6e1c40d1b85237e99e8675004a4a542b680070de636c46f0933f0b8a34e42db88dea67f461c1d189aea67b009494a856d0946373c9ab933ea52b001c37886f5252a0234251930b88c211940159366a5e74d8c06d5295a52a0ab49ac856d03a200940408067030e378407d80e7092202f4394872b0e5a214442988410faa1d2c3b687b703064d7c6f08491019a034c0638dcf08264bcc99e8274a52b15b4378929526160234251802b08c94d660388025000e1bc437a930b055a4d6404684a308c211949b3c0db26cb0ebc9b1c0ed09114d662b681d10102019c6f080e7092202f4394872d10a221043ea87b726b24d7e33a86790cf617f46e7935b8922039c0338413097616242005359810215b46f080e703a2019c24880bd0e5a21043db872b10a61db43a5872910a21c5403880cd018e373c20992f304ea4cf40c1934f800a01da979c06703e6005c0fb83ff25e635ca99ec1a50dea0a2499e80a9015e016c240533d8dea1bcc2428cbd012a2cca985c56d252a4d5499e8d88a52b1bcc6c591e581161104985402582fa06049ad802523ca0b249af8db6a3cb341400386f326be36dc1d083151bf634fa012c02501021bc494a808d094611842328467074e4d3c15482c91b6647946d7534f8dea4a5404686f10946118423283af091200ac9ac532b9b12363c67a849b08264caa94ac0250ada4d6c0c0817d000e1bcc0c38db105920e8418a8dfb1a7100962b686f10de60dcc9a78029004a00ac06880d3050e4a529adc0070de64d6c9af8db705920cc41d0833d1af24d8612b8da4a6bf1bcc1b98d950116110416192fd850e4bf46bc535b80e24d3c9ad8daf0592001c2b69357011a128c9aec0db05ae19d29adc56d00e24d3c3789357011a128c230846508ce0e9c9ad82a905924d246d9535b8dea15b49ab808d0de2128c2308465075e12240389359800e4cd29abc0070de636c416483310742367c19e82571ae54d4e12b8d9ea69f15b43798373269e3624045844105860a1c0fe935326ab1bcc04582c3050e00dc37884a308c94d4e9828d72a69f0dcc99e534b8586363a99ec56d000e1bc437a86f32666) (q (ReplayFast.packedGroup 6 0x12842d485af0b5a13fc0468465075e0e9c230846706620ab40e7808100ce02f4394872d10a221043ea87b71b8636fc6e992f3883e12d292bc08d0de211941d7802b08c21bd415c92f29b87019c6578dc307f909e613c93471b9e09e49a39348a2af495c0f74279866209e48ab8cf71b9d455e13c8331055a02040e78067017a1ca442887d5004a37346ef935922ae373a9acc6f1000e16a42d782b91ba619d433d84bb085637728abc02506620ab404081cf00ce02f439588530eda0dcc6b881f704f6111c6ef82bd22ad0e560e780810729455e03380bd0e5221443ea91572637096c6fa51578de2001c6e685a90b5e455c33d86751bbd37362528dde84f30cc41568081039e019c05e872d10821edc39588530eda1ca442887d506e6009400386f104f233dc6e685ad0b5213fc2d7931b07fa100400b827b0cbe12ec6f0531b882637826e6c331055a09e467b8dcd06e6378420980d900e602040e78067017a1cbc41887a10e5a21043db872910a21c5497e928580ce4b626e6c2790cba0cc41b986a70d3e187467b8dbba49248c213cc331055a02040e78067017a1ca442887d5004a001c3788dbb057209e46f584a50cea16a433d8de10b5e373213cc07306620ab404081cf00ce02f439688410f6e1cac429876d0e961ca442887d506e6009400386f10de64c9c942841326c632bc1fe85fd08ce111c23584ff268223a413c85ad0512031c25280ad198d36ee01286a70d3e4c6c6f584a51b754c6e19882ad0102073c03380bd0e5a21043db872b10a61db43a5872910a21f541b98025264e4c6c94282bd1bed4c6e00380670de2104c65783fd088e13fc13d85ad03ee12946be5285800e019c378922f0b5a13fc20185fd0cf237da917c4a51bed32be03386f108260ff493984b4866300941988caf245e4d549428ce8a45f36242478d8e995f1bc4250808d08ca00dc37992a70de2001c25085a90b5e023423283af074e11842338d891b0a32bc20687b310a21f5425a8d8e86634c6c917931b056a073c0408067017a1cb4397884110621edc3d0833125aa362c1c98d88995f001c03386f10b5a13fc1fe84131b1d0e4e15c92d500e60ad46c793630bfa0e4a198d31b056a073c9a8817b8116020403380bd0de60adc967844305060a1c14481f302f6373c39588530e0e1ca4428871f0102019c6ab8cbb00820cc20bdc08100ce02f439588530e0e1ca4428871f195e01041298d7319620eb40bd4caf8e56214c383872910a21c7c04080671ab232bc1d6803d02f705ec04b5351856a02040e78067017a1cb442087b71b1635a46c4934d8c0e4d8c6c7531b804a4c6c220cd99011611046be82530cc94c6e00386f1094a16a42d7931525aa0b1c33a8d89269619ec98d8d970f66106442887d50976363a9a5d3471b9e4d262468dd2a68f12542478de0a6371bc400384a50b5a13fc0339333075a100c1fe85fd08264d2c33c5315894a4c2e353869f1b770af430c8678872b03ec0f6c32124a1009601281ed1bb20e546dd83911b6e4d9c972ce05055e1274040800700ce1bcc05e872d10821d0c3338d79058a0e8418a833d23cb4aec68243919b7602040e7837323ca38146ec849d055e019c05e872910a21c5439688410f6e4b9439788310f420e4297ed34726d14b967028dd9093a019c6bc860723f34b641ff439583da0e548fc8d94a3cb47946ec51f9811a0adc9ab51e5882637c21cac1ed072a36ee0738df09acf187446fc60716ad110e15b92e4872b00940f68e051bce12640408177000e019c37983951b6e110c6ca82af11be35e416283a1062a0cf49029213030d237e0f6866787464d82221c6f30116110416092fc872b00940f68e05072a4b5467b8d94872b00940f68e05093202040e78067056a02f439588530eda35e41ca8d950c8a0dcc0fb827a872b07b40128e05093202040e78067056a02f4045872b10a61c1c39488510e3e07b404080670de60adc9728283050e330c14481f3007a0cc691a8097088605ee0bd801883db4bec01287a30102074419888df072a199c38682af00ce02f439688410e861edc39488510faa001c37982b903da359c6d983a1062a0cf495d8d009acf1bcc5ae91f91647023403386f1082620cc32f8b229067104c04680670de220ca0f6c08103a20abc03380bd0e5221443ac817d03da079c69d41ed80ce02f439488510eb207b403380bd0e5221443ea872d10821edc04686f1082619fc591c4bb096e162423383fd074e118a333c1d101020dcc97d866690674da420083a70b124d4423146678f460ab459143958662237c0128667072a20cc07382bb1b6520ce01288df0662199c1ca808d0de2036423283af074e0aa43d181d10102019c05e872d10821edc15d80250e1a019c6d78d6f262a36b21cac08d0de2036423283af074e118423382a90d3e1a9c30e87a303a2020403386f306e60e5405e80e71ba637dc98d8b58872b0aa434f86a70c3a0744379872f10621e84419839516b22d7432f930b047a35d2419c72f10621e8434f86a70c3a359c6be4667a5f600943d1808103a20cc46dd870d055e019c05e872d10821d8c39488510faa1a7c353861d0de620cc3338b5916ba197c8f291f99a6e17149a64667810207441578067017a1ca4428875902fa199c3984833a3f2374a333c72910a21d6433381ed83da) (ReplayFast.packedGroup 6 0x11441ca8d6f08a60094942930b0e1a36bc37886a70d3e4d5a942c025010212942508daf0e1a36c430383ad26c632dc3da923f90a61f1a1cac39508a3122c24784932616377a1cac45308a24c2c512839499e3022c15b80da872b1bc400385ad09fe4c2c04081cf00ce02f439688410f6e32bc39588530f8e1db43a5872910a21f542d485af1ae2377c1ca8cfd0a32375421484b508ce33c46e78dbf811a1182678c02501024a1423593371976110c6c44caf80ce104c6784451839e114c012808100ce12942508a25017a1ca4395872d10a2214c42087d50f8e1edc2288d711ae635f41d6923f195d114604081cf00ce02f439588530f8e1db439488510e3e128406c80cd004a1bcc98284131b9a373c6df8451089a19140049302a60b02040e78067017a1cac42987c70eda1d2c25284a1004a4c146e78dbf250a1132982c081039e019c05e872b10a61d2c39488510e2a00942c98081039e019c05e872d10821edc22093510c0e4b3c9b19304a69f12446ec459386e64d3c0c442d585aa036a229c4530b2636ba65bd337089a36042358443196d164e2298592a6f316d42c84593804a1bc43798d71169a0dcc2c953039b12110c1418cbb0512026a6dfc2b1018e0334040846708d211ac6df8cbb0886016c6c4930301594a160e78081264e164e6c48253259e355a229c0250de21a9c34f8593261618742298d6f25861c32229c59326162894247808100ce073c22980bca47f4cdc23586619ad2110c6584453891e104c985872d10821edc39588530f8e1ca442887d50e2a0094378866108a60234230846508ce0e9c25b923f26d1114e209848f004a020494293692492181c2298d791a5a197c97746618b8a009437886f31c0a350c22085b70cc133c61fe8401074e0eb46cf92491bd5164e01286f10d4e1a7c2c98db71ade0744678870d26af1874961c607185933c624780250102019c2518db1075a32e49b186031b7132e63da87b710a621043e3872d089a02f423582ab176f32dc2218d808b27104c247808100ce073c5db8a25017a1ca4395885110a61c543a5937909fe164c069802502ee001c03386ab0d3e32e40aa834702b201dc0dd80412585164e04081cf00ce02f439788311016036406680250b264d5c967850919e2094c67953798e5a21043db872910a21c54209848f269b019c9a6533380ce1cac396885310821d2c3db937307f92ede25181cf091e009404080670de21bd42e29379017a0ab415893331af235a469684430b6e1214658846b176d4de625180d30826123c012800700ce1aac34f872b0e5a214c420874b0f6e4dcc1fe936909fe4ddc65c815506c60d1a9bbd3770c0635e42848cf2a6ef380c2848d06a6eb034c355869f197205540b083469973073c06c80cd01021bcc01980f101fe0a1c0c4818506e632e29b9c1cf004a020400a83ad03120dcc9994025a5f60092937cd8919fa0abc9375371800e1a7c37986a9058e36bc1d0833d26df153c291536d8de216a42d686ab0d3e1bcc15d83a10b920e8c28c834aa41302f49048142a69b01dc00483fc82f70b1c13c40258de20094003817b0b52452c2d6531d82ee1bcc0e2924b1a66484e19e83a0a297153c2e44dbb8a96172213cc48f0cea19e433d85fd04f1367e3788d9d811a119213cc401229612ea0bdc00701b21bcc13c802502f636bc1d08315094a1c34245808100ce34dc0e28d9d25aa0cf4398cd890e6233f26cec17b04f236bc39fc3a30e43367412b8d7082f7001c06c86f304f200940bd8db307420c54252870d091602040338d3b038a1c8496a833d1b1e3404398c2af24251c860bd82791b6607961d181819b42095c6ba417b84f20094252870d02f60abc250848b01b202040bb800700ce1bcc39081811b620e8419e83152496484c67f4181830209e401284a50e1a07940bd41818e42009425080d904f2001c379817d03021cc46d883a1062a0cf469c8dfb19fd1cc6245808104f20094252870d02f60abc033817f017a1cb442087b70e5221443ea84130de20eb41fe84ff0b4616bc33f84ba8e4309e4012817b09421c843988d9f1ae51cc601284a50d3e1a9c30e82790e1a1bcc3228b570c0e17fc6bd472184f20094252870d02f60abc250848b01b2020400380670de605fc0be80bd0e521cb442888410eb21edc3b1873103ee181c9b18241263a36c20bdc0250942122c06380d9019a09e400380670de605ec96a8d8b1b020eb41d08315067a34bc92f8cf501f637ec0a081a5035232e439f87451966015c428883101561f543dc8467195d05ee13c8025094a1c34250848b0102019c353869f0c3a1c846dd936d02f6110c6b482b3269a497c916417b82f60714655536d8dea023c23584850de62cca390c279004a1294386848b018e036406980cd0102001c033817f02fa4db4390817b088635a415991ed1a5d05ee13c8025094a1c34250848b196605ec658536d84f20094252870d0942122c6c58d7302f70acc0bd4721807a0eb423580990e461c8442088530f6e1f5c65753478c8a2b6a13cd2fb04f1370e03982b901b50cc66f08df70c8a0cc26b3ccbf0886363a674cd990886331a198c6a70d3e1bcc6b38d7484f30094003827909420cc46e19257004a12849858ce89b870cc4012800704f2128424e848f1bee495c250930a86631bc4012800704f2))) (q (ReplayFast.packedGroup 6 0x94378869f0d52104c69a839107264b942d685a90a46152c5c2439387462c849af4391830234d400b800705721bcc1d0833d062a0e1c0f292d5004a1bc4229870d19aa19d499f82d3129a09bc448418183ca005c0408067030233ec05e872910a21f541c883931b5e4b5401280070de21bcc6ef92571b120dcc5a485938c8a373a1c9d3591bb10e460408067002e060467d80bd0b2636ba0c0c1e5002e4b540128081000e019c20981810e6232d405e872b10a61f1c1c88d810e1a4b1492b8db087231cb442087b70e56214c3a5801725aa0094040800700ce1bc41c885ad09fe495c1fe8393002a4bd21c8c3911b291cc6209801705724b5459087311b6d2c86209800700ce1bc42d685a909fe16bc0bd4731804a01d437886f31b2a4dac1b987311bcd06060f2801705724b5403980250102019c3788181196a02f439588530f8e164c6c0870d258a36c404693428b271cbc418880b002e4b5401286f10de62d342c883730b6e34ba0c0c0250302164c69948db88d6241a2c9c5870729060600b82b903ca19e42fe86750cf64b542c38413004a020403380750de21bcc2e285930e7e34bc05e837303021cc646d8b2108c211941e684388b271bc42db92ef128a4cba0f2c01705724b54040800700ce1bcc0f2838707424c7418a833d0b2634c43988000a3af019c8f244538102019c8eb82af017a1ca4396885110821d643a192bb08a5475e033928519ea475c3ae4d3180ce12946ec8cfd1a6e16dc95d8cb7999a07ba2c9c1e5002e001c15c86f307420cf418a8387263a4b54012808100ce1bc42098cb70002164c69884a11a6a0abc05e87290e561cb4428885310821d643e387b70e864b0427f85a30b5e4b140f78d38a58b0eb499b52c187fa00541d6814919fd34d600b800705721bcc1d0833d062a0e8c96a8d2f1afe33d407d92c51bf534c69728d948b27009404080670d3e1aa42c385930a4e0abc05e872910a21d64698850908a7114c6774d318de2301a65bc1e5002e001c15c86f307420cf418a83a3094a32dc69f8da51a0a03ec6fd81a5035234d265bc1e5002e001c15c86f307420cf42528387263a4b54012808100ce1bc42c98cb7017a33541388c3099ab1bc43798b4c996f128c0f28017000e0ae437983a1067a0e1c98e80670e5a21043a18cb719fe03ec66e4cb78e5a21043db872b10a61f1c20981e5002e001c15c86f307420cf406380cd00e600940408067075a4d8c1fe844d0bfa1424233846b0ce24d046528c0385a602b22c9c6a90d3e149c2e286f11a5e33d42db8509180507960f28daf002e4b540f280250de21bcc66a41e5802e0ae400381e50883073c98e41e5802e4b540f28cb5004a020403380bd0b261cac42987c7088236dc38684a11b620eb465b4441802e4b540f28cb50102019c05e872f10621e8439688410f6e1cac429874b0b260ae4039802508820dcc0c4801525f9110696a8d9509420e4e39788310f421cb442087b725aa11041c98d8a8b27104c0f28017057201cc0128081000e019c05e872d10821edc2c992c11a62366c96885fd049207ec12e8d50a5a3019c05e872d10821edc39488510e2a104c96c9368a583161c378869f0d52149c9918cf88b27020403380bd0e56214c3a5872910a21c5420980250b26005c15c933c9a630ae40398333105e093401985fd02aa13fc20041e5802e4b5401286f10de6129433381e51b5e335690d8d888ccf073c0e88db6872b16dc2e2839483cb079400b92d50cce33546dc82631b353356012929a8ccf35fc1318d9683cb128c252801725aa020403381e50cce02f439fd3311a65199e0f2801708260ae403981810bfa09341998d331a7e33bc284933283cb005c96a80250102019c2e281e5017a0e542db8db7055a36521cac6f1184d079600b8413057201cc03387290e5a214442087d50e8606042fe8671049a19ec18a833325de47920c0c72d10821edc39588530e964d8c9b493731b61005e0038395002e122c0c0930b000212746e941818916123c9b6934e802f005c6ba8395002e0e8c12b8da0802f005c1ca8007004a1bc49b685c50302335469641818e320aec0038387004a1bc40c0870d0cea256499f4017802e07941ca4017802e1cfc1ca4181a61e199c040806705664bda00bc3950746005c0e28d2d04ae34c200bc01708260e540008025030234b46bb84a11ae60eb496882af1ad2110c65881a925814b461ca8d2d0576001c1d180170002031c06689af004a020403380bd23da1cac0d4885319621f1c22193371ad135de69686f10b8a33566bc87218b6e309a0c0c3950746020403382b3017a1ca412b825310a234c46a7875925a2079a00bc395074606041ca84a50e320e8c00b87208e3307449b3401788260e5425285c50d3e1aac37982bb000e0e8c1d0834b004a019c37880171af234b42db81ef02a61d7460188410a021c646bb807702b600fc66a4017894a0e541d19361072a128c06682bb0746020400b82ab260a4d4c1d6930326c54c1637985fd0c0619c416982831b2d4c0e01280810f661ed442888530eb21f1c226846b250a4b3c2219320a50b34bc229c5b703dd005e209800705761bcc1d0831500ce02f4394872d10a221043ea87b70ec6114c9b480170481114e15d85fd0c0619c46a0867b25dd0e561ca931b1ae911463018df4872b) (q (ReplayFast.packedGroup 6 0x39c245801700ce075c3048179010602f4394872d10a2210438a87b723f11826253801703ae1bcc06c80cd0de2001c22881a300660a1c98480f12372039c24580670c12020c05e87290e5a214442087d50f6e1d0c41981411a09182637980d9019a1bc40038451034600cc143801703ae46e4078932b1b2907b637980d9019a1bc400381a300660a1c07891b9002e4a94355869f069e07b425086091a63074c6848cff19c3191467a4609a612039c2458017254a019c6708cdd010602f439688410e86182403386071a1233ee190814099c31a7c353861d01ce122c5a48d731647236c67f41eda3721aac34f834f0d4e187437980d9019a1bc400381a300660a1c98480f1006a104c073848b002e4a9403381d7094e118c233844b03da05e404180bd0e5221443ea84b7096a16dc591865f1a852c8e3788c2c88971a7c353861d1c0a35e4682860711b507b6984841301ce005c95280670896337404180bd0e521cb442888410faa1edc25a8b230b1234240f68d7c99bb36643038d6888971a7c353861d2612039c0338c030106112a601cd6919ea236e1908b1288a3039c2458017254a019c69382b508a24b5490092710942075c69180bd0e521cb43978851108220c43ea87b710162c8c9bc4451802e349c95286f10d4e1a7c30e8d110c0e236c93884a108a230b246dc017243d114600b8d271a22181c34f86a70c3a0ad4073848b00ce075c2538d23130e112e05e87290e5a214442087d50f6e20ca0c0c017000e1bc437982bd25f6060468b8db30112477c0d180270202114400b928d1a2e49d4033848b094612946d88db71b5e0eb49294181857a005c00386f10de6112c670844b0302005c46d8cdd057a300c33a4cdd88964c2a46dc6f10dea0224043808d1952121446d8d1c980701cc00391868897060400b86f10d3e1aa42528cdd0896347c0f291b91806340266ec017094a075c24580d3019a4bec15e800700ce1bc4379921b1a36020c15691b9034602f467e80f10e5a21043a18141243a0c846b8444b802e129425181810de21a7c354844b1a3a379c8dc8cff1807149c991444b88964b5400b84a503ae122c06980cd25f60af400380670de21bcc60191b9034600cc07882490bfa4d8c5a487b9055a20c46ca8cf50e8a3372601c44b25aa005c25281d70916031c06692fb057a344c1568cfb1692119c234846b0bfa3464654867100b6300a225c017094a075c251848b019a4bec15e80070de21bcc2258d7323ae34746f382b101064792225c017094a075c24580cd057a001c37886f3089646e40d18033050e34c4156926f856235a2698c3ad010a104c97d8067169202f439688410f6e4ddc1fe444b802e12940eb848b25f634441588b490c0634920c0d2fb057a005c00386f10de6060468b8db30112477c0d180270202114400b928d1a2e49d495280670916128c2528db11b6e49bc6d74181a5f60af400b80070de21bcc225818119c3347c590c08923be068c013810108a34a1406d4181a5f6112c00b80070de21bcc0c084511a3602248ef81a31b8604049424451a5f6112c9854181857a4bec22586750cf619e42fe8181055a020c00b80670de2123c209930b1642075c05e8d310e521cb442888410faa1edc9ad84b71a46379c233808908c1112e00b84a503ae128c24580d3019a06041568083057a001c03386f10de602f439688410e86112c90e8ce11a3e07948dc81a308a2340290ec017000e019c37886f31a3646e40d18cfd006603c40a08315105d338600b800700ce1bc43798d311a3a379c8dc81a319fe11460788cdc8897060404182ad002e12940eb848b00ce02f439588530e0e128c06682bd089648746ba84511bc1112e0418017254a001c03386f10de6346c6b88dcf034607dc22580f10202006401f8ce0a43b005c25281d70946122c06680070de21bcc6988d1d1bce35cc8f2d1b9034633fc0788cd786424c920c0c2bd002e001c37886f3243a479496a8d8f1a26060404491df0346040466b8dc3250b03b40e04cd7802e344c8dc8cf50de21bcc04480070346040466b803f254a019c25184a523ae365490d926f8896494e209850900ee0ff4916d1ef0e2934d600b80070de21bcc68b8d81011234d28f2d30b243a0af400b80cd094612948f2921b23ae075c1588450a43b037c0738d6688a3021424582bd002e019c05e872d10821edc6988d1f03ca11448dc92211a01486e00b80070de21bcc68d8d351b11479600b80070de21bcc6888d351ad1475e00b80070de21bcc68e8d8b1a6b48740d14d31802e4a942238cfa83af074c0eb8d052372348a67dc0850826019c5a480bd0bfa1ca433888510cf64a525a4c067010a48b49b1481f9ade1c3437886a70d3e18746d7860718551f1e8fd87b4802f4bec00b47318ac61702304d2531af911063048839103d0e4e3788c32804b4dd46c94017800e005c01281811ba60e460c0848b092a495c6f041818916123c24692571b9d00960c08025074636841318df483cb12946f84025830236cc01286f10de6486c0c092f9002d060600b82b9000e11040f2801705724b5404080070de21bcc0c0838707420c5419e839307221cc400087c70b5a13fc93747c78102019c6ca91d7055e4832398c0070de237642d693710b51114e2db89448727060400b800705721bcc1d0833d03ca) (ReplayFast.packedGroup 6 0x129400b845108a60c7469f80e903c9114e6f080e91a7111466d980e91a650c762b6929a84db001c63c80e9192505e60bc92011a5e362c6cc84991ad201ac012826d017a03a46c7426d9b3212646b4806b000e320c39688410f6e36241d68cdd1b1e0ffc207815f1b2505e66c782bd000e320c0778d131b1601c401286f11a5e03a400b931501b617146ca856d08a5009601282ad055635ba012d26f1b01005e91284a50916480405e8017094a001c1d28669000e0094003837302ba169c66a402582ba322200bc72f1062202c39588530e96122c6c08d8b1a2636246c78d951a5e15b42db858f09fe140401240078de6001c0bc826d08a20b141d08315067a005c925831d094220ca00bc46502f2114400386f3058a0e8419e831525aa20cc00b831d094a0002232c17908a2001c37982c507420cf4925826c872320c439d401784da005c952925f0c8a498218ec6f10de6022400381a301e2477c0d291b904da0c746fd81d51a7d0c7667781cb1a0909b60bc826d25f6114400386f3058a0e8419e831525aa0234378839123be068c18e8833034a03c42518cfb055e00021c8c00704da05e497d8451058a1bcc1d0833d062a4b54039808d002e4a940338d1b2402344c6768d1f0722104c23280bd055e09c469384c326b9119603387290e5a214442087150e86485403b426da5f605e422880070de60b141d0833d065e4b5423286f304da001c0bc83a100ea4a4a136c6f302f2001c00b92a50c12344c138826d098619d499f82d31115130e68f8d0d19da1a7c37986a9094a348c29385c525da346a232c45108ca0c7637886f30112001c0d180f10066477c0d28179058a0e8419e831525aa01cc033883319f6031c245808323da02f418e8cee88cb05e422880070de60b141d0833d25aa005c68e920119da001c0bc86f307420c5400b80670de2343468f848d017a1ca4396885110821d643a181ef028e16bc2db91e088c346e494783a3069511460bc8017000e1aac34f86f305760e841d1834b027e46e494582571a211116033831d01790c8e24a8dae863b019c39688410e8622720f6c49923e106066708d0882f3005c952800700ce1bc4379818102f2345c946870d0112068c93a803503da020c15786451b6211946d7848b09424bec6d98db7082607546ff41ed82f234d415b8d8082f3060400386f10dea05e40f692d5057220cc304808d08c211949b28dc283db05e400b80070de21bcc0f6831d011a119468d803503450c760f68181144a05e400b92a5000e019c37886ab0d3e1bcc22280892372068c419834f01e20adc18e85ad09fe114419186451ae633fc0fb8321028a1d144188765248e0902191d1b91b1633d40e9832288a335f412d8e08863b0adc37886f30112001c0d180f12372005c952806703ae0c741918d891ae633fc0fb832115be05041378745146220c416687651632197c12043238de21bcc0448007034603c48dc8017254a019c04284990c8a35a467a832102821d14418872f017a0394697431d802e075c37886f30112001c0d180f12372019c6cc8e0508a2020c3d1874510621cbc8a680bc83db06045128179002e001c03386f10de607b42d684ff0b260234230846508ce00dc01a83a7075e46f468c8d271a22490c021840d093a100c3d987b50f762144429880d0f521c1c3b383c9078e4a9c00b92a50b9a019c9008d1303ee496c00c825b04a60c8c18e84c32481164e0bc86f1000e07b42d685a903021a7c354844523724dba225c6451b1d111600b8d11243e18220f6c69f03021a9c30e8a2502f2005c00380670de2075c0f6808d08ca00d41d383af237a34646939243081a12741ff89870f6e2104396930683db1a7c0c086a70c3a28940bc8017254a001c35586a9263e112c60191b910660d3c29382b703da020c22286452492379c2c98cfe888b1bc43798089000e068c07891b9002e075c68484451afa0c848a692508897060498f801703ae28940bc92a5000e019c37886ab0d3e1bcc0738b21011246e40d18833069e03c415b81ed0896020c05e872d10821edc3a18caf08a214249014b2181ce4c7c00b8d271a2234743038b4890671bc43798b208c13005c99d41798302005c0bc883303ae182496a93091ba6034c96a8c0323721bc437980cd000e068c01980f11066122c417831525f637c46808d8f0a1234c6041925099f733d46fd8d2e9807005c68f460982f220cc3048dd2906703640668017254a001c37886f3245e128468f8de10346191401982871b1d182634f81810d4e18740bc80170d5237dc68f8d751be2181c8dc8d010a4e164e2848c1883db1a7c353861d19ba300a0bcc48b01a603340c08017000e019c37886f301ce05e42c981d70c124b5498481ed2372068c01980f11b1233f404180bd105e1cb418a92108c13005c0bc859303ae060451286088b2703640668017254a3734250859324351826073848b01b2033400380670de21bcc0f691b9034600cc07882871b1235c467e8083064209aa228c0671a1233ec6be41ed802e346a0bcc0d901a603340c08017254a001c37886f308a246e40d1803302020a1c98481ed049217f40bc84a11a62104c073848b01b203340338b4923ae338c041803f1bfd05e60c08451237207b406986f10de6033400381a300660364124882f062a17f414393090826))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1635386970dea17d405e872f10621e8439688410f6e1cac429876d0e961ca442887d50b8a4b540f2874505724b540398d951c060dcc99393450bfa376420883fe8e8b1bc4379856d0e8a09d61b981f504ea085c5a347458de234bc6cb85b725de18ec61141e58de21bcc6a58d631a560dcc2b681e48e771cac429876d0e5221443ea83a50e0e03bc15c92d5240201cc37a867505b2033414482a7011e013c03d929906c610140dd882f015607cc23392b91ace34bc6ca85b709691c1e0398363252111960038c8306e61192334c08b22810cc619892328ccb01bc029807a8cc3197c61646098c8a38120bfc72f0179005e3798017019203540e1817f1a2e3474688808500d60ac430485931a4e4b3c22182830932343c6548289008e19840bc80e11a1919862358d1e8c1334446928609259e095468746099a3a347c24680d501ae19e42fe8d25010a34440e1860901d23432304cd1303ee0ac4035800718ee02f412c872d1a2a21043b1815d04820c8467644c38ac61722232c5c5000e1bc437985a71932324c63c81e58b6e2d120bfc081002e070c06b922526164c7c512817f1b6235bc3868daf25060eb430381e519f203ec23286451b022edc9678d51008e006438388530e561ed405e922101c24b6a232c1e519f21aac34f834f1ade035c985870d1b5e181c0038c890d4e1874379881f16ae2c440be831b140e366c198c163037507966b780d726161c346d786070d3e1a9c30e86f1027e4c64699856d103e19146c08bb7088606a40de89f282ff1a7c00b80d726161a9c30e86ab02fe35cc6f5924903ca0d3c59141e59bc2078469c85c51bce16dc621417f802e035c9858a250d3e1a9c30e86ab08ca0d3c0bf808f08860cc40f284c319ee1982261c32109860dcc67a41e58de607941b9934686631a7c353861d0de635f46848ddf25ce0c841988ad882ff1a7c353861d263e489437a8485037a05fc3048d75196234b423581a913c9182637a84850ede1d9c39d417f8de635f46848df7198e05fc190846b06e62b52232c01701ae4c2c0f086690c1105fe0408df719d219946a1846b01c6011c91c4017802e05fc2328d271a22347468b84430d561a9c34f86f50c3a346c3038745069e33b419084850e751d1634f84650d4e18740bf8d271a22001c63b8d1d1a2e005c22186ab0dea05741a38d15090a0c5c3a2417f802e09a40bf8bb7259e35440238d6f00d6119493e8db101022894379808b056e0a1c0f98daf075a1e8c67c80fb039a006438388530e5602f40718db28f4735bc232870d1b5e181c34f86a70c3a001c644801704d22edc6d884430dea12146d9815708d606fc93389de84d71cec58b865f163105fe0e7808108ca289400b86ab0d4e1a7c30e817f069e09ac6b98cff1bd6492446d426b8dea110c242808b259e0adc379828305120a1c040869f0d4e187498f922503e609a413587450ede19846ba8d4708d6038c02392391a591dbe37a8485064234046528cfd08d6181c5e54745888609a439d87670cc21d146ba473b8de21cec57f47678c0e374c65d874588d62ba239dcb11088e2b9a135c0811a1237dc67486651bbe03ec13547098df630ca0bfc465263e4894379801701160adc141828908864b3c0bf866982ba0e92304c69f0d4e187400386f118fe327c64785a72585119600b869f0de6022c15b82830d4e0b4c30c867084d70eb4023846b01c6026c00c8cdb0e4505fe0038c91000e31fc6498c7d18e60ac4023846b01c605e691b809a802f1a9c34f86f3002e05e42c981cf1b6235bc6c0870d0c8a18746d7881f0c0e05fc5ab417982f2345c98a81d682f34c54333401784d605e42c986ab0d3e005c1a780070d4e1aa430e8465191236c46b78daf0e1a33e43038645103e2c442b6831b1b6e366c0b4929c88cb1a7c0bc86a70c3a09ac2c986ab002e0d3c379837308ca35cc67f8deb24920c8456c446584d605e42c986ab0d3e005c1a7846489871bcc1908cfd1a12060446f446586e611942618cf71af9130e1908cfd1a120604303876e88cb1a7c353861d0de62b6c56c86451afa377c198c6031c1109ae0bc86ab0d3e005c1a78d811ad233d419081e58d4e1a7c6c4861d19ba2c4a0bcc6ab0d3e005c1a781791a2e344467683210d3e1aa498a8d1b0a4e348c2848afc82f3005c0bc86ab0d3e0d3c01292010de21aa4912930b262a122c29381e51b6235bc6d78db719f236cc1d685090ada2bcc11e840308a232e20f2d31526160dcc245922519aa061c0f280fb1ae6373c6f3845319ad0796245856d030e35e469f81e501f60c84074826a82f31aac34f834f1b02362c6b48cf5064233d4378869f0d524c546c485271b2a14242b68af2802f05e400b859306621a7c353861d08ca1bcc30484c31b61182634f86a70c3a0dcc3048d731b9e37ac30392308c131bc430485a90b5a14642e4460986e61bcc994831d1c09164e99c82fa866305e400b83311b620dcc6e343318d3e005c353920102f2119430e80250de60cc4261cd6f1b5e1c343038645103e2d5c0be91e3140d0cc61b984c30662374a261c373244a33dc24580c71afa350c0fb80e9017a1cac429874b0eda09d41448a47030603d43844465800e1a9c34f86f318fe32246488c9f06e6191430e88df191d005e01284651a3e34340748017261511969858179004a) (q (ReplayFast.packedGroup 6 0x8d40cf8021018605a429081630386035c37980890de2068415c824d0bfa00dc94885c5034634e467f8de31bce16cc2818c128347069496a91b9034632d40c08069072a07b4042827923d5068e04281c10d3e46e435485210d2e13dc039807b080a069415c92d501121a9c37a876f0cea068c21b85f50cf601a41f9833108ce029c15681d71a7e37646f880e9265e12da0ebc0690cea19ec04285c50de6075c13a8d3d0a0616c459e826f14b909d6074827483af01a46e98ce503ae1424079916a833f009496a8017000e3244641819f0c8a327a1cacd2f0c8a350a191c6091b2909e638780e9089509d605e872910a21d643ea81e925de16cc6f641d780d219e42fe84651ba648846f841a39a0233bc07486f10b921a7c35485230b4634046778d031a0a33f42d9806d0a0209e20cfc00718f2072404282b925aa01cc04486f10de609d42fe86790492035c01981a282f31bcc9534025802e05e46d880071912022437886f3033e02146998177251a071c6b791b90e5e1aac34f834f046a00946c086450e1a0af46d98451091a02f4394872d10a221043ac87430ec6075c6cd831b0729075e0e38007191205a46da85bb03dd05e600b91b90d561a7c1a7832301121bc43798179033f110c15b81d682f3005c8dc86ab0d3e0d3c0bc8a25033e0e921c6c05101121bc4379929e833f0c8c0bb8235033e058c8dc838d1ae6356412a8de8871b06040e984490c8a33ac38780f3071911266b48d4b04aa365a0cfc3690646058c07786f5033e0354224829f0d0a0b62224c1c302ee08d48dc80890de21bcc33381c1034203c41c68d731a7233fc6718cbd064206b44e3438d8e5e02140c081ed017a1cb4420874302820c846b486451af905e615e801723721aac34f834f0646022437886f302f2110c0ebc2870066068494c81c082f3005c8dc86ab0d3e0d3c0128449074a0c8c0b4816323721cbc0bc8d7324c234e42298cff1bc2338c6f1832101e616ec65b814082f30c8c35386ab041a03bc15e8499010601bc8dc872f02ee08d404486970dea05e4027807b080a1c8416c80ad0cf6119c24085f5079a4c2c98a846522c6075c078873b0e560e341908d2d01d235d21c6c6a70d3e186435485270e5e05043a188410f3e0e341378a2d144e28ac9bb86251bb91cee3b48cf28e430af416992c70ce105e6191816301de0af424c808300de46e40bb823501121bc437a86f3054e12140e082d9034219ec00f80f100f610140bc826f19aa111c59941798de205e45354449802e1c841d241798e5e112422381788e5f01a40358cf282f3199c0e092d702f21cae05e87290e5a214442087d50e8612dc0a083211ae905e60e092d71a0232946778cc901d201140bc472186d2299c0cf4499a372362c6b48d2f24be33d46c7808500d60c8424680e9017a1cb442087430ec60e560a0806b01e2004c8de824101ae333a191c177046a46e404480070de231fc6488c7918ea01ac158808503920c840f28c9f093219146419279259e110c1448c7d18e603840238179088e2c1a0f2c08500d6001c37982bd192609b424680bd0e5a21043b181e5048207cc0fb8287190507960038c9d0c06323a00bc1e51a3a005c96a85931a360eb424a82c71a2e344c15692011a3e34942088d0d00da072407480bd0e521cb442888410faa1edc1ff85fd0ce219e433d84a525de348a18ec14b022109ee0fd822e83cb09ec0038c890646079213dc1e504f6001c1918c9084f7005c0f2827b063a0c8e378869f0d520e940ae81690b92148c2d1431da5aa001c64f8cf7190509ee0f28017057201cc00384a50cea19e433d85fd04f632246d88d33064636cc2288daf1b7203bc03683ad08220ffc3d988510faa12ec25b85bb08d236d418e8dac84f7005c15c81e5094a19e42fe86750cf64b5490086f1039e09ec6c58de108a6373c6f482ad00da123c20880bd0e521cb442888410faa1edc25d927308010cc623292d500e634bc6c78d971b1203a4208806d075a0ffc3d988510faa12ec25b85bb08d2364c6c2831d80aa10d403d427b802e119496a92010572079425286750cf217f40e782750cf61a5c35386f5074a0b4c38385f504f60dcc1ca831d0662199e3338d3b01c632aa333c0e901c232fa198c0ef0661119624a9348863b0ab40e780bd063a1cb469d8d371a8221041d6841124790e56379806d11c2221c10b8d56863b0ab407781cf00e602f4394872b0e5a1cbc4288853108220c43ac874b0eda1edc3d0932725e20c544178021005e01ec6e1840503ce0ffc514427ba5aa34bc6c7934b1b2e3624074841100da0eb41ff87b310a21f5425d85bb02d2364a13ac007190609b46498c8f193a0ab4246806d075a07d6208922883cb07946d88db70ada36dc69983951b65079600b92d503ca379c98b8d8a83cb005c13a866725aa48041d287070ece0c7469f80e9091a171498486f303ca0c747028d9506e619140fa88e724ba09ea18ec5c50de215b418e87211a5d09d600b92d508ca4b5439f876f0e761d1413a473f855a1cfc6ca8d8f0ada0e523b7c49516051d1696a87450ecf37c418e8d8e8e8b4b540748d2f063a34fa39dc5c50de601b46c48dd91ba634dc1b985b711b909d61d287070cce4b5490086970de21a9c37a86f3017a1cac429876d0e7619ec2fa87451be2363c6ae856d04e9) (ReplayFast.packedGroup 6 0x1e9e42487f88f4b212441047a390921fb23d0c8490f7d1e2e424878a8f3f212440a477390aa1dca00cc84100311e7642087f28f1f21043c7473990821ce23c9c85126251c0e42887028f2321443e247878f4e1e723bdc7a70f0d1dde3d3877a8ed71e9c3b547578f4e1d5a3b7c80f10011db640787ee8ed3203c3f34767901e1f423b1c80f0f851d5640787548ebf20d4414474b906a1f3a3a4c8350f811d1641a88168e17215c385474390ae208a39fc85710391cee3d287f68e671e943ee472f8f4a1ec2396c8310fe91cae41887908e5320c43af472190a61eaa380c8590e011a4e41f86928e3320f4349470b906e1a4a00cc70b00311c0e38180188e1f03ec382c0690e09060e0e281828e1b01cc41746ed8116460222ec08d08b902c604380b0815b021c05645f58d6e17d2188c6bb0621091e039824688bf023422f4463811a118a127c073049d092e039824a849301cc124424d80e60932143c08b050d0a0604582808507022c141428581160a121c0c6f3070113de35c84f68aff1bc42bf45818de216022c1c6f10b0515f6378857c82ab01c40aa40ab810e02aa054c087015102be04380ae8be71adc2f945fb8d6e17ea2fbc6b70bed17e635b85f889fb1ae427e44f98d7213e227ac6b909e913ee35c84fa80f701bc03d430f8d760c3a189c6bb06250c3635d830c8dd71ad437546e98d6a1bb21c1c6f307050dfe379837e833b02240ce419b8112066a0d0c089034116163788584817b10fc05e4179811605e234bc48f269d1986365918e8c131aec8b245a780a6453a2c9c007193d12660038c9888cb001c64a4461800e324a229c007192111460038c8e8897001c6454449800e321a221c00719050ee60038c7e872b001c63e4393800e31e21c6c00718e90cc60038c728647001c63b42fb800e322213cc0071939050614481408307020407a81a7030509d6148826b8f0607b641a877683cf195437c41e58aa21b3437441d783ae06a40d38ec483af3bd40d58f76830333340f3417b8cb212020a0c2f9045502f600b86ab0d3e11840bd8443037a02f413c82fa817b005c05e82bb0de60e8406b817b238a0b4c33a81e500021bc4198801705761bcc05e83a101ae05ec8e282d30cea000422192cf03c6077c1d1814103ca09ac0eb8d1119da0c6c68a417b817a05ec0c0801705761bcc1d086f11602078c1c681e5185608f46bb8d7483cb1a9c34f8614830305ec17d801705761bcc05e83a103be078c1d180070d2e1a7c2d381870ada35e46d2831b15b605f44e181bb0256059454686ed06b22c520bdc01705761bcc05e83a103c60e8c0bd81ed071a164a0bdc017017a0e8c15d86f3074203240e181df02f607940f186f10d3e1aa413a81bb02ca14841c6800103020c8c3228d691afe364c18d850315e50e3600b82bb0de6299c1d0427587460aec37983a10192070c0ef817b01ae2854388923305a619d400086451ad235fc1288d4a83db15b46bc8da504b2380a0f2c017074607946888d1504b234920f2c0bd002e06f40f282bb0de60e8406b82750c8a293433a82d303d909d613a8d2e83db1bc466a826f14d5079600b82bb0de60e840f181df07461bd422381870ada34fc6bc8da519860c6c0d48485138105ee0038c75190e31fc18d817a817b1a5c355869f03460d2c0f280bd259e110c0de81570282499c0af81530dda264450786ab0d2e0c340f6844703ae26dc4f183591a2907b637889f683af15b46bc8da504a2358a05ec1e50d3e1aac0d1834b03ae02f40f642798de230c48a8817d141d07b60de81570f25075e07780170d3e1aac1a589af03ae478c91941d781de021c02786ab0d4e1aa414f815700f608340dd814b007202ac1e683b8817b005c34f86f10d4e1bd40de80bd262a187400085930c8a35a46978cb31b1206a430389f3088e12144ef40bd837a079434f86ab03460d2c37a80bd1a1a348c65484851a3e17142db846b03da277205ec017037a079415d869f0d56068c1a586f1017a075c13c8d3e83af06f437881d704f315b443781ed82ae499a0ebc0cd1b2a0c8c0eb8cc2817b005c38c81e501de1a7c35581a30696077c4d782bb010a036c24581ed1a5a34fc6978cab00d60aac2b686671a7634dc05e846b075a1ccc22687a50f9107b600b871903ca1a7c35581a30696077c4d781ed04f10cc6330839284f3005c34f86ab03460d2c0ef82bb135e079407781bd010a1bc437982750cce48940ab9267139a09c48f642758de21bd465981a91b1e121423589da83db0aec0778719010a15b46bc8d95198601ac15581a901c247b20f2c1a3000e321c63f81e5259e094463e41e5800e31fc0358c77002e31e40e282bb0d3e1aac0d1834b03be26bc18a808519060aac0f68275010e03b40f280db0002122c1368c8f017a481c92d4275800e31e463b86f5037a31cc0d48c93090a11ac4f041ed800e320c63b8c79038a05ec3228087019a327c0de8c7303af19d40d482d310ce21820d1c3a3002d067e428874882f7001c63f8c83055619140f28c9e82831bd4242402581e6050200bc025002e067c6d883a502ee4a340038c89071a01cc07781691b6a01ec2028d3300d24b546c08db308a216ec1b18235105e1914019870d237a035c0ee8daf1b6e14240bd419f874a005c012807306c620bc01991bd03ba1a7c8dc86a902ee))) (q (ReplayFast.packedGroup 6 0x21c04580891db63e947ff900b07460b6443190070ca24034190846b118535fe10a82171165342e04680870909332e10b8ca78b9a179a516cd791b32220c462826f132d231604588c5145a06a40d58f6e945b2314043808b1d76069c776494d810e022c77d81a9203d218e046801d011600bc04486f90d361aec6bf8a2d0b06218c65388af19962532431c01d005e28b435d808b10c621dc665c21504de3522653c087011205f46538ccb035a342a6d9c0cb019202341d080169b3336644b180cd019217242e285430b5936c604a82171dad36be37e89709b5b41547db83212091369631a85e69b37111c2b74963811a02244b14d99805a00741b4813c9b2f13ac6cac2ff1b1f1dec3f44963899e160a194c329005a03240aa89630aaa26a24b1c0c9005a055419489629b1328b41534963935225661b78d7692471d142f248cb842e33a2462c0870116022476d8fed035a3d72458c6fb134521c606580bf05b11e5e1b483a48f171bf44b1432981920ca40b080cb07170e841d243298652032401681551afa2562194c5c9019200b40aa8d89190635e447a832910ca23140be878a865303240168155190604fc0438089065205741b48d8102fa1e2c37e8923116214ec08a8eb31c3a232c7ab803d01be01dc1c591568f17021c0448d8f1ecd0ca6194838707490ca636182e30dfa21c40be83770f2e1e2c1ab83289b271aec37c4d8f9ff206b47724d898192032c1d092969b0b1da42754d818dfa21c26bfc02d003a1aec35c813c9afb023404484d50b05232e36182e306aa0bfc1a68328918b231429c88ca9af3021c04481bc9aef1b3437448ed8df623b26bac1ab1ded35ce36685550dd135c615f8203049135be15c8d669ad3016c05642098412082c3594d6783f609226b1c6070801357607d8d2c999f333c6ce4d598b6616ec7514d5781da0a5c0564d519e5201147c44d4b8df6319a6a3c6fb1751350e038851e9a7f13546394d3d8b9a17aa513ca2707f934d601e846b013134ce2098400903b012c40e4d2f81e603ec7594d2d80d24822695c0610071347e2ed8d198da61aca68bc49d0bfe0ffa68ac1d9020e0552687c1c7241a051a686c2b905b1342636783610dd133ee1518cf981da02b267bc39705da0dfa67ac0a703812af655e863f0c6a2afa55ecacd0c722af2679c36d061d33ae2b286ee99d3172c2f34ce3897e14ac2754ce18b96490266ec12b061d336e0998cd786d20c3a66ac6cf0dd5333e26a857e999b04040cd4cc9899e13d2663c4a50ced330e10a8290997f1e7c4134c758bb2087c2fa43f598ea11d21f5c3eb00460fd265ec05b08f632e61d783ec996b1dec17e4cb38d5e17e2658c5950b8132be3a584749953133c27b4c9f85ce0e1264ec7e11026179434684e89933133c27d4c9586d20c4a649c3e309f532460a986d50a4d323e36a834899170f7426684f899131d7c3264c878d5a17d42f9806107620fb2641c4cd09ed31fe3a1877098fb0f8c2fc4c79a3324a2263bc6d502a60d2263ac7430f9531ce0ca857e98570f748be4c038bb200e25e5c7fd0fc613aa5dbc13709f52d5e2ec85d700710b56267857c859b0b3416a4b498ab217025a3c13906212d1609684f6967b07b43cc4b238eaa2c8608a81b296231ddc1484b0382ce06ea580c2df06f12bfe0fe828095e702140418ae78b9a193256fc4c10ae92b6e160837d24f52b6600f822a95ab016c0554a8d9b7e36741d7848894cf49143da4a5d80d214243e2916902912936022806901c2291c01291ff0e3d291e0d68096945b1aec35b82309453010c20683ff144f48b403b4a25809e02aa50ac59f09aa15f2503c1d9020e066a4f9c0c7018a19d24f0c319241d212604b884903d1277e08682e7033527760aa851902e9276e116822f05d20c3a4e6c9cd0922126c88349cda23a123c88449c381060ab48e149c18fe60fb24d7c2e506192646248879291cf01c40ef80da91c300f420f846f00ee237e95e809891bb47248fa48db855e48aa44ec39b01b5222e8fb8096910f013c15d80ef053e0b6442b80ac906b078c41a48678a8a13348db48618b7612d242cc3a907f9215e32886f890ab03fc0aa485380c20fb2428c1e901322126922875a90831fcc1f8483f86361c3a40ac4a5102920f608b8141012d20de1a083390d6520d6164915890671ce4391437585be0dd2418c46f013120be2dd81e89053050c8e982409047458411748218d6a1be240fc509029120762738118902f45d41154815859219da407c14325d60612406c70b0ef9202e301880187520ffa3fcc3db0caa460c2f9476d8eda1c623fbd2cd00ed1fd60e291f68fe70ecc1d886b28fdf0164152847f01591fb615286f8869b1e243be4345868a1a941a6444580e611123f3c0e124711f7602f91548a4b04bc29247d181064ae23e7c0e725e51f2624892ee8f8b125c910473781ea1cda3e1c07f257d1f063799172804b071c01247bf838e4c423ddc48f26d11ede03f92348f67017493247b1885245b23d5c6f122bd01de0338076813701fc04d4277810609da0c2c08103090626040818887ff01b41ff409780fe025a227c085089d0ff603683fc880701b4201440180da1002120c06b048105260348148828701a40a1414580d205120a3c069028d1136042844c813301fc04c409d80fe02720f2c6b503c9) (q (ReplayFast.packedGroup 6 0x41e60b3885ca07301bc0b38e7c901f203c4b65015864243aa7facff5085210ac88a4ff5a21e10b488848dd80de23747128f931f2b10ac7ca48dd91ba104c74c4fd98e5207ba46ec06f22d6389a407c06f0b5e12cc40788dd1c4d3cee3dc922722ce48ac006814291bb16bc46388dd1e753e6e2058e8e9e7712cc4078f3b00de39fa79dc80f096601bc0b38ea09e6317542fa484d8d5a1a8429147638ec62132779c1671cfd1f9e04087e691bb14f44d2480f91ba203c2598ef32222059c216910e9de7105c40788dd02ce1064259912491bb12cc46e8e9988323e6a707c77f060923762598f928c37186c350861690bb434c42dc40d219d203e2598517a1a6106487044b380de203c2598e7d0a2710ac86c44f180e201bc089816a8967203c03884b30a2e3f62259c80f10b621742158f950a26101446384b30956203c42d885d1f7615a4270841f019e0304013801b007e03cc28b903921ea071c27888331e7623740d281a70156405423d890f8afa067246ec03f11ba0462419c1ad1065145e2898405118e12c4255885d1f7615a435c8e0f01a6033c2d284cf09f6243c28b86f8921f00ac00d890f07dd26664cc8ff503563bca4ccc1ad034e3b82487c6b70df21954327890e8a2f19444cc451389fe216c20f880f095612cc202807300e200ac00d802910ba3a6428983f11c463f4c84e80f320621efc3a0924504a641a428b822e9d3301c4037854902d9144e289841f1d1310ac87b451785120a7c3db8f308a271adc27f842b0852383c0398071003600a486b90a91fb644547ca85170a2603cc81d87bf0e82491412990790bde1acc183822b05120a7c3db8f3c90bb216c2158429101e059c88a485b901e01bc42d85bb1c89216e70784b10956203c0378e9910b612a425980d3019e3a5c0b38e251c8a217427f85aa90bb01bc0388e33038e03cc0398e631a5a0ac41d18e8890b701bc646885b10ae21728f1c659014e1222407c413082212a425580d3019e01bc86b8e8523c613fc40785a8a3eb00ac00d86510c9e0fba407c411082601bc2078eab02ce38a485390d712be071c2b580f3101e050c71e87410af248fc70e8e9e9c3f034c01591ec9c3b0eb42264d5d839a3572707c0d3019e01bc37885a9093138367068e1f1c1606a470e4e0d9c1a383c0d58e389c1b06b40d38e0ca3e3086c2f649998dfa2662419c099106604628f6c65108bd47ae8f08e7ca2d701bc71484111c49429e038806f1c6e1044719495f80de392c2088e449193257c464916a918f0dbc85388c6a3cb193c2f951ab897e46aa8f1c0d3019e16aa8f0c413083e43328efc07100de05aa8ebc5ab1d31388e7118413083e3e3a711c06f1c4a101c7114a6794ce02628dbc4b50dfe12da8b6c6cf225f0d9437550d780de42d488b842b1d3142d620984111d593aa632b86f8918f46dc463807300de3aa485a825b22593f2e367836122d9231e463835112b301c40378172918f01cc03891a512b20dbc89790950dd2435c7e586cb0a0a231a514c3a91451203640682fca3a732d467451b7a3a6034c06780710b5646dc2d451d381a6033c36685aaa3871c841e348c9919208f44af49378d9e1ba2463c937047a231a8dbc4d50a4544be06980cf1aee16aa88cd12f222e180488c512f8c06181c89750a799aa234406780d30aaa16ac85386eb0d9625048c083fb130946062b38902a14f01cc03890d71fb20c6c853517d9b1e4a2283ed0b104a641f28b9c657044a32ce659830ca2db01cc03882e5069545ae039862f07f642a28b2c07322bf175430c51598e361ee4209934ca2af0a1c1768380a2ab0ea420483fca2a30b14909514d88f645061d7845ca23b15dc8dd5109a36a091a0c4c56d0311441e0e680fb029141561db86b2a0930aac120500d80be0fbc1f984f30875402e22b8a14901f073407d81a7101d401e075807a9fff1d7c3ff4fed887e191a2f0c77d0ef61c2c42785e10dc93eee038806f02d93ede0398249005e036a7d2c6f30df13dde36a86b29ee313441f74f6f87863d7e2e685e49ebb1a243458d969eaf0d7c8d44f25878218dc2f24f138786327277bc1bd0376015c0564ef58baa17ca776c6230b9617942388ed38ece206265cc5f50be6018465c4ea385d6049c1884e058cbe173c3234e0387a20f8401c4dff80b602c26fbc357047a425a6f8c5cd1bd7179c65accb5103537a608983009bbf159c3774dd9810e022c32b8225054d37362af86e89b8f085c82e8fbb063641326dcc2170bd936de36586ea9b6b3c9c769831b1e251c063c987009b631594374438b8652032c064838a9b5b0f147924d99878a1c6638c8d858ed213a26c0c64f0df114862a9852093473dc47af81a91d790ca61b789a90652268a6bfcd850f09268e4d188a69afb194468549a38df60b4c4d14a2d8aae13d24bac5e7129b1d143c1490d85ba0bfa194c32911e921de368852290c702542238f028a87150c641478b9ed606a475b432986520dbc4d48d79051236cc0178a2d0f16218c3d988c51b01219637d895090c721dc3c580cb005e091c14480bf01160e8c16c88630c9e24346d6894d10c924361b48d7e8f1709bc3c548c3819a032404680891afa16ac2c04877918609bc14480cb017e021c00e802f01120b6443186510c9e243443b822f1b6225d2461c0cb005e091c14480bf011a) (ReplayFast.packedGroup 6 0x144e0758a248a1f07f411744b9899e15fa259c5dd007111fe1d58469089911e61c283a087f3080c376404d809a10742f183c88303071c0c089e087ef12842bc85a8877b0db43754325864a26ac10c89b0864b085410b89b8847f19bc06c867084730ae412441f980b602a200dc071003601bc0fc90a71c6907e60fc801b00e2104c20c8fe281a313042744065808a214200dc4051c2a1fac00d855920660c9470a83f901a2101477940258df6269200dc1f90a260c943f582391c2a0fe4012848f01e61014015801b00ca13fc2a4855507da119c4af81c701d20ef40a189690e8e1ccc37d84b880cb07e428983250fd608e470a83f9004a0344202851700ca08fc25984b10a1224ec8fa86f8847f08e40fc806f01a6033c4998509047d019628981f9064a1fac11c8e1507f200941de896c804b0344202851700de00ac00d802507de019470c847f0df1019600d840500560fbc23383f109c203cc039806f008a01944198e3e80cb006c202802b07de119c037806507ee391a11fc5ab1c910096079840500e601bc032802b003611e403f80451d3a399c7238495075a071c0d680e107ee119c1f684e10ab2157c08c8d430e6a47fc381823f00490fde022807f01e6071c07083f7063d11e620280f300e601bc74e8e671c8e386424a83ad038e11e40a187470f7a100c3018ea488f3034427f850908f2145c2ac90ea88f3145c060801b118e15a41f18ea901590fe6069802b08be101470a802b01a6367c28b84790df10fde391924524160fe40a180bb07ee143a711c57903391d0611585f881a303440679263002d0fe63a083f925bd350e0798d2d0f2613fc39a8d4287f30fe40a14e15847221726fdc1ad111703844454dc180fe02147884d439bf6046211cc1f90a26370411c8e15080a10342098d430832001c06090ff107b1fbc37c42398826106470a8f4f0832104c03990b1035a01fc072803f01e6019400d802904721d0492291c9107908e60e380e5007e03cc01287bf047608e41fb83f91109385620c841300e641f26fdc4e10ad137062098419208536f620690fe9a87145c6e04c8d89be1aca42fc1ad034e3b923f5c51302263eea287c04500fe03cc0e3831f01c21c8c38f920b00321e4c11f920e89e30754254c50902851096254841f084a4442254ce8921e110c627083ec83f307e42189037085640ea218c325074610c21dec5af077910c60fc84f1085612a428987eb01e610c428747eb80e23f6a287cdfb064243b2278c43103f2144c039807121a6428c7eb80f3074640546fd44a980e642a2218c1f90a2601cc0d281ad0952428c79c8711086112a628981a503f210ac0d68f3d03f212a4060801b015602a432c806f08a211ec6de86f88953030400d80ab015219640378451080a3bcc240443184a641da192c4f10a2507e6037851303f239141928e950b5e01bc0388e33038e03cc0a1920b0eba323422880c1003603a40f481a5035a3854055913f01510c9603780711c66144c0fc8e45038e03cc0a1920b0eba3a5407483bd03d206940d683251c290ef62db84b2864b01bc060801b01520a241de83251ce10ef6074806f00e238cc0e380f30286482c3ae8741247601cc73180cf004e020c15581f71a5a4abc254837103d2066c0d38e3a864b030400d829701510c7e0d680e1013107e621885c90a5210c42ac85650a2601bc2188e451c46323422884050182006c2e286f90b0e40cc74681f9034a06b470a80ab0cb202a20fcc513009601bc74a80e900e238cc0e384310b5e03cc0398e6300ca07a43ae87392416046401284bf077a0c7c192850f0fd620e40fc8d4310be0062711c06f191a114442b8e2290a306b44284e23880a00ac00d83ed10b92326022883381c220ca3b1c5f30a171ab427d443180de39f40388e331c463a5c72284050056006c74a87630b6e10c4373855f06ce21741f89165119110c60378e9500e238cc7118e450ec616dc285896908620eec42e44318c8610c23b1c06f09fe034c06791d688631b943b184309c47140c2988535118e25a2710ce431c8e101c722485d80de21747468e95083a3a6a42ece251d26101c752451390ba388403785131cfa39ec2038e7e8a27144c710885d1c453e1e0398e998da21862711c1671c45389e2038e349c4b10447cd4e2380de388c713485d9d32107c712885d1f0e3e4a42ece99083e217274cce251c42144c86681671f1d2176710885c9c4b104c2068e210a2641e47c84e219c42144c0b38f951c4a3a640378e269f2b38940378413082238a22c5c58b0971389687a8f9300de3e5471250f59c423e1e0b385129f0b1fa43bd83049c43144c03790f509e638847c284131f0d43d6202806f089240cc779c5170df1350e37d899e8a27144c2c385c71de6350a86fc41321bd3bce0378d5922de43d42078ea49b7b374420f8dbc9ab3105c7794d439fea161c6a1807100de391474b8d591c66140c49950f580de45bc7554ef388261064892480f929a17b2289c5130b92203a642c6530df123760e381ee8a2f00ac00d86b90d6e0fc2289c8dd101e144c28b840500de3bcc20381670ab211246428e7b21d740cc37c50d781a601cc037802b1b3e40e605e84529de72374289806f1de5145e289903911b9144e46e81670a2e104c28950338056006c1f8865507d940c681884132065)))) (q (q (ReplayFast.packedGroup 6 0x358e1ed85f89a4f0d544864d1d844e17e24cfd28118dd0096012899e9a2715942e04d118df62b3a687cacf1a1b1bec5684cc387ce12225c0c0691a1d29761b18344948f05bc21a816a93bb3e1427749c384060afc143499b8a6e14e42958b80931b0b0c33a49898d862a4a424c0e1109125de0f089dc92e7073c4e1411b8096046a032c0e100c9259e37b8d8892c3039c8ac495d8c5a37da4a7c3c11dd9252e0ea8a5c927b1064712418983a2062249cc49d1ac520c607188309253011452348e181c623823e8c2ad0fa11f2607487c88f8b01b43e247c3807a1f0a23fc48d08fd0fde0ee83f6924f0774711431f808a0c7a480c36f1b9923ae0ef9150913703bc68648938c3e33a23dbc0df0f6d1eae00387aa911f02040428d1d1a36020c68992d51a224d5469386a70d3e266a444c6f10de6068401a91dd01ae36740ed801690f30b9c1bf451783ba145a3ccc12b1ead1de602790068ea70dbc6b9464b8de636ca30bc6530ca20a7430b80c7015e02b4471802308c5185e3298651053a36fc22f88e3004602c214eccc30ee202b20d8c64b13420a740d8807f010a194c32788bf0c2e08b478146178c9e194c44941b1853a22fc325894b111e119c040808500fe020c3bc8617113624e43a987990ffe390c47581b110f22224471894f08c615d456f8f1d075e0ed426289291e423c6c27a893d080e151448041b1810201fc0d885c512ce16e42df8f4c9113020403f83f9111203642518281050600dc1058463032a15fc76c8ee71dc21a8c4cd48899b7e117c01b83b518e60a1230bc617053a01fc04188bf0c96252c3bc864f045a2222490c3ef09e922264498efa8ee30084011876f8502036422f4617917e192c4a58779053a0adc1fc864f111e119c03f8281006e07f4105845f0946224c7808f0b1df2181c30b429d917e192c4a5876f01da1dc414e888f08ce02040428d69015e02b402b8889113624e43cc87ff1c8623ac415894f0aea2b7c25e84fb12512226447864f08ce02b402c8085010639244499056905706542c0429d911e1bdc37a808500fe020c32b86530fda0a744bb905715e620ac3b384750bc6431a3b7c8bf0c96252c3b8888f08ce02040418927018e36fc22f85c5006e008c1d783b50afe1dbc66180b111c606dc27d8921117e223c23380b10c9e08cc444476f911e194c3b74927911e119c04080830ef235a405780ad0042008c02c8dc108c6117c06c828111c62224490c89b11d624e416f879906f1238e0ca88998afe1ac41c24889911e020c32788891126416c82c85c5203e16dc4ae83c51241224e10c821511252226040808500fe020c23a90090f961f4c0ca924f0eee390c44447798ee2223c042807f0cae194c4bb8af310561d9c23a83c5078224a44808b110edf259c042807f0ca6195c4bb8af310561d9c23985b50edd1dc6447808500fe020c4c488990c9e25cc10d82910ee21de48c9876708ea0eec1e283c1124e23f45888961131a13d426684cf11c526362ad86fd1319390e04080831601370601180571932118a661c0c5018e0a0401b845e9297192c45f888f0102021403f80830b0e330c4c488990c9e25cc10d82910ee21de48c987670ae611d44a583bb078a0f0449388fd19f7133c7214cc3917e192c2c3888f0ede26843278cc31b8208b4042808300fe3c7c447846720ae33ec863804f04c239ca6e0ccc3117e192c44785870ede021403f83f91ce2031414081fd01da3d1c6e082551e0539c645f888f0c96161c3b78cc3134239c403f808507f2370434182b71e8e3d2414086010416185e30b89869d13129416180da9ce3223c724c467015a0084723c2b70501330e45f864b111e161c3b78467010201fc04184a108be36fc01b8023076e15e46618cfb1db5330e040807f07f20a1414080c505820b0c05683811dce3b8476c86a51337181c30e8986927301fc04181ed19851dbe040808500fe195c329897715e620ac3b3876f08ea15cc1dd83c50782253c4948901099e13d42ab855b12ce1bf44cd48999312194c44c464b917e192c4ca48e3810a24e489a894a914b01fc04188a51c8a25f2444c07f0106238c4448e4584360a42721c55d09e92c462ab85c09233065425c464b911e192c48c8af3162138ee0fd82469623229432b897c9233223c32588270f3e229432b897d122317346d2464b810a01fc04189110c9620b43bb828e922301fc041828f010a01fc3bc87670cfe11ca447c88f0caa2462447c97d00fe020c71d8911111e19444c4889b15e6086c485cb111059223e488807f0106223c10d890b052231fc57949118ca619644884e3b9c76391432c8e43121538ee03f808304360a443ba87710f021d0c5798e3b0d1e172c17e89870df60d446db898c9c77020c03f821b052238ec3ba4e459132390e57985cd104e38ee3cf8da49c6b0bb41a34da58432369270cc54509e938562a9851e919718944654d758572093208dc4e702353566019801f0461350e0fd824a944b1ac41a549e180a64b224d8c85502e926ae0fb904892d3017409e495fa1ba43a432290c092770f1469e485f90be35d47fc49338d8a1b04634485188261092419cb9f0cbe2e923f5c6d30baa184a338c67122dd1ec61c282950f811bb63388ea50f623aaa338cd591fe919be320863f1731145e087911c830303ec0d480e10301) (q (ReplayFast.packedGroup 6 0x447450c89bea23b194455147718c9e2b022bdc6d30de602344528cf70af61dc4104911d007148560cb86531445484e365921186de1baa906c29d11c535fe25f8d7ea413083c1dd89dca40f08f48284ac5957e188c5624c038bf617d41f38c02832f065c2e286f3104245ba901c2dd05f948064a68304832f065c8ebc6b71f49458e0ca857f0d5a1ac43e085f908f606f266fc6af0f810fd6369834a832f065c1fa85c512161dbe4db8a12835f173469e83bb09121a14047865d0ede191a0cbc197035e242c63741af8dfa1714624419785a606bc66f916308ae02344858fa50d3615fc0cb89a5230d458e08a843f0dfa41542e6916304361a1432e8647104e1e043cf83050dbe179a8ccc26919ed458e2e28a72a0ab171461e4cdf99be1bcc4108ad099bf1bf42e28ab888eb11d476985ea94070f1404a87d28e0311d47698f5e835f1c045fe82d319be06ba3c4c05901611dbe41683278eee0a4a0d7c701087e0b4c0d783270de6208460043278de633dc5558a5b17ea2bc437c85cd04360b7436183550d3a1a5434c82fd06fe1e0c3be83870e8a1d7c3c483270bce191c11b86010cba18745fc4701835e238c3808a0f05a6337c16981af11c61c044df86f3087e41548b191991406173410d893b0ede2042501c8211405466641089e2a2c71bcc41089b2a0ab238c67b89b513ca28144e3821b05ba0d54591ccb512751f2e16e835505f91c061698cdf05a606bc3e58acb087e1c02590c4bf09d522661da90548e0304545e78c5b19ee0f1438047cb85a6337c3e544739e62186c3f592b0836b11cc2df81b48aa32f545e48bc3143a086c3c187850e8a1da469e8ce307862ed42a88b688f972c8421f82d3035e1f2c44c9163012a2c8c4858c60a2c7242c5ea4b2185a606bc3e5843f11320b4c4858a848fa7045423a87cd0fa61f8c3ab84ed164212f40bb857e913304546739163012a2264591c21b078a466244cc11519ee2c3c44c8d2702ee2c8c3c25163979233dc2e6821b143a1e0c3a28f7b8c72179a673c11514ee294467b85cd078a28c469387830f0a1d143b48f7a8f970b4c3e58cdf8e82117c657c4a30d091d0601b80230e8128661e2809508ea1f343cf8217127526ee04a847493731bf455c47cb85a610fc56085cd14462a8c04a83c508ea1f2c3b7c74323ae191a14ec29d032a06f20d7c1af0ede0fd44f4476f887e0b4c134876f22c606bc1c7490b8d6a3e921c7caab17fa2ec452d890b17e906be169876f22c609a4379843f035e0fd41c789b9104228324dcc3f50de626e441089e3140648044d949b98de620844de438f87ea06bc169876f22c60fe41c78a0e87eb06547d2869b0afd0e3e134843f07ea0e3a4dbc6fd13fd0fd67d2869b0afe06544da89e5240228121c7c2691f4a1a6c34a86990afe06544dc89b70c4218644dd41af85a61dbc8b18771053a0fe413486f3034a04f41c783f5022a06bc50c470194fe1c0404a8caf0f05286637988211f4a29f450c8bcc8e0329fc3808b1699b31dec18141af822a19ec21f81ae99a7086449d4a1d94a22ba4380c21b05ba0c0a0d7c2691f4a287434d8cdf19a6339c6508ae70afe01b424d807f105a05dc1be8757035e33642dc80e103960ac43804a1d8de620847d28a75178e286604a8ca087eb0fd44108ac887eb10fc4108a21157e0fd4550438f853a0fe4134843f143204541c78a7f143a2f3a452c2ed072e0e021c7c11504d2480c5738827105a1e043ab87771a4e22941b88fa50d36337c6698ce7194215fc036849b02ee0df40d78cd9039603841c782b12601480e53b8bc9143b02546508fa494332b2c50c8aa315820fd604a83c507ea2b9a50cca1d14320f1457388270f3e18e47af52018b9a0f14573821b197e17aa485c21b012a242c573476f806600d43b751638ee2458c01b8741876e0ebc3a0516388be3d248b151f9929a0c0a8fac81910361dec3b483030d2213b28ebc65d0d09466649d91959da611d28b7cbef22d71bf46004f7b8bca1b742774f699ed23dec0d48ecea2cb13740cc857ea2b308646744c3b8bc60bf24a7c4ab129d305661d852b1829454625584709c4b0f148bc49b7936e26e41e28e24a2871b44309511d8de60bb468f50f5894619e2876c32305f60e4c198838d03021122875c6cb0c392b5e94482ff05ba2b5a863c6d10c39429e046913709ea13dc1d78125007141f63188633174541e61d79078976f0f945db50798abe13d283bc53d0a6a303282dd1bb037941663cd8378a0af2ffc37d8c00a0932ffc37f8beea03f405462686fb189d405637f86fd18e140261a9890ca00f31247fcc6ff18d93fd655c86ff159d3eee3af8ae69f37008c1184f8f80563e3a7cac1531c293e460bb8ade9f1f034c6ce4f858ed220627a6c3b7075e17ca7a4c20b03fa17d2790c4d900713c7629c853b17193c6e1ed8ef49e170d24781c1d9020e0672779c8450efe1f8417f869109d53bb689a919519c53b9e2ea8ee48aa31b342a8851c9dcb1b2c3094ee18ace10da74ec21918b52dae299853d16d5162e2db858a9ce700e417a86ed89b21aca338c6710dd939262608e4915bd39c67c284ec9c9346542744e258b9a193632685e49c471a5437c4c8999121ffa4d8c9b102e537de37e8b609b832c048cc927e8c9b32fc3264db3878645ea6c4c57f0de2450a2b0c5610b81) (ReplayFast.packedGroup 6 0xede299853d16fd08ce1db8197046637ac23a846292332c2c2c48afc88eb0ed483c43b7832e133c1198f8f20f2117c2519069076e157c82a43b78ab632a43778163087508ce0cb8b4919a60b4c23a8f8f08c60ebc1da8197123211d47c78463004606bc01b82331b7e031c05683b718c22f543b78a85012a086c7848ce71e093e3e6f581969e4b1b4c2ee86b29dc3015c07680a8876f0edc0cb8b4919a51d9e1fc837e88431ab4351876687cb028c1f2848885830e141c082c105010ede23a8197169237ac23180371b7e0364169828119ee0ebc1da80231ef63e3c1db90a709f614a408986fd1b2a2f0c6138a731616086c16e83550d860bf477283c10bc22e44262854518250ede6f58f7b1b7e128c1698463006e036414083b7006a035c0ce88a5070a0b6c3528f910dfa36546218a7316161734310821b084137ae35c8b118ca23e9248cc12d09f51d9e121861c88430d546f54415884e108420a90f08af714d46044475832e1ae421f84cf12323e94329864f0ca215ec3b38abf137a2a8451085cd012a11d41dd83c109ea2a742ab8cd288eb085c23a4767832e2464588876f0d723e9432786510ecd2c460cb857b0d723e94329864f0ca22c423c0c7810f3e0c0c77085ea9623133c21f8a8517aa318410d80950b9a11d41dd83c109ea15745d5457b832e24642bd89bf0af6065c35c8fa50c9e10fc56085cd0ca2194c5518a23012a3c9454f8b1119a53c961e091951e4915ee0cb857b0d723e94328864f12321d9c4db457b832e1ae47d286510c9e15ec3b3cb110ab241522bdc4cf0afe1ae47d286510c9e387c329817722ca10fc6ca90710af61bf45e18a731616025410d8766a0e3173435c8fa50ca2194c37e8bc314e6310c04a821b0c4211d467483bb103213ec3aa81130365415626784f519520ebc02f83eea09b193c77a4f6f8da21aca772d2011a793b861dd811309f529e64ba83048ee3133c3a0c06100ba13ea0d7c64f0e81065e16981af0ca2065c7c7808d0ee21a1496e84a31b3a00dc1db8f6e8ee3194434284a30ee219e20d7ca79035e065c6df846301b2128c01b8023076a0edc1d78ee520aa093c8348ee105a608cc5558bf51762296c5788b7917f20f0410d823d209941a63278684a0ab1ad437982ed0d9e1aca804c6b71f77193c7d24f7b8c9e118c16987408ee30e64161877106fd3dbe1408cf705ae1c347b786a50c313dbe06d8d85850232be1cd837e94f306bc2e2916e8cc319847af494f87863dbc330cd851031185e25f8c048aa30efc04a8ec0835f17140d781970ca236fc231864f075e0edc251843f1ef63b942a88ee1129d15460cb81af1ef6194423183b71b7e128c77286d90ca6036401b80230c9e08cc1d783b50c2e10fc3308caf24363b841278a79043615441e2906920e241b483a904d0b6a181c62145518aa2044c08a81c113c932be6578113022a070450246619dc219827bdd2a1035e194c0cb86510c9e3dea7c8c2470c393dee6df80d908c600dc140802304660ebc6698d9519ee3dec6278bd5150a0f1410d90710b6a41b27bdc5cd0dfa29cc6138bc31616086c26083c505ba1b0c8e58d3c9b2b3184693c6fd187906be48581ae929f316c6248bcf18c6253c5d241af8b8a4a8448581ae9a270d4c17e4a7994e6292c53c894f14a1198655c8ac115462b1c4a78a9e835f475c0cb82d30b8a1bcc37c866119a608b40d78a8518c2086c6b08ce71ab506be16786f30df2023421f86fd187a309c539821b06b206bc6a688110746464c7c8918a99cf16d46274cd393722b4264ec3c5193932be21f8c3d18523bb43a98c16943b154c21b4a03870a1dc634e8fa48cc332bc6df438f8d2a1a6430941b5a5ba43d20cbc1b517fa065c3298651241a06d44f48661032e194c0da843f071e1dc42e68a030436287404a84750782334c90d809516f22bc416e87430f060bf41a88dde99a72ddc398916e943b19445d84a038ca6296a3b8c64f17e90e3e33081b5032e19443278653087e2ec45fa8a5b012a086c1c78cf715e21d9e16e835505fa1d5e3c1874383da0a4a1c7c269071d19860da8aaa8c9b09a457341b5832e1944329843f241a06d45078651159619343308a03179d19863278c5a8c9b194c53f41b5832e194c328920d087e1dc43268661036a086c1e2893b0e8620643b384710eae344c4ff84ab13b21f4e1b78dde8eaf17143b741b5832e194c328920d0c9e06d450245619b2a13ba0dac1970ee21934330843f012a1f4c1df81150c9e2e6c50e8c610ac2079461e8c1719c61f943f4874b0eae06d250ec1970c9e1bf482a4661832e194c328920d13ca1dc43268197022a194432786531792086c3308bd50e860f0c5b4856103ca2f0c5da8ce30fd2486c3bd8a1c8e8704548fa8d3c8cc3173421f8f7b1022206c3a1877b15ce466450e464d832e194c328920d136a402421f819719a60f143b881150ca61944906864d22ca193c70f86f70af628c46738a850cc214a41a9821913b9339e08a8ce71a4e09a47dd8782a01348540cb4cd3a23a065a326c653223a48544da81150ca2193c329843f14f21934542921b1462334c40d877b2011486e1768cf7072e1b3c1b283f9068d19361e285cd19ce1884134864ca42b19443298a50a23b193c3298a768ee310fc0cb86530ca248343b892149433008438647718ee2))) (q (ReplayFast.packedGroup 6 0x34a42df8d5a98b714c480a8bc9032206543e082c1004200dc62d8bd507e60f1483685bf2041316e0ca83850582082c1fc838107361f049199185162209fc34d900b2531307681f893a97f319442444bd789ae347a5e4c53122dd2eee1e2893b1f0a0342480c35119b9210e16e83550e161c642f0884305fa178c372480d85ba0d54406476786c61d9a298c753120214c40c88c3d0a62064437986ff182e316c5fa8c5f253e2f245dd8bd7185211c43e98b9a9777316c173836b17f20c3c0ca81131dda30a2298c9010ea614c23f1d2850ef914c6298921b0fc6468495e8c131892309c55c8bef098a17346098a7316162f0c364821b05ba472c49d4827a57631223f1c53124361bcc94f9007209217343f18c27098246847fa8c1314e62c2c94886c904360b743ba869305261dec0478303022607023f1c6f3253e41248038531032a49bc8c284bd0d461ab4358923307021f041c282c1073609a41fc827f08ae20ac252861d24e6192441387e306de1ba479981ba8a6324042984bb584364a9a298c7532436064437991a11ff24a7c5eb8bbb0fa64a6c29885cd183a4a7416e8bb4983b2bc416e92c88a632e945e78bfd183a3a7429892c2976b173496492a5176a11c45c152a589821734364852b254a1c6422383c316d14a6e94d8aaa97772eec5598c07160e30c45f183c505ba1b2429584bf0b9a1c62964cbdf1762111c9524ff98dfe3fd47fc8c1f17fe2c6416e85cd0d9214ac25f871907861f4c5d452c79f0a24ea962c76901a134f64a68d3ca5830f1496052c38c763eea960c3c316c54afe7c28d3ca54b1b2426292a48e271c4c408506b878a111c83552bd8d6a06447d2865b0ea62f5a3b3c2ed0ece38d295dcc27178619345f7521d80664872948cb0b18264aec55c40a381460702939d27318992f5e0ca92990d620e041cd86f317ae4a7c948882aa577131495cc2dd0d921e9a957c17703754a968c691349203240435192a4a54f0864511512f8d9644ba952c12d0abe13da94fc651104119262e68648a533065463985831e362daa945c21b23e20a4493ac777103549be0ca858318e6115c78d85aaa4cf11f40de525b843637c2305c23d0c1548c60ac81baa42312842d250f9894622646ce4fff9ffe191a87ac4ed1f0a3d7a724c21b2405193622383c501a239243f281770ebe19341c2503fa32620427ddc3c501a23dee7c285ec832306449334d9785ce0bd20c8c19121ea2fbc6cb819502ee486c0c88ba10d6e0dbc3a983a51a2a0aec7dd836f200e309c93784c10ffa1f8c16c80ef02d605cc799c1130a5213aa6cbc7d3174243d49188cdf8d4a48425fcc2e706d64a2a2dcc3bf21fa43e42358f32853b0b742608d9683232e8487a819124ce0a7494c904914b62f8c5d88bfd15563dec66f8447243605dc57882dd06a6085417e877d232649d42b981e50b722de492d903f0c5e2fe294ccba1053a499c35b87d31f764a6294ecae908e22b9294dcaa3159611c454f52998dfe2f4c6198ff908e22ea294bc2c72211429e2f980610455064687a8191234245ba0c8d2970dfe1bf45d091a117aa31c461a89a50322429a776c4471dd94a5e17381950f8204ac1885295818e16aa14ec29d24ce1d4c0ca8f1b252316ac0638ef6a507135c8a3521f894a169217ac36919b9064617392332506487c32782f523ca06442fa528f894236fa0c8c19125a54a368e487b4a5171f041865285a32615c2920d19324814a0e09a82290621496e32786cb209a496c798527d85ba08546895231a4620b043e08021006e0fb42fb527b9c0617ca93ad2b5176a49045ef4e05888e3812929c3e10bed337e918864f19be494c2fa52738cbe310a938c1fb0c3149be5e19241184d499e804901ea4cb128422f517b877e45ea14ec195053a160291cc5d522850bd6327923919be0bcc17a8e02a4c707f472352618baa17da92fc64f1e61497632785faa14f130437e92a1175614dc1df90a7249613a292dc061190e4474115525380c2205a238c4c1088e14dc1df84ab09d211c4925c74b0fc949261b19242a48f2b7c5ea844718dd490e1cb83a4a483130489d523d804200dc1f65239a4621f042fa4d198d6e175468c521f8bb2175c90f4cc38caa028c661523797de14f45bc52318d5e17641604f1b81923c6a5ebc19716d712842d5499b97ae266c5b59230a46b449482285b722593046906837e84ff00a4106827f01b52f5e5eb923518212f5e5eb8bed0a6a2db291ac52f0a762dea919c089005e0b02608cb8f0a5a3042918cbdd0a622dda589c6c30d7e2c4a917cab30b122aba912c2b701da0b621c1c3810706022c90652218112022c1c1521fa41a00e490ec1910581485653492b514c5483617982f50071475e0448087037d465606c80c705b1462e36086c315e9459608c91cf03d1458e35b8d80a2a30ebc22f511d8d6e1bcc17985d90d6543d635b86f30df2193c7c7901ea14f2f545d5844722a141e609681c0a0eb0e5c1b18e34a0e3085417e4cdf8be6337c2fd4f1b81aa078c8c54c578caa3c6a5d0c6b70caa3e92471d16104550a76471829d0caa458a5cac3af08c518c65d086310c7a2e525d0cc570c6e2e8282ac17711493e463618b16996b1a2c65a4f0580ae02a20cbc1971692065c7828f8f8abe3c261b786ee9e0b08cc9504ce78ca63e9223ac94d19d1) (q (ReplayFast.packedGroup 6 0x44dc01c812509ed2ece5dc8bb3246d30be36a91b097bb029c2424bdb82560c4a5ddcc910ad12ee65d58c010a6e313a5d9c53b0a722e4258fc53b163d2dfe08181050d652dce11e8c40964713742bf4a538d7e306244ec3991139290615b82d888ab1214546845522b928fe51f853b0a5e290251fca530a6a28fa58acb150a7614bc5bf4b1596e614d45ed4acd832200a4564c5290b9129f657f8878901f203c17e4a698df62c62421cfd51c62104c7e947ff8d82307a32dc6c3163119360ca8582831b414c832864520bd027e2238bb2805300a40c885c90ab20642014d249031a365c014809f0ffe2ff47c88acb14fe2c5c618821b05ba0d542608a688053064437980290d621a7456686f8831b027c94087fe813f06443ff86f30cb6027c35882db0d3a0b9c17686f916222b3458a818d14622c1c5498ac915d1063659184c1108629f204fc65b0ffe49240c882f500522c5404f8a31160e2a4c326821b15d23ef432883bb078617142408ae5031a2ee204fc1911af22c8c32684c1108622f45518651013e335a5dcc4a11b7616b2591ca6b1566210c10d835505ba2f2425f83c3180e36ec5c24b158b9a2aac5788a5b17c6086c1aa82dd24b61b0c4068637098a2de46dd8bde960b2114372465b8ffe1bec32d893ba4922c6232dc7ff0db2415c37d86f312761ac434e82e70df22b3c32d8843200e1304619493b8ffe1b6482b86fb05ea00a4567893b186529f626085cd152629f45514029832a00a478d4ac984362eea53ec6c31b3129a617e87850bc24b1249dc4c11087173442147ff83221bcc3ff86b105b61a7417382ed16462b2458886f918022b34568893b14fa2f346178b1504360f140688c5b0fd124ee534893a8f4f0f143d34a6994d23ef410d8a8494d30f141e184c316cd24ee5348bb9160a086c49d4acd832a160c70f8d7918e616642cb918695931ffc59182e71a26415c4cf81911a7e36ec5648c3509822eac1e186611f7a086c5404ac995922b345588bdd1539401e0ca92670b0534fe2ca8d3e8fff1ffc7fcd14b03213ef695f80d09a7b10ac63d4bdd898219823ffcd3d16461ffc5ee8c6f186a19345ea4bdd9a7a065478d47ff9a7a2c8c5ee8bfb175e173478d8177032a2f8413f844722761ff43ff875f15ce09a467b8aef25720bd45544f1b85820e140de80211aad34f69198191164600a468986510b8a06342d680d3094212140c88651013f17140c6809f22b506360c68f1a9a27344c4cf443d8ac610f2689c1911842300463884bf0cc2130c5d54cd78ca2121411984a1151932261b583a49647465c0c84661878618cc330482b818e16b2014c19507020e641cd92330322065416091850052036c22b859710551e9e1e18b668a630f0c2984781878214c2349c21b179114c631d8db884ff13042628bdc832309fc0c88c3d0dfa09fc298819118c109fe29892a116461e9c2e6869304fe0bb416d86b10a621e0480f8a73161637ac10d835517862f241dd83c109ea2e442a29299200d2f2669e82fc96471a4c7de47a78f022f24349827f05da1a7416d853122de407c5398b0b1622086c1aa8b2317851e0613f82e70a62334a349c6930dfa2f248cd8bc90b9a09fc17682db0d6214c494c8781145e298c53486c9098a1e9c3fe8c8924291e06298827f05b60b9c17685cd17921ac494c8cd704361e043fe8c35202a308489a8deb088e2f5266bca91155a1b2455884c50f4e1ff495a8c8982ee467213fc27f0d2714c4950427f84fe466c2e6869304fe344c6448cd714e532262988cf7114a09a40bb901f1826309c6f584c51786111c644913a99af335c10d8ff90b9a1a4c13f8d13200f462c6098c27161613144064ff98d263ef62988c4e996b32d42f34c1d8da21acc259c5db0965209e32883d9090109fe298827f25411d9e1b183a484ff2f2466b86930a621734413827f22de309c36d8a731f7a130410d880d0ece2c2a13fc82717921a4c13f8fbc904f17345e48cd70d2614c47fc916f203e309c4138b110982307458588438d86210a7fcc5cd1792335c3498531032a09fc4529299231612f48b7884316153ef65f78f338a5e304a689c27f1a253bb6792803899af1a4c17a8ab88f3f00dc11746938dfa1a4a3b3c3970daa1d9a349cbc923363bb4298869319ee22941fc817720ea1b4c6108a8518d24ad43fe879f11951a4e776853119ae48743498ad102ee308495a87fd18de13142e692b916351a4e2b587c107020e142d18c2115a231bc5428b1b07360fe42c484c50b9a086c16e86c902aa413c3498fbd0ef60c6c17e4eed8a623bb461a827fa46606543e082c1070a0fe413f4eed8a622f2461a8d13899e4a6266bccd71a253a762a28c8299af04e466b4d138dfa2f2266ec43f0add2f26298819118c214c45e48c4e983b0e5c74e4bc98a622f24542427f832a0e14105803707020e6c69f84d50b3e160c13f918508bd2f265e48d970a62307416d869d05da334c950901504362c6c5888bd5127724ec40d8c5b8ef6344a60ecbc91b2e14c466992a10436316c61a8cdd163622940bb8eed17aa30749234eed872e14c480a8b111d3b1a543b34cdd8a62316c61a90151b2e334c5e4819105ba3a740bb822d06a60bf43be8cdd2326491a74ec53118b630d480a92a1179206443e082c1004200dc66e8bd508c60fcc8354cdd9622) (ReplayFast.packedGroup 6 0x317299cc215042e2afa629c62d0c7218fc6294c6580a6238a62ecc6518ba18a462a4c658c4a18d463253378c763172999c04100ed4cc61648674a65f00c41f7532b8df62842994c0fb028546b62508579228141c629a86c10c860d6437291ad20e14c9e2509140a64b15ac0ce4fa783923e9a991c88906454c86282853ea63f0eb424a83fe8b8700f403b416d8a8615640ba85c302da13dc1b181e10216055298ec2e306ed4c6e0ee819aa633071c65b920ea62f1cbc393531580a608c411586570be520be074882e857f080c15f8246a62708b413d931185ca0d7402e830e90c3103c430530f875e4992986c2c704994c2608a890ca60f054c0b94cb58d0e32d2981d2fb1b3230ba8c7c48d096d151e2a3918ea603090c11552fd9c6200e408f830e86c30d8466a52fb8bb6186294dc35f05ca4a6c8aa52f9827246a268fc4a108b9201e35d8d1e8b1f163c0c291fb100d4af626c8522a56b0d744d751df8de2364a8c0c06117cd45561af8c8e8f371e6c2b850a58c0e180486c5033807e03d40d380e5030a4af403b404d88d2013224bc1d50a06125a7e2c49b22a9255624a83ad07f9249e07a81c5030923ce0838926903f075440f485d8752102427383c68fbf034c9444511921a034e6c78ce2819f25b437e894125fa14447e281670226034c06785ab10ba25b44aa89a5117a159c2af8903125e006c67187df249e4c040398071068a0d2c1c386b105da15fc4798177250d3f1628891df06a2006c8c089a48a2321744b686fd231e2692263c0f3098e144242ec96d0dfa217252ec07300e229727e1c17d2569217642e88bc8fef03943fb485d9f86269497c8fc50ace1a54037890325f640cc42e842510a224f46de4fc58d9e033c037836f13613f0e97c807300e24c0c00d89a5118e1b3c36588d11206156c4a090a5130a08f47e18fc4a14b01cc2848503130a08f4852530587ba4792981c9a50d9e4c061a988d0a5fb231c4d252fba1ae1be297cc6cd25ef269437e896ca5df157497752f580e601c4979c6af0d420d2a7e1c5011f854bc628487bea5df0f7466452ed8c9e0f7477a4a8d9b7e19445465157858608248ab52eb9eae08c2974c1cf26191536366854c88e3161c2384c7d8caa31f2494c0e1125131d632b8c74a30b1bcc8c24db18d9e0d9c6d84f3b80d23cea513c1c7092d258620f804300ed1efe4b0841322ce1efc00a8005144d35760408d5ca5cf154c21d52e585a20b2c06d454d8a9a463a8d7c05f07d91d468d7875125114b6e2ac84f6a5b34ba434252d5854e0b2c1434487810e023424352d382960d2a968c66b22854b3e35186a502214b3607580aca593175c1eb85f2a58b30845d5852d180146868d085faa5871abc3508348a57f153c42652bda3f61c5a308c6110d654aee26084eca5731b4c30c52a9899e134c8dd4f499e920a1a952c5d9248d294e4998a52824708a4091529d84564a6e0fd8c2e9a3f0b9468f529984de0a32948d0631e520a2c860528580ba08aa941c3fb184149be3bd884f0dc949a61eb84d109f51bb636886eca4cf02240458384a48f193c2fa4be7811a2f9a91bc1e3070148ce35186189647064c5915231856e0a0a7bbc4d51eed462e37c92a9037920c60d7845e8f67012441841a38346193c35b918b1f4a1be416987b2a43b07f414247b3837a07048c292690f660e92853c6af03fe429a90dc2e7061d48560ed91ba980b09bc6e04ad980662b6204fcc05013e306a8eac0610be5462e0d1864f0d6e3e9437c86a70bf2333e86b81bd038202248c2810124d2017c00b8be7875e00e23d5c4630bae0ebc2fc458b847a2f9a24bc0f30285068e0d1864f0d6e1be435582f488e3125c4e641a3a012068a14dcc01189e31bc5d58bd508e230d20d1c1a305361adc32786f90d4e17e402d8c7d199d0a6e35b864f0df21de4076829b0886020c02c86f10cf60e4c169822b015a00dc0fd918508ce0ee481c832300d60aac6ce87ab038a1184136848b0b15068e32781a30d6e1be435385f4834701643bc864f0d6e1be437881a305a608ac01b81fb0b8a457481c41a380b2068c667c0ed05a602b20d1c6b70c9e1be402c81a306a21de4053822b006e07ec8c28ccf08ca266c1d286ab185e05cc0ef91da999f1aac2b48c2f074a476c81c80d703c6333a0d1d18b034546c602d91a187da175c2fa41a38c9e1de435b86f90d4e11242fc8cbd0345462e3bc864f0d6e468437c844924da462a13bc64504ed46863bc864f0d6e462c0db86f908921a7c354816724621194291899aa317016432786b70df2462c8cec2d30455462e0dd9185806e00cc37891bb23aa035c7e9cd9f002d2f8635b8be10d6e3f4c941482b818620aa85ac34702c20d3a647c153185e323c836c2c5049141ae5b58582a0cb0b2433c500ba0162a125f0c2e51eed185e932858284ff09fc30b8be0a0bf063c2bf4123a28e38c4091503f8da63664359412382460c3a816c03f00ed40863168b9ea02b085493f500b98de09bc5b05007a22e42d48944fd5882210ac73e4fd38daa1bb27dec5f50d5e0c327c8c12300713c6e2ac85c89c630ba417580389b330bbc6cc4e1f83c205ca6ccc2f1007134fe71b85091d35344e16382488d131a242744cd7a1c616dc8164c5b9d460c44174803898832f0c2238c2692ab25b44aa85891281062e0c581b89773)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x494492c80130481003e006800f10514d860e381c91d620cf475f5209818e030c06280bf231e475e7fb8e0aa31f098476651499d8e123c76150ef93463af2829c4912291406e1d18ebc9fef01bc07780da91e707044794f6980ea4d827b2c2631d993d6e04182ad24553c6675c8eef84b63b32695c7f31a553b8e7ec87da9d4310447664e9187fe32e63018ecc840707ec763848f00da0a2475b8ecd1d6a03a40e082030746247e12f8ebc8407080c75d8083040a07cc0198ebf06fe32e4156819b25be247c7594e4f89464192726c73b0a81337e18a81449973072475a4a19943201ea63cc48f1d8d31762498ec6979735c475d49a387463afa4cbcecd04b2057475e498b98f24a1a4c1c12d199926064c08e91082643f24c0c407081a3a824bfd16f12a3334c08a876e929331744d14947950a251637e8a7292631adc35d81fb046124ae0e38505028d249624785bb081e12ea48fd23b0fa1246e03083f2920f017c09e48e588d2463a462c08726f60a9a461c0e7085212ec99680769183264c25b48b59ae235bc15348af9a5a3cec00a83fc914f229c831909704a63a12453c8a704b6095472748a7a096098472e4895912a41441318e4c912b097412f8e6a9123429c116456f89822f2c2b7487b821a066a43ac413080e3a4a0c0d01b21de43847f1904303023d3a439c0ef10df015403d480d883a443a315c5650aaa168a2a8ccb907d5075e31582d3114e18ac169880d0c9e21d44cb88f519be190c13786df0c560b4c406864f10ea0e2c437879906c6075c046808b011242f4802844702fa1544439486f8c560b4c406864f10ea0e2c1b1886f19be0074045802f0456497c44a8981116a239410a835904de414a43ac01d005e1f1c777926690df18b466f4865899a3dba406ccdf0c7225fa31ec6c3101918de09c91d68aa321a462b886a83af18ac16981d726ee1e641b48551132e18f431b88a68c7b1f1c47a463799be021c045826f0dbe220c48d80951e3118ae4588cde8aa335f466f85510c7e25422a8c62b1185075e0eb85510c6d18ae044808d0b061ab43518cdf019a032c26186750c262414315863d130518de00e802d1af204f22a8ccdf12c621bc2a8801d005e4674327896319be497c2fd894907ba18da2a8c96310ca337a0ebccdf03ae21940eb8cdf0aa221be31c89468aa3021c04481b903ae21bc4578cdf0062007436e86fd10be25141698d7d0ac61564448890711f20fb448f88750aa118de31588f883af21ec31b88c1010e02240dc888312c64df44cb8cdf0dbe21d40eb92091261075e0448087118a075c32288b71ed121d6169801d005e04549bc8874916f0334065867890eb337c316892490e7337c31688748c6f021c04481b919be21cc66f808701121b7437e885f12fe25c42b18636912f12fc29784ea90f7258c0438089037203340658897116e262c43d892b118a075c08a86450cea3da2243c655090d3b6e13788e9811a021c0458089012a3c7c76d844702fa23a242fc85f1eb518de66f86371209075e04680870112075c7b28ff7035a3b8a2abc5570b9121ce31c8872a6fb1b7466f4f65811a021c04481d71ec94826826920924bd121e1f18486912f1bec66f489599be18e4316889524be225a9bdc01d005e08c29bcc22b24bd4dde3e3838a9fff111c7ff856e9fd319443424f598d4a1abc3094477812a11da212c4190849337e66f89a88f171e2c7ac4f6b9dd23fa40d58f6a99bf45b41c580c9019645b404580892442337c23c426ba02a09ac94c4eeb83563baa777c22b0d5e17d24ccc9991ddd4dd68b689a8a6e7396c3228e6ca6e306a40f441f580da038c0fa4c9fa44e0ffa3e3c08b0112327a3e2c7c50f8e0622601c65518054dbe32a85f2a6db04840a6854902e1142e1f1850b18f94c6e2c1931b0af9347632b83e91a394dae15380ed01554da62ec821f18f94d7e35b86bb26bd4d9e64d93671be549d614992750bd54d969b28aa8a6cf104c6ed5365878a2a82544c35906ae2a229b1c69d24ce0e2a55acdc30c29286e55a8217143529b610c821514d94d861b181749da711dc76985eca6bf0a7c116535d8d1e0bf2694c5bb1a514d6e0728076a45b06b419251cba45a25522f2d1cb0bc94d66922831ea6af47bc3d44a6781c625542358a6697db039c4b049fd93fa04545f65355894a184a42ec04b10b94d4e369834e86f30b7c13783788c171b1c3054f4d9e9a117a9a8d0971f9a0c84865534f8d721be29a6c21906a60b746f853498c3a4d2419b86b2a6970b1453d8247040a0c329a4c2c522114d1e5bf8038a68b09f41c2534380ae02c29a0c2e906194cfe32b85f4a67b0f8c27a523783ba48da99dc06700d201b47195331899a1b540a98522a59b1ae48b2c6f10df1448e07981c722c928de02792cc942f28dc10c8a16a21b3f4c1d780168e2713042e683c50bca111c38950a180be13d27f7c4a5266131768508c5d03563fba857c6550bf538662668e18a14306b462e500f835a069c76c4ff3810602048074f7983f60cf47b6c2c5048d3d9e0e480e91b553d8e16182869de33bc4856910b0c0e448a778cef1214217fc8574ef18c0618048864edf9dbe06ac0d38ef09dbf3b7c0d68ff29ddf3bbc7614edd9dba3ae27adcec91ece06a47bc4eef9eea06a47b14edd9eb606a47b64c5d9dde069c76e4c5398a6) (q (ReplayFast.packedGroup 6 0x100a0ccc00f1d720c54019870c801f0624758800f06420e0475f400f9d860664767860703123ac40ea8509049e03c41b8800f24a10e060c48eb10636406a0ccc1891d6207547618509049e03c415e83711a5a05fc75980350066020c0428ebb1d8a128c14381991b3905fe1c08ecf02fe3ae40c48eb1039a0204761824f01e200b40e182bd06e21d347fb8e0b1d8e095c2478ebd0c2248623a6c3811d9e062475881cd01023b0c034824f0916128c2528dab1d8a3b2c76387bd075a142475083fc87030dc40c48eb102fe3ae45e583808c230c844d1438187023b0a0bfc03302fe08e21c0c49d03123ac404081cd059b03c4127921882ff3b0c63c818902ee0e0416383710c1e3ac40e680811d8601a412780f1006a007c013802d0066070c6518ca102fe459c166881f220e3b2c27f84a50b5a137481f824687034b3c7ac86130d5a0442166c033271506260c482b91d7207de4cb84a88313062475f82cd1d72265c7058257203506260838eb3021203c4019838703ee0e043a78611094a128c0c48eca8c230b3475c802d1d9a094e0e1825b23ad0626762818906e6094a1c0c371020e3acc0e782cd1d7201ac040824f229205fa0fbc1f706e32634763425387023aea0fbcecf059a3ae40fb86011d9907de0838eb3039e0e1c1668eb900d6042401983811d7607dc1b88611062e1f4475e828902ba382c1298eb706d22b62308c081049e48ec62e92de87030e04143437193561d9497f92e8859b052c166434380660922166c033048d093e16682a90066091c166824f1d9e0abc75d89c3056a0e5c75f41498c220522127c2cd055203c4019874d094a128c7638ec31d963b141b8824f062a3a841a18eb10a12207c308d16912a90d0e01982cd05520dc41278ca31942041c0858343067a3afc8ab87ba86e31d3476184a31d8a0eb42528ecb1d8e0b3405d80f1006a007c013802d194632842fe8ecd08220ffc3da91fb0f8a0dc490681890c22043c75947c58e9a17f42518ec5094a3b2c76182cd055203c401981c3050e3aec1568ebf074223ac18a894b1d611d3616682a9004e00b401981c301b61d341438ebb055a3afc7fb8e0b24123b3475b938725611d3601682a9004e0b3401a801f0066328c650920d0e9a0924308c60f0c211d3601a8371055203c40e1810b09ba043c26c8eb11b3a3acc76286790bfa3b0c3e285ad1d950b361548027005a00cc0e18eb905660aac7678ebb0e9a0a0416686748e9b3ae41558ebb055200cc14382b31d9e128c7628ec3075a12947658ec705563aec1588ebf017603c41b8837d1d6606243a692271d423a425e5c31b064243ba210c2ef08423c923ddc2ad1d7500160e98069131a001465c871524aa47bc8ff920f002a3b0c24787bb1eb617f45e54cb9931a32e403b400583a600240028041241e3adc3a38d6f0f7a17f43dd8ec29ddf3b0c77785ff1d993bbe76183a9091e10141ff92270fb24df43e44cf19d823b0c1d4848f00da0234202898d038612847778ecf1d6a10e403780ef1fee370c67882bb1d723aec75f86070392327c7ad4eef8942070c15e8ff7087109de15782769abb3cec1fe4d2f83860aa47fb4cb988563b320e1c1c31d8526360748eb4901707f414a82808387496475c81c309533bbc70541c389523ac40e1815f101524e6203885890173b1c2548eb11d6a078476585b71d92171c207850102a22dea0e1cec7091e12a475881d91d6602040e192591d7201ac75a80e903be3afc158922b244e078476580d701aa1014829867b10163b242808401127217f433b8ece89533b1c24792591d72070c75a80e90952142476581e303ba3afc7598d2f05620c849c8480b880a10d4766880b1d8112a67638eb501d2123c9c98ebf03b63acc6ae8cb91d8e3ad49c98ebf03c63b2c2db848f01d2496475c80d705660aac7678ebb0952101420092270fb212ec33d898c89533b1c75a848f01d21efc70584a91d92496475c85a702d23adc1288ebc9973496465c8eb8a7273b1c75a848f01d2496475c82b119720902254ceb51d8e070c07485bb196e12a29c7c75d03dd12a692c8eb9125612a41908ebe8953070c0ef81db03c63ac469784a91d95496606a93931d624e3c9ca8e3b1d6e057492c5395a726053c7585393a72a4e4c9c753978e8e1ef4200539581aa091c01080c3271e01ec2028eb5057e3aec04181fb1d6e09342fe81c31d863b3412f8ebd02d23b242828ec701d2123c20088af0f720ab48b38ebf0286076c6975393a726090c09f9354a72703546b3824d1d6e3b3412f83631d794e3e7668e0b01aa09841318eb71d7a38ec1998eb1271e3ad29c8c0812431100e0088ebb080617f46b8538f9c16039406a82611d6e38ec6b783150bfa3b0c20c938f1d960774759870f0e8e459c3de871b00ee00243dd8ec6a71f0394284849b0f7e3b1a9c6c29505b14e2e18a8246a4b3496475e538983be05529c3c32f04c63af29c2c1c71d694e0e2508ecaa6ab3ac475a936101de0ae476681d7062a01cc12485fd0da64dfc03d840506c6291c7608ec71d860ea424783ff0f72459c3878147241e3acc28480f11d9600e40ee85db26aa3fda9c0c0e9125624943998746a6ff3b341b1805310514df633e8ecca6f34d840f7525984be3b3248fc3ad07fd20a648f8eb6809b0eac026424183a601a4190800f2456) (ReplayFast.packedGroup 6 0x17a418249978066007c117499196ae17da3b2c6fd0eca1b924c6d04f04b6395a4b0ce4b0b6e3ab21a7c8a519ee0e5c0838d71069d24062b3893691e7175492948afa6224ad2414c2e506be31da2f4c94d0bd1207e1af880102e301740298170900300e408f92ea8fa30b941af8c2e8ecb1d9461347c5843237c23ddc2e50baa2f8492f47658d82452c603474f875e36723a6c3f926a51a4e2c48c1e8c231b4c1a445e1822a15ba2d2c1dd2421145635186b1069112a635b8ea886f3260420f8e9680033fbc000400580e600120d5c2df04360de41378e4503560c0a222c4cd2679100e2a48c82870304548be84ee86fb0f6427e437187ba13e435691e48687195c2fc433b8e720462199c52f1c490bfe08e8cf4856f1a7c34a86cb05fe0ada190cc73065e193217fcd81203d0ade35186d118260adc3698b0b0d961af434a869f187a0bfc5f784bf06422ae416e835506662114372833b0bc230ea199c6d316160c8455c835505ba30f436586950d3e1dfc1a1901e86431a944808c3d0d461b4460982b70d7a0ccc61e82ff0d461b4460982b70d96211480f88250da2304c5f784bf064230f41dd83c51786194424091e3189210fc5398acd15ce09bc5a843218fc213a45f742ff8da2304c3698b0b0d961af434a86a50d3e1a8c17f8ab9064221144098370864304e41878351056e0c8437243718d7a1a8c34f86a50d2a1b2c36886d316160bfc55c81390622083c27d83bb0c7217b217fc2ff09f60eec19d434385fa086c37c865314e50cee1aa82dd203e1be432992a10d2629ca17fc35505ba304c15b811305fe1dec42783338c721b92197d23716d50c8609c84fb06221be42f882c38c7230f215bc5290a5e2d145f7425d83c616aa0fbc22302760c420e1c65917b9066635786a1068d062623d8b9482c303a44c840c185724ac40fd8d6f05b24c4c82680611eae08aa013c05b17cd003e07292f080070624705800303863ae400781891c1629ec013404185ce0c42001c1891c163c6400181891c164ac4013d18f1d6d000e75f81c31d72000c763400583f634aa001c1891c16000c75883150009000e0fb8eb9000647bc763816109fe062470580410bfa3b0c8a48d32800705840c48e0b194632840e18eb900821b440018ec90a2a46d438681991d8e3ad40b080031d92146476585b703863ae43ac80dd26f1000e0b081990312382c0e18eb900821b4438a8ec701ba030405f800319463284214802712c23adc76092b103f60cec69541c3831212a20b0c1891c16070c0b08f651d79070e0c48e0b0006070c7b48154833306647664253856e4e320ccc2530bfa0662129c1891c16094c039825b1d71094e0eb81891c16000c0e18ca31942096c13082631d723adc75e8dc3256207ec19a848b065a0dc46958ec114523b0a127d1b5049106660c48e0b04b6098475c8d6f1d6d06260cc85fd01de0622101c3ad193d066676681d703323ae410180c5018e094a101cec31d9a066475c860303133b0c0c48ecf1d9a075c75a806f03860af41208ec701b63b144c6848f082212941d68ecb07fe072c2db8fd90f71066676181891d9e3b340eb8eb500de070c163930d1a264d8401080ef01b601ec2028203033219ec16c41999d6a06247678ec7094a3b2c2db898d09163b8c25d41899d9a06242ff8ec283133b1c76681891d9206640b485a7105106660c48ec91d863b34208867d131a3ad421a8ec102fe3bbc9138ecb0fb233c412741898312261c7618ecd082219f44c6849d00da075c75a89250fb21ccc91383ff08020eb428085051d8a3b2c7588199094234bc6d541899d863b3407784110cfa263424e865d03ae3ad40e1861b1b86062412e8ec1086a3b2449287d9244e0ffc20083ad0a024e0c762425d9d86197430d81891d9a075c0e180ef1b86104433e898d1d6a05fc77792271d961f64250824f91ca3b120c4c0ef00f64dfc50c4011891e071c2078505031200444574189881e0622120c4a3057a3fda0ccceb50396071476588f31d6506260e385051ab905fe2478407100101066ba8d6f1d6e3b1c020825d1d79010618a8333065e3ac40028ebe804f01049ad8eb4801f4e1c76640039d8631e40078ecb00060dc40138ec303123ac412780f1005a070c7638eb5038e1efc7058ff709423b140428d2c8007009c0018eb91d860624758824f06e205fc767860704820aec75f417f804e000c75c81891d62093c07882c905863afc75d81d3064234c2013c37103123ac49c281891d62000c75c802706363af40bf89a2804f13fc013417f83123ac427f80031d720c84013c19903123ac412780f12432003c765817f1d66009c01681c3010a3b1425085791056036a0ccc00f1d9605fc75981c301b206640428ec5059b15e42d6419983120b3475840038572000c7638ec303123ac407880330332382c20983430bfa10043dc916719be091a001c0031c1606660c4803326aa091a001c1891d6213fc7638371049e03c40198003270a1112001cec30826003c765817f1d6600d40e1808500063b1403b84a10af2117438e85a508ce1ccc2d784b4801f00cc0078eb903320b149c5800f1d7206640c48eb103aa3b0c284817f1d66093c078837124a2020c75d837d1385066675f8ec301e206247588199103e1d1c3de920b001e3ae40ea850900d2093c1b892511eb6))) (q (ReplayFast.packedGroup 6 0x10d420280531262221c3088dcd0112032c6b385fd0022444488f849510d5004605a808700fa022410192b1062a051421a80e901f60044144809c816b032c6b385fd010e022410192b1062a051421a8405016a02ec43591110fea0a2407d486b90d61ee48b3892b0e1e4072435c401123e141489047f5816a027679e910b202e11ac0d487f5013903ee0658d670112080c9588315028a10d482f89e105b2315c095867b10d64e042dd901701f64c62435c08701123d44890901d08d606a44354011838e123c008921901f64072308d2b102c61a9419f8610910f014c49881fb00de02fc0628d411b99080e9588145086a10140ab888703920e1c029893103f601bc6838fe31fb64afc24780e91ade058c2fe86d325862dfc8c081ef1fc2080c3ae488780a624c40fd806f02ae341c7f18fdb1fa24afc247906d067e0cdc44385fd1daa04148c08d2b1fc2022448f8fab0f721ca47b24105820a047c68c82309a831b4c6b34145a56210d4822903b02ae3ecc2829043091e014c49881fb00de08e418a8d41080a17f436984010f72459c88381451ff603c40448dcd9a56380c1848230829314140a446119ade055c30846cfa08e40ec30390268003000400b436786ce1b3c6e64d3f9a7e3ab20e6cf19039a071c0e98ff09e333c640e281cf1f5d3c667d38fa29d133a247da81c51f593a260e681c71ff92f1603980390492091c26e8d18975b022c744487b8a063c621bdc1db06f621ea5b2cb65175a0f0c5e250fba5c61b9216ac19705a9430e88290c30c8a43ea95fcfe50b763f8a0eac1cb03aa3eca93dd27b208648d62d89234a55f0c6c7e852a780de01449a3529d8b82407a93dc5b32469496610b92a6a4a72eac928c52d1841446688c90b8a467077c1d25225838e03cc02281ad01c2474290bc6b3061e04146955211890a482607681f8a37b077425091bd006a367a240c6a50d5e18520fcc48503f21202900c4a3228147ee99e86ad18f90c76178831ca3af15741be4d8f899a152427a44d99b1e20ea081c55302a605bc8eb803309b2040c8878c8ea3d7007499751e3806a008c09e51d782a605bc98380510279393663a927a8fc705f426087e325111e6e0be84c10f364c7228ace4d0e8d0b1628a82c51301274e54c89d3022a2cea8e9d177120d3f260a9910e9f733f347dc85e31f91473e357824e8f8b0b7c3e24a958d5e0bc493d49cf966e273c08a8a948563053442642ad85620ab484251b59b1e0c0a8d1c5950b893d8e37e86fb181d0426084938884131abc35286ab0d6208244e18f630c29463e37f8bd0a2fb1b0c57e51578dfa304a364c6c916354526090813100713d960e28f64a21f1b445e5434f85e20d3a819c1c5206500460748010924b03a44924875882221d2432c6b910c943c63569232999f1bcc6674acd8bbe2b32014c5df0051387624a8e1c87bf15741ef490186ce240249cc48f127143be14b9224a0bf014c13d4241811a0902829c6510901170e06f85c2a03715249984fd98da24bea7e2c5011f89249e0d38926991715146454a538db2294a7e9c69f0d4e186411f4f87a37a040444490d7011200d47e981c105764cd25dac2f917693dde3788f769e4b0bbc7924f6f899a466c48745a58af216927b4c05d23453d9607093709e7711ec65e919b0a253c660e693289ddf092c124831505524862747c05b075e11ec1f74a258af245724c0c6a3144911ce327866b08e50de61bc8981082e103c2048e8e86f30de4777842308363a52777d0f108523a321bcc37921e53bb68f590d29dcf0b141264ee39f0a45e2767c1330805151e36685469d9b194c9a74ecb849235bc2ec85f49d931b2c773915f1e620b1c71d43df82620f7c27c4ec78baa457c30982c71a593b16121820c9247248c6d94ec38ab22d122b8c4c1107615c4760c113255d3afe2ea8c7c9d7b19647d2460b8b96182a75dc3e32099248e49187e49d7318bc11e90a89d6f1a1475ac4a525b13ace3f287450f010de61bc910e89df04542774eb18bce253472b4ea9986605f45084ea198d231c432f8c6e9d2f0d7c97e812f23513a461ed91e492d32b644b44e598baa3dba72bc2df0605224e90088929c4b08649008da488eb086431284750609093e1a4834b058a093a1b5c36b0dd30c3435286e89c1728dc0b54dab872e0bb463b417182a6471c0b88d992539360694d92b49abb123c25b4d3380920f1c98b80989a63086c409877f1a5f4d742f34a1983321852453c8a714310b2625281e3037a0b247f78089230d34b6252867499e31b6480f42c9859206f266fc69d06c630ba164c1e319be0b2490b4cdf80e2078c25282c90b5a4afc7c38cde859301cc0f182c9094a06541d0836325ea4ae48324cdf894a41923dfc48f0f7d32e60e381e899471abc17882ef1c064792407c2df101d32861ed90ae8c4318848e9474f89421d3a0d0c19b034207742be4c9f806600dc91e8c0307e1277608a89dc8fe30da418640b986d2486a05bc53f0fe21e748f7875d07fa02e405b81e898f320bc8e7881c837f017402c81be900f0b944038eec98e72d5c112834298bb04040ce4c3d80ae02aa53cc2190c7229e261dc63917352f8637e8bc297bb09a467b8b509797154c2914b6b89464532453c8a704b2225250cc8a7112a095c1288e589357166482f49a38d2a1a7c89f45e98432) (q (ReplayFast.packedGroup 6 0x153c49f84bf09d61f940f690d70d7604ac4d7885710fa083c4958912910301bc038801b06a205ac08989590a9e24a445890d7004a0b4c4a0892f1146225c1ac83570fca22f446881ed0d7604ac4d788571102083c48b892b812a0a4a494c56512b122c62ac8958803724a44d286fd12da22c400d492986de006c038806f0ace05ca00dc01b1205247e24783fc92031ac427d48dd8cae4d3a458c56300de10ea445c1cb03d1221e3298d9286330c6418b8fc690eb4abc84d486b9022206c92787770ef606aa428ca0720ea345240fc81f18aa18ec5ce481f8c5e18945cc47638ec63a946de91108f7b0da40998c950f7a15743cb91a919b6152408485a702d5203684382571ce91fd635786a50d561ac430c92971eb11ef60998cdb0d6213da3dbc06113b51e2e06c83a08ec7214443a8e9a8e8f06ec0e08d151c151c1e32a83e30ec51b8e08781ba8ab71a8c2ad8c2a86e31adc379911d1ce50d362ae837086570d3419546978bb207ec2fa468188d61eda007d0e721b2126c86c902b21c23f340078e848cdf014403d46678a9e171a318ca6d1435183e307878a82f7144c0bd926a8c2318c462c907d18d5183e7b581ad034e3b5a2edd22f157113be1cf83a489b7054c0b7449d9e5206b4815440b8eee4a6219ac3350c7219bc3218b96866b0cd499b8ba6866b18d433742c798963c745f54203837206448dd41d3881620320e6c0110b4d061e8809115080e44920c0c4ef022a46d204ec75911b90046008809d086d052645889a881f740a479381a9202102760b281fb047200440fd80fb06d202720a2c6c122f9026e246846b096a264c04d4141810601fc0428f1e823b44dc27d40fb802207ec04e830f05ca03ec1234111810601b424e9228821b0b1c1234105a29213e2075c6fb165d02ee37d8bd2813f1bc435984dd013d02d688784d71e41027e26d8038813b014c11885d5262901f602281ad14cd00460fd8239021a00440eb843503f6014c03792b102920f6c701807d0a26047404e81450405027608e81ba80fb07ec037801103ae052470180f100a64ac408882450be20f441ed80b50c1e0c542fe810d086a10144988105013e058c8f9809d01d6073405d807d1f31027e08281fb00de00440eb814900a64ac408882450be20f441ed80b51b32183c48086d3021a01e421a8931069220d470a809f254e05ba03ecf931f2e125403e410580a607ec037801103ae4ac408881490c1e24c404e86810209027604e8ccf11110416037805303f64ac400881d7022209140a485f107a20f6c05a8d991c061b4c18a85fd021a01e421a84050e0e0d240b78835020a481434b86670302061c23584b70fb2489c905891f028233f20c3cd3919fe378c9c08dce830332946558cc1270232ea03ec07d241d03ae08680eb1ea9052603780530022075c95881110c1e240436983150bfa043403c8435080a24c40fd823125d60c241af8799103e485c1a483a7079a0ebc1d886f111124b5c41a8c3d10ee027c34b8149028233b46818d0519de33f465281870a0206a44f541498e8e482c3de875d07fe34dc6ea8cbb1a3606a441741418e1e051c69085031a45027e3788dd31b4237b46808de10a0a1b8c04f41118da607ec3f586130462176c74b410d8022075c0fd805300de055c95892eb0296380a075c1130022075c20281fb00a601bc0778d6f25620ae406082a101d617f497587eb05120f441ed8e03016a052c7ee8fd71da2125448f87b5248a24a47d840bb817601bc02981fb0022075c086811100f210d420280f325620ae406082a1062a4bac3f583d1016a07348209037029240f205dc06f00a607ec00881d7021a044403c8435039a02ec0c0814101e610140fd92b105720304150831525d60a241e887eb149a02d479c81491e81050608680530281060603c80ea82230f6c1e68231100200e47189139022102ee0e69019017603ac7a540bb83f602ea0a0c1fb1f523b447d881c5017504362028011021a05047aa8f93086a3e64282818119ca014c49881fb00de4ac497585ef013906060fd8d4320da344c18a8f8b1f3a074c2ff849d272e051a086c1fb00de00440eb80530c2208c4701810d021e17bc0c08141086a24c469d816f0d660cd49584611828210d43084181828210d40c089e10c230da40b74181828200440eb843500a601bc9588181070e080e49881fb25d605bc2f785f107b62a547018335021e1acc3788b95002d06069588315028205141448fcf149a0a7c7964145a3e6291a0a0c01103ae07ec029806f02ba041c701823123520c3c1238d4301f70b1c7ac40eb853e030205dc1a701ea038402291d10282222a05ac0b50946367a008c01125620d8c5238f79074902d604684a308ba2a545e2409d87a20224701810f207d01f62829396802307ec02992b1040604fc00882f1020201f46fa8163023e0474082823120da0f6c289818080fb004408080f1006a00b40a28203038e4ac418a8435080a07ec029806f241e482c3ae807d222a405c2dd882f1eca069479e926b01d630f429283db046101f607881c7062a483c3a387bd01d20404178805303f6123c03e85fd080214146fe810480fb35c47f98eee8023080c9588315028a10d420281fb00de460400886f30de237d46ee8017242a123c83685fd10d5004603781fb2302080c9588315028a) (ReplayFast.packedGroup 6 0x60616f81809beb193c1ea8d9d24212f6629a853b17b137b625986149bc70e6c4914de182ce0e926eec3d526dd375602c805d0381201e1eb88069ba70f8c9b74da18db2415a060c6430c7e368406084c31751373e1ce83449b9b0cf40b54dbd9d8e17126d0c0c119e12e6632b8b98802300442fb48078baa0fa467e42c78a7a0b1a2a5c54b0875030606084c3100d367e4818d9997724b6a403c0c11e36201a546c5990b89201e16986d91a46068c24c86b703ae413492f8061151a00d41d883af238e1fac403866b002e0e7c4914a8da09a497c03085d50da6193c35b81d70c32214c49f82431fd2484404f866b0e222a326b3c12509f52dee0eb8929143617ca060c0c10c5b1bf43168c42820b0f742ae81048cdb0d8c1cf814f0689030669180c10c9e3bd41e8925f03ae2e5c0608b7b1a450916369866d048a1852682c1cd22bd2fbe5f7853317bd2dee3278ef507c211cc92f81d716f60b4c681822b073e053c34b935290a7193c8f288530be932469328196820b4b240eb85f30d5a17640824b2f8d5e2cba63bc6af18ed2c1635b81d714362c148f24b2f8d422cba63bd0a70be930be08f8912972f08845cb4b2f86960d2434b906c8e0f075c96483e30e0e17cc4a5c5d9177111162a484448fbb1a5c61740c18182126632190208183348c36c904d24be01842ea86d30bfa193c18a81d701821f7459792c90c3224fc12181cd19fe33f401c85a3172a4ab4886845301e2126419e845112960e32597c7dd209a497c03086d30c9e1adc0eb8c8722ee15a44cd915f039a119468c880705a6429a3eed04d24be01842ea86d30d6e075c1f183d50ad2266c30c8243039a00e42328b7f1eae4672060c1a318ee413492f80610da6193c0eb8363165e090c0e680c125924db401c40c1a4be0d8c36981d7209a018459781cd02a61754682864f0d6e0fb46438c9105a6340c16b871101820e7c0ee90ed0fb931de36985d51a0a413492f806107aa075c49f836318ee0e7c6814d418b9e3ffa69dcfe90ca234ec90848d18de623420dacfe90ca206d49084d3b8cba3fb269cc037004608ba69bc01f015934ae25c84a11a25063e0c78ef6972718e43218b929a470b0c2618c3a876f0edc5c54d2183ae3fa433589229a370b941ae92b526260d1a689c4cf1a0f4c6c08085829a0b19ac3094d0383ae248a680c0c325291d361768397114a33dc781874c99ff1ae437884cf0d650b0e37e82c299fb1ae44818a4c8023004421c4b7d8b5607742c14b6f96fa14bc5b74c3b8c8630ea677d0a109ed33b6030843899cb19ac30d4cdb83c6036a660c4a5057a036a65dc2ed072e3c2c4524cb386ba4be2655d0f12635286636982bb057a2862178c2f125a5329637d8c5e9947165c2e24c9f84864ae21bad299167a0dd264ec14b00712d1e1cf80da8a4b12fc08a91b509d50d7e1728f5706be149418644d789ae2d1a4f0c89d13c131ce41c8baa98d719448ef483990720d5c5724c5b874a47640f185c490734adc78d8c2b15ca1b0c5948b9b16f20b8c564863910722a7c10c90fa90732e9431c85cd0dca22f44228b691072194426091df1709315605381bc9857351c5d54c1d84de30425c9c62d1725304622384c502fa41642ba4c039d9a0642573c4cd168d134e1378ae6844713ec0f584d309a2088c10e803897d70b7c92d4be7927e0d2a3dbc3070f6d265e0ce8c5d132e010208ec0ed015d006e00d811c975b006c5d6409f8036027a082c01b020902d600d80b486e3006c1b84bc580363da25dcc01b22910e0e00d83829733006c7264a9580362a520b8c01b02e12e5e00d8e969323006c4c84b7b8036328a3ddc01b0f752dde00d8c729003006c4004b578036327a259c01b09652d1e00d8c1c965f006c98148078036201a013c01b004d2c1600d8d2a94bb006c8c04a4d803640fa50dc01b16ad278600d8c10934b006c972498580364bf24bcc01b17cd048e00d8122913b006c44e496d80362ee24acc01b1c61250600d8c5a927f006c6cc492f80364832496c01b180524a600d8e02906b006c41a49238036461a48bc01b22b5149600d85249227006c8a340db8036036a01cc01b0071240e00d91369203006c89c48ef8b9a49d2468cc850051233632c8d92918f0abc3c948bd993a2c12410c659104122e606a88b181860b62205cca70816206a3d3cb770f4e2e62451c5090b6e2dea44fc65509110f4e1e984f49103006c09a8f9090fb103484f478187520f1a365c2250cae3ef22dac6551b250c46328934e83e3044c7ab41eb92020c42059c13912022d1a039c1150a2101c67208e830b6e39fa037c6511b2500960f880b303d5006e01287d3134a009400d83510dfa25b42b18958804b01bc00d802500e23f2c4b688c70b6a240c1a887530dd601cc36588d1130a250411e83fb2145033e206903680e31d4c067406f804a4bda015c3c30b96248a012c01b06a224a4012801b06a2256429488b112522204496806f00e205ac089854f127e12fc27587e503da1d1448190d700560b4c44f88a3119a0d4c45c86bb0256215c43e8913235e1e0404a89790526083c3278cb29147006c1a8892905a6227c4ac8529116224b4037807102d6044c2a7893f097e13ac3f4877b14ba0e5c47788a31172085472b48a380360d4449482d3113e256429488b1125a01bc038816b0226)))) (q (q (ReplayFast.packedGroup 6 0x39923b1c0e503dd107620e876290b7107c2068fd6907f017c030831286d70dac0b283128dd33a7c73a86451d5d1b7e7158e3f107e38e2349c6ad0d461b7a330d11b22161914862444b88c2112c20384508b6b39cc2da46239dda3b2c42d8e7e8b6b3a14870841321b10e661cc8c4c81f703ec25886e9185612c42da9251180116d61b487970962188c3308da30b6a30045098c2118a2044c25486928cc3415c92886608f173fbc2e346e981f612c461580fb0c4614a42588661142614a4258879706d231440898165089216d460084a918421a4e25f84eb0fca07b43498609041e2f544958a848d2713ac3f281ed17aa2a148058095051d198682b86930cc23182349c4bf1841188e63884b186d236c42b286e90b4e348a07dc0fb203d0fde2558bd081f703ec1b486ee81f745b41b48db701f627fc11f80fb06d2284450590e30962276207dc3691b6e03ea1ccc693186503ee11f80fb24e60da437590e90d4a1fc418781651d0e4ac412d909881f70da407d919f05ce18240b2815b1bc20e643d88adb0dfe2ea461f823f0c460fdc61c462392be0ef662f862318cd03ee1de8c890f1608fc1b488810dd61a943f8830f02ca056c388800f01f639cc4198cd6877b1e2c1b483bd0d4a0c3c0b2815b001e39cc5d44ecba3c2101c73d4ec781b249323c5cc8903c61e2c12e4ec3810e02342414db3a1b6426430190e89a470da4691879698a3486c18988810e22252261fc6cb05b2340461cce73001d303660686330c4e3142606c6ff181a2fa461f802b18712dd61e18f7b1b6522c61d291d9057622c2163cf1d058e2dd275bc6f10951277624383e313b9006e285848707c61954934848900b2006c9b480a9018e36748bf4ddd825a3772306c2570c193a6e243850b18fa04840988a1a97b3045418249df8d1a13b2161c9df05852316329808b11892cd626181a292832fd42978c1683d749a40f583e912812c7658e853516692dbe5ec8b6e9bb304b49338e9b177125661128dd922e60c341e883e112b117962e685e49d470f8c64c4e9b85e609f474bc385195e3172746c339122624b26eec1c1014233d476185591ee213f230bc4cf0c2e12e209ac22507ba04d2271c4e31ebd2e4e10c920290cb0bf434586e4857f17544324137a2ba065a092c137024a286a0fbca7b057e21e209acea3026a0d0c35781f694330ae450c48398db220e240fcb93103d1b2636086c884131a741044b57805e2d5a430c0e910c11efe07287be925b0ce449640b38c6e02ca19cc5d71bb9042619c81089003200411841f580fe07d253cc35914f1163e0e791f683a307442c74e8385723b2a5abc02116ad05860e5816090c3123c4304b7785ca455209acdd916ed048e0918134946b45e451a4dd38caa17d26e0c0a500be1222695d103222e10347564d139a26117c06b8ccd1a55366e02f83f29b331b6482b852f183d0b1e36c82c697bf2f7c5c1852f16f12f7e29a853b17bd04060e0810103791b8e37a86b316fe1b8a6c5c5d51b7e0044251861a831f030c0c74cab9876043491c40b3827202cc27d82291955359e0f191d899f30a7c67c4d2382e6348c9c44c41983e131461943819882130c1c045e1888e1782383c6550e0d310636c8c41203d2bde36086c315ed348e0ba80ff02e5300e3798c029a070f7492e4bef97de14e47994c4185a6062a3fac69d0fe927c676e900f1dd63faa4eec6ad1ace286a175c6af05d20bac4dac92923c924062608d9a83170e04261818a8c5b3adc398418b831618b2440c37b03b60b0e666830e83170e04261818b07024bb4161474382a2443a26fd233074a078c293418b8702130c0c542b7961614e45784135861a0c4c09a895883f7078c0ef851e83170e04161864f24be075c0fd819110a611cc681904d07a21d0c6b4818b214e2b640c783e104561a5c61d84df08be48742ea86b70db21bf495082b716a229cc62086b304de362a0c5c221122622040c548538186031c49147438702315c16141fb83f6214c69146dfa4e2240224cc68d0bd507ee1c08d2325da315c826925f07760f84107822b03f630ec06086df14620d5c5118a5b136a0b7424c46df8dbe0d5c36e89dd137e2a8c5558aaf012a45e43a187e493bb49f43c1878503da1da44ee89e922f227c24eec9dd12562ec236fc0c10dbe1b7457889c713ba2a4a61dc6d122bd20c604a8efc8ac30f6421b44998dba04542b043818932075c1c088311876195c63a85d5259234744818d991ba532ae11089029063190c4188d4685c70b8c1379190906330ec41888538182214a49ecd13195120c6060864318760e0449e904d24be083c572864f0db2068c35c8fa50d0a19ac41883e906ae08ac56c81fb19562ca44ec8a4b174a2a7c5c2826f02fa37026e9c643256d2b9e7548b5e927b17546e94747a33604b43a344258d722b9a20ec425127a3a3420e8e949ce73f5473f841921a539365dc840290a7193c429925e9c63111c13780951e3d37d632a91de9a4305dc04781bc87030e043218d468703190c1698b79187640240608c3b0c9e497c1c08853a562457c34f8d928703190c1c085290a7217245c8438198761754327925f238e214c82686850cd60eec36c81a3070234845468df494fb1b648b7439b81aa0e6c53e4e0b85be14921c0c6d90dfa1b7c66989b707022d42701c6fd1615) (q (ReplayFast.packedGroup 6 0x49ec4ea8a4317162db45c38b63012a4b044774111883a044447e82ae920b0b4c8b848ff8da237b247cc2d726ee1ef41b483a5113a458c155c2ab18e523de06b859f18ba1ec21c6c1c5038e0c8c8dc838c91d70cd413c48d58e562a1242dc0f523a10e6e3e0839b132d1bb64cc8e0d081a3b7c001885b03523d8226bc6ed09ae00e2451c49b09223a5242dcf73081a3dd204fc03507e101c60388369013e169c1894071825601c2421d2b50c120e82406cba716ce12bc5c7409f80e204ac04f40718f7a01c23b1c63b14e91b2e19f8e5c8bff210c42d85fe8d070aec16c45ff9c4e38ca258cc3919ad11c623886010c06436a238d08d0bfe42621b5d0e71d5a095c85c433fa11a104c84842ab87d610720eac41d18e503ee02f83f080e30da4339836906d601c404fc369187e0e92038c309023e01741b4809f074a01c40b98da303aa03ec37785c9133503ee1a086ef08ca03ec40f82211609075616782d7067a186c33588e70ce22412038c09f06d20e94169811f03aa0aac03886831c9e40e46c94071813e01c41b482d3074a0aac258852900ba083c7f486850b8a193c0f1879f045e207c20e802f1246165c64442ab813e047c1b482d3074a075430d866b0d060aaa159c2af08e22734246912885574c2c6c941db83b638e447b41dba00e11c415741d585ae0c2402e86bb256235bc13d833f073e193c8268a5d242227048d792ad0062370a038c15b013e0da41d2871105ae0b4c8b8805d0ad236dc6b781db120a2e940ea883520ca128c99d848b02820abc0fa82b304b239047178e6f1c2601c40e382ab107d0ace71f8e631c5a399c4518e6883eb096c131908d20463f0484a81f521210abe00788eb04ae42c485490b9204e3f1c0fac5090f7d075634290690f3e08bc01b811183aa1b2c0fa8259056639fc73e8e411d0e38bc7378e7b01d2180c1d481c7022107d671f8e631cc239b47088e2d1cb6399c1d484930bfe0abc0e381f48d97096c131908d20464264845909101ca124c2ff8a2883ab1944365926523da003c245880d010623ac12b90b12172409c2db81d50ec5076e04f83691b6e35bc167871105ae0e941699171023e017446a808903b6036c24585b5083a1e7c52e9069028220d471c88eb11ef096473184111ccd23ae7358e751c96386c71b8d3f0556038418d8b8091ab027c1b48db722da0e94169830900ba1f047639065083a41a43cf488da56e2eaa43ec05d22c21acc5e285d7045d1d8e07287630eba49542e1807700863c3a434c8ff11ee235444688691db623e241fc0e123cd0ace15582b31ced18468258f0d0516421204fc369013e39542d3809e85d32c5460d8bfb0a5a2e8a161c87d18a103ee07d8eaa813f027c16183691a12368a04fc09f133d0b0e30887f105d20da495a82c28c23027c308899e8f3f1e7c1f846118c220da44af883f0aca45b437586a30d4a33cc08f8de114ba22c415d82d907361f04680890e8c23257c04f822507d618444758ba48c23184413c88cc91d70da4112809f0aca36dc475495f813e10745d248eb981a31b2405c3691eae0b94989815b06951e362448dbe8e571bec54146dfa2f22982339c5a71ca9027e04f83691caa169c04fc369013e0daa097c369062604bc18682e90c1226bc71540fba1ca0cf4739409f81f61724678809e81f703ec1128369013e1b642b4879705760b6461f9171061219cc9588381018611e44f985c518ba15e4365467381f608941b4809f0f2e30fc08f82bb05b202fc489917104420e0450c823f20da1b7c20e867315b63aba36fc3af0d97282c4af4673847e107456d8d2321d103ee04f83690db21e5c61f805d1d960e04405409f81f60d4404f8313025e453c07d809f06a20dae4d7830d05d20b0e38688a6813f0dac07d83510e561b2c11082291d9a16bc3cb85a7057630fc8b882d90612047c05f80c3018e037450d88eb1ade19cc04f815b0b91027e1a88c3f0d763a8416184790dae027a161c35105f20c549218e9f06b60b0c3c6878f1d1247fc3ae81ef04c61b7a475c0fb06a21cac365879705760b6450c92b111d53b361b5901e94331b2c50c82d913e61faa395c36b066a03ec2d3872b1ade3a8411f90bb04ae3aba765c22f006e0fc420e8c2a9d3f0d4417c831524860d6c750823f11021e3c74490471d5e1d743b14e7384ae42da732c29524c51cae1b5833501f61cac95887970576202c16c88eb93e6186a405c2790f171aec739472b866a09e41a886bb05f20c5445782e514321b4c1ad880b10821cac67b871b1cca1e5c74f81730f1623ac30d4e9f84f20b9435d88af0da63d5c0ad834b04f639ce15086f89ccb266c2b491011d562fb48924e558626394e028914e9c5742bc1ea838b1309368e0b992331361282e7158a0a86d703ec1a8836b0dd61a94186830f00ba45b46db8d43047e1bbc08f8de10576368c72a841d14ba202c5054a5d9ca62972505c6e904b2282a72ac23f15b63abc12c8e6c9b4738e46d14e53875e08841f84e3984c6095c8548413216138ae1318257101a42ec32290ac9b4708fc56d82631a47095c85d436b8b4e0daa66bce531caa101c7284c5198a2399a644cb7917362da47dd8b84813f027c62e4c519cc2101c731470f8e1e0e3261fc30f021205aa61cc25710fb21f420f8413213921f643e90a295b720cc5d44a0ba6e6) (ReplayFast.packedGroup 6 0xe0432785fb06c60d1416b811d10de0eec80d85b909e610bc33989b68b7310bc86a8e8121be4ada1a2c39719ee229496683f903373c0c1a24063843a018c32b82cb13c20a9c45a933f1e921a8483a406380c61b6480f885100c6265c4f5811d043a1b6432792a5059e17e412486af25e6323c5038569136e217c0ab8379256d018e10e89eb132e0e941cf839d00c617dc43891950bb23fdc83688a680c7265c4f5812f10a2047410e86b70c9e4a9416785f904921abc35085d70cda0bc41a5819b22ca118c2dc815b02be018a2dcc5c70b0e16e442f815706f22da45bc8b85174a178454f45b993b227942dc89e893d7265c4f58851246204bc08e83810db2343c3958359252127ae4cb923d05ae0b3c4378249114d270637d8d0f20ae26345084851843a33dc723923d0bb217da3a6c6f304fa33f2334c6d90df6343c3958c2b183e2d7c16f907088430bbc7624285850a19a421047498da60bb41cb8cf7114a1d341fc8f7710a24d4a217ca531382212c3a48359085d074e0b281d293230084019923d132127868d885fa93ab2cbc2fa49d1a54a323c357924690d3040482d406380c600e443486ed1105136e2a784da939b1bf495b85351825270636c86e5136b0d64669442f953e2b1c5578aa3085e2ae24d8c363260d265e1b1821d825e08744cb895c843b08744cb8a6893571b644afc2d3203d087636c8997043a256678d901e843b0874480c6570d6e1be4353933e843b0874400c99719e1087610e899712b20e04395927d12921df429491930b821bec2c38900843b265c4ac838112be200410e89489003257c4cb86fb1001257e4cb8959070226ac4a485290df62ffc297895e92032f4c5ff8c6d120230ca4d5c9970e55087637d821c93330f74930495992b2265e32786b70df21a9c923498d822a3d7477986e48c5b497c327862c92bf32c460f495d8df60d641ab8a8e92b304bc68849498d8649bc93e490f9e3633c2482c35706b22a4a431c21510c523fe08a89c691fb1bf437d8f630a6a2e32339c949140e05aa097c67302824ad409788f985ce1fc2097d3770db204bc418c83106ae23fa418c8fd0dfa20c447c8bc29063241437e8c9506d223e49a1876f14e6085c418490591f2365247fc8f91c0523f63f8807111f20bac80f48f980e223de3cb8d670e6109564c6826104aa39a2477c6fb16bd081e1038a1b0196092243ecb31088e2d2a420c6fb177d20a61ea90ae901b2d3c59c852b1681202e0958c950382016467c48018dfa29ba3ddca5914c614ac53847b78496350c9a047a7982a2fca3cfc4c1097e27aa3c6c6fb166d19ce038836912b1006e751801a823f047c2dac221143626d22d4c3fb1d7114e606b819a8a4f463c5e0451d847a09bc843450fa5062eaa171d24f05c5137e683845f24ca035c666857e857f0afc3d344a7812a3b4a17ac2f518b111e652c8baf012a279a22dc7f31919105674b820b0582105462e40cf9c4240c420f80ce882b03546c243319356036a184ce1f13610bd65a9826f14e9074e51b81c08247048c6214187830e105417a90ff081e43da0c3c18703a643f420890f285eb106c2049110857f0afc5f983bf07862f1a15fc3c107862eba159c8a104de23c2155d131101908765ff85391899076e9598c2883ab2f845ea41a9a0d615fa091cc2d0b123062088cc4f186a1624610407186d219cc0388799022101c60888369024601c41128bda80e301c43a981111b2e048c08887bd025633d41554123a6ee04441b481a90246008c01a8e8d02562f6c67c81c08353044417a81a906121edc35282e706d21bac0ea41a9822205061b48bda822304448a58070822301c43a9814106d204440ed82d30de61aac186921d08861c441989323072606a413c80c1141a26cc13789d083b705041b481110d560c3437886a900e223ac11287bd1052054c1cf8173232a16a45dd418b8de21bd400b910d0f1905061b481110d560c341878071043a192c34f86a90316050425081da843b01c43a9836902221aac186821d0de622c210ec22511d5062e22992b101790446038875303164ad41598225043a044403886d505ca22bc35d87bd10823b0c94d82e50d762f5c40042b380e2062c95a929b031601c445792b5203e07d43dd82af9b5e26a20fac27b0fa1062e9bb901f06d201c40c5921b061e1ac435281db1d8e0e920edc4df1245062e3de901f02224ddc08f83690ca2477c16982d7031601743888e8d0ca234e4287879f0d0a10742418c73094627820c5c0710c120c4c18686b10d4a05041d284df1d8e16a2088c0710ea604420a0c1410a4d0446088901e8283056c28e411180e21d4c1b480710d760b4c08892b51eae22bc17286d5028227040c586d5256a4c1c6c087bb1015062e017822f209a2dda0a0c6d505ca1aec266812722c221f411780cd0c9e0afc96c411186d20e941b4807111f2035c8ec921b059e210c17388f706d20b4c47c80d723b2486c167884302224d2c08e84a70cd62bfc0a0815b0ce2076c0fa818b175507d693d836a83b72e3c5c4895d15c105060a081db056607d40c58b6713ae2b8c5248b9d012a08f470841db8282076c2da411186d201c4169937711f2035c8ec921b059e210c02e820f05ce4d2c24587bd023a1284251811f14ba23fc482847918ba116c8b18d93103e10741b5811102b6))) (q (ReplayFast.packedGroup 6 0x1c2e16986398bbe138e116816c856f0adc1ab84e300e2130c70144e3920a0ada1cdcf150c0e3cf215bc381056d0b8e261901e856f0adc36c84e312bd0ade36c82b70c72177c271870b0dfa407c4db8e0314e631ac1cd8ccb184e2d4417188108e1749dc271c86b056f22d415b84e3269a380a271c9b9056f3c6c38588b50db225148b782b709c626da4a2c9b90e171c2c4a288b5269a2bc2385c945116a1c2c9a689c68e172524271c2dd0d861734984898d0f061df43a284e30e1522d631c86d9116a19644ae8a0f132237ac4cf49918d722d7437c9165046a05f4618495d959649dc5fe8a0f1592263215bc9c7056e263457848b5a4ee3c6c45a494d843632d245ad277128a2c5c53f86c31a62211445a494995e21d242618ae4928b26245648aab0dca211478984c3153d0e6e63582e707361fc248dc4a1124518e62ef863912922f8231cc63912920d5c701463992921b6480f82d30c721ef431c83331a721e244a4894512361b643b7916f012a0da46d649498c7221ae261807087370b9c1cd48418dfa2102418c86b194d18e641883330c7208b2418c8310666240449dc6fb0db22c649a6899e92030b4c116483186661a2c11644ed878a13b2199c83105a61b64199901e906305b41998831256a23de1ac89b890a30f045b8433382da214495a834502da3c6c1ac8851256a040c5608851256a452c16984c3155e288c5518aab153e3acc199485182da0d44428895d00e2182447b48ff86b20d5c545485185a620c60b68351120a1b649bb8609106118b60a8862c8c17189430544d186a62e4a210c5dd08410f4e26883d28ab7156c8d948198b0e48d2319c7c71bc500ae319802a85df0bbc54a480fa6be1be23a4c53b13190a6636086e482db040c0b6863905321d2231fc2190db2210c16f8df125410a660b681030532206442889010c7e05b416980bb101e23ba428c9010c7e05b416986d90df6267c9a6893a853318fc0b6890110a20a6436c821905a623bc16f8df1133d0a6635c8fa519ce1b6437d899f269a2c6414c8cf690a3240431f816d11fe0b4c10c86d910a2415a47fc9e517622f3c08a85cd14f1214617c83c50bda206c3bd920310a223fc182490182da040c45ec6fb05a6317a421c6fd16a1203e36c8219101e0f1482b48198aae3772198cd7919460cc231fc63f0e931b6480f82d302d918fe40c87488c730b4c31c863e903301c41b487970ac60aec42181e30b8d1d260b6868b8db21a261698d0e876f48dc2d5416d82060edc95a80c10e921a244808bb51032294469888450dfa2f0c45e881b0ef60bf4182868b02261b94261816c90331d2448083b7256a1a2406086d91032251437e901f1292300c5a88beb189125264808749076e03045da8819128a1bf44ff80951292206c3bb877b1c8a49fc5ee49498db22ed449ecca7254105b629484f709a213f41f7805502d924061db92b50db2334c40cc3b7256a1d2478d868981821a245da8819117a206c3bd927f24922cca45ecca7179d20663448bb50182206453e86fd078a203c42fd24916a120663448bb50182217c69888451032206c3bd82fd0d1622d656486e490bf030452d83c5101e492451e4851a4fe0c1492489d2903336e466583c517f91a260608aab14462a8c1e286fd1b722ae440c876915920f1434488bc8e93040c1db92b514ee2b0410a80c106c6418a1dbc381076d18fe31f8c5e876f0edc08187491a4e1bf455c8b0b269a3122400c6c316151d364a691f08e933c6c1db81031002496442884c302060fac3a6874920e521465188a5114b61b0c45e853b0986292a400cac1161e29dc56489488e9b2ba45518bb116d214ec4a44749878a0f045bc4673878a17b2334cf7d26863bf2316c5a11c29178629d90568b732ed454f43b7a6ee1b6464a87f102560b9c4184347963a14bc58f421d8d420bc450d41b9946e06e204dc0e30135080e83b83b683331a8435786b7068e10bc0a582068207087403181030332175493088f31e621b4c99f820303221d9c8e084211af20f4435b893f0dc624a2101c6d324be36f2092c6ad024a13ea0ccc06309861b6480f8103043a0d8c03184c30d6e193c92382d305ae4974952819922ca08e44ea86a11ad20e7c178820302ae229a081c103100110be35686a7239d066e67b88a51ae2066a0ccd247254a08e40cc41039e360874031842f0c5a04bc08184f58df63662217cf1b00c604bc1c0862d069f0d1426d410386c6040a163c93d195233241d78d12850f0f5c27a406380c60b1c10e828720362732163cf1b050f018c294821d0db20a1c4cd8153109a1bec92382c6850f018c10e8bdf06c605ca031c6d900c6068c143901e868734dc43442879e36240436c80630346407c36c80630346087443889911c8e33dc0978363069d018e10e80630baa10bc168834315aa21bc1438657054e022c2ea83430da61adc68e83d70e9a24fc4e18cff0f5640e437c4287885e195c03185d506860b4456a82a70596087492f812f070248f4143924306a2136a217c06324be1b6480f80630d6e08742ea8749132e10ba26dc6d9138110be92f821d025e0d3e0b98668868b1b641ac8d0e82e7054c26d854f1ca605ca031c21d00c60d1432b82d1059617ec56a83e9267e31d415386a1050e022c1a78a1a868b018c78d86d9203e04bc10e80631e36) (q (ReplayFast.packedGroup 6 0x2a1482b8b61142608540c0444186a206a417a83751e36195422085fb0e22227a220c24f232a195445c85d50d6e0f541f3850f229e1102287c6d3120e3b841788b7f24ae1212220c6d302ea05ac4c8833d0df24c2c30e43758352452c1ba81a905ea1104287866d08e5143e3278e8288e71714327891688830b5c1bac1a909860d440d48f1b085e490c12242f582e60d442178abf14ea08549218b5318b20bd41d2838706e910be6d881a884ff20ac4e042459d4231c45d58ad1184231a46008b6118de143c4998627097e0b7c2e78440835306a414d86fd0353270c13f86d503520d440a9855302e21f4435b8245085e491a219c2150a4906ae93581aa84ff270c0d4916d0fa20914834865d08660ba432786b722ca044413f8bd5254230d46a08c68848b0b5c239925f209a175456c82451252036c121866c88671adc1ed8ca11d221ab435386a118ca10e2174c64f260a0d34964894a835306a417486fd06b22a6a174c1a922da2eaa14dc359157106a60d4916d13690a3e1ac8ac0835345b4627916d0352334a127c6d3209a497c8af8061260106a64e187d10c9e0a6c37881a909aa093c92f88911a31093e8b689c3080a1f440d1829b0352406c1a884d50daa1adc37881531b56093c16d828f042a284c8058c01022a0c0c3c181ed05190a3e8b68a84835345b44e187d1035210144cd81a30c9e1adc54282151f4a284c6108c011c162d820d4c9c322da10143e881a30c9e1adc14d83511f4a0ba454281a9058e14a45098c2117aa31a48058c6f0d8a0fec25580950c5e173c14787750f421e94306843283531adc7d2801b09de260c0d442e98da61b8492f429ba2da334c8b6870705d2101414d42e9880a270c3e8870705d20d44307864f209a1f7492f460f85d21b548b681a306a2054c41691c702e225a46b7860f02d51f761f383770fba08aa416c35113a10ba68b681a306a227544cd85690b460444418882d20fe0ba44b4921d129e432413789d29063097c49e4707a0360d444e1916d080a1f440d189d50222168c383876f186a4a845ea8c2116c2402c16f8c108e0f193c20283e30e0e2624695482d94b2298c4d98e0b14751f468b681731b291b8626786e08e2719ec80f46e18de21ae43b888e28c1f014c0af8be68907183c12889f0858709441614327940a0c9c560437787aa0f9c49f4327822a2fd2100c979090905ce0b986e126e905ce0b9886b02e60d4405a85df02e64ad44e18343115e45b4370832705a608bc10092b913c90d0e1699312864f270c16981730f321b848b692b513863d5c38887bd0226083c3b78a8522de0d0c6358bd5012a0f142f6832710350d0e8b7811104fe30d41a18bd50e264a821a1d2a1199643d440883bb2326337424140b580e222bc05a8d8082e745b437085df02e6022400e802d010e22ec9bd821913ae35e443f860f1e3604f20d5d34302e905ce370916d15a2275c8b686e10bbe0d440d582d31e36415c10c84c3066a30ac0b98b75184106ae4eb916d0dc20d441a187d106ee130c8a582192492177c78d82e90b9a20b469d82bf0bd606ac40d482d905a06ae31d81aa86ef45b42ef84c306690d0e92483a509de0e1c1bb85c505ae248c41a85971fd20d0a3e8d14b098608649248f1b0fa20ba617489ea8fa3329c40d81ab107620c43e88b38906317347588831130120ee4f7883b13cd27ae5ad8a0d1836382c5fd49d7a2da275c66949e9888e41ea4ebd2490dc245b480f876705a60e1c10c8a8525422d84805837483571e1c3bd877713ae29245d181ab164d27963128c6893c3168c84049dba27a4aa24eac3970337066c3698cba938745b480f498194b204544d9496d8ace01c21bbcd0f150a2d8410d82df12da395c08981c10376023c0bb8293167a0dda4b6c7830efa07b492782931a424a1a4a7c5a302223e7a44cc89908c524f62d181112259214696384ec9063086c418483b897e14b44a747d196ea2d021fbc5df16ca0f1442842ab8556312c1fb8ba68a1f143c63441a9899e06a2370c98100e2130c4c092b51eae1ef43e886e10182083c08986d90dfa309c8b7883b0fca1d1449e47d1930225b42ef92b526261f447ab80c10db2270c635901e9387083c08987bd0db21bf48b78c131786225c1e28f7a930325b447b84c31e36452c060835915562abc54f925916e902d60a9910f016a090c4c049c1a44607e24b6c96d10d626aa198c86923161a6c1984997853e41e24c8c6d3127e42d41a48243193926263bc848892db0b4c1a2495d85e200e24a6c0d501ae19e20a7c14f02d5202e1cb8e34825704ac4054949856e00a44a4880a919b029c32c88cd199e12224a4c5df056e00a4095c12b06d22f6c0518cf513b500a61c0802887a70f4c4b64029920a00a249dd1d9074918fe49d8bc4805318fc36c802912bd246e32891828c7f00a415b81910db218fc669470b8d3e388a051c129014500a615b870b0052029c32c85c508aa029c0de86590af21212014cac90052246c0148d10923725244228d310e5500a615b85c90a520b4c48d8949108a204c3bf8d3100522ed4653927f1471252637286c3129a28c248dc2b70e16172429489890dca211440985c51af200a45658c5b1ebe2c0c1dd81dd1236414a49dc0371f351c2e385893b0e1634424a2d2891d824a1a45ac1dd0b890d0e77b83432375) (ReplayFast.packedGroup 6 0x104406e83d30eba1f64249908b0bae12d47b2846708d617ee80091ad211d175e2df90908927123c23791b686e7124c1b94551a12242542a885b72045154684a80ed1e1a408c2a880ef1cb915460e590910922104406e80c707a61f6440484b508ce11ac237908f211615448a04577a11e11ac25a87d907a710441e9400980124d6a2a8c56b0b211496849850f884e425a208d091211a104484b44f9a5be071c26ac15f1f81043634b810c88c313545e24029806200a447f44518436102a111c52d2355070e353865706724cfc2f983db10e61bc4353869f04f2070c6ce845108c2128c20886850c262b6c2c941c3802e40e453d91f3006211220d4c1a9011a070a09cc1390445049609281a289bf49f410a8756896317ac239c76913bd11060188b1a886703948f4442f8d6e17e437a86b28843315c7a643e5880a01c21eac73100e10f4e92a85c2877b271408a8aee86ef14041bb43b9807a0114714439386b22a1a1c6c35306ae2ab21bbc4091f8a1ee4396854086eb15e468f40838106236a18cd351063221d21b9c67d096d0d9e50d936e86cb15ac2d141b982ae06e21b0c98114410bee11682351ac908de6ea822a846b08d499c82191441066e1cb8363033508d699c8a7482f308dc0bc8023031600d401b8235207108de0bc8023031600d401b8f6d002e08d64bc844a82f3008c0c5803702f22ea4353869f0e1a3f4c2c98615106505e61b0802303161a7c0bc84490dd601c417f41798046062c37980370e1a0ee40bc823706c905e6011818b006e0d9c38683b90d4e1a7c1d1817905f6110c22883730c32180c169823504de291211bc6a70d3e08dc30c43678046062c13c436595a608f4592418b8de61de403d80c7135a062a1b0c6f30db220e41c08d4703460d843798b290db21bcc41c81a306ca05f44ec43658de22e121b0c8891a490d6e4148102869301c454f835300622b921a2c36524850cae16e823d065649f2112c225025d0cf63c187450c4a179a198cdd302050c8e10a826a85ff00c417f4311953e49fc59442ff95c60d4c54e42f5844e087c01c42f184b2098c72f42c99cf2422412d90ca858b01b4042849524550a1652a8215154d090e16289490da6090c4a48799050a00c44cb816c850b252401886388507064414142438ca24b3448d8285176e19442ef8d0b129200c412183d3062209e40b48da884871ae401b8f2504860b246ce866b0c390b260188651002e070c2428827238a1de421091cd08910a1632886b90bbe1aa435883e51a1625244818243050a43e430e42858ca20f9468589030d521ae40e18fa5050a10846c9822c858b03044a442c38d763e920edc1db182d0ace137929918fe1922147c4bf19c102ce1ee80b2850f19546b1426d97be4b1210ec48d08d21f3a0dac4071ab90666021807717da0394812409f803e027a0c0c641077905d648184f882e73a6c081414b8a16040a0a3c4a50c39047e9958a12814b423424d9094806302944358030814b00c41b082af0149033e159898e806302940188089114a021c00e808b005e0d4406782d319aa08ac6bc8d7d0206245447888bb131e21fc450809504de085477d40cf814a270c6d88345135100c605280cd0196032405f8031003a05cc459937b06b225ec8d283670ace0fc447d807b225e3edc0c040a58332052c0528175019e08a408f814705c6066603880a482eb4ad4052414b814a0d448d4414786c20292067c0a500e2130c052817306c23652052c2870986033c0a38657050e1adc8b28351074a0e7c16882cb249216bc18a80a5034a0cc437c828f0ef20a7c1c987ab2526009481c83230eba0cf4905870e814b033c0a38657050e1adc8b28351074a0e7c9248f1b23ba052c36985d5014a3cc42f985a722be474c6e640a58cae1adc8b2817509160b4492482d30b5e0294254807b0b8a223c1c9826d0942000422a838d03de1144877875900da231c221414b8cae1adc16883a51e363a0c0da819918ea087403d814b190e474c2a8816b207220da0a5c9a30295051e1438db102e6051a122c387002d066663a8657048a17ec2f9906d044e0662092c3dd024a17ca0f3c6b703cd06a619c82ff03510a3e32c80a72315091632b85f30bae09120a5c3d506ee0f9c0a54287819e0b4c4e142458cae17cc2fd86a1044e25720dacc750cae089c2fd85f50472016c350880b25a906a663a8039044e24b20c0c2c30961029632b8021044e029496a414b8072052c178906d069105d61d2839f1349053e3568d1d1205051e1478c6082531bc441041018ab2367c4818286819f06a42618101019e051c08181a90db204a459a83511e3625a42d3814f05ae11ca0a3c1a9020204a412780cf0db22cd40da4129868a033a080c0cf02e60a3a07ecad91435033e17a86b703520d4421780cf0b920e942779243073a171407e8b35098615648ca82d90b5a03b437881c1020206f416481290aee286c12286d3269103f62ca859b10d203b406d40cf8352452c26181a905ea10bc1ba8351049e3c6c2208175232a22e492185af062a17242e285290b5a143c0c091e302b6137c5d582c5019e17fc16c81c701ba07bc98c875d01fa482c3c7814706b62a1482b84331425143e44d8ff702be373a0c0c24f023a490c0b58a0718561bb45094175849e0d4492191d310e605d429483bb1a1e))))) (q (q (q (ReplayFast.packedGroup 6 0xcee84880e300123e04022833f21261044845841b09ce1ecc3078723002a0cea208c33f212619ec84880091f020114846840f091e184c235908f075e408c200c48f00123e04022840f0c2611ac847846701c616ec49287db0e5207a47b281cb20020dd484a43fd891e0ff219fd08d0cf642440048f81008a123c19f908b07fb11bc2038612867f0cfc1e9843510dd0cfe33d909101c600247c080451cba238484586cb0b86027438a871d08ce11ac0cf8733211e050c846848f097616bc19f90950b4a0ec699390010ad6249c811433f8f92408a0c4c33f0012320c1e9805b08f60ebc1f9808d15aa35a41d881890cae2c8c17a8a1b0be90ec61e9847b075e2b54004837503750cfe19f854919790cfe846805b08f60f4c56a8d69075e13fc0048f81080a10d42a28e5d2122425c1f9803f01ce123c63a8077004e1c548f783b108023f0428c8b22828713fc0a18405086a423472e83fd2121050e848833f1cba15240a1433f867e423427f83fd87623f0428c9095204600247c081ad0b6e037a1d8c7bf2045050e65e8f0d067e0ebc846848f09fe00247c0805507da119c0a1909320460c7c4c98860828700247c0815f20463f0418f81c702861c7a19fc3af09fe42340048f81080a103c365909300aa3cec2a483ed1e1a408c0af8467063e3f04391920b144d0c267e2928d10390b16280850909aa424a10ec5a7248d06de0048f8103c207747e090232002069c65c404997da4cb410e404380864d6a004c0490b92002207dcd6b1ada1fb2024c00902ca39742d7908d036e4244365848f01ce03ec84584f30092119c25a83b30fb1012607d908b01ce012400485af07a62b548d78f0d075e15da0dbc563001103ee02480090b5e0c245f6932d0f9d012600485af034a012478681b7204640040e280fb2116424407481e90eba49545f682c51cb903ee004833f01f6397219fc0491e1a408c0db9001038a00242d781a5212203a40f4875d24aa0f4c6b58d6d067e4ccc41e904a86ef119c23d85510969012600481a50b5e012484582c51cba408c84886cb01bf037c2e183770e364254394888a858b002407dc1650b91012602480e120450126024909302ca069472e88e1212101261628fc1034a423420480fb0092027436a42c5801201240d285af01f6026439287291972408a04ec5c301be237a02fc2a901b50026848805f21261b8402f909321220024202902301d20b140ab908d1f82141424781c7013a050e8f791ff07fa00540a1437781d200f42e187170e36491439480991a6a3d9423385fa858b017c21d800880bf4234811815b1f82071c0b28e5d212203a40048553080a1efc284909506ee017c162900107661d741d88f0d0b7e3d921d8c16506ee0f4c6b683b0876739741e98d6d24aa170c78683b1914e1fbc40742c5a12e39740338009080a16940ee908f058a49542e18f0d114e06dc38842c583ae123c1e987d9058a0aa406d84a521320dcc041846708d642146ab8f0c86ef059421c800886130f4c233846f187a3c32004c009204503ee2379090801303ec1bb830907a6059472e8009211635b4848869707623c144108c3c8763422c8488bed0e3a1ccc0728f0d092642321bbc0fb02ca3974004908b034a42441bb88e11e190dde34b81a5036e40040e281650c190c2644680fb0012422c34b909081f7002484590930dda3974211888d0012422c1e980fb1aee424433785a30ad639745f687150f2211fc84784a11c3e16aa07dd0950db2424c8118009211616cc1bb908c80130f4c02f908d001203ec8498309212a140431f430981f61924004909313364234848840f1706104449b830881f71cb423386490012408c0ad8fc102ca39740728569211a4244365848f0f7e142484a870f01f60ec41d983af0c56423c2b585831c3a07743c885ab0faa129425b909921d620ca387d0910e1e15a2396c1651cba1924004902302b63f042b4908d07d6424436587bf0a124254387c6391752425c33e9099057a34b231cc64f20d212946db92d88013423427f800902ca39740ad90230e1e3f02004c4ff211a424c3968e5d0c72119c8489023091e105c43087d9244e495400483fc8c73423420b864907a646bc1d7908f0c72255478687b915aa06dc3949023034a40040e2882f21211cb602f83d300f51c3e3df90908c7f2e0c20b863e8e0f1b8484946ed87a619ba36ac1571cb9192684686492126424420786d5204616ec5c846e18b76408a36ac6490dc242441e9812d10ce30f478680e31aee133484b84052126138484684370876123c1ee815720463f0488785bb18a64c8433d879d0da91b860969097080a1924849909109c20f4c84684370876123c1ec83dd15aa055c78690231f82038c2dd8505264230243ce86350dab1f6425d46498daa119c32446d5a12213cc845869709c2059472e804317da1c5c390878121191a5e20f81651cb919b639485bf03d1192684684f32116424427083d3080e0ea40968165187a3974786804317da11bc8e187168c7f01ec72e4639882e472c2e14401a11a2554200908f16d611c2313d37b0c7d026e144809a8c27038c46080988c1f11bc6994591900a1642306ce5d00861fda2ffc46b075e423a2ebc1c9038e42240848fc08aa3123484744118a0a055c7e043d381de154484680ed20463c3472e9091091e) (q (ReplayFast.packedGroup 6 0xa5c1404065834e0714074866d0fb5017e006908f08d20f4c0da83730cf6426415e829f05b1009e5be85a2801b00247c09023001a0264786400d801a11f46b58d6d0df100368118027211600247c083d3212203a400680d70916128484a8065039616dc0f481a5034e144c05590011cba007c5f6819d0e2a15ac2c8400da122408c013908b001a00247c0809d00be13fc28c908d1f82123c203885900c345a4513405fa11a027400480611cba144c02f81ba80c34244247802721160ea40368061013a161c81180e900123e04025843f17da28a438a91ef033e24e4362808d0b5e1694800808101ea07140d38737030a060c3819133098a0b7c2e8918c811b4244013908b17da1c6c394848f00da027481180e9011a00247c083d3036e036c15480a5059a4002052c081038a069c219409da04642440749095039616dc0f78065a11a009c845875d24aa2fb472e9227212a0b1449c4061804e422c203908c808b119c6ab402780123e04013809d1e19009e1d7800d08f6016c02280270aba0fca013c3d308f635a463a802700c2016c1e9847b015612845918b9480c311ec8a8404580b60f4c23d8d69075e35b41f688dd1d1d003606f8f0d008a013c0309095212600247c083d3211a140400680ab08ce11ec848908b12724d5c42e400d80c24254849908d0a0202940048f81001a400407a80df1e1a0694184908b031211ec84885b103a215ac84b920108e2186c2e08c0a808b018484a843f008a4242030c06501be3c340048f81212611ec84584e70096424420d8467001a400407a8061209602dc40e873d0e5e425c2f183ca816f00247c081a72045018606f8f0d01f600247c080df1e1a019423d908b2122119c006900101ea0f4c05b8061015102de0048f812126139c025841b009e016472e904b17da1c5c39091c90796086408d406580123e04987908b0942003480080df1e1a424c0328023009e117472e856b084640cc8114065a61e422c06f8f0d07a602ac030c1a5204600247c09093001a400407a81c518f24242006c0df1e1a003484a90230af212848a6908b2122424c0308467144a106c0048f8109ce012c1d383c7211a1eb43ec886080c3003484a805f8af24a3a006d09101be3c34849843f00123e042d880652046072c05b80e903d21d743b0920b0e66125c7e081d9001a422c23d850f0f92018422f400d81d216c40e581e90ec21ccc3ae87390eb2023421f80091f020f4c20d881d0f92002c006806100be0582032c0df1e1a10fc8488045212616c424881a50a26119c23d908b0836045c25a87d9244e019208bd09101d2408a022ce5d01ce011205bc5b300123e041d383af2116423427384090a0202da06fc0091f02027604c9022813700247c08099835a0052022d093211e00247c08e5d007e424421485b1092201dc461871523de0184022908b00cb3f148464061a11e128c33f9098808b424c84885b11cba10a424880091f0200fc03b871d0e6612d423391410ad639748499091085200247c0803f00ee1c5440285b109224234280858c802b037c109801500c200247c0806501e63f0407a900103b20cec848804507a6425c03d8405086a408c84985bb013219f484c8241057a423c04d82d88133424410983d3002a01840048f8100f6423424784352126408c2028045080217fc30940158676023c1e980150512050a00ad09101c600247c08045012e1c8c91390970426026402a806501ea4004044801507a601ec20284352046424c84685bb1092123c1ff81c9039611c484488352129026619d82e11cba1b2c3e1406584260cec84880091f0201140329093022e0ebc28780991cba02742e187c308ce1c5c8e4811909c20b84030843b07d90b86144808f07a6050e52086108133424410980652126045c28780091f020114846809908ce050c08c87350e7a067c39d82e1212a14042d8853e85c30ebc0048f8106ea0ec20a1c09908ce423410980652126045c1d781430a02499484a4143a122019408b8213075e0264233805509c20fb438390970012023c0a1867d21324804120862d151a07044f64143a122423424780652126143c07184bb0fb21e7436e85408133424484680652126038c0048f81008a0264393873310c2408a08bc0652126084c84880e300123e0402283d3211e11ac04c87230e72046408b8e5d02861014437414380123e0402290912126423c23580e301321c9c399848d096a14ac533908c822f10a404e406580ca037e72e86cb2046424410985bf01bd019629482130776424407180091f02015421a902302be3f04846848f022e423c1d7806502860b82032c1c7008a0194891846708610b86046833b2122038c2d785b7212a12842d2900105c212ac2578ba885c301a40048f81008a0f4c04c87e70b1e0aa466d9088822f123c03480e3008a01fc23583ad01322324391871f0e72482c00c8791022e289c170844f0a0e14342e9871884274244071908b11c21ecc72e87250e52084c20d909302be408c7e085bf1971084e848908b0f661c8c39c88e11cba00247c08045067e424c20884e50926045c84687b30e461eb4913871f08de01fc03683fd075224e40bf83c90e061b14109861f05c23382249c0091f0203cc26a44118f661c8c39c80e3008a183c00a8118867f1ecc391873901c6139c40e80150c1d) (ReplayFast.packedGroup 6 0x18c4a98915131e22ec43f8863114101de06680c90b5900162e485c51afa193c35b807720d218e496e836d094a1b9c33c915f1e623bd476491f3065a016456c910d000901de59a85c50c9e1adc04d91650df21c2c35486a70d56070c217874f00ed02761de8a90813717146be864f0e22121422a84a1151a248a04cc6c121f501660e184a880af21f45ad404180ae0164020408d8d6e3962034d25914ee085456040678ca201a403386f11b26065c22c8a251405020e11a8d4c80fb08d483140778ca24842034c65100ce01a437885790df21aec0cb40698ca2019c22b808b1b1201a42cc892280d30b4c033865108b23624723820b00420fe422b92d91d3209741c140678ca23e9432884850d36193416986512411019637f8b1880c31ab42f784fa80bf4e240b7404f847e43a2022d04922de01148b68aea808b01145f287d316da18ec0248aa5269a2fa2022d16f008a2a94024c7d300e101168b7804522de45b457583530b1635d41b78008808b45b43278ec88087073c7ad402da5ce00360f2800d0aa60122009c68307490036006925d248e0f8421a884d0026053450d4013801a49741f08435248e2134327925f1942040c0f28089011600b404381d7054e081c0ab88a103720574948848310fd00360e68c3b008622dc02180130c9e00340e68c3b00a61adc50d8b990b6a479421a8045009e25341d291db0df1016e55b83531611013e327815d1d6a147a022c36302e1010e834801383ca052450e85f107a20f741ed800d039a30ec0f286b705ea244c02d84050aa601e40098381039a352c02280430a3e3e542e3911902ba2064544803e8087010c025c0311209010e0e6930f1de20e040228d6909fe00fc0b1804e802735a402981cd002604f466786f880273a8463484ff00263bc4987929c8027012c009804308d63cfc3018f1680b7073461d823e8093172480f400d8d6e00342f88048809f012c1cd846b0175012e367804522363e8403e8f52807f00fc0044049886a053495e869f0df10116858912b0c0e4442021d0b30c06444a01fd0a51b6500360a680330aa600340298015109a4c5200ac035005a00cc4c240138c522f42006c5530066053442683692629002e06282bd15690026811803f1f82002c848908d00121b2c20780128013003484783ad24aa489c84880e900123e0448f8015205a3972005c00b212216dc07481cb271d00fe00590910b6e03a40e58cb700123e04079800b09e2423200ac2c50015004e0af909280170034847800b091a4242005c00b213200fc8448015212a00241e980450092004c156804317590126036908c808707840b74013807e42240e480152126003484780850f261d640f785bb2121002e005809b1e19002e00a800b0a4a4242005c00b211600fc84482b5002a424c846806d21220724006908f010a0f4c07485bb1ece47a439981a506ee2b52005c03f21120ad40e4801521260034847808500123e0427380431cba004c034800b1f82013c7868049009611a4848404b801a423c1d580091f02012c1e387a90f5e1e441c8844d023215ac0d281a71e064002027c46d1191004e006908f010a0054849803f2112072415a80431cba00247c0801300923c34070846d26b24b7a024c4050ef1004e00a9093007e4224009804581d24242009c00d211e02140e482b5008639741d580091f02139c025922b25be1ce43d6923b078e119c2368f0d009e144c51b81a5051220740098d5704ee4212021c067084603948fe8042807f0054849909107a6425404d8f0d010e20d484c8525211a003484783ad212e19f468b92270fb2249200ad095002a00fc04d86cb0ef23c3201fc0091f02425402f8e5d007e039403b871d0e661c540cf91ff24aa0124006908f211a125403680852122026c786805b00c23f0407981c7241e1e4c02281dd03c6400484483890305018684a804901363c3402d8087212200540308b83211a00348478495075a00247c0805f1cba00fc07280770e2a47bc1ff86c50e3a1ccc92a806d0a5202141e98d6b1ada078402281c50bae07248009089020e345441a834121321fcc302803903e61c0c07b80f90eda131a022c087001a423c24a83ad23de0ffc036808507a61e4c15480db094a42640418663210a011425b405f809200541e9886e80930034847908d092a0eb4030908b0092017c3eb871700ca0ffc03680852122066407488e51cba13e433d85fd0552198c66390988093422c006908f211a12540048f810b5e42440748469009212d472e87d70fb64914394831f1e1a05ec0d2815f19723f02032c061001a423c84684950f6a489c3ec805f0b5e424407484690969017e006908f212248fc02f4061a11a0034847800900c23e0200ad08d001a423c0048f81080a01942b1801500c313fc28c895500c23f02032c405001a423c84683ad092a01b40048f8107a610d48488e5d212e03a401f807703ae0ecc38a875d23de0ffc2388835211207247ad9085175a16fc0db405f86ca11fa00ad08b001a423c848846901d210148469097002a40040ee805f036a1f643eb9227247e05fc23f84710ad6487a02fc1d707a619f46609098802b075c006908f212211a407480091f02012c1d6849500da02141e980f5034e0054786806506e6017c84c904b057a20d402690890f5225cc381908503e6))) (q (ReplayFast.packedGroup 6 0xec80d82b6809f14a4784403f807e30a201dc03b185100fe37e8c2700770014384401981de43643bc807b00a2006424e8f8880334384040886f21a20ea4036807b00a23e24332906300761de4794846f0f66101c391833f0f5a43941e4815f1f7208440798018801f0b4c3758db70d42003c168803f0fa6199499f8181175218d45cd403f9b6e45b46ba800f05a61f4c004825b047e3a1c56d86010c82319a007c6eb0d4a1b348b68f091b6e003c68a815f074a35d40ef893b0f62229a007c7d300e23e3c67586eb0d4a1a8c366916d1e1236dc16982891f9a40ac1d281c702ea05ac007803f0312013c094832115b6474c31141758ef205947948d511bf63e2201fcdb722da35d4169803e801f359c007403f847e00fa074d1c715b203a2069c11501a60c120b7c287020504d61c6816e819f04d4059817512c61f1c24388a110fe254c48a80cf11d105d609983dd03d60884114855d02e9078e0de88b510d10786312915883b30e5c68d4041808202c20e8c2150519073e55089bd012a28820d7cacb154226f45588a971c6228820cbc69f0d4e09e47e983810c2a3a842c940d1955203445584081839e25f40408381035e065c4ca41af839e02040d7820f256a074410c88be83a325f40e7c1d1000a073c04041d181021bec4d041cf8dfa25ba0d7c94912f902960d780a48363399467b4197994e32fc5794085842a09d2040c081232e269a040c197039e269c784896d12ae3c242af81b10ace0dbc3a986b50102200c3c380851c863e940e8408581021ff43d188ad1152021445541d181021ff43d188d711b2234c042c589044636dc4c340818102021456f91351239073e0cb8081010a25ac4a18753126a13140248ab9036215d4485880316a21e1c7214197934e3c244b686b5036245920c4c5a30246439a04cc09902fb00c44a44099813225240c48cb30db2065c0be8cd2831306244db419781321b6437e901f0486310a0bec6d90436188437e82dd05be217c0be4099929249240cb8bef039e252406080310db21bf46698b511826086c04c41cf929206243cc89b6832f0a242ef8949032e072695a88af03e9065e4a4924901821b644dc86fd16a2114495041898dfa069415b80c1006225c46248ccb0e8a212c0e4819703120a6460941c98dfa069415b80c11892332c40d877b0b9a1b6480f80310512177c55c822d202a29e41998b51022a37ac8b7419786ba02d20c2c0c100621b94432868712e9060e4a48d26819b0e745a3402b80562bf2065c1831571005e70c901b002e032c06686670b3a166c4d240cd8a8a3c244af40cb832e0e9201cc039125e4d1200bc545203607ec8ec854503923a74099919b10ce0ccc1ee901b002e00bc06580cd03ae231493386750d5e3c247b690c718d2233c4bd88bb133a0d4c0c24017824215141e783dd099a0f7c00b886720362ee4497827d084a073c0ab900c839f2134773820c83933a742a281fb079e0f74266801710ce1ae409081330c4e1a949bd81c900f2055c28f92650576406c1d080db142a37620e4c5450875005e2a28867203638643788b95002e1bcc0fd91d88387453c22441b98a8e407a0dbc2fd157106d63648c208367085410c8a6d142e1f7c52a41a78e9a39220cfc6c70655066e10c83c506021e0c3c287450961066610c8198832f48841944185847a172c10c8da510361dac132402b80562bc209bc52d164103a622f931a8123024478d8076812301dc36c84c304d901de5f780771292349c6d791570a661bec04882e9189902468ab853501f501de4e685290ac21b6495081890dfa2ae40188077022604b4199820f060a1e0c3a28381194e03a436c86fd03122ae40188077022604b4199820f060a1e0c3a28381194e04dc3be924f0df614a41638b511c8606140488daf05d102464ad89f90122308a0c2c9fb184a25940484137826e2ef448482e881d3066c9778d2680ef14a40cb80e9031214a41c086fd0db62ae45a882df033e0df427e801b09ee080c1dd80770309067e07486fd16a226ac0cf8189066627341a6822c833f062437e8ab905be1bec2948ca90db223f460789fb188a309453791d7183a04da074c52901d22d120ccc21514bd03a61b180e8832f33dc0cb8191052e41e20cbcca9033506263de8bee830b15ec5cd4183a5122d420bfc6ff15f1053611e814c82fb2524584417b95960e0465341398c6e04e20b7c03107262bea0b0c02f003a08aa0aec5cb09a2086419e414d8f6e00220a1c219060a17a42398784827b47ec081413b98ae362a052c0a51921038e0718d34826f2104293401586d20052093c5dd193d04961b18daa80ff01fc41f411b8d5e105208cc2290b6902fe05f8852822f0b241788e8b04ae426a07dcd47000a4ada07ccb73161103de3a4804481eb18ec5ba40938c9e0492048c44702fa1d444c5928903921e0c3be87850ebe464c9278755227615cc58081b30d1a1324265827104e6024c0488647093e2212074c9db0375039632e8fe881bf0d4c11e8008816f049c09d85b51a0502ae63e8102814b019c09b409ba492252203bc4bd0bc9001635b864f22ca0012031ca0d13ea111c4f14005800a1712006d1d50be90016834914b000a4a3c006882b106a005c8b1400d800a4a3c03b854d001a068c1698062801b00342a54063810e007401780710456) (q (ReplayFast.packedGroup 6 0x964128823d062e01d403c802b0632045c029815701de169c45c887105b21f4c15e8c69090202f4187806e80570d4402b805104b2094407a831700ea01e418d823d04ae0d5c01882bb1172465443882d91fee476c06e80ed193638dc70d806b01fe056c42a8f0918d24b9c3688fd900e21184015406b80a2095c12c8e4b00ca38a41dc81ad00d638f40e2885a80d7014412c82571d4a392c07a831b1c6e08ec035803106a2041c4bb836b12c2072c451807e80f3229c83382bb237d01d607a80510636094412c835700ca0d4403a88a71f7e055c189815f1e122b4203ac29501ea014418b823d04b20d5c018835100ea01e418c811702ae012418787f518d101e603c81df00620a8416191d880f303d4028831b04b200c414f82d11daa01e406487c723b101e607a8051047a0d5c1a8825904ae0c6c71b804918d23ecc11d806b00623f6c3fa861b061e20d40b28fe71fca072c24d85b300fd01d607a80510636095c12c805700ca01d471b85a70fa6343a03ac07503be00c41a880790dd635cc8ec86a51a2a0e1203cc07503be00c48ed82a101ea0194028823d04ae09641ab8c69117601e464d86f880f3077c01880530b4e02f468a8109070a476203ac0f500ca014418b825906ae0d4418c811702ae057c14f902f1f1a3c2479781c101a101be56c815480a30d441d2835100a201d444a826300ae0194018806f0dd602e485886cd204e01e476391950542242a05cc3510fa633ac07940798b5e16dc12e90b880df015c057817480a301bc73580f506ae00c41a8805100e210148138079192a1fc4304814102ae059418c8fc7216e0dec6b390032172140c2d9851510f501e6028807100de39ac1a880791af6015c1d282bb0f160b62028c06f1cd6019405c87791e2a0144784815f02ca3f1c81392251f0501460378e6b01de01bc73580b90ef23c5407a806506ae01ec028902703823e0c068c1ad137902f62a98e99056212ca05cc7d302e901be037817500de015c057c2e300e101be02b806506a236dc3e9834900e218bc3208ac280af048c03887d300ad018e6ce8c6b08bd015e018806f0716034409180f506ae21ac095835105a60b3c16b80b9074a359c763888111ce02f4328805723da36fc1da857e80af048c06880f506ae04ac16b82d306a221ac01882cf017201bc1d28d671d8e0e2c47380bd0ca202bc440838712761ef4038858100ae04442a981fa80af00ec07a835706a236d423c81c700ae1e6c03141c79fbe0c6c85540bd80e21aec37c870b0d521aac37880bd0a420c340888d391b3a379a05cce3b048e08143f8406f82461bcc06883510c1202e4443806f0f7a34e46cd8071086e059421c41818aae334a091c0f500ca0d5c1a881231b6e2b42091c0f500ca03441ab803106a2048c6ef8abf18d20b4c312823d045a08d46ba9050824700c46ba835101a20604329822d114e03bc03d805110e61de432880f500ca0d5c0158c990382048c6348abb0dde287c1fb815f1b8d060607a806501a20d5c169802b045a060417f823518d22b1490341818d6a4592091c23d024618943178b9a824708b48288f151f0648b481340d1824601c401580d1024601c40bac18101e9048e00280650fa6334c1a8864f006200549bb81191f7903d607a8441024605d401880051c0505d601880f5088205ae4a48b0e826b2524652412381ea407c09184c3069103d63e980f482531824732887880cb0d640324123880a03d603880311526012c03240f380e22ae2032c1e50fa60d4c17c803100ca1d4c7c780f301a22c3c5788ae515fa086407a40d18d6a193c8b2406581a20d4c018806481e71f4c01540d19e120d4c01885651615016e10a892a805700ac784818100563c240188b1b00563c2402d86fd02d5016e01585c8807f15947fa402b8a5204a4014802b05a600fc17f823501e62afc510863b0246016c2a48aa9078614c47c280d0824715642a781c7155103ce0948029007e079202dc0310052016c1698235045a00ec09a858913c100fe01d803106a21d4c079402b825200c41a8834902ea1d4c2af85651b6e18ac01f81db0bb60e640918353005500fe0188d75007d05d60ba80290881071e5ba8134825304a42aa854f11ee071c0f2c3530881071e09485550a9e23dc568412982520d6447b8189800a3442094c189025211020c4c12903030d4c1ab8ad082eb0d4c687416b80620a6c5844129807600c41a880f38aca36dc31580f3007e048c2ed80df123100fe094825904a200fc8404129a172097c131904f0b4e39a2079c3511b6e00c46ba4015803e005204dc151127500fe1a885a706d500ee01f8c3500761f4c5c2403f807e026c535803b170a130c04c409b8df60b4c619403b807603cc61a864302521d94422877f02d630a41f28ab3043249fc04d8b4c82d703cc61a8643007604a43b288450efe05ac0ba820f07ca1f2c559417582d603cc61a8643007604a43b288450efe04bc0818ab324fa29ac0d4818082d704a40798c350c8600ec1f28ab302d6040c0ba818193ee263474d8be282eb03cc61a840503461c220b5c3e515662c1c0798c350c8600ec0948765108a1dfc107927f24922d32094c0f3186a00c41ab8b0681e7484c616916d0ea635d458385a9180d0206081804f99862774055403b809e30d429d853d0a6a2f8c6138c072336) (ReplayFast.packedGroup 6 0x1ad406d8c710d6e318435d8ad1043218d407582d10d3a0e8c6b2825306fe2d843e28c6e81d7036c35a80eb01e631c431a80f081e71adc35a8c6081d71adc09a40db8d6e1aec169822d0d6a036c6d38d4d070208d206dc2d305ae4d8c167869901a24b4406d86b70d7608b434d874301d60e0406e40eb8d6e1aec169822d0d6a08d40788d5b019210ac2138c7b02d2357a068c0d10d6e1ad462980eb01a203ba078c6b70d6a1aec17d40ef8d6a08fc7508e0681d703441c0823f1c0e352c35b86bb01d6197c62f8acf129201b4422881303c103ae35a899e81a30b4c35b86b50d7608b4068881f01bb01a46b240d18d6e1aec169822d01ba034435a85530986038c11a8d451ab6357c69480f881c7130c4a486b70d6a365206eccdf01a3037406882b90492008401b85530d6e1ad435c80c9103e0fc46e48c9b081a376a06ec2b90d2a1a6c11c80ef004201ec12681531795034615c89b1049903260649213173e0324068800d01c62ea2068c07101ba00ac54f8b9b019207840ae881b15ca1dec1a280d081bb032478482d301ba2ea2074c5fd1aea037a073c02b20c5038e0648f0901bb1bfc2b28b9081a316e418840c99756351c0648b9b175625240648bab01a20b4c52540d180da2114060807100622e6c6988a9e819303ec5d5406f8a7601ba03ec22d00f902f63bf86fd036d00a601484e281730a7c0b640b5957249fc5a840238226008a058c4cf238e2b6407485390c2d008e37e80ca801b3e3c16987d300e20dbc37586a10c9e17cc34f800d00464a7c1f640238046471c9648339234102ae74d856880ff380c58d40799572311c538826b16a101de2ec928480eb0de40b38622800f4924048800680231dfc94481130f2a079c0e0847b048a2512003c0110caa175403a803100da21143bf807924fe083c2fc83bb05f201dc0d4824f000e1f8410a86fb0dbe295a03cc07500ee00440d48655000e175403688450fc201e410785f90776085451a8a3280f301d417c8077002206a412780070f1a01b4422877f006201d43f08077002206a417e86910caa1adc27483bb215e01b4422877f00620c1408982f900d50046003807500da21143f0877f0062040c107927f00222cac59691790776040c107927f209a03aa008c075006201b4422877f0206083c93f8077000e00443f086d903461bec59b8b3f22f62ea203bc007002201d417c806d108a1f843bf80c1006201dc081820f24fe0d1c03c82fd060a1a4403f86fb139e001453e407f931a13a41df89c880f32cac4c689ca80ef001c008807500ee01e410a8059147d01e603a800700ee083c92f80790df6085402c8a5680f319542ea8077041e17e41f383bb06b601d403688450fc20304018898d0baa1adc2749179097a1e7c43686f1149901de0038075006201b4422877f24fe0be44e98304800f01d417c85d50156001c127807e800f01d4018806d108a1dfc2ea80ab041e49fc47a85d50156087c32b8007041e01d403688450efe03040a780771112024403c904d259237f4279831d05e901e6018806d108a1dfc03c40078db2004405881a30baa02ac10f8075006201b4422877f041e49fc42592a3018223b40a78077000e099a03bc5d50d6e1b4c018880700ee1aca058c07505f2093c2ea80ab00ff00c403688450efe083c03cd27f11dd01de35882db1bd213ea008c363002101d603a89b9031201d6038835d002101be29e804480db1b64036901f00da1bec06080311e36452c3ff84f50dc901b6036806f0a9e1724036c06f0dfa1b644b882d314e602646ca806d0a5201d40168bb280eb0d8c05a8171027901b636c86fd018200c41698a7301323654924806d0dca1afc621925f243a4a841378363218101be37e80c1006201bc60986c100ee1b92037c2d30062030403780910dca1b04532807510d62aba03ac21b030901be0028c170d821b944a085350aae2e6a036c6fd0df603040188b5111ea2d7c002806d15320d7495a8f57115e0b941a1806f0dca1af436086bf06962d0c5ac80ff09663a62037c07106ba23d405a8b430a5e01d2036c6fd16a21bec5af800516aa01b40378b430a6a14bc59480758aae2cea037c6fd22962d42036c219030901ae37c81bb230a08da021cbcd149e09bc5984011808601ac2ea801080d71b4c8af404387a2010c0eb83e1127e1b4c35b85d5024e01b40188d05089234642f8806b16f501b602181d724c23cc437a83d10d6e17544798a4d0da6049c494806b82162dfc523404398ae175435b86d3006236a403581272572010c9238db724c23cc44798999135e4cfc1e883f910e224a449f8a4d021e2dfc37184dd05823e240588899035e4a444c040438baa4ae40e6803121b2049c3f58043087101ae3f585d502de00c409392b921b20044021c031039a3a142f890e10086437425184208087039c247802d00da10142fe8031263e0eb43da87b9244e48fc922916700d60bb41778209066e022486090cb0086404a035c3dd006236a42ea86b70da63464035892908b6021c2b58f29089a1a0404a80e280d700c418a80f10216043c7e687052025019626b85d5045d015e1e282190056066c34786910bd63e142764053842a3012028c11509b20c0a015c051005600c41a892b126821c32028c17500ca012402b803f807e3c22015c05701ea0d5c018835100a2)))) (q (q (ReplayFast.packedGroup 6 0x1e5c2b1805e8203025c064807102022b02084cf1b01c10406015874881d7025c652809702022d540708025021200ec075806d108a1fec3f085c90b8a14a42c3857100da21143bf802b012e29dc5fa901519662b02084c0e10de2041c084802b1af2063c27180710e62165c491410181c603ac01581b102d903ae07084c30051038636c80971b29030674d8332817b06540df8816813308a4097409782fa03ac3de8949018201b4422881301c20264199820f012d02664a4806d108a204c06080eb013202f409e85ed077604e40bd8e0f0226040415281c0827b083c08040bd817a1aa49a780ea820303840b640bd929203ac3de80e101d605b408080c100da2114409820f0bda0eec1e080c9145a179c34780bc812f1dfc04b40f1993200ea075c94901e203ac03688451026030407080990db20404339820f066604de012901e820303ac07080ba81e33684075c2d30131038607086f301d503864a4806d108a1dfc07080f1043249fa078c0e104322524060806d108a204c6538b5c81d7048c04c40e181c202644a4865901d6342c1af40eb9292030403688451026038495a820f194e4a0495a87990e2201c41e68bf881c31a2c04c40b9937e2a647e18aae813302e453f80b9129201b442288130182177c04c80e100e24ad47ab820f19d217b41dd8c6301e2055c21e40e1929202e4060803100da21146988aca817325240368845102603042ef8ca7041e4ad403440a78afa00ea050c4b90075025e697817a808f03ac064403d877e0322012d1971e36130c05080a7004a0afc015802902da0d8c27780b905420402012c0a109863c6c05383eb232e16bc14481a505a60cd481a8dcb004a019c3ad924505463cd40708097008e00f483985a71d25028626180c91e36195c25481a91d6e03cc0f180a10ef204dc0bc83ed089504de0188363038504d63c28769098604dc0644129862a00ac0a68c68814f2334053412786d204a2091c65900cd02ce10d830480d702cc038400b801601aa032c00b00c9045e0058626821f002c411410b80162342084c00b1909041e00588568203002c8c540fb8016442207bc00b0d6503d656882df16c103ce0058fa481e30b9445792b506ba09ec1fa407587b2157421b404f87c601d4064404b80de243a008c029020603c4027802901e201bc02580710192040c32a83810db21bec68790571742079c3859183228a196c29d8b5f0d5610bc3728011108903c60148103070201bc02580710db203c409e850b1d7e14a40898b130dca21143bf86fb1a1e243458c40f1870201bc0258071019203be36c85e109b501be025807100521b64064800500de068c1c080eb8db21bf466980f7136d034e37286fd100101be01482d300e205cc0b08ad900de1ab43a08a1a80df00a43278381043a09e4033c00b0df1012e038804a805303c40778949019200a403791a316dd00a607780711292034c01480eb02d61b0c1aa813500ce03cc3bd884f07021b92079c355064e2b5a077c183229600a4069894901e201c40778b6f064e00ec4a481350ca217142c3882b03f210fc2b78bf481e33c6c0c140d3801600a405180ef00e208b409a86510df2062c0348394805303bc0388028814f002c32c80d319ea44fc0538c551b82461411892d481df252445e40eb80e22524560404d87820132071c00b1621037625680c881b70f0c06440d380163af2068c227043e195c9a7864b0201027e31d80c881070f1424c84ec809b155c064401d8c9e32841ed87110911002e026801d0016032435b86b5066a0b4c1c08762809b020c0058ddb19361de42d3804c8107002c06480831ba210ac6ed40838016032420984191be5007635b86bb051208b400e8289001603240418cc50ef24d9a041c00b01921adc35a86bb070208d46568d5b0ef234f200ec289003a020c35b86bb01b9020e00586b70d321a5435a881f07f21862026c0c90d6e1ae437b8df31936101c6e483eb013e2d5c02a8200803b002c00e804d019221cc04184131b1a0a2c6ad408399020a2c63d401d809a007404786f70912002c0648409081a0a2435b86b50d720afc19980830516357c0e98c7a810736440e98c80809b35541458d86803b354c1458d828017002c34e926707160d8c00e808b005e021c4b3869d24ce0e2c01886bb0d6e4dec37b80831a1605b2005c00b09861ad416b901e8017038c00580f105a60b2c02680db0cea0e3a026c0e301e20b2c07580d10d6a1a6c026824d071e128c25284c30afa0444700404d81c603c416986990d2a1864077400b81c6101406886b70d321a5435a86bb0d36034c6298abd0bfa18641c7800b09461294261857d022237946eb8def263e1ed4390804d1ac207346768930809b1adc35a86b904c2013464b8dc5086a37e410c87a680171ad435b80d318a60e3c071800b059619d2069c0d301c7038c06080eb80620d8c6d340d3898603ac07986b70d760b4c35a823501a21ad435c86bb18422b446008c4f0056034a079c6b5142503ae35d86b70d6a0b4c11a822d09860b3c1418d4903221ad480540db8d6e1ad406d400b8d6e1a6434a86b51172465416c80f10016314a06dcc5301dd034601580db06c6034406d86b70d6a1a6c6d380c101060b4c7e4833481071adc35a86bb045a020a06dc0db0d6e04d406d86b70d6a31c463086351b4e) (q (ReplayFast.packedGroup 6 0x3220cdc62f0191065621480c8832710b4064418f87f603220c4c5370191061e2b585ac830b15ac23141838ad646ea01dc583007505f62c2803a82f7165c01d41798af200ea0bac59f007505ce2d0803a82e3165401d416f832a00ea0b6c6f1007502d601880b482d700ac712415f80561f12052c2d30149056e015819e82ab00ac191415380564052067c55b019d045e6ac8116829f2e5c95a414d80e2093a093c2e70fe20b5c09381f719ca22720a5c3c10191051621b81870191050633880c8827b35a40e0405b85be0b7402d413b84363b9405983bb0f062fe40f6808f052504e68fa92bb0bd61fa43478cd8825f12ac06441298102006c02b805e823701bc3e2801a81a3161c16a80d08233064c01d4007800e27f2088c007025104360038c6081eb001c07a4079800e01e2084c0070f7501f6003807c8087001c0214103800e073a067c007019d04060038478813b001c04e40fd800e06d207cc00701f103be003836081d7001c63440e1800e4d9206cc0071019035e00382aa81a7001c15f40d1800e0442065c00724a5030e0038ea08183001c80540bd800e454a05dc007122902e600388ba816f001c57d40b1800e2a5a054c00715dd02660038a58812f001c5404093800e2282048c00718e102060038bd480df001c5b0406d800e3082035c007189d017e0038c0080b7001c56e4059800e28ba029c0071425013e0038a208097001c4e24037800e2b345d08c60806b001c6374029800e2c6a011c0071509006e0038ad0802b133c01d4011800a334a005c035023234e2004c285022a0c92003c02b006e0054004801b00d60204107800700da21143bf800b0021006e01b9249000e1b644af804b0012006c01b806d108a1dfc0038015005600a4011814a8053002400a80290161006e005804b000e00dc03688450efe0054015801b0206083c008401b800e00ec01b806d108a1fec3bf8009002a00ac00d8e9b088a044c10780cb060a02e2025c7bd001100de00386d912be0054004804b00ea040c00386d9006e01ac0b08093203d00de00a8009009601d408183dd000e00dc1c58cf123ca0184023c3dd23ca017405b80fc806f0054004804b07ba33ec00a8009009601d408183dd000e33c48f2811b00c1002600386d9203e005401b85d50012001c327904d0776011c8a1810d1875011e1c0802b0db2024406988450dfa45bc3f09179182500de01b8009000e005436c901f00de246c74840378016002400380150206350c67882d3243a1bf45a88c4307021b645398e030a3a4a82005c0070db2407c80480148013001c36c901f002a0e04015864f00120d746d48d92801301b4422877f000e00ac004800b202a4924421400b8012005400383810056002c01b801d008d00de03688450efe00ac081820f0362004637e80b480170b4c03688450efe00ac36c81a324921fe4081820f24fe28f2004c9b9000f21ac2618007002a00dc661914b006e002400380150caa0244005801100ce03cc2d3822b18b611948c28b02801700dc0278d790015013e0048015000e195456c91830661002e36c8015000a00240368d0f000e21143bf8655006e00ac496820f060a044c00540378012001c00a8037018201d41f1801b090e01c402e8ad906cd00de0048007002a1954002838100561b6437d872b133e03cc5af80371a1e136c0298529012232c4754403780e202640274009800e016400a4007802a001c37884a910d6005400286d91a1e002403688450efe001c00a8103041e0014015927f2346024401b80bd11dd00de0048007002a040c0028381069e1dc405892e119ed002600a800510d602ec00380150de212a4081820f070200ac0048037234602440a286e5108a1dcc3bf9203138e016c5184037800e005437884a90206083c0028381005602f48d18091028a43ec477400983120052003c0150206083c002803b0012089410f800701a200dc6888015000a1b6437d899f20ae2c64260863d1956173c6a5403782060344015838101220094112800509b5001e00a8009044a00ec081820f000a01b44228825006e001c05d805f159e2b2c7028ac680bf00ec03688450ff61dfc015927f0df631b46208b5f20aa44ea01bc015020600241078015203601b4422877f044a001401586d9004a1bec687905717b22842004c009006e074c2e44037802a040c1c0827900ce17c42e48563083a0322004c0150206083c00286d9001201b442286fb01761cac4cf877314220254148826904de33dc5af4009807600540818789000a00ac36c872b0df602ec4cf8a111632111c04a80371a96350c11e80091e2236fc23180d901ae00d48e38aff033a0c1c76c838515cd00de00a80050702040c395803b0df6284405d80950db2267c223878900be00dc2318f4680bf00ec00a8005070200ac36c86fb0176267c5088447012a017c3e689bb0776025c0648071009603ba04bc13b1e8d017e32d8015070200ac42386e519560242027c6551bea0f6c24480a90b8a030c6dd827e805301d42678c930caa0f8c0158989009d00560848381012e03ac00a8029140a04046dd80e08053025c5fa401581d60054048838100da21143f0802b012e28145fa8c17131a225c0f88ac0802b03ac01583810122025c57b86e5108a1f840148a0517ea305c4c688971582044c6938369002a) (ReplayFast.packedGroup 6 0x144671810d26260e94029c7e5073e1d1446580eb19ca248a028c07105a60abc005814e80530444014402d80e200b4038855300a207ec1d2405185a60724003893a809b000409a9288809703b42608f311dea083c1dd8e7080830394159403d810a054a01dc1a1007500e60ae80391cf6069486640398192067473e401f85a6027480f40079ff2001c07180070072049400f807d01020004002810d002e00f402b8098807b00040868017043600f416e80a9078a04e201ec10d0436000400b805f078a0c0c8fa87850ed2020a01cc039002e1bcc00f800705f245bc8b1810d00d2004c0b487830f0a1d143b4808303a900e63798107000d00ce0c4802b0539007617c8017003a0434034916f0ede04e402883bb0a5210da003c0912492007c3798007004600ac33d8029023e00d448687830e8a19ec26f891100a6079c086402f807a11da003c01f002e000437f80068027004c02f401f805e02e401c86d1003e40240ec8126803f00e401782e701721bcc80f807d117223e43e0803300ca007c9924039805e1bcc01c901f023e025c015800103ce014c0208003018608fc47c830b1e5500e60178017201221ac086803501d64924379916f128e1dbc0c086251196204440d873f0eee041c0ea8095078a1c04148864501d6182c014402f8de6005c02789bf1556343c6698001020e01f4551804d25761f943a5804b1375005e2a3802f021a005c04f854700ba0b4c80f805d007200bc00b8547099a150c03882d3012e1b442d388eb022d017601780390f7a08b201cc09b0a8e1ef4017810d1e3601742a387bd005e0b4c01c8f1b0a92043400b901b01ce0d4404380890ca2320c0b1839500cd02262a381d4810f04bc585814b025e2ae40d38a7280ef251c0ea805d0ede052c25340398a8e00bc08680391d9e363c20183bb02263c6c669901f00ba194407985ed01ea47e202dccd300b637c202eccd3203e086c02ac2d3128d00e62a3802f002e133402a85491b1e00e48f583af014e05c40b981751246407a02ac02f002e01742a49111224a05140cf83af07de0154752405da23e151c02e8f1b03a901762a3804b888e00d201cc02f002e03ba017c549190600bc2a381211b1e0f5c01c804b02920bd2025c4cd0a8e005c017805d233611146c780390be204cc80d878918ee012c332818b018a031c046867701d6030c0cd80a31ea5012e0178d8f0be204cc2668547002e466c222803918ee4b2c3c48549032e0234075819b0146386c7a881951e9d00e600b8d8f005e17bc10e8549028100be04d802f0a92193c266870b0a4500be8cd81311d3603fc2a38035005e176450d8089010d00be03b8d8f07ae054409881570266152474d86f301fe005c2a384cd005e02244978371011a146c7b780a508be128c06185c701ae444c753819f224d00be2a38035203601dc6c783d70262055c09985491d361bcc07f813f002e1334043802f05e6447401c808d0a3637fc07580a1030a022c05d8093137e056c02540bb9546056c5744093888e02547a18e17033e3cda045c5471692251a043cd8f07ae151c2668e4d12f2022c05d88830076111c04380930cae4daa043c1d7010e02547a3409b8a8e256203bc1592036026a019c03305e645d40fe8caf2649005e00b817902f6033c645930500ee340a0bdc545190605ec266854510ee055c21d4181842e251a0bdc7bd0a8e03ac80d810d01ee06020bcc1b90a8a17220b4c02b060905768678e7f0352434a021c447008504660158215060a415c920877c821f0d443a34025804a064205cc7c7017103de0ae802881df13346778920806f00dc012c02512bd03b60b68066813b130c075819b012e195c061823f1c12019a04bc09d18a6025c09180c3047e382204ec081021a025c075809d0f7a00ac00084750d1102760868c53012e00ac000809d0d12030c11f836921d1027602b9056812f030c015809718a602740148369022102763cb835d21d220541ea40978002043407585cb18a601a401580971a1a172c4498097812e027456740a380a6047a04ec21b12ea02ca029c8d5012a0202009c01b022a014a000c4c31e36465c000809d022a004c82b409d80e2465c0098d0e800300048cb8013023d01f60b886668027465c002810d013e17240158071232e0b4c002806900fa153c294800100e2465c78d82d301de00140868363013a004c06d805e8027069c2f68aab1dc62aba000c5c502260704076811302f617240dd81c10146465c2b180250ef200041d18012800349e48de80010886114c3228034814717241d28169232e3c6c0bd8113037607042e4802505b207748ca8f87057a0ae41d284c30a9e0da43b381830a2e061c08c81790146186c36b40a3804a0b6415e82b9014603dc30e82f701d6030c0ff8b570bee066c03490828147009416c82bd1af206c40da80a303ce043c25980690186420a0dac1b1004a0b6415e90ef1ad200d433086e90352430a0c1c1dd030e05ba0bdc113021717140dd81dd1af2248c25292ab0376172429481dd1af2248c0bd82d7000a00940e08107015a007c0c1810b0aca0432009c06701da0a8c00941b183360cd42ea80ea835f043410c868900d106b60cd809f16190386035858900d901365518005021a013407040c9880e03220d4c40d0191069620980c8833f105c064419d883e))) (q (ReplayFast.packedGroup 6 0x248cb800b13fe000c37f8001001a004a00bc0df141100260008003001a00148cb8009000d003e00a800517ee001c0748aec801304548244003800200ac8cb87d30ea600540058007000a00648b6800f0006005c0cd81ad183228045f88073186d000e00080070056465c3a98003000a08543188199050a002428881b3068a28aa004c007000600140044019800200ac3e98007013e086400bc0010006003c1169062802b36dc00040138016001c0028bff022a2842005c001001600ac007400b8002002c008d16d0001002e0059197032222c2005c00122da4624169800d1b6e3b9c001822d114e00040088f090ef205940e040078002001c001800b001a2b02003c00b0022004c169800101b6001c784852900062abc8bc87e50e8a288c06d809f1b71004e0028003155500463e9800080170004001803e800f1d4c00040059f1e0002001c0490003000478d901f000a001c00080031d7601d46f58035021a027c669815f00dd000e00082d3000a001c00b801900d208b400580110de600d406881d50036004c0018365002a009c00f802b0039007e35286af01f6051a009c9e9002500761db866b19ca0fe41bf83a30319006e11987f5065d00461698007003201a4086805503aa334c015801b0069002e003801905a608b4034801d0022002a00ec001006a009400382d30032043402a8069003a043c0408cd3003701ac00d8df6803b07541698007003201a40868035004a0154669803100de006e0a982df04de1e0c5e4803d0ebe11b4269400b8032043404f800700320004169800b004a01a401a810d00aa329c40d877701820a4404790788017075400c810d000e0b4c04f8069001601540a585ed1036334c01680770ef64a2c09791990169002e00382d30032043400d802b013e002c0ea401b80320004169800700d208b400b810d004a043c83c812d017e00d43bc8d69015a3bdc27d80f10042145c070870d04aa016a00cc0050c9e0004169925f25da005c0a69263000e068c8268dff25622b648af868501e61a8c3359151007603841b280288017021c03b4005803e002c00380010036008c0028161008e00ac00c84f302ce059401c4019800e002c00d8001000a05840118047005600740a0816300310016005801b000a000400b8d03005e02ac8fd402f8036002c0008d030346005c011800501d64d0c036818f000e251c6698215005a3c02014c02d006a3c8c0218f448047002c00d800100460f741f482d700f6006c005801d04f2458a011c00124ba01848f2401d81d6000432781050335006e4ac800080270054053400b8016001c075810d01ee006a008c0010aba01d401882d306c6155c0d5802d1df9002e0188007021a00d400592490235002e31280ea800f1ef4000c0070001000e06a91a6800300046868002800f000c33d80ae8003000438980028003004400180bd0002001c04081e7021a00d42e6816a800f000c33d905700260044037800700da12fc46a800b023e000426180cb01ba13ac925802e8027004400180bd00020be433d809d024604a482b810d0056195c02540118056000c00582f90cf6017c80f811f0026013403686670b0e1f8c0b8400b800619ec09b80030cf6407c46a800100560854182878303da0744149808f037a03040bb80030cf6407c000803702de00d408c8080800700a4011800301220b4c4a38035004a0554037400380460044005809105a6000c089836302ce25a4014894722de00749a181d5005a08547748f0700ae16f408692a524be092c07c8ef88053002c0118cd28007002c011897f000600a400ec091003a05b4083401d8122002c0118cd322de0b4c008835100fe0b7403580330a220074036402986c60042001c02900460244169802d023a000a016c9470ede02540ea402380460244085926d0021008e2618091000a002c1698011045a01a4000802324da334408340238122001400582d3002208b4034810d00020d4406983eb1efe4d0c0b181671dfe394483781010206064c0a140118022008c107800b01220b4c1168005201200d44a3802b02aa37dc03c40118122002c008809100162404011c00b0046334c011809105a600b410a8946805b00ac0488d4f020e008c015800b01220b4c016894722de07543b78951012a19a2016c02b1a9e02448b18091004607548b7802b05a6043402b83c50226417416b813c8053002c0094023a29600d4011800b012200140d7802b0002353c0148aaf097e0b4c027810d10a22a8c32880f3008202c2014c091000a0b4c086800100ae00d4014810714a100a60058091000a00ac000810d027604a2011c00b012200140d7802b00020b4c0868aab013202cc3c181ed006a04ec7728bb120c211bc149400b81220da4005807105a64ad49bb830d05d6043416d802d01fa1fd407581110c4a02a405b8059042e0a3a005c09106d221ac03882d300464ddc0058029044208a44c2402981220da443583a5004600a40168023256201c4672825d05a64ddc005812b0c66220490e8063018200ac80290bf217a15b4349817c8047083c016807105a63d5c157800b00460424617810d26260e9416b8397019a0364672803501d618942054023805a3d5c08982af05a6008c0228a731826014425f810d26260e9402984ea804745ac0168f5702260abc169802300da) (q (ReplayFast.packedGroup 2 0x1e00080050022465c0058b0a800b00040078009005600148cb8753002a001c784852901be306400580451afe2432007c011002a35d2006c0010ea600340bf400b8dfe00040048003001a465c002800b0f0a1da46719048801700040088003001a00546ba800f002a002c0038b1900564c2400b40098002) (ReplayFast.packedGroup 0 0x836f0002465c3a9800300220014003800d15e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41549 : (runProg 6 (evenMask 217) (s41549,get4 s41549 0) p41549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h88 h94 h96 h99 h104 h110 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s41549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,Z7322,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z5042,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R (R Z5788 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2620,(R Z6702 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4118 u63 63) u127 127),(R Z7564 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),Z5310,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5982,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u64 Z2895 64),Z6844,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4503,(R Z7813 u116 116),(R u65 Z418 65)⟩,⟨(R Z1312 u58 58),(R Z5484 u117 117),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2194,(R Z6216 u104 104),Z2194,Z2194⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),(R Z6952 u99 99),(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩,⟨⟨Z618,(R Z4696 u117 117),Z618,Z618⟩,⟨(R Z1496 u94 94),Z5678,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2345 u110 110),Z6460,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3566,Z7097,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3787,(R Z7403 u80 80),(R u65 Z22 65)⟩,⟨Z899,Z5206,Z899,Z899⟩,⟨Z1832,(R (R Z5816 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2668,Z6738,Z2668,Z2668⟩⟩,⟨⟨Z290,Z4248,(R Z7612 u99 99),Z290⟩,⟨(R u88 Z1115 88),Z5371,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u71 Z2018 71),Z6030,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z6874 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4563,(R Z7838 u116 116),(R u76 Z470 76)⟩,⟨Z1358,Z5524,Z1358,Z1358⟩,⟨Z2238,Z6280,Z2238,Z2238⟩,⟨Z3373,(R Z6977 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z650,(R (R Z4727 u63 63) u127 127),Z650,Z650⟩,⟨(R Z1605 u127 127),(R Z5702 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2440,(R Z6552 u104 104),Z2440,Z2440⟩,⟨Z3610,(R Z7172 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R (R Z7479 u80 80) u104 104),(R u1 Z38 1)⟩,⟨Z943,Z5249,Z943,Z943⟩,⟨Z1873,Z5845,Z1873,Z1873⟩,⟨(R u20 Z2685 20),(R Z6783 u80 80),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4312 u63 63) u127 127),(R Z7650 u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z5407 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6088,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4618 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1386,Z5557,Z1386,Z1386⟩,⟨(R Z2267 u12 12),(R (R Z6344 u80 80) u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3424,(R Z7022 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4955,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1724,Z5736,Z1724,Z1724⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6610 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3656,Z7217,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R Z7526 u104 104),(R u65 Z71 65)⟩,⟨(R u20 Z986 20),Z5282,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1921 u117 117),(R (R Z5862 u63 63) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2828,Z6810,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),Z4397,(R (R Z7761 u104 104) u116 116),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),Z5447,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,(R Z6144 u99 99),Z2136,Z2136⟩,⟨(R u64 Z3090 64),(R Z6925 u99 99),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4659 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1424,(R (R Z5586 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2285,Z6390,Z2285,Z2285⟩,⟨Z3475,Z7060,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z749 71),(R Z5008 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z5766,Z1754,Z1754⟩,⟨Z2563,(R Z6656 u104 104),Z2563,Z2563⟩,⟨Z3708,(R Z7281 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3753,Z7335,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z5048,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z5796,Z1820,Z1820⟩,⟨Z2634,(R Z6712 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4199,Z7588,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5320,Z1076,Z1076⟩,⟨(R (R Z1976 u104 104) u110 110),Z5996,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2940 57),(R Z6849 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4528,(R Z7820 u99 99),(R u65 Z427 65)⟩,⟨Z1322,Z5492,Z1322,Z1322⟩,⟨Z2207,Z6232,Z2207,Z2207⟩,⟨Z3320,Z6956,Z3320,Z3320⟩⟩,⟨⟨Z625,(R Z4711 u117 117),Z625,Z625⟩,⟨Z1564,Z5688,Z1564,Z1564⟩,⟨Z2402,(R Z6468 u99 99),Z2402,Z2402⟩,⟨Z3572,(R Z7135 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R Z7450 u80 80),(R u65 Z26 65)⟩,⟨Z910,Z5214,Z910,Z910⟩,⟨Z1836,(R (R Z5827 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u20 Z2673 20),(R Z6746 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z294,Z4267,(R (R Z7616 u99 99) u116 116),Z294⟩,⟨Z1129,Z5380,Z1129,Z1129⟩,⟨Z2035,Z6040,Z2035,Z2035⟩,⟨(R u121 Z2959 121),Z6878,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4579,(R (R Z7846 u104 104) u116 116),(R u76 Z477 76)⟩,⟨Z1364,(R (R Z5531 u63 63) u127 127),Z1364,Z1364⟩,⟨Z2242,(R Z6294 u80 80),Z2242,Z2242⟩,⟨Z3382,(R Z6999 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z654,(R (R Z4732 u63 63) u127 127),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5706 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u127 127),(R Z6564 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3632,(R Z7183 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z7489,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z5256,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6790 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4342,Z7682,(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5413 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z6104,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),Z6897,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4632,Z519,Z519⟩,⟨Z1390,(R Z5562 u117 117),Z1390,Z1390⟩,⟨(R u76 Z2272 76),Z6354,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3441,Z7026,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),Z4967,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R (R Z5742 u63 63) u127 127),Z1735,Z1735⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z6622 u116 116),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3670,Z7249,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R Z7539 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5290,Z1023,Z1023⟩,⟨Z1925,(R (R Z5868 u63 63) u127 127),Z1925,Z1925⟩,⟨(R Z2851 u63 63),Z6815,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4408 u117 117),(R Z7768 u116 116),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6160,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6932 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4666,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5662 u63 63) u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2289,Z6404,Z2289,Z2289⟩,⟨Z3512,Z7067,Z3512,Z3512⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5020 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1758,(R Z5770 u117 117),Z1758,Z1758⟩,⟨(R Z2584 u58 58),(R Z6668 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3715,(R Z7293 u80 80),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,Z7359,(R u1 Z14 1)⟩,⟨(R u20 Z868 20),(R (R Z5055 u63 63) u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1824,Z5800,Z1824,Z1824⟩,⟨Z2657,Z6718,Z2657,Z2657⟩⟩,⟨⟨Z262,Z4224,(R Z7592 u104 104),Z262⟩,⟨(R (R Z1101 u30 30) u54 54),Z5325,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6008,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6859,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4543,(R (R (R Z7825 u99 99) u104 104) u116 116),Z436⟩,⟨(R Z1339 u94 94),(R Z5499 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2212,Z6244,Z2212,Z2212⟩,⟨Z3328,Z6965,Z3328,Z3328⟩⟩,⟨⟨Z631,(R (R (R Z4717 u63 63) u117 117) u127 127),Z631,Z631⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5692 u63 63) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2425 u63 63),Z6478,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3585,(R Z7147 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R (R Z7461 u80 80) u99 99),(R u65 Z30 65)⟩,⟨(R Z914 u84 84),(R (R Z5221 u63 63) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1842,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1842,Z1842⟩,⟨Z2677,Z6756,Z2677,Z2677⟩⟩,⟨⟨Z298,Z4288,(R (R Z7625 u104 104) u116 116),Z298⟩,⟨(R u7 Z1146 7),Z5395,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2047,Z6052,Z2047,Z2047⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4588 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1373,Z5540,Z1373,Z1373⟩,⟨Z2247,(R Z6312 u80 80),Z2247,Z2247⟩,⟨Z3388,(R Z7009 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4931,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z6580,Z2459,Z2459⟩,⟨Z3641,(R (R Z7197 u80 80) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R Z7499 u116 116),(R u65 Z63 65)⟩,⟨(R u20 Z972 20),(R (R Z5267 u63 63) u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1895,(R Z5853 u117 117),Z1895,Z1895⟩,⟨(R u126 Z2812 126),Z6798,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4366 u63 63) u127 127),(R Z7746 u116 116),(R u71 Z328 71)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z5417 u63 63) u127 127),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R u121 Z2117 121),Z6116,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z6912 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4640,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1394,(R (R Z5571 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2276,Z6368,Z2276,Z2276⟩,⟨Z3454,(R Z7032 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),Z4977,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,Z5750,Z1741,Z1741⟩,⟨(R u57 Z2522 57),(R (R Z6634 u99 99) u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3677,(R Z7263 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,Z7543,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,Z5296,Z1038,Z1038⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5872 u63 63) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6822 u99 99),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4416,(R (R Z7798 u99 99) u104 104),Z387⟩,⟨(R u121 Z1277 121),(R (R Z5472 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,Z6180,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6938 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4672 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1447,Z5667,Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6424 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3527,(R Z7072 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z5028 u63 63) u127 127),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1762,Z5774,Z1762,Z1762⟩,⟨Z2605,(R Z6680 u104 104),Z2605,Z2605⟩,⟨Z3725,(R Z7298 u80 80),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R Z7388 u104 104),(R u1 Z18 1)⟩,⟨(R u20 Z879 20),Z5197,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1828,(R (R Z5810 u63 63) u127 127),Z1828,Z1828⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6726 u104 104),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨Z269,(R Z4239 u117 117),Z7596,Z269⟩,⟨(R u88 Z1106 88),(R (R Z5339 u63 63) u127 127),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u7 Z1993 7),Z6020,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R Z6866 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4551 u63 63) u127 127),(R Z7831 u99 99),(R Z462 u12 12)⟩,⟨Z1347,(R (R Z5507 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2222,Z6264,Z2222,Z2222⟩,⟨Z3353,Z6972,Z3353,Z3353⟩⟩,⟨⟨Z644,Z4722,Z644,Z644⟩,⟨(R u96 Z1581 96),Z5696,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2431,Z6492,Z2431,Z2431⟩,⟨Z3594,(R Z7163 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R (R Z7471 u80 80) u99 99),(R u65 Z34 65)⟩,⟨(R u20 Z919 20),(R Z5231 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5839 u117 117),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u20 Z2681 20),(R Z6764 u80 80),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z315 7),Z4306,(R Z7630 u116 116),(R u7 Z315 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5402 u63 63) u127 127),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2054,Z6072,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6888,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,(R Z4607 u117 117),Z485,Z485⟩,⟨Z1379,Z5549,Z1379,Z1379⟩,⟨Z2254,(R Z6328 u80 80),Z2254,Z2254⟩,⟨Z3415,(R (R Z7017 u99 99) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4946,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1706 u99 99),Z5730,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u64 Z2464 64),(R Z6596 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3647,Z7205,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3887,(R Z7507 u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z979 20),Z5275,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1902,(R Z5858 u117 117),Z1902,Z1902⟩,⟨(R u126 Z2818 126),(R Z6804 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4387,(R (R Z7752 u99 99) u116 116),(R u71 Z332 71)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5426,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u121 Z2125 121),Z6134,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4648 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u20 Z1409 20),(R (R Z5580 u63 63) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u76 Z2281 76),Z6380,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3469,Z7054,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5001 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,Z5755,Z1749,Z1749⟩,⟨(R u121 Z2542 121),(R Z6644 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R Z7275 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4111,(R (R Z7550 u99 99) u116 116),(R u76 Z185 76)⟩,⟨Z1047,(R (R Z5306 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1956,(R Z5972 u80 80),Z1956,Z1956⟩,⟨(R (R Z2877 u117 117) u127 127),Z6839,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4484,Z7804,(R u1 Z396 1)⟩,⟨Z1288,Z5478,Z1288,Z1288⟩,⟨Z2186,Z6200,Z2186,Z2186⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6946,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z605,Z4686,Z605,Z605⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5671 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,Z6440,Z2336,Z2336⟩,⟨Z3533,(R Z7078 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z827 1),Z5036,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,(R (R Z5782 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2611,Z6690,Z2611,Z2611⟩,⟨Z3733,(R Z7303 u80 80),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z7330 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z5045,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z5789,Z1791,Z1791⟩,⟨Z2623,(R Z6704 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4120 u63 63) u127 127),(R Z7566 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5311 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5984,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u88 Z2908 88),Z6845,(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4510 u63 63) u127 127),(R Z7815 u116 116),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5485,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2196,Z6220,Z2196,Z2196⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4700,Z620,Z620⟩,⟨(R Z1497 u94 94),(R (R Z5679 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2346 u110 110),Z6462,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3568,(R Z7105 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3801,(R Z7413 u80 80),(R u65 Z23 65)⟩,⟨Z907,(R (R Z5207 u63 63) u127 127),Z907,Z907⟩,⟨Z1833,Z5817,Z1833,Z1833⟩,⟨Z2669,Z6740,Z2669,Z2669⟩⟩,⟨⟨Z291,(R (R Z4250 u63 63) u127 127),(R (R Z7613 u99 99) u104 104),Z291⟩,⟨(R u88 Z1118 88),(R (R Z5372 u63 63) u127 127),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u71 Z2019 71),Z6032,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z6875 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,Z4564,(R Z7842 u116 116),Z472⟩,⟨Z1359,Z5526,Z1359,Z1359⟩,⟨(R Z2239 u99 99),Z6284,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3375,Z6979,Z3375,Z3375⟩⟩,⟨⟨Z651,(R (R Z4728 u63 63) u127 127),Z651,Z651⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z5703 u117 117),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R Z2448 u127 127),Z6556,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3611,(R Z7173 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R (R (R Z7481 u80 80) u104 104) u116 116),(R u1 Z39 1)⟩,⟨Z958,Z5251,Z958,Z958⟩,⟨Z1876,(R (R Z5846 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u20 Z2686 20),(R Z6785 u80 80),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4328,(R Z7665 u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5409,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),Z6092,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3022 57),(R Z6894 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4623,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1387,(R (R Z5558 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2269,(R Z6348 u80 80),Z2269,Z2269⟩,⟨Z3425,Z7023,Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z4962 u117 117),Z705,Z705⟩,⟨Z1726,(R (R Z5737 u63 63) u127 127),Z1726,Z1726⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6612 u104 104),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3658,(R Z7220 u99 99),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z87,Z4060,(R Z7529 u116 116),Z87⟩,⟨(R u20 Z990 20),Z5283,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1922 u117 117),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2832,(R Z6811 u99 99),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z338 7),Z4399,(R Z7762 u104 104),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5452,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,Z6148,Z2138,Z2138⟩,⟨Z3091,Z6926,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z586 76),(R Z4660 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5656,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u76 Z2286 76),Z6392,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3501,(R Z7061 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),Z5010,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R (R Z5767 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2576,Z6660,Z2576,Z2576⟩,⟨Z3710,(R (R Z7285 u104 104) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,Z7337,(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R (R Z5050 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z5797,Z1821,Z1821⟩,⟨Z2635,Z6713,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4200,Z7589,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5321,Z1082,Z1082⟩,⟨Z1977,Z6000,Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z6854 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4539 u117 117),(R (R Z7821 u99 99) u116 116),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z5493 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2208,(R Z6234 u80 80),Z2208,Z2208⟩,⟨Z3321,Z6958,Z3321,Z3321⟩⟩,⟨⟨Z626,(R Z4712 u117 117),Z626,Z626⟩,⟨Z1565,(R Z5689 u117 117),Z1565,Z1565⟩,⟨Z2412,Z6472,Z2412,Z2412⟩,⟨Z3575,(R Z7140 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3808,(R (R Z7451 u80 80) u116 116),(R u65 Z27 65)⟩,⟨(R Z911 u84 84),Z5216,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1837,(R Z5828 u117 117),Z1837,Z1837⟩,⟨Z2674,(R Z6749 u80 80),Z2674,Z2674⟩⟩,⟨⟨Z295,Z4275,Z7620,Z295⟩,⟨(R u7 Z1141 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,(R Z6044 u80 80),Z2041,Z2041⟩,⟨(R u121 Z2960 121),(R Z6879 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4580,(R (R Z7848 u104 104) u116 116),(R u76 Z478 76)⟩,⟨Z1365,Z5532,Z1365,Z1365⟩,⟨Z2243,(R Z6296 u80 80),Z2243,Z2243⟩,⟨Z3384,Z7000,Z3384,Z3384⟩⟩,⟨⟨Z657,Z4921,Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5707 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u127 127),Z6568,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3633,(R Z7186 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,Z7491,(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z5257 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1888,Z5850,Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6791 u80 80) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4344,(R Z7739 u116 116),(R u71 Z325 71)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R u57 Z2102 57),Z6106,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),Z6898,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4635 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1391,Z5564,Z1391,Z1391⟩,⟨Z2273,Z6356,Z2273,Z2273⟩,⟨Z3443,(R Z7027 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z4968,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1738,(R (R Z5746 u63 63) u127 127),Z1738,Z1738⟩,⟨(R u57 Z2509 57),(R Z6624 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3671,Z7254,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,Z7540,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R (R Z5291 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1928,(R Z5869 u117 117),Z1928,Z1928⟩,⟨Z2857,(R Z6816 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z361 71),Z4411,(R (R Z7777 u99 99) u104 104),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z5466,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6168,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6933 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4667,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u96 Z1433 96),Z5663,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨Z3515,(R Z7068 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z5021,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1759,Z5771,Z1759,Z1759⟩,⟨(R (R Z2585 u54 54) u58 58),Z6672,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3718,(R Z7294 u80 80),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R Z7360 u116 116),(R u1 Z15 1)⟩,⟨Z873,(R (R Z5056 u63 63) u127 127),Z873,Z873⟩,⟨Z1825,(R (R Z5801 u63 63) u127 127),Z1825,Z1825⟩,⟨(R (R Z2660 u99 99) u116 116),Z6721,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨Z265,Z4231,Z7593,Z265⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5326 u63 63) u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z6012 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6861 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,Z4546,(R (R Z7826 u99 99) u104 104),Z440⟩,⟨(R Z1340 u94 94),(R (R Z5502 u63 63) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2216,Z6248,Z2216,Z2216⟩,⟨Z3341,Z6968,Z3341,Z3341⟩⟩,⟨⟨Z632,(R (R (R Z4718 u63 63) u117 117) u127 127),Z632,Z632⟩,⟨(R (R Z1578 u32 32) u63 63),Z5693,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2427 u63 63),Z6480,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3589,(R (R Z7153 u99 99) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R (R Z7463 u80 80) u104 104),(R u65 Z31 65)⟩,⟨Z915,Z5225,Z915,Z915⟩,⟨Z1843,(R (R Z5836 u63 63) u127 127),Z1843,Z1843⟩,⟨Z2678,(R Z6757 u99 99),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z304 7),Z4292,(R Z7626 u104 104),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5396 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2048,Z6056,Z2048,Z2048⟩,⟨(R u121 Z2964 121),Z6885,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4594,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1375,(R (R Z5541 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2248,(R Z6316 u80 80),Z2248,Z2248⟩,⟨Z3390,Z7012,Z3390,Z3390⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4935,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5723,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,(R Z6584 u104 104),Z2461,Z2461⟩,⟨Z3642,(R (R Z7200 u80 80) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z7502,(R u65 Z64 65)⟩,⟨(R u20 Z973 20),Z5268,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1897,Z5854,Z1897,Z1897⟩,⟨(R u126 Z2813 126),(R Z6799 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4375,(R (R Z7749 u99 99) u104 104),(R u71 Z329 71)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z5419,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R u121 Z2119 121),Z6118,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6914,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4644,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u20 Z1396 20),Z5575,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u76 Z2277 76),Z6370,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3455,(R Z7036 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4978 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R (R Z5751 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u57 Z2525 57),(R (R Z6636 u99 99) u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3679,(R Z7265 u99 99),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R Z7544 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R (R Z5297 u63 63) u127 127),Z1041,Z1041⟩,⟨(R (R Z1948 u46 46) u54 54),Z5956,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6823,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4418 u63 63) u127 127),(R Z7799 u99 99),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5473,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z6184,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6939 u80 80) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4679 u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1461,(R Z5668 u117 117),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z6428,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3528,(R Z7074 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z811,Z5031,Z811,Z811⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨(R Z2607 u116 116),(R (R Z6682 u104 104) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3727,(R Z7299 u80 80),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R (R Z7390 u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z882,Z5201,Z882,Z882⟩,⟨Z1829,(R Z5812 u117 117),Z1829,Z1829⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6729 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨Z270,Z4243,(R Z7603 u116 116),Z270⟩,⟨Z1108,Z5356,Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z6022 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),(R (R Z6867 u99 99) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4552 u63 63) u127 127),(R (R Z7832 u99 99) u116 116),(R Z464 u12 12)⟩,⟨Z1349,(R (R Z5508 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2234,(R Z6268 u99 99),Z2234,Z2234⟩,⟨Z3355,Z6974,Z3355,Z3355⟩⟩,⟨⟨Z646,Z4723,Z646,Z646⟩,⟨(R u96 Z1582 96),(R (R Z5697 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2432,Z6536,Z2432,Z2432⟩,⟨Z3595,(R (R Z7165 u104 104) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3837,(R (R (R Z7472 u80 80) u99 99) u116 116),Z35⟩,⟨(R u20 Z922 20),Z5233,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5841,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u20 Z2682 20),(R Z6772 u99 99),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z316 7),Z4308,(R Z7632 u116 116),(R u7 Z316 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5403,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2055,(R Z6076 u99 99),Z2055,Z2055⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6889,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,Z4610,Z486,Z486⟩,⟨Z1381,(R (R Z5550 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2256,(R (R Z6332 u80 80) u104 104),Z2256,Z2256⟩,⟨Z3417,(R Z7019 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4947,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1712,(R (R Z5731 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2472,Z6600,Z2472,Z2472⟩,⟨Z3649,Z7207,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3931,Z7509,(R u65 Z68 65)⟩,⟨(R u20 Z980 20),(R (R Z5276 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1908,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1908,Z1908⟩,⟨(R Z2821 u117 117),Z6806,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4392,(R Z7753 u99 99),(R u71 Z333 71)⟩,⟨Z1235,(R Z5427 u117 117),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6136,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3077 64),Z6920,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4649,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1417 u12 12) u32 32),(R Z5582 u117 117),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2282,(R Z6382 u104 104),Z2282,Z2282⟩,⟨Z3470,Z7055,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),Z5004,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,(R Z5757 u117 117),Z1750,Z1750⟩,⟨(R u121 Z2547 121),(R (R Z6646 u99 99) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3692,(R (R Z7276 u99 99) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4112,Z7554,(R Z190 u84 84)⟩,⟨Z1049,(R Z5307 u117 117),Z1049,Z1049⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨Z2878,Z6840,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4492,(R Z7806 u116 116),(R u1 Z398 1)⟩,⟨Z1302,Z5479,Z1302,Z1302⟩,⟨(R Z2187 u110 110),Z6204,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6947,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z606,Z4688,Z606,Z606⟩,⟨Z1485,Z5673,Z1485,Z1485⟩,⟨Z2339,(R Z6444 u116 116),Z2339,Z2339⟩,⟨Z3534,(R Z7081 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),Z5039,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5784 u117 117),Z1773,Z1773⟩,⟨(R Z2612 u116 116),Z6692,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3735,(R (R Z7305 u80 80) u116 116),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,Z7333,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z5046 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5794,Z1818,Z1818⟩,⟨Z2625,Z6708,Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4196,Z7568,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5312 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5990,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6846 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4512 u63 63) u127 127),(R Z7817 u116 116),(R u65 Z422 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5486,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2198,Z6224,Z2198,Z2198⟩,⟨Z3318,(R Z6954 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z621,(R (R Z4706 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1498 u94 94),(R (R Z5686 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2347,Z6464,Z2347,Z2347⟩,⟨Z3569,(R Z7130 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3803,(R (R Z7418 u80 80) u104 104),(R u65 Z24 65)⟩,⟨Z908,Z5208,Z908,Z908⟩,⟨Z1834,Z5820,Z1834,Z1834⟩,⟨(R u20 Z2670 20),(R Z6741 u99 99),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z292,(R (R Z4251 u63 63) u127 127),(R Z7614 u99 99),Z292⟩,⟨Z1121,Z5375,Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6036,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4572,(R (R Z7844 u104 104) u116 116),Z473⟩,⟨Z1361,Z5527,Z1361,Z1361⟩,⟨(R Z2240 u99 99),(R Z6288 u116 116),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3376,Z6993,Z3376,Z3376⟩⟩,⟨⟨Z652,(R (R Z4730 u63 63) u127 127),Z652,Z652⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2449,Z6560,Z2449,Z2449⟩,⟨Z3613,Z7176,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R (R Z7484 u80 80) u116 116),(R u1 Z40 1)⟩,⟨Z961,Z5253,Z961,Z961⟩,⟨Z1877,(R Z5847 u117 117),Z1877,Z1877⟩,⟨Z2735,(R (R Z6786 u80 80) u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4332,(R (R Z7671 u99 99) u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5410,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R Z6094 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4624,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1388,Z5559,Z1388,Z1388⟩,⟨Z2270,Z6350,Z2270,Z2270⟩,⟨Z3427,Z7024,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4964,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z5738,Z1729,Z1729⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z6618,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3661,Z7223,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z4064,Z7530,Z88⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z5284 u63 63) u127 127),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R Z1923 u117 117),Z5866,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2837,Z6812,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z339 7),Z4404,(R Z7764 u116 116),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R (R Z5453 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,(R Z6152 u104 104),Z2145,Z2145⟩,⟨(R Z3095 u58 58),Z6928,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u76 Z587 76),Z4661,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1427 96),Z5658,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u76 Z2287 76),(R Z6394 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3503,Z7062,Z3503,Z3503⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5011 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1756,Z5768,Z1756,Z1756⟩,⟨(R (R Z2581 u54 54) u58 58),Z6662,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3712,(R Z7288 u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7338 u104 104),(R u1 Z12 1)⟩,⟨Z859,(R Z5052 u117 117),Z859,Z859⟩,⟨Z1822,(R Z5798 u117 117),Z1822,Z1822⟩,⟨Z2637,Z6715,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4208,(R Z7590 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5323 u117 117),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z6002 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6856 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4540 u117 117),(R Z7822 u99 99),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),Z5494,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2209,(R Z6236 u80 80),Z2209,Z2209⟩,⟨Z3322,Z6961,Z3322,Z3322⟩⟩,⟨⟨Z628,(R Z4715 u117 117),Z628,Z628⟩,⟨(R Z1574 u32 32),Z5690,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2422 u63 63),(R Z6474 u104 104),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3581,(R Z7143 u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,(R Z7452 u80 80),(R u65 Z28 65)⟩,⟨(R Z912 u84 84),Z5217,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1838,(R (R Z5831 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u20 Z2675 20),Z6751,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z296,Z4279,(R Z7621 u116 116),Z296⟩,⟨(R u7 Z1143 7),Z5388,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2042,Z6046,Z2042,Z2042⟩,⟨(R u121 Z2961 121),(R Z6881 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4582,(R Z7849 u116 116),(R u76 Z479 76)⟩,⟨Z1369,Z5533,Z1369,Z1369⟩,⟨Z2244,(R Z6300 u80 80),Z2244,Z2244⟩,⟨Z3385,(R Z7004 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z663,Z4922,Z663,Z663⟩,⟨(R u1 Z1672 1),Z5712,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u127 127),Z6572,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3635,Z7187,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7493,(R u1 Z45 1)⟩,⟨(R Z968 u84 84),Z5265,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,(R (R Z5851 u63 63) u127 127),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z6793,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R Z7741 u99 99),(R u71 Z326 71)⟩,⟨(R u88 Z1212 88),Z5415,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u121 Z2112 121),Z6108,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),(R Z6899 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4636 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1392,(R (R Z5565 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2274,Z6362,Z2274,Z2274⟩,⟨Z3445,(R Z7028 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z4971,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,(R Z5748 u117 117),Z1739,Z1739⟩,⟨(R u57 Z2512 57),Z6628,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3674,(R Z7255 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,(R Z7541 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,Z5292,Z1027,Z1027⟩,⟨Z1931,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1931,Z1931⟩,⟨Z2858,Z6817,Z2858,Z2858⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4412,(R (R Z7780 u99 99) u116 116),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u121 Z1274 121),Z5470,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6172,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z6934 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4670 u63 63) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u76 Z1436 76),Z5665,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2310,Z6412,Z2310,Z2310⟩,⟨Z3519,(R Z7069 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z782 u32 32),Z5022,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1760,Z5772,Z1760,Z1760⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6676 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3719,(R Z7295 u80 80),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R Z7380 u99 99),(R u1 Z16 1)⟩,⟨(R u20 Z875 20),Z5193,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1826,Z5805,Z1826,Z1826⟩,⟨(R Z2661 u116 116),(R Z6724 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z267,Z4232,Z7594,Z267⟩,⟨(R u88 Z1103 88),Z5337,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u7 Z1990 7),Z6016,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R (R Z6864 u99 99) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,Z4548,(R (R Z7828 u99 99) u116 116),Z459⟩,⟨Z1341,(R Z5504 u117 117),Z1341,Z1341⟩,⟨Z2219,Z6256,Z2219,Z2219⟩,⟨Z3351,(R Z6969 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z635,(R (R (R Z4719 u63 63) u117 117) u127 127),Z635,Z635⟩,⟨(R Z1579 u63 63),(R Z5694 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2428,Z6484,Z2428,Z2428⟩,⟨Z3591,(R (R Z7156 u99 99) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R (R Z7466 u80 80) u116 116),(R u65 Z32 65)⟩,⟨(R Z916 u84 84),Z5226,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1859,(R (R Z5837 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u20 Z2679 20),(R Z6759 u104 104),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z305 7),Z4296,Z7627,(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5397,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,Z6064,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6886 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z483,Z4595,Z483,Z483⟩,⟨Z1376,Z5542,Z1376,Z1376⟩,⟨Z2250,(R Z6320 u80 80),Z2250,Z2250⟩,⟨Z3412,(R Z7014 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4936 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z5724 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2462 64),Z6588,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3644,(R Z7201 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7503,(R u65 Z65 65)⟩,⟨(R u20 Z974 20),Z5271,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1898,Z5855,Z1898,Z1898⟩,⟨(R u126 Z2815 126),(R Z6801 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4376,(R Z7750 u99 99),(R u71 Z330 71)⟩,⟨(R u88 Z1224 88),Z5420,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u121 Z2121 121),Z6120,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),(R Z6915 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,(R (R Z4646 u63 63) u127 127),Z545,Z545⟩,⟨Z1398,(R (R Z5576 u63 63) u127 127),Z1398,Z1398⟩,⟨(R u76 Z2278 76),(R Z6374 u99 99),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3456,(R Z7048 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),Z4995,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R (R Z5752 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2535 121),(R Z6640 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R Z7267 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z4104,Z7545,Z141⟩,⟨Z1044,Z5301,Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z5964,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6827 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4420 u63 63) u127 127),(R Z7800 u99 99),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5474,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u110 110),Z6188,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3197 126),(R Z6940 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4680 u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5669,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6432 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3530,(R (R Z7075 u80 80) u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),Z5034,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R (R Z5778 u63 63) u127 127),Z1764,Z1764⟩,⟨(R Z2608 u116 116),(R (R Z6684 u104 104) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3729,(R (R Z7300 u80 80) u99 99),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R Z7393 u116 116),(R u65 Z20 65)⟩,⟨Z895,Z5202,Z895,Z895⟩,⟨Z1830,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1830,Z1830⟩,⟨(R Z2665 u99 99),Z6732,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z271,Z4244,(R Z7605 u99 99),Z271⟩,⟨Z1112,Z5361,Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R Z6024 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z6869 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4555,(R Z7834 u104 104),(R u76 Z467 76)⟩,⟨Z1352,Z5522,Z1352,Z1352⟩,⟨(R Z2236 u99 99),Z6272,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3359,(R Z6975 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z647,Z4724,Z647,Z647⟩,⟨(R u96 Z1584 96),Z5700,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2434,(R Z6544 u99 99),Z2434,Z2434⟩,⟨Z3596,(R Z7166 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R (R Z7474 u80 80) u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z926 20),(R (R Z5234 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5842 u63 63) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2683,(R Z6777 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4310 u63 63) u127 127),Z7646,(R u7 Z317 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5405,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z3018,Z6891,Z3018,Z3018⟩⟩,⟨⟨Z491,Z4611,Z491,Z491⟩,⟨Z1384,Z5552,Z1384,Z1384⟩,⟨Z2259,(R Z6336 u80 80),Z2259,Z2259⟩,⟨Z3420,(R (R Z7020 u99 99) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4950,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1714,Z5732,Z1714,Z1714⟩,⟨(R u64 Z2473 64),(R Z6602 u99 99),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3651,Z7212,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3963,Z7523,(R u65 Z69 65)⟩,⟨(R u20 Z984 20),Z5278,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1919,Z5860,Z1919,Z1919⟩,⟨Z2825,Z6808,Z2825,Z2825⟩⟩,⟨⟨Z334,Z4393,(R Z7757 u116 116),Z334⟩,⟨(R u57 Z1239 57),Z5429,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6140,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3088 64),Z6922,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4651,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 Z1421 96),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u76 Z2283 76),(R Z6384 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3471,Z7056,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),Z5005,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,Z5759,Z1752,Z1752⟩,⟨(R u121 Z2548 121),(R (R Z6648 u99 99) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3696,(R Z7278 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z194,Z4114,(R (R Z7559 u104 104) u116 116),Z194⟩,⟨Z1054,(R Z5308 u117 117),Z1054,Z1054⟩,⟨Z1960,Z5976,Z1960,Z1960⟩,⟨Z2884,(R Z6841 u99 99),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z401 1),(R Z4499 u117 117),(R Z7808 u104 104),(R u1 Z401 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5480 u63 63) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2188 u110 110),(R Z6208 u99 99),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6949,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z609,(R (R Z4691 u63 63) u127 127),Z609,Z609⟩,⟨Z1487,Z5674,Z1487,Z1487⟩,⟨(R Z2342 u110 110),Z6448,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3563,Z7085,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),Z5040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1787,Z1787⟩,⟨Z2613,(R Z6696 u116 116),Z2613,Z2613⟩,⟨Z3737,(R Z7306 u80 80),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,Z7334,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5047 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R (R Z5795 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2632,(R Z6710 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4197,(R Z7576 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),Z5318,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1975 u110 110),Z5992,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2939 57),Z6847,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4524,(R (R Z7818 u99 99) u104 104),(R u65 Z424 65)⟩,⟨Z1316,(R (R Z5487 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2204,(R Z6228 u116 116),Z2204,Z2204⟩,⟨Z3319,Z6955,Z3319,Z3319⟩⟩,⟨⟨Z623,(R (R Z4707 u63 63) u127 127),Z623,Z623⟩,⟨Z1553,Z5687,Z1553,Z1553⟩,⟨Z2401,(R Z6466 u99 99),Z2401,Z2401⟩,⟨Z3570,(R Z7132 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3805,(R (R Z7421 u80 80) u116 116),(R u65 Z25 65)⟩,⟨Z909,Z5213,Z909,Z909⟩,⟨Z1835,(R (R Z5822 u63 63) u127 127),Z1835,Z1835⟩,⟨Z2672,(R Z6743 u104 104),Z2672,Z2672⟩⟩,⟨⟨Z293,(R (R Z4252 u63 63) u127 127),(R Z7615 u99 99),Z293⟩,⟨(R Z1127 u94 94),Z5376,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6038,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2958 121),(R Z6877 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z476,(R Z4575 u117 117),(R Z7845 u104 104),Z476⟩,⟨Z1363,Z5530,Z1363,Z1363⟩,⟨(R Z2241 u99 99),Z6292,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3380,Z6998,Z3380,Z3380⟩⟩,⟨⟨Z653,(R (R Z4731 u63 63) u127 127),Z653,Z653⟩,⟨Z1659,Z5705,Z1659,Z1659⟩,⟨(R Z2450 u127 127),(R Z6562 u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3620,Z7179,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R (R Z7488 u80 80) u116 116),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z5255,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,(R Z5848 u117 117),Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6788 u80 80) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4334,(R Z7676 u116 116),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z5411 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),Z6100,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),(R Z6896 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4628,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1389,Z5560,Z1389,Z1389⟩,⟨Z2271,Z6352,Z2271,Z2271⟩,⟨Z3430,(R Z7025 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4965 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,Z5741,Z1734,Z1734⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6620,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3663,(R Z7225 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,(R Z7537 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z996 20) u24 24),Z5289,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1924,(R (R Z5867 u63 63) u127 127),Z1924,Z1924⟩,⟨(R Z2850 u63 63),(R Z6813 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4405 u117 117),(R Z7766 u116 116),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),Z5459,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z6158,Z2151,Z2151⟩,⟨Z3107,Z6931,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z588 76),Z4663,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1430 76),Z5661,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2288 76),Z6400,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3505,Z7064,Z3505,Z3505⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5019,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1757,Z5769,Z1757,Z1757⟩,⟨(R (R Z2582 u54 54) u58 58),Z6664,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3713,(R Z7290 u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R Z7341 u116 116),(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z5053 u63 63) u117 117) u127 127),Z864,Z864⟩,⟨Z1823,Z5799,Z1823,Z1823⟩,⟨Z2652,(R Z6716 u80 80),Z2652,Z2652⟩⟩,⟨⟨Z247,Z4211,Z7591,Z247⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5324,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z6004 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6858 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4542,(R (R Z7823 u99 99) u104 104),(R u65 Z431 65)⟩,⟨(R Z1337 u94 94),(R (R Z5498 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2210,Z6240,Z2210,Z2210⟩,⟨Z3324,Z6963,Z3324,Z3324⟩⟩,⟨⟨Z629,(R Z4716 u117 117),Z629,Z629⟩,⟨(R (R Z1576 u32 32) u63 63),Z5691,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2423,(R Z6476 u104 104),Z2423,Z2423⟩,⟨Z3583,(R Z7145 u99 99),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R (R Z7459 u80 80) u116 116),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z5220,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1839,(R Z5833 u117 117),Z1839,Z1839⟩,⟨(R u20 Z2676 20),Z6754,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z297,Z4284,Z7622,Z297⟩,⟨(R u7 Z1145 7),(R (R Z5389 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨(R u121 Z2962 121),(R Z6883 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4586 u63 63) u127 127),(R Z7852 u116 116),(R u76 Z480 76)⟩,⟨Z1372,Z5539,Z1372,Z1372⟩,⟨Z2245,(R Z6304 u80 80),Z2245,Z2245⟩,⟨Z3386,(R Z7007 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4930,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6576 u99 99),Z2454,Z2454⟩,⟨Z3637,(R Z7193 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,Z7498,(R u65 Z62 65)⟩,⟨Z969,Z5266,Z969,Z969⟩,⟨Z1894,(R (R Z5852 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u126 Z2809 126),Z6796,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4364,(R Z7743 u104 104),(R u71 Z327 71)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5416 u63 63) u127 127),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u121 Z2115 121),(R Z6112 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6900,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4639,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1393,Z5570,Z1393,Z1393⟩,⟨(R u76 Z2275 76),Z6364,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3446,(R (R Z7029 u104 104) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),Z4976,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1740,Z1740⟩,⟨(R u57 Z2518 57),(R Z6632 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R Z7260 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,Z7542,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z5295,Z1032,Z1032⟩,⟨Z1937,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1937,Z1937⟩,⟨(R (R Z2872 u117 117) u127 127),Z6819,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4414,(R (R Z7789 u104 104) u116 116),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u121 Z1276 121),Z5471,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6176 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6936 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4671 u63 63) u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5666,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6416,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,(R Z7070 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5027,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1761,(R (R Z5773 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2596,(R Z6678 u104 104),Z2596,Z2596⟩,⟨Z3722,(R Z7297 u80 80),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R (R Z7381 u99 99) u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z877 20),Z5194,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1827,(R (R Z5806 u63 63) u127 127),Z1827,Z1827⟩,⟨(R (R Z2662 u99 99) u116 116),Z6725,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨Z268,Z4236,(R Z7595 u116 116),Z268⟩,⟨(R u88 Z1105 88),Z5338,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u7 Z1992 7),Z6018,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),(R Z6865 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4550 u63 63) u127 127),(R (R Z7830 u99 99) u116 116),(R Z461 u12 12)⟩,⟨Z1346,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1346,Z1346⟩,⟨Z2221,Z6260,Z2221,Z2221⟩,⟨Z3352,Z6970,Z3352,Z3352⟩⟩,⟨⟨Z641,(R (R (R Z4720 u63 63) u117 117) u127 127),Z641,Z641⟩,⟨(R u96 Z1580 96),Z5695,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2429,(R Z6488 u116 116),Z2429,Z2429⟩,⟨Z3593,(R Z7158 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R (R (R Z7469 u80 80) u99 99) u104 104),(R u65 Z33 65)⟩,⟨Z917,Z5229,Z917,Z917⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5838,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2680,(R Z6762 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),Z4304,(R Z7628 u116 116),(R u7 Z306 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5401,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2053,Z6068,Z2053,Z2053⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6887,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,Z4602,Z484,Z484⟩,⟨Z1378,Z5548,Z1378,Z1378⟩,⟨Z2253,(R (R Z6324 u80 80) u99 99),Z2253,Z2253⟩,⟨Z3413,(R Z7016 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z683,Z4941,Z683,Z683⟩,⟨(R u65 Z1704 65),Z5725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z6592,Z2463,Z2463⟩,⟨Z3645,Z7203,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7506,(R u65 Z66 65)⟩,⟨(R u20 Z978 20),Z5274,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1899,(R Z5857 u117 117),Z1899,Z1899⟩,⟨(R u126 Z2816 126),Z6803,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4383,(R Z7751 u99 99),(R u71 Z331 71)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5425,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u121 Z2123 121),Z6124,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),Z6918,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4647 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u20 Z1403 20),(R Z5577 u117 117),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2279,(R Z6376 u99 99),Z2279,Z2279⟩,⟨Z3458,(R Z7053 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),Z5000,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z5754,Z1746,Z1746⟩,⟨(R u121 Z2541 121),(R Z6642 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R (R Z7273 u99 99) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4108 u117 117),(R (R Z7547 u99 99) u104 104),(R Z163 u12 12)⟩,⟨Z1046,(R (R Z5302 u63 63) u127 127),Z1046,Z1046⟩,⟨(R (R Z1950 u46 46) u54 54),Z5968,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2876 u127 127),Z6828,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z395 1),Z4472,(R (R Z7801 u99 99) u116 116),(R u1 Z395 1)⟩,⟨Z1282,Z5475,Z1282,Z1282⟩,⟨(R Z2185 u110 110),Z6196,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3204 126),(R Z6942 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,Z4683,Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),Z5670,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2334,Z6436,Z2334,Z2334⟩,⟨Z3531,(R Z7076 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5035 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,Z5780,Z1767,Z1767⟩,⟨(R Z2610 u116 116),(R Z6688 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3732,(R Z7301 u80 80),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R Z7399 u80 80),(R u65 Z21 65)⟩,⟨Z897,Z5203,Z897,Z897⟩,⟨Z1831,(R (R Z5815 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2667,(R Z6733 u80 80),Z2667,Z2667⟩⟩,⟨⟨Z288,Z4246,(R Z7607 u104 104),Z288⟩,⟨(R u88 Z1114 88),(R (R Z5362 u63 63) u127 127),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u7 Z1997 7),Z6028,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z6872 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4560,(R (R Z7835 u104 104) u116 116),(R u76 Z469 76)⟩,⟨Z1355,Z5523,Z1355,Z1355⟩,⟨(R Z2237 u99 99),(R Z6276 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨Z649,(R (R Z4726 u63 63) u127 127),Z649,Z649⟩,⟨(R u96 Z1585 96),(R (R Z5701 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2438,Z6548,Z2438,Z2438⟩,⟨Z3609,Z7167,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3841,(R (R Z7477 u80 80) u116 116),(R u1 Z37 1)⟩,⟨Z928,Z5248,Z928,Z928⟩,⟨Z1871,(R Z5843 u117 117),Z1871,Z1871⟩,⟨(R u20 Z2684 20),(R Z6780 u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4311 u63 63) u127 127),Z7649,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R Z6084 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,Z4614,Z493,Z493⟩,⟨Z1385,Z5556,Z1385,Z1385⟩,⟨(R Z2264 u12 12),(R Z6340 u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3422,(R Z7021 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4951 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1723,Z5735,Z1723,Z1723⟩,⟨(R u64 Z2474 64),(R Z6604 u99 99),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3654,(R Z7213 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3967,Z7525,(R u65 Z70 65)⟩,⟨(R u20 Z985 20),Z5279,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1920 u117 117),(R (R Z5861 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2826,Z6809,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),Z4396,(R Z7759 u104 104),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5430 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,(R Z6142 u99 99),Z2131,Z2131⟩,⟨(R u64 Z3089 64),Z6924,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4654,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1423 76),(R (R Z5585 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2284 76),Z6386,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3472,Z7058,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),Z5007,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,(R (R Z5760 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2560,(R Z6652 u99 99),Z2560,Z2560⟩,⟨Z3707,Z7280,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,Z7561,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1060,Z1060⟩,⟨Z1969,Z5980,Z1969,Z1969⟩,⟨(R u64 Z2886 64),(R Z6843 u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4500 u117 117),(R (R Z7810 u104 104) u116 116),(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5483,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6951,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z615,(R (R Z4692 u63 63) u127 127),Z615,Z615⟩,⟨(R Z1495 u94 94),(R Z5676 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2344 u110 110),Z6456,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3564,Z7087,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5041 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R (R Z5787 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2619,Z6700,Z2619,Z2619⟩,⟨Z3738,Z7320,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41549 ok41549)
