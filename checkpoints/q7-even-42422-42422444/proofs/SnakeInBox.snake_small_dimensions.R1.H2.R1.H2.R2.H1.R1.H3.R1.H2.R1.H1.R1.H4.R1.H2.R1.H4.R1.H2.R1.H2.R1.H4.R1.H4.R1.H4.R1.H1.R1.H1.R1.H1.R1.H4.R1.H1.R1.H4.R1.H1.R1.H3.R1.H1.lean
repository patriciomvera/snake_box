import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s34376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117656804573224) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 116553870213172) (lf 2886000675) (lf 2886000675)) (node (lf 129207314784459) (lf 666609715362562060) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735783) (lf 1071957878195994672) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112160656195725) (lf 963853888912883736) (lf 112160656195725) (lf 112160656195725)) (node (lf 1053937981860438178) (lf 13422362688) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14430134467) (lf 720657308937617428) (lf 14430134467) (lf 14430134467)) (lf 2023655)) (node (node (lf 83417800140907063963435012) (lf 1116978477548437532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 136353669906516) (lf 3959857203) (lf 3959857203)) (node (lf 140202699612319) (lf 999900282413105174) (lf 140202699612319) (lf 140202699612319)) (lf 3277083)) (node (node (lf 102815008776339) (lf 16643981352) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325103) (lf 675614715594063880) (lf 12819325103) (lf 12819325103)) (node (lf 66527500754985) (lf 999887084515278880) (lf 66527500754985) (lf 66527500754985)) (lf 3391835))) (node (node (node (lf 1335443) (lf 109960223064128) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 1144026463994478644) (lf 55528894308389) (lf 55528894308389)) (node (lf 114362968260748) (lf 7674539165976971395084) (lf 114362968260748) (lf 114362968260748)) (node (lf 9372022478413690945710) (lf 999903583229689918) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302663) (lf 131951596797976) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 1035945568885194816) (lf 96768634470564) (lf 96768634470564)) (node (lf 65427317907527) (lf 101165002440724) (lf 65427317907527) (lf 65427317907527)) (lf 17114587327)) (node (node (lf 10256777031044682629126) (lf 900814488306286632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577405095) (lf 136354072559706) (lf 16577405095) (lf 16577405095)) (node (lf 15369789603) (lf 8560289131788860375062) (lf 15369789603) (lf 15369789603)) (lf 3424553)) (node (node (lf 88521223397525) (lf 900814488306352172) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 8560009900915381501960) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 7674638258362913259556) (lf 128108608659657) (lf 128108608659657)) (lf 3359079))) (node (node (node (lf 1237127) (lf 1144031961552699403) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 16643981364) (lf 11745419427) (lf 11745419427)) (node (lf 16040714443) (lf 1044936278015803404) (lf 16040714443) (lf 16040714443)) (node (lf 16175145169) (lf 936853181466984510) (lf 16175145169) (lf 16175145169))) (node (node (lf 5436088337) (lf 774704901304713244) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1080989262411497536) (lf 11879702695) (lf 11879702695)) (node (lf 8120885273) (lf 6493947550754970746902) (lf 8120885273) (lf 8120885273)) (lf 3482023)) (node (node (lf 1677910025) (lf 139646432870440) (lf 1677910025) (lf 1677910025)) (node (lf 16644513944) (lf 8855473108646722584676) (lf 16644513944) (lf 16644513944)) (node (lf 127558718603428) (lf 101165405093914) (lf 127558718603428) (lf 127558718603428)) (lf 3506485)) (node (node (lf 6375596059) (lf 1026915279751872556) (lf 6375596059) (lf 6375596059)) (node (lf 125358554317000) (lf 792708305905909768) (lf 125358554317000) (lf 125358554317000)) (node (lf 58830516477995) (lf 792724798580326438) (lf 58830516477995) (lf 58830516477995)) (lf 3441009))) (node (node (node (lf 109961364447366) (lf 1080947480969150488) (lf 109961364447366) (lf 109961364447366)) (node (lf 10920940892388331929636) (lf 1026922976333267002) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 132505178579089) (lf 6493929535256949604372) (lf 132505178579089) (lf 132505178579089)) (node (lf 135255098540210) (lf 8560289160376162697290) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1812127763) (lf 1144000075715215388) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 8855464086054305038408) (lf 62125695672361) (lf 62125695672361)) (node (lf 120410684874907) (lf 738672806958759958) (lf 120410684874907) (lf 120410684874907)) (lf 3260687)) (node (node (lf 720660063086346376) (lf 136347495432232) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 483357) (lf 630578719320277000) (lf 483357) (lf 483357)) (node (lf 135805726941351) (lf 828759099197227040) (lf 135805726941351) (lf 135805726941351)) (lf 3391821)) (node (node (lf 35736342749213) (lf 9371972904725949218860) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729796874249) (lf 1044909887320539144) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856929895) (lf 792726997603581994) (lf 62129856929895) (lf 62129856929895)) (lf 3383707)))) (node (node (node (node (lf 548869) (lf 954857688062918700) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 126450682822708) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300482) (lf 8559955859918876213260) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140203907735727) (lf 999895880608301104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647185) (lf 1116976278525181976) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 13690830912) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 7674584206371291693076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130793)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 125358687682646) (lf 1466515) (lf 1466515)) (node (lf 1004422578034032798) (lf 7453340372176197894166) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211553)) (node (node (lf 837756402579759250) (lf 1144039658134208552) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325167) (lf 8781325793804024987656) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227497) (lf 8560199065293870940192) (lf 62129454227497) (lf 62129454227497)) (lf 3211615))) (node (node (node (lf 872488965) (lf 524299) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 14362001460) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 720652910891106316) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 127555697705030) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695903) (lf 8855464059666025971736) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 14630469696) (lf 1433647) (lf 1433647)) (node (lf 135804653068439) (lf 8560145015501272629268) (lf 135804653068439) (lf 135804653068439)) (lf 1148553160883421374)) (node (node (lf 118208171548823) (lf 1080958476085461032) (lf 118208171548823) (lf 118208171548823)) (node (lf 12013854871) (lf 136354743648356) (lf 12013854871) (lf 12013854871)) (node (lf 15772442819) (lf 828750302701420570) (lf 15772442819) (lf 15772442819)) (lf 3195179)) (node (node (lf 720662262378037388) (lf 1026915279751774252) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369576643) (lf 738665110377365512) (lf 15369576643) (lf 15369576643)) (node (lf 136905372803301) (lf 909828290805055524) (lf 136905372803301) (lf 136905372803301)) (lf 3309929))) (node (node (node (lf 22541666230281) (lf 16644104312) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 1117018059967332404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434573) (lf 999876089399001100) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367650955440) (lf 999910174259494982) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879456909) (lf 837755296490618908) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1080990361923141696) (lf 12819226795) (lf 12819226795)) (node (lf 8120770585) (lf 8559982887014198624278) (lf 8120770585) (lf 8120770585)) (lf 3260681)) (node (node (lf 2214797321) (lf 981886979388424232) (lf 2214797321) (lf 2214797321)) (node (lf 105015911276715) (lf 9371999957110039068772) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731273252903) (lf 936833390257684506) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 10805829787) (lf 1116987273641459756) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821732469624815622) (lf 855785093397463048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630361895557480490) (lf 855785095410728998) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391859))) (node (node (node (lf 352267) (lf 837753097467363352) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1116994970222854202) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8855378520966094717072) (lf 7674521155976508391444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147479) (lf 8781695128555888640080) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 8855274910680699322396) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 9372062992111659581512) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120410617757850) (lf 8191102048734865047574) (lf 120410617757850) (lf 120410617757850)) (lf 3195157)) (node (node (lf 828750302635262088) (lf 1053952271081603112) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 434221) (lf 6124985639985762959368) (lf 434221) (lf 434221)) (node (lf 1108013067185963174) (lf 8560081971703559094304) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3260753)) (node (node (lf 10625612834976808796176) (lf 102258876825652) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15638012041) (lf 8560226073697495678984) (lf 15638012041) (lf 15638012041)) (node (lf 62129856897071) (lf 1044936280029069354) (lf 62129856897071) (lf 62129856897071)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 117656804573236) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 139646432968756) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173398212802) (lf 828744804203675660) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140203773485263) (lf 8560199074089963962416) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 385055) (lf 9150539907251877609496) (lf 385055) (lf 385055)) (node (lf 3020251149) (lf 14227767360) (lf 3020251149) (lf 3020251149)) (node (lf 14295908500) (lf 7674593213570546450452) (lf 14295908500) (lf 14295908500)) (lf 2089087)) (node (node (lf 116558434312338) (lf 9150548916650155622428) (lf 116558434312338) (lf 116558434312338)) (node (lf 3557072917) (lf 136353804124246) (lf 3557072917) (lf 3557072917)) (node (lf 9371950412022486253726) (lf 936831191234428950) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195173)) (node (node (lf 18143888236565) (lf 1144040757645852712) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362477601) (lf 7674539163777948139528) (lf 4362477601) (lf 4362477601)) (node (lf 66528037642313) (lf 6494001601647080685604) (lf 66528037642313) (lf 66528037642313)) (lf 3342687))) (node (node (node (lf 2483134469) (lf 13422878792) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642914) (lf 1144031961552699444) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 828753600296828940) (lf 7449731147) (lf 7449731147)) (node (lf 13577312605488242360368) (lf 1044946176573243466) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1140957193) (lf 9150666008041444212760) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1144034160575987776) (lf 7449485359) (lf 7449485359)) (node (lf 135254360342678) (lf 1044916484390305812) (lf 135254360342678) (lf 135254360342678)) (lf 17047683312)) (node (node (lf 14429708439) (lf 109955995041832) (lf 14429708439) (lf 14429708439)) (node (lf 16577257623) (lf 136354877866086) (lf 16577257623) (lf 16577257623)) (node (lf 195720049893474) (lf 8191075029336124031002) (lf 195720049893474) (lf 195720049893474)) (lf 3178801)) (node (node (lf 87971467526284) (lf 1116987273641361452) (lf 87971467526284) (lf 87971467526284)) (node (lf 14295867593) (lf 6494001586253917896712) (lf 14295867593) (lf 14295867593)) (node (lf 9150666052579048063176) (lf 1071957877390688292) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457387))) (node (node (node (lf 79791760533807327459983364) (lf 85772107743256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 1144040757645852724) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901283135817486237712) (lf 8560199054298754662412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 1044949469739221062) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 954848888547082268) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 1144046255204073536) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 7010483406417541988374) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 88520954929289) (lf 109955995140136) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155454634) (lf 9150666050922397696102) (lf 104466155454634) (lf 104466155454634)) (node (lf 61029808136231) (lf 738678304516898848) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)) (node (node (lf 10671579287) (lf 117659287601196) (lf 10671579287) (lf 10671579287)) (node (lf 5436416071) (lf 999900281473581064) (lf 5436416071) (lf 5436416071)) (node (lf 131407411765419) (lf 999900283486847014) (lf 131407411765419) (lf 131407411765419)) (lf 3408249))) (node (node (node (lf 81000833945388945089052676) (lf 10200973336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 9371900854828492554298) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 828747003763834900) (lf 1728595) (lf 1728595)) (lf 17114800375)) (node (node (lf 12013756563) (lf 918820090991345692) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 139651667968076) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913288357382577635406) (lf 792716002487304214) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3211543)) (node (node (lf 85232590831888008332066826) (lf 1117004865827602472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 7674512142180183867400) (lf 35738356244527) (lf 35738356244527)) (node (lf 62129454243941) (lf 936849888300892192) (lf 62129454243941) (lf 62129454243941)) (lf 3391829)) (node (node (lf 725166411895472272) (lf 963872580610506804) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 58829979623499) (lf 5682263784414951669772) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291503) (lf 8560226092389193351210) (lf 69826438291503) (lf 69826438291503)) (lf 83565568262155)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900822189115768890) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1080973869248479284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027432139) (lf 8559964867118130970636) (lf 14027432139) (lf 14027432139)) (node (lf 9372026984762366017710) (lf 8560289146082511536176) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187975) (lf 119856968712216) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1117009263874179136) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376054807) (lf 7674638249566820237332) (lf 6376054807) (lf 6376054807)) (lf 1720444884563509310)) (node (node (lf 10256524826167014998022) (lf 9372026939125384740892) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308711) (lf 8855491115348650704982) (lf 12819308711) (lf 12819308711)) (node (lf 6913024035) (lf 8560199059796312801302) (lf 6913024035) (lf 6913024035)) (lf 3260711)) (node (node (lf 18143888187405) (lf 1117024657037197352) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 720650711867850760) (lf 6644359235) (lf 6644359235)) (node (lf 108807751488355205487820872) (lf 8560036937906308562980) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424613))) (node (node (node (lf 188423) (lf 1080980467862077524) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 15301640244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 8560081960708442816524) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074417) (lf 1071971072872398928) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731785) (lf 963856087935942684) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 16107044928) (lf 4228243495) (lf 4228243495)) (node (lf 8120885333) (lf 8560226080294565445652) (lf 8120885333) (lf 8120885333)) (lf 3227907)) (node (node (lf 13745439023113) (lf 125351036878888) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986675349635222) (lf 136355548954736) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 195720049893412) (lf 8560054946807259938842) (lf 195720049893412) (lf 195720049893412)) (lf 3309873)) (node (node (lf 4228128799) (lf 900814488306450476) (lf 4228128799) (lf 4228128799)) (node (lf 116561924391106) (lf 8191102041038283653128) (lf 116561924391106) (lf 116561924391106)) (node (lf 1117024664621465800) (lf 8560226089090658467876) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309935))) (node (node (node (lf 110511187435657) (lf 837753097467265048) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128485) (lf 918836583665762362) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595533) (lf 5682272796012252938260) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023603) (lf 1071984262045827142) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252833928) (lf 1035913683047710748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622125) (lf 128656283091016) (lf 35737416622125) (lf 35737416622125)) (node (lf 1558295504352788506) (lf 8191075027137100775446) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326221)) (node (node (lf 101715631349909) (lf 125351036977192) (lf 101715631349909) (lf 101715631349909)) (node (lf 855786745484361882) (lf 9372026982006338224234) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135805726957799) (lf 747685503771656224) (lf 135805726957799) (lf 135805726957799)) (lf 3162443)) (node (node (lf 14966579351) (lf 131952938975276) (lf 14966579351) (lf 14966579351)) (node (lf 4899528713) (lf 8560145008904202862600) (lf 4899528713) (lf 4899528713)) (node (lf 130857655943338) (lf 999890383050162214) (lf 130857655943338) (lf 130857655943338)) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 837753097870065688) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 8855464078357723643962) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698586323) (lf 8559982885914686996500) (lf 14698586323) (lf 14698586323)) (lf 17114783975)) (node (node (lf 29139004497941) (lf 1026906483658850332) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 125358553464916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 105785658223678075989245982) (lf 8560081966206000955414) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326231)) (node (node (lf 120407194837147) (lf 1117012562409111592) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705567) (lf 6051207670890045292552) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642343) (lf 855771894828744736) (lf 66528037642343) (lf 66528037642343)) (lf 3227993)) (node (node (lf 88521156264080) (lf 1116994970222805044) (lf 88521156264080) (lf 88521156264080)) (node (lf 120410416455883) (lf 6272559594774731063308) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090855) (lf 909828291610361904) (lf 132507192090855) (lf 132507192090855)) (lf 10201653272))))) (node (node (node (node (node (lf 90117) (lf 1105960) (lf 90117) (lf 90117)) (node (lf 3422871587) (lf 117653516058676) (lf 3422871587) (lf 3422871587)) (node (lf 120410416439491) (lf 7453151215494289850380) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192058063) (lf 855780690921766960) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112161729937549) (lf 10201071640) (lf 112161729937549) (lf 112161729937549)) (node (lf 1053944579064430763) (lf 1026930672914726976) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14430134419) (lf 7453205263087864905748) (lf 14430134419) (lf 14430134419)) (lf 2023639)) (node (node (lf 83418980732527781374738436) (lf 1144000075715313692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187619) (lf 139652204838996) (lf 3557187619) (lf 3557187619)) (node (lf 140202699579599) (lf 1044936278686892054) (lf 140202699579599) (lf 140202699579599)) (lf 3293467)) (node (node (lf 120407194820755) (lf 1035953265466703912) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 7674521149379438624776) (lf 12819325087) (lf 12819325087)) (node (lf 57731273269289) (lf 1044923081460072480) (lf 57731273269289) (lf 57731273269289)) (lf 3473755))) (node (node (node (lf 1597587) (lf 116557292929088) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 14227767348) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 6493974566855176880140) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 111063023042630) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 136349643374616) (lf 1433735) (lf 1433735)) (node (lf 96768634470540) (lf 1053959967663112256) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232641372183) (lf 936849887495585812) (lf 52232641372183) (lf 52232641372183)) (lf 140204310388959)) (node (node (lf 10268893331) (lf 963864884028997672) (lf 10268893331) (lf 10268893331)) (node (lf 16577405079) (lf 9372026973210245202010) (lf 16577405079) (lf 16577405079)) (node (lf 15772475619) (lf 8781650060673777647638) (lf 15772475619) (lf 15772475619)) (lf 3457321)) (node (node (lf 88521223397517) (lf 954857684640104492) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 6125057697579801018376) (lf 15235375299) (lf 15235375299)) (node (lf 136905372803303) (lf 8560081973902582349860) (lf 136905372803303) (lf 136905372803303)) (lf 3408231))) (node (node (node (lf 1368199) (lf 15301927012) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 17046683700) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040845519) (lf 7674701295563557027852) (lf 16040845519) (lf 16040845519)) (node (lf 16175145137) (lf 1044939574134489150) (lf 16175145137) (lf 16175145137))) (node (node (lf 5436219409) (lf 6862963500321660567580) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1117018059967332416) (lf 12819243183) (lf 12819243183)) (node (lf 8120868937) (lf 828747003898052630) (lf 8120868937) (lf 8120868937)) (lf 3178761)) (node (node (lf 18143619751945) (lf 102258876825640) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 9150621013826612281444) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 936849887898239002) (lf 1892455) (lf 1892455)) (lf 3162431)) (node (node (lf 4228112407) (lf 1035922479140831276) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 7674638242969750470664) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 7674638259462424887334) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457393))) (node (node (node (lf 900803498022609030) (lf 774702703086764056) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10920940892388331913224) (lf 1035930175722225722) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 132505178546321) (lf 828744804740546580) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023543) (lf 8781650089261079969866) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 837755296893321244) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 9150611991234194735176) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060489244874) (lf 7674584207470803320854) (lf 122060489244874) (lf 122060489244874)) (lf 3293455)) (node (node (lf 828750302635278484) (lf 139646432968744) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 532533) (lf 8559919828922833928200) (lf 532533) (lf 532533)) (node (lf 1108016365787996386) (lf 792721500045443104) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3178833)) (node (node (lf 35736342732825) (lf 8855473077860397006892) (lf 35736342732825) (lf 35736342732825)) (node (lf 7047028745) (lf 7674755336560062316552) (lf 7047028745) (lf 7047028745)) (node (lf 69826572574827) (lf 101166478835754) (lf 69826572574827) (lf 69826572574827)) (lf 3408255)))) (node (node (node (node (lf 155655) (lf 102263641554996) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 128649974513716) (lf 12013838499) (lf 12013838499)) (node (lf 1053955576194228418) (lf 8781316788803793485836) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 140203773485287) (lf 1044931877553094704) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 253963) (lf 109961363914776) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 1053954470104891456) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 6494001592850987663380) (lf 1744981) (lf 1744981)) (lf 16712130745)) (node (node (lf 117108525703317) (lf 8855392004271011168284) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (node (lf 1144036915530088606) (lf 7674701301061115166742) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3244321)) (node (node (lf 981871590655615122) (lf 1053968763756265512) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1144019321196232862) (lf 5903651732698609958920) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738633) (lf 8560226086891635212320) (lf 66527500738633) (lf 66527500738633)) (lf 3244383))) (node (node (node (lf 1409359877) (lf 126450682822667) (lf 1409359877) (lf 1409359877)) (node (lf 11544076450) (lf 1026938369496236084) (lf 11544076450) (lf 11544076450)) (node (lf 7449747535) (lf 7674566187574735667212) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 130854232637510) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695919) (lf 9371972893730832941080) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 1026940568519524416) (lf 3288719403) (lf 3288719403)) (node (lf 135254830145746) (lf 909808493555925012) (lf 135254830145746) (lf 135254830145746)) (lf 2089209)) (node (node (lf 14429659287) (lf 1144008871808172072) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 139653278580836) (lf 12819161239) (lf 12819161239)) (node (lf 15772442787) (lf 7010483408616565243930) (lf 15772442787) (lf 15772442787)) (lf 3244331)) (node (node (lf 87971467575444) (lf 1035922479140732972) (lf 87971467575444) (lf 87971467575444)) (node (lf 14295867587) (lf 7674584199774221926408) (lf 14295867587) (lf 14295867587)) (node (lf 132506789388489) (lf 936849888569327652) (lf 132506789388489) (lf 132506789388489)) (lf 3359083))) (node (node (node (lf 40134926016521) (lf 1080992560946429959) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 1144039658134208564) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843418185) (lf 1044912086343794700) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 1044946171204288582) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 85766202359836) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 1117019159478976576) (lf 16040452267) (lf 16040452267)) (node (lf 1549285556453179416) (lf 6051252714582900473878) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3293449)) (node (node (lf 88520954929301) (lf 12482723880) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276699) (lf 9150666049822886068324) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029808365639) (lf 1044919782925189146) (lf 61029808365639) (lf 61029808365639)) (lf 3547567)) (node (node (lf 10805829783) (lf 1144008871808335916) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 101164197134344) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164155175485482) (lf 101166210400294) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3424627))) (node (node (node (lf 614411) (lf 83567179104280) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 116560715481146) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1080978823360118928) (lf 8191029990041315360788) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800679) (lf 8781695136252470034526) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 117661435084876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 999919527894007962) (lf 7674611229068567592982) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227925)) (node (node (lf 1269787) (lf 1080973869248479272) (lf 1269787) (lf 1269787)) (node (lf 434205) (lf 6493920521460625080328) (lf 434205) (lf 434205)) (node (lf 1108016365787996326) (lf 8781442900588476366880) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3293521)) (node (node (lf 10625612834976808763408) (lf 900822184887795764) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 128107132035209) (lf 8560289124092278980616) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574767) (lf 936842186350706730) (lf 69826572574767) (lf 69826572574767)) (lf 9060024331)))) (node (node (node (node (lf 286739) (lf 1105972) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 963880277192015924) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 7010438364923710062604) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 8191291214212866113584) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 647199) (lf 117657945423896) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 1026937269984591936) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 8560036929110215540756) (lf 1761367) (lf 1761367)) (lf 69826438225983)) (node (node (lf 116558702747794) (lf 125354795368476) (lf 116558702747794) (lf 116558702747794)) (node (lf 1387137825643986964) (lf 139652339056726) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6913040483) (lf 999881586957139990) (lf 6913040483) (lf 6913040483)) (lf 3162407)) (node (node (lf 18143888236557) (lf 1080992560946429992) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 8559982879317617229832) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 828753601907441700) (lf 66528037642281) (lf 66528037642281)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 13422362635) (lf 2483200005) (lf 2483200005)) (node (lf 15302230181) (lf 14630469684) (lf 15302230181) (lf 15302230181)) (node (lf 6375989319) (lf 747674508655378444) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792259289136) (lf 1071967774337515594) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214731789) (lf 9372062965723380514840) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 15301640256) (lf 3154468903) (lf 3154468903)) (node (lf 135254830145686) (lf 1071938082557181972) (lf 135254830145686) (lf 135254830145686)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 116553870114856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855785096216887446) (lf 139653412798566) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1603338648727339044) (lf 8560009910810986151962) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211569)) (node (node (lf 1302559) (lf 1144008871808237612) (lf 1302559) (lf 1302559)) (node (lf 15369609417) (lf 828753600028393480) (lf 15369609417) (lf 15369609417)) (node (lf 1117024664621465828) (lf 855774093852000292) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506539))) (node (node (node (lf 79791760605864921497911300) (lf 8855139800492854706200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 1117024657037197364) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396716465226540220432) (lf 8560226075896518934540) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1666396739890462770) (lf 1071971067906097222) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 963856087936040988) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 116561655005256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909840411) (lf 720658408449245206) (lf 52232909840411) (lf 52232909840411)) (lf 3244301)) (node (node (lf 101715631349911) (lf 117653516058664) (lf 101715631349911) (lf 101715631349911)) (node (lf 104466155454618) (lf 9372026979807314968678) (lf 104466155454618) (lf 104466155454618)) (node (lf 108203214782563847118798886) (lf 8560027928508030550048) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743)) (node (node (lf 12819095707) (lf 8855401020266358947884) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 1044936277747367944) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 1044936279760633894) (lf 129207851638955) (lf 129207851638955)) (lf 3424633))) (node (node (node (lf 81000834017446539126980612) (lf 1080947480969248792) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 117660227125306) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 7010456383720266088468) (lf 6107603027) (lf 6107603027)) (lf 16712130791)) (node (node (lf 14161240211) (lf 954848888547180572) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 117661971955796) (lf 97318457409680) (lf 97318457409680)) (node (lf 12913148743045081579550) (lf 7453277321781414592534) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227927)) (node (node (lf 85232590957989897410068490) (lf 14227767336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244511) (lf 8559955857719852957704) (lf 35738356244511) (lf 35738356244511)) (node (lf 66527500755045) (lf 999900283084193824) (lf 66527500755045) (lf 66527500755045)) (lf 3424597)) (node (node (lf 88521290514584) (lf 12482723892) (lf 88521290514584) (lf 88521290514584)) (node (lf 99739700883462732043010058) (lf 5903624713299868942348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 8560289142783976652842) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 83571943931928)))) (node (node (node (node (lf 1204359) (lf 12483354682) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1144024264971190324) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 828747003226963980) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855513644349823500462) (lf 8781650074967428808752) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302673) (lf 125354526933016) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 1144030862041055296) (lf 95119232770189) (lf 95119232770189)) (node (lf 7986667591) (lf 8191147083631627206676) (lf 7986667591) (lf 7986667591)) (lf 17114783983)) (node (node (lf 84023517438318590189256710) (lf 94561490010152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308695) (lf 9150639020528540401750) (lf 12819308695) (lf 12819308695)) (node (lf 15504023779) (lf 8191291199919214952470) (lf 15504023779) (lf 15504023779)) (lf 3309863)) (node (node (lf 2214830101) (lf 1144046255204073512) (lf 2214830101) (lf 2214830101)) (node (lf 1663171) (lf 7453205256490795139080) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 765702101304426532) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457381))) (node (node (node (lf 319495) (lf 1080980466318344203) (lf 319495) (lf 319495)) (node (lf 10847144904496058220550) (lf 15435874356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14966989007) (lf 101164465569804) (lf 14966989007) (lf 14966989007)) (node (lf 16175194321) (lf 1044957171689521246) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473609) (lf 10469310492) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 16643981376) (lf 7449468967) (lf 7449468967)) (node (lf 5839167513) (lf 8781587009179482718228) (lf 5839167513) (lf 5839167513)) (lf 3252619)) (node (node (lf 1677910037) (lf 126450682724392) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287171734) (lf 139654083887216) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15638241507) (lf 828759098794573850) (lf 15638241507) (lf 15638241507)) (lf 3326257)) (node (node (lf 6375612447) (lf 954857684640202796) (lf 6375612447) (lf 6375612447)) (node (lf 125358017413314) (lf 8560036922513145774088) (lf 125358017413314) (lf 125358017413314)) (node (lf 1117024664621449416) (lf 8560289139485441769508) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3342703))) (node (node (node (lf 83572548509830) (lf 83567179005976) (lf 83572548509830) (lf 83572548509830)) (node (lf 57727112224777) (lf 954865381221597242) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178595529) (lf 5903633724897170210836) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859795) (lf 8191291228506517274698) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1053928081825628188) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 136352864600136) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610245066955) (lf 8560009908611962896406) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 101715094446217) (lf 126450682822696) (lf 101715094446217) (lf 101715094446217)) (node (lf 532539) (lf 5460866824533992112136) (lf 532539) (lf 532539)) (node (lf 131407277777063) (lf 8560036935707285307424) (lf 131407277777063) (lf 131407277777063)) (lf 3195211)) (node (node (lf 14966841503) (lf 136350985551916) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 909801896486158344) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207784521898) (lf 1044926379994955814) (lf 129207784521898) (lf 129207784521898)) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 102264782405656) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 8855473085556978401338) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 6493974571253223391252) (lf 14295916739) (lf 14295916739)) (lf 17114783959)) (node (node (lf 46731190542357) (lf 1035913683047809052) (lf 46731190542357) (lf 46731190542357)) (node (lf 131953275027600) (lf 126458065109076) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245099727) (lf 8781442895090918227990) (lf 122610245099727) (lf 122610245099727)) (lf 3162395)) (node (node (lf 102814874558611) (lf 15301640232) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935505438) (lf 6124994647185017716744) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 62129454243913) (lf 7674701306558673305632) (lf 62129454243913) (lf 62129454243913)) (lf 3277145)) (node (node (lf 1335331) (lf 1144016568389681204) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 6493920523659648335884) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735787) (lf 936849889374634032) (lf 140203907735787) (lf 140203907735787)) (lf 10470088732))))) (node (node (node (node (node (lf 155653) (lf 126452897726504) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 524340) (lf 6644097059) (lf 6644097059)) (node (lf 129207314800843) (lf 7674512144379207122956) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192058031) (lf 7674701315354766327856) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 1026904284635594776) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 1080973869248479296) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14698569923) (lf 7674566191972782178324) (lf 14698569923) (lf 14698569923)) (lf 2039929)) (node (node (lf 86321931657363) (lf 109961632350236) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532083) (lf 8855491114249139077204) (lf 1532083) (lf 1532083)) (node (lf 140202699579551) (lf 1071957876451164182) (lf 140202699579551) (lf 140202699579551)) (lf 3326235)) (node (node (lf 120409073901723) (lf 1080989262411497512) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 8191029983444245594120) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642341) (lf 1071944679626948640) (lf 66528037642341) (lf 66528037642341)) (lf 3490139))) (node (node (node (lf 1597603) (lf 117656804573248) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 1080980466318344244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465227) (lf 828750301761896460) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913489) (lf 114361557975110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695879) (lf 139648178307096) (lf 1695879) (lf 1695879)) (node (lf 95119165653132) (lf 1080981565829988416) (lf 95119165653132) (lf 95119165653132)) (node (lf 65426780905495) (lf 1044936278552674324) (lf 65426780905495) (lf 65426780905495)) (lf 140204310388927)) (node (node (lf 118207768879251) (lf 11543085096) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819259559) (lf 126459138850916) (lf 12819259559) (lf 12819259559)) (node (lf 15504007363) (lf 8781695096670051434518) (lf 15504007363) (lf 15504007363)) (lf 3522857)) (node (node (lf 86322065875085) (lf 963864884029063212) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758963907) (lf 6493992579054663139336) (lf 13758963907) (lf 13758963907)) (node (lf 132506789404873) (lf 855785095276511268) (lf 132506789404873) (lf 132506789404873)) (lf 3457383))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 1035953265466703924) (lf 15503515811) (lf 15503515811)) (node (lf 1071978771065200842) (lf 909804095509413900) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132506789224625) (lf 8560199081786545356862) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731940489) (lf 774704902110019612) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 1144039658134208576) (lf 16040468655) (lf 16040468655)) (node (lf 5704851481) (lf 7010456384819777716246) (lf 5704851481) (lf 5704851481)) (lf 3211529)) (node (node (lf 2214797333) (lf 954865381221548072) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115755) (lf 9371981942711529554020) (lf 34638576115755) (lf 34638576115755)) (node (lf 61029942616135) (lf 999900282681540634) (lf 61029942616135) (lf 61029942616135)) (lf 3244351)) (node (node (lf 6375596055) (lf 1053936877918748716) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 8191147077034557440008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 8191147093527231856678) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3482023))) (node (node (node (lf 106507) (lf 94568200896536) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1053944574500143162) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118984) (lf 7010438369321756573716) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8523817079) (lf 8560289163674697580624) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 7822257242551085383708) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 9150620998433449492552) (lf 62126769446953) (lf 62126769446953)) (node (lf 122060489244826) (lf 828753600967917590) (lf 122060489244826) (lf 122060489244826)) (lf 3326223)) (node (node (lf 828746454143238280) (lf 1026930672914726952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532525) (lf 5534689829625983565832) (lf 532525) (lf 532525)) (node (lf 9076870068535266394278) (lf 7453277327278972731424) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601)) (node (node (lf 87045020344130017658339344) (lf 8855491092258906521644) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15638077641) (lf 8560199052099731406856) (lf 15638077641) (lf 15638077641)) (node (lf 62129856929871) (lf 936849888971980842) (lf 62129856929871) (lf 62129856929871)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 9060220980) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 131948912050228) (lf 15235063971) (lf 15235063971)) (node (lf 1053962173398221003) (lf 5682272791614206427148) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407411994831) (lf 1071953475719970864) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385035) (lf 116558433779736) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 1080976068271767616) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922681647124) (lf 828753600833699860) (lf 186922681647124) (lf 186922681647124)) (lf 16712016057)) (node (node (lf 85772108734610) (lf 9150539909450900865052) (lf 85772108734610) (lf 85772108734610)) (node (lf 12550824083) (lf 128657222615126) (lf 12550824083) (lf 12550824083)) (node (lf 1144036915530023070) (lf 8191210135125922136086) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3277089)) (node (node (lf 981886983952621714) (lf 1080990361923141672) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592305) (lf 828747002958528520) (lf 4362592305) (lf 4362592305)) (node (lf 66527500738601) (lf 8781587015776552484896) (lf 66527500738601) (lf 66527500738601)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 139647037456448) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 1035945568885194804) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 8560009903114404757516) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662138960) (lf 936859785516154954) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 927837191354318982) (lf 8855473066865280729112) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 1080983764853276736) (lf 3288719399) (lf 3288719399)) (node (lf 122060220809366) (lf 936830091722801172) (lf 122060220809366) (lf 122060220809366)) (lf 2089201)) (node (node (lf 10671546515) (lf 102258474123304) (lf 10671546515) (lf 10671546515)) (node (lf 16577454247) (lf 128658296356966) (lf 16577454247) (lf 16577454247)) (node (lf 8634112179769926238370) (lf 720660607472500762) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309867)) (node (node (lf 87971467575436) (lf 1053936877918650412) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369609411) (lf 8191093033839028895752) (lf 15369609411) (lf 15369609411)) (node (lf 136904835899593) (lf 999900283352629284) (lf 136904835899593) (lf 136904835899593)) (lf 3391851))) (node (node (node (lf 40134926082057) (lf 702645109048705048) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 1080990361923141684) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418129) (lf 1071933684510670860) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 1071967769371164742) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 900805692213329948) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1080992560946430016) (lf 12819226791) (lf 12819226791)) (node (lf 12691900401952093700120) (lf 6493974572352735019030) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3326217)) (node (node (lf 84122774184073) (lf 1035930175722176552) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911211163) (lf 9372026978707803340900) (lf 105015911211163) (lf 105015911211163)) (node (lf 56631493189671) (lf 6125057710773940551712) (lf 56631493189671) (lf 56631493189671)) (lf 3162439)) (node (node (lf 12819112095) (lf 116559775957036) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 909828288926007304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962059) (lf 909828290939273254) (lf 131407411962059) (lf 131407411962059)) (lf 3252619))) (node (node (node (lf 1155085) (lf 900803493190074392) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 8855392020763685584954) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360086160) (lf 8559964871516177481748) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8523800663)) (node (node (lf 12013723795) (lf 9371783744745506291740) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491159056) (lf 9150548943038434689100) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1826911) (lf 8560054944608236683286) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 50031738724379) (lf 1117002666804314152) (lf 50031738724379) (lf 50031738724379)) (node (lf 368669) (lf 828743704423596040) (lf 368669) (lf 368669)) (node (lf 1108016365720846502) (lf 101165807747104) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342673)) (node (node (lf 88521357631641) (lf 918836583665713204) (lf 88521357631641) (lf 88521357631641)) (node (lf 127557309112456) (lf 8781650052977196253192) (lf 127557309112456) (lf 127557309112456)) (node (lf 69826438324327) (lf 1044928579018211370) (lf 69826438324327) (lf 69826438324327)) (lf 702645113813434392)))) (node (node (node (node (lf 548883) (lf 126450682724363) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 13422362676) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 675616914617319436) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452495) (lf 8560226095687728234544) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647215) (lf 8412679151501408124952) (lf 647215) (lf 647215)) (node (lf 3288702989) (lf 1053958868151468096) (lf 3288702989) (lf 3288702989)) (node (lf 5839151175) (lf 7010555462912068419604) (lf 5839151175) (lf 5839151175)) (lf 1720444884563640414)) (node (node (lf 116558702772373) (lf 131951865233436) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416606375) (lf 8855464093750886432854) (lf 12416606375) (lf 12416606375)) (node (lf 7181475939) (lf 1044917583901933590) (lf 7181475939) (lf 7181475939)) (lf 3211559)) (node (node (lf 15944730714125) (lf 1117021358502264872) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 6051252706886319079432) (lf 5033746499) (lf 5033746499)) (node (lf 62129453998121) (lf 747687702794911780) (lf 62129453998121) (lf 62129453998121)) (lf 3375461))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1026940568519524404) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 8560036924712169029644) (lf 7449731143) (lf 7449731143)) (node (lf 16175194345) (lf 999913478834339920) (lf 16175194345) (lf 16175194345))) (node (node (lf 3288473613) (lf 837755296490520604) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 15435874368) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553951382) (lf 7674755343157132083220) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3187075)) (node (node (lf 1253401) (lf 117653515960360) (lf 1253401) (lf 1253401)) (node (lf 1107989974287270054) (lf 131957099724906) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1603338648727339044) (lf 738675005982015514) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3244337)) (node (node (lf 2214846491) (lf 837764092986343468) (lf 2214846491) (lf 2214846491)) (node (lf 15369674953) (lf 747672309632122888) (lf 15369674953) (lf 15369674953)) (node (lf 1080992019110461640) (lf 936838887815823396) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162479))) (node (node (node (lf 79791760605869319544422404) (lf 9150287705672744402968) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 1144046255204073524) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716465226540187664) (lf 8560289126291302236172) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023651) (lf 1044957166320730182) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 10469408796) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 117661166649416) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 7453205264187376533526) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260685)) (node (node (lf 101715094462601) (lf 119852807749672) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466155389082) (lf 9372063008604333998182) (lf 104466155389082) (lf 104466155389082)) (node (lf 131407277777123) (lf 6494001599448057430048) (lf 131407277777123) (lf 131407277777123)) (lf 3293511)) (node (node (lf 14966579355) (lf 125355869110316) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 1071957875511640072) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139978) (lf 1071957877524906022) (lf 130857656139978) (lf 130857656139978)) (lf 3449251))) (node (node (node (lf 81000834017453136398098442) (lf 1116976278525083672) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 8855401027962940342330) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 693635711173345300) (lf 6107619411) (lf 6107619411)) (lf 16712130775)) (node (node (lf 7748434236364146507923) (lf 963856087936139292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953275027628) (lf 119860995244116) (lf 131953275027628) (lf 131953275027628)) (node (lf 12913288357382577569822) (lf 7674638250666331865110) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277079)) (node (node (lf 87421711769747) (lf 14362001448) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956091) (lf 8781316786604770230280) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273498697) (lf 1044936279357980704) (lf 57731273498697) (lf 57731273498697)) (lf 3490133)) (node (node (lf 88521290514576) (lf 1026922976333217844) (lf 88521290514576) (lf 88521290514576)) (node (lf 99740291179273090748661770) (lf 6051198665889813790732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332567638062) (lf 855785096081817648) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 954846692946640920)))) (node (node (node (node (lf 1335431) (lf 1035930177937129530) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 963882476215304244) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 7010456379322219577356) (lf 13758980237) (lf 13758980237)) (node (lf 9372026984762365821102) (lf 104465953243198) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 14362001472) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839052823) (lf 8560081965106489327636) (lf 5839052823) (lf 5839052823)) (lf 17114718431)) (node (node (lf 10256777027746147745798) (lf 837764092583575592) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454265) (lf 9372026971011221946454) (lf 16577454265) (lf 16577454265)) (node (lf 15772459235) (lf 8560226081394077073430) (lf 15772459235) (lf 15772459235)) (lf 3326247)) (node (node (lf 2214830093) (lf 837764092583641132) (lf 2214830093) (lf 2214830093)) (node (lf 1728707) (lf 7674566185375712411656) (lf 1728707) (lf 1728707)) (node (lf 132506789404901) (lf 828759099465662500) (lf 132506789404901) (lf 132506789404901)) (lf 3506533))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (node (lf 10847144907794660253702) (lf 15704342580) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16040730831) (lf 936849886958714892) (lf 16040730831) (lf 16040730831)) (node (lf 16175194289) (lf 1071978769453793374) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957257) (lf 1035913683047612444) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 17046683712) (lf 7449600047) (lf 7449600047)) (node (lf 8120885321) (lf 8781650059574266019860) (lf 8120885321) (lf 8120885321)) (lf 3318163)) (node (node (lf 18143619768329) (lf 131948911951912) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989973884518550) (lf 139654620758136) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15369789605) (lf 792718201510559770) (lf 15369789605) (lf 15369789605)) (lf 3391797)) (node (node (lf 2080595991) (lf 963864884029161516) (lf 2080595991) (lf 2080595991)) (node (lf 125358554284226) (lf 765686708141637640) (lf 125358554284226) (lf 125358554284226)) (node (lf 1925227) (lf 828755801064947750) (lf 1925227) (lf 1925227)) (lf 3375473))) (node (node (node (lf 900803498022609030) (lf 963853888912687128) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727649128457) (lf 963872580610555962) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178579145) (lf 6051207677487115059220) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859763) (lf 8560226109981379395658) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1080949679992504348) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 139651399532616) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610245066907) (lf 6125057705276382412822) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 101715631349897) (lf 128649974513704) (lf 101715631349897) (lf 101715631349897)) (node (lf 483381) (lf 6124949611188743929864) (lf 483381) (lf 483381)) (node (lf 135805324288167) (lf 765699902281170976) (lf 135805324288167) (lf 135805324288167)) (lf 3244363)) (node (node (lf 8191210140627843104918) (lf 8486529189186280128556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047094345) (lf 936823494653034504) (lf 7047094345) (lf 7047094345)) (node (lf 1071985919098699946) (lf 8560226090190170095654) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 8486340027006813945880) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 954873077803057216) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916691) (lf 828750302298767380) (lf 14295916691) (lf 14295916691)) (lf 2089207)) (node (node (lf 46732801155093) (lf 1053928081825726492) (lf 46732801155093) (lf 46732801155093)) (node (lf 131953275011216) (lf 128657088397396) (lf 131953275011216) (lf 131953275011216)) (node (lf 140202699612375) (lf 909828289865531414) (lf 140202699612375) (lf 140202699612375)) (lf 3195163)) (node (node (lf 120407060603027) (lf 15435874344) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732696719620923834398) (lf 6493929528659879837704) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 62129454243881) (lf 909815090625691680) (lf 62129454243881) (lf 62129454243881)) (lf 3342681)) (node (node (lf 2617548835) (lf 109955995140148) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 828743704692031500) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090831) (lf 999900284157935664) (lf 132507192090831) (lf 132507192090831)) (lf 102263641554984))))) (node (node (node (node (node (lf 286725) (lf 139646432772107) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 125351036977204) (lf 11208532131) (lf 11208532131)) (node (lf 129207314768067) (lf 8191020978444014092300) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735759) (lf 936845484885590064) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385041) (lf 1080947480969347096) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 963882476215304256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569875) (lf 8560009907512451268628) (lf 14698569875) (lf 14698569875)) (lf 206716307161192)) (node (node (lf 117108257235091) (lf 112160655638556) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466531) (lf 9150566962934502342742) (lf 1466531) (lf 1466531)) (node (lf 1144036915530088654) (lf 855766397270605846) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3178785)) (node (node (lf 120409073868947) (lf 1117018059967332392) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866527) (lf 8559964864919107715080) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454227529) (lf 7674755349754201849888) (lf 62129454227529) (lf 62129454227529)) (lf 3162463))) (node (node (node (lf 106663500726406) (lf 1105984) (lf 106663500726406) (lf 106663500726406)) (node (lf 88255274378863047984037892) (lf 1117009263874179124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 7010483400919983849484) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913457) (lf 122058139484230) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433759) (lf 8486529178191163850776) (lf 1433759) (lf 1433759)) (node (lf 96768634421388) (lf 1144031961552699456) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609976631447) (lf 7674701299961603538964) (lf 122609976631447) (lf 122609976631447)) (lf 140203773386943)) (node (node (lf 10671562903) (lf 1026915279751708712) (lf 10671562903) (lf 10671562903)) (node (lf 12819259543) (lf 131956697071716) (lf 12819259543) (lf 12819259543)) (node (lf 15504007331) (lf 6493974574551758274586) (lf 15504007331) (lf 15504007331)) (lf 3162411)) (node (node (lf 88521223348365) (lf 11543150636) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295834819) (lf 828752500516749320) (lf 14295834819) (lf 14295834819)) (node (lf 136904835915977) (lf 101166076182564) (lf 136904835915977) (lf 136904835915977)) (lf 3228009))) (node (node (node (lf 40134925950981) (lf 15704580202) (lf 40134925950981) (lf 40134925950981)) (node (lf 15503581351) (lf 1080989262411497524) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 936825693676290060) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 936859778536783942) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805715085) (lf 9150359765465805717532) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1053968763756265536) (lf 11745452199) (lf 11745452199)) (node (lf 8120868889) (lf 7674539171474529533974) (lf 8120868889) (lf 8120868889)) (lf 3227913)) (node (node (lf 1677893641) (lf 963872580610506792) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 8855491123045232099428) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 7674701303260138422298) (lf 61029942616103) (lf 61029942616103)) (lf 3309887)) (node (node (lf 6375858207) (lf 1080958476085624876) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 8560081958509419560968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 8560081975002093977638) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359091))) (node (node (node (lf 221195) (lf 8855211858086892765208) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1080966172667019322) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 941365585509941392) (lf 7453160227091591118868) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 8781650092559614853200) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 7896044218846057807900) (lf 12013707411) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 9150666034429723279432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060489179290) (lf 747680006213517334) (lf 122060489179290) (lf 122060489179290)) (lf 3178773)) (node (node (lf 828750302635278472) (lf 1035937872303685672) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 532509) (lf 5903624711100845686792) (lf 532509) (lf 532509)) (node (lf 1071984270166999206) (lf 7674638256163890004000) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3244369)) (node (node (lf 10625473221738958618640) (lf 9372026947921477763116) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027399305) (lf 8191291192222633558024) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574823) (lf 999900283755282474) (lf 69826572574823) (lf 69826572574823)) (lf 3473791)))) (node (node (node (node (lf 286731) (lf 109960223064116) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 136347495432244) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173263995074) (lf 6493929530858903093260) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411994799) (lf 7674755358550294872112) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385031) (lf 8855392002071987912728) (lf 385031) (lf 385031)) (node (lf 24741897609229) (lf 1144026463994478656) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 747678906701889556) (lf 14295916693) (lf 14295916693)) (lf 136905708339384)) (node (node (lf 954848893111279762) (lf 117658213859356) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3557187621) (lf 131955757547606) (lf 3557187621) (lf 3557187621)) (node (lf 1144036915261587614) (lf 8560145016600784257046) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3326241)) (node (node (lf 1286173) (lf 1117019159478976552) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 693629114103578632) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139051561) (lf 8781695102167609573408) (lf 57731139051561) (lf 57731139051561)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 963880280480464968) (lf 1409392645) (lf 1409392645)) (node (lf 15302172834) (lf 1080981565829988404) (lf 15302172834) (lf 15302172834)) (node (lf 6375989323) (lf 6494001588452941152268) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138928) (lf 999910180299456586) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1187857) (lf 9150620972045170425880) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1117012562409111616) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951382) (lf 999880487445512212) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2040049)) (node (node (lf 14429642899) (lf 4295393320) (lf 14429642899) (lf 14429642899)) (node (lf 16577454231) (lf 131956831289446) (lf 16577454231) (lf 16577454231)) (node (lf 1876069) (lf 7674566195271317061658) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 86321998758028) (lf 1080958476085526572) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369674947) (lf 8560027915313891016712) (lf 15369674947) (lf 15369674947)) (node (lf 136905372803273) (lf 1044936279626416164) (lf 136905372803273) (lf 136905372803273)) (lf 3441003))) (node (node (node (lf 79790579942186610048679940) (lf 7895909108658213191704) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 1117019159478976564) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396576851988690042896) (lf 7674755338759085572108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 999913472794427462) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 918820090991247388) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1117024657037197376) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248285069336) (lf 828750302432985110) (lf 1549304248285069336) (lf 1549304248285069336)) (lf 3178765)) (node (node (lf 101715094462613) (lf 1053944574500093992) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 9371999958209550696550) (lf 102816351084699) (lf 102816351084699)) (node (lf 65428391780423) (lf 6493992592248802672672) (lf 65428391780423) (lf 65428391780423)) (lf 3211591)) (node (node (lf 14966595743) (lf 9150539918246993887276) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 936849886690279432) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 936849888703545382) (lf 131407411962027) (lf 131407411962027)) (lf 3375481))) (node (node (node (lf 80999653353768227677749252) (lf 963853888912785432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218878664867) (lf 9150539925943575281722) (lf 96218878664867) (lf 96218878664867)) (node (lf 1080978823225868432) (lf 8781325800401094754324) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 7986798679)) (node (node (lf 14161207443) (lf 900805692213428252) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 131955086458956) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451415) (lf 828759098526138390) (lf 69825364451415) (lf 69825364451415)) (lf 3162391)) (node (node (lf 85231410240267290920763402) (lf 13690830888) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 666607516339306504) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 909828290536620064) (lf 1908841) (lf 1908841)) (lf 3375445)) (node (node (lf 88521223381137) (lf 954865381221548084) (lf 88521223381137) (lf 88521223381137)) (node (lf 1663051) (lf 5534689831825006821388) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 8560199070791429079082) (lf 61030076833839) (lf 61030076833839)) (lf 83571943735320)))) (node (node (node (node (lf 548899) (lf 102263641604154) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1026930672914726964) (lf 15235113123) (lf 15235113123)) (node (lf 182524098199564) (lf 7674521151578461880332) (lf 182524098199564) (lf 182524098199564)) (node (lf 9372026984762366017742) (lf 8781587024572645507120) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81605370723245044590002182) (lf 9150548914451132366872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1080980466318344256) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376054855) (lf 792714902975676436) (lf 6376054855) (lf 6376054855)) (lf 1720444884563640382)) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 9371981935014948159574) (lf 12416606359) (lf 12416606359)) (node (lf 7181492323) (lf 7674755344256643710998) (lf 7181492323) (lf 7181492323)) (lf 3227943)) (node (node (lf 1946378253) (lf 1144042956669141032) (lf 1946378253) (lf 1946378253)) (node (lf 5570617411) (lf 828750301493461000) (lf 5570617411) (lf 5570617411)) (node (lf 66527500509225) (lf 7674593222366639472676) (lf 66527500509225) (lf 66527500509225)) (lf 3391845))) (node (node (node (lf 73735) (lf 1080980466318344199) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 1144034160575987764) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449862223) (lf 792710504929165324) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074449) (lf 1044949475108126800) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957261) (lf 85766202261532) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 15704342592) (lf 7449468971) (lf 7449468971)) (node (lf 5839167561) (lf 8560199058696801173524) (lf 5839167561) (lf 5839167561)) (lf 3195139)) (node (node (lf 18143619768341) (lf 426024) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974287270038) (lf 136355146301546) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 195719848542244) (lf 828753601236353050) (lf 195719848542244) (lf 195719848542244)) (lf 3260721)) (node (node (lf 2214846487) (lf 102266124582956) (lf 2214846487) (lf 2214846487)) (node (lf 15369674957) (lf 7674593206973476683784) (lf 15369674957) (lf 15369674957)) (node (lf 1117020816129425608) (lf 1044925280483328036) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3285391))) (node (node (node (lf 79791760605869320014209030) (lf 774702701744554008) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 900822184887844922) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858317001) (lf 8781650055176219508748) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 1071978764487606342) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 1026906483658752028) (lf 14027202705) (lf 14027202705)) (node (lf 26941189365801) (lf 125357748158536) (lf 26941189365801) (lf 26941189365801)) (node (lf 1558297154224275482) (lf 7674566193072293806102) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293453)) (node (node (lf 88520954912905) (lf 524328) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816283967642) (lf 9150666053121420951658) (lf 102816283967642) (lf 102816283967642)) (node (lf 128108608643239) (lf 828753601639006240) (lf 128108608643239) (lf 128108608643239)) (lf 3342663)) (node (node (lf 12819095703) (lf 126455380754476) (lf 12819095703) (lf 12819095703)) (node (lf 7047028807) (lf 855758700689211400) (lf 7047028807) (lf 7047028807)) (node (lf 130857656139946) (lf 936839987327451174) (lf 130857656139946) (lf 130857656139946)) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 1143997876691959832) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 8486529196882861523002) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430150867) (lf 7674539170375017906196) (lf 14430150867) (lf 14430150867)) (lf 2040055)) (node (node (lf 1220629) (lf 10469507100) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 9371927890719907987540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12913288357382309134366) (lf 8191147084731138834454) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3293463)) (node (node (lf 102815008792731) (lf 1080981565829988392) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956063) (lf 5903633718300100444168) (lf 69823350956063) (lf 69823350956063)) (node (lf 57731273498665) (lf 1071957877122252832) (lf 57731273498665) (lf 57731273498665)) (lf 3178841)) (node (node (lf 88521290481808) (lf 1080966172666970164) (lf 88521290481808) (lf 88521290481808)) (node (lf 99740291233317385788735498) (lf 6124985642184786214924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332299202606) (lf 101166881488944) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 963853892201398296)))) (node (node (node (node (lf 1597575) (lf 1116994971229945914) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 13690830900) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027432077) (lf 693631313126834188) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762097385646) (lf 936853188446388286) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 1026938369496236096) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470535) (lf 8781442893991406600212) (lf 52232641470535) (lf 52232641470535)) (lf 17114718399)) (node (node (lf 10256777031044749778950) (lf 94562295316520) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416508055) (lf 125358956118106) (lf 12416508055) (lf 12416508055)) (node (lf 15369789635) (lf 8781587010278994346006) (lf 15369789635) (lf 15369789635)) (lf 3375401)) (node (node (lf 1946329101) (lf 94562295382060) (lf 1946329101) (lf 1946329101)) (node (lf 1859779) (lf 8191075019440519381000) (lf 1859779) (lf 1859779)) (node (lf 136904835916005) (lf 792723699068698660) (lf 136904835916005) (lf 136904835916005)) (lf 3539301))) (node (node (node (lf 1122439) (lf 1080981567373705302) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 16107044916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972619) (lf 999900281742016524) (lf 14966972619) (lf 14966972619)) (node (lf 132507191877809) (lf 1071984267011932264) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 1053928081825529884) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1035953265466703936) (lf 11879702699) (lf 11879702699)) (node (lf 5839069209) (lf 5903651740395191353366) (lf 5839069209) (lf 5839069209)) (lf 3350935)) (node (node (lf 2214797335) (lf 136347495333928) (lf 2214797335) (lf 2214797335)) (node (lf 16711622809) (lf 8634112179761805312100) (lf 16711622809) (lf 16711622809)) (node (lf 15638241445) (lf 855785094605422618) (lf 15638241445) (lf 15638241445)) (lf 3473717)) (node (node (lf 4228112411) (lf 11543248940) (lf 4228112411) (lf 4228112411)) (node (lf 125358554316994) (lf 828759097586614280) (lf 125358554316994) (lf 125358554316994)) (node (lf 61030076604459) (lf 828759099599880230) (lf 61030076604459) (lf 61030076604459)) (lf 3408241))) (node (node (node (lf 109960827576454) (lf 10200875032) (lf 109960827576454) (lf 109960827576454)) (node (lf 10920688686960707141640) (lf 12482773050) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 114912724066449) (lf 6272568606372032331796) (lf 114912724066449) (lf 114912724066449)) (node (lf 1728691) (lf 8781587038866296668234) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 1116978477548339228) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 8486529204579442917448) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245001371) (lf 6493992586751244533782) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 6789122479188201341064) (lf 131948912050216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483373) (lf 6493884492663606050824) (lf 483373) (lf 483373)) (node (lf 131407143526567) (lf 7674611234566125731872) (lf 131407143526567) (lf 131407143526567)) (lf 3342667)) (node (node (lf 1318945) (lf 8855464070661142249516) (lf 1318945) (lf 1318945)) (node (lf 5436416009) (lf 999873890375745544) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 8560289140584953397286) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 94568470151309) (lf 900803493190172696) (lf 94568470151309) (lf 94568470151309)) (node (lf 837765199746654370) (lf 963880277192015936) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14698602707) (lf 7010483405318030360596) (lf 14698602707) (lf 14698602707)) (lf 16577781975)) (node (node (lf 46732801187861) (lf 1080949679992602652) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (node (lf 122610245099679) (lf 936849887629803542) (lf 122610245099679) (lf 122610245099679)) (lf 3244315)) (node (node (lf 120409073885339) (lf 15704342568) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732696719070832476190) (lf 828744803935240200) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 66527500755017) (lf 936836688792567840) (lf 66527500755017) (lf 66527500755017)) (lf 3359067)) (node (node (lf 2885984291) (lf 112155286831156) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 7010429357724455305228) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090799) (lf 1044936280431722544) (lf 132507192090799) (lf 132507192090799)) (lf 109960223064104))))))
set_option maxRecDepth 524288 in
private def p34376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8e15780bf071e0b9a7b7c1bf00763dba7f0c6f30e893f7e286850f08fe13a27eecf370e8f1e3c3a3475f8e921d7a37dc7d90df53f6e03280b5052600c40374fd981ba04dc08c4fd783aa3f1a7eac2211cfd3f4e0e580ac9fa300941df4fcf840e08ba7e6c12301e93f2e103822c8e531ca41364fc98596188202fc03f00bd1b861af88e2812f1b8404b4fc781ae3f1621d80ac8e271c4c0394f5b80823d6a02dc14d00b53cae01b8097006e3caa7e1c38f03c93f060348f489f7f1d3436146bd806e01ac35e8fa09f7b1bf43a747a38f921e8a7b3cf6703d53eee1ca8f969e5b3cb404b4efd85663bf27dcc0d71e5d3ede3a7875b8fb61d6a797c2bf01591d4617880ac89f31a4c27c46df812e3cbc08d46db812e1b6c36f87d90f9a1b0c3a8805100120f127dac0c91f65264e4c689930bda266a7d9c043058202b27d8c0571f5f3d340f54fab837e019c7d54fad844a0d8c1734fab81c23d227d4c09f05f53e7e7cf84109f4f00a40394fa58d8e1caa7c9c0bb085a3e4a7d0c425006e0e547d04fa3806e3e861ea83c69f3b3e7404b4f9f803e02b2782cf05012d3e7636f86c700a51b9637280969f371a4c1bf4f99806e04f408d4f978b7e0fda7cac6c70ecd3e4e12e83db0d7700dc35d4f918db6025a77fceff04711f263ee87c90ca53e3e32282fa9f1b00dc126802d009d3e2e20f80809f13107c2334f87827a02e412882ad0e353e161c782ec9f07026c05386930bee3c2e31182fa8e3700dc79b878f0e3608dc00980071e153cde01b86cb0dee3cda796cf2d04793e0632282f69e1f025c78781ea9eff1bcc37f472d8f1e1cb27bec22f1ef7082415147578e921d5a389c713012d3de614d8f77841208aa36ec6dd012d3c5e1a380971e2e05ba745c09708aa3a2c36d4f7582b20d027b9c037016201bc0288f718d8e1b4a7b7c0e10231099e1a382669edb074c7b5c2c307153da6034826694cb0d741b18a649ecf1bcc3854f658eda1d2436c46d78e5a1e3c36b4f6381920a741794f6181920a7403f47238f8a1c8a7afc09b0142016a7aec6650d0d3b063f187818fba1e023e9c7d50fa51b8e37180968ee31f743b847278e4e3b041734eed8ae639fa3efc7e10fbe3bb27adc0cd02a2016a7acc43d01593d5e221850c9eab031403f4f53840e08aa78ac2690e53025c78a87289ea31f643934f4f8402154411f47178f9a1c5a7a6c70b0d8f1f343634f47807609447a34f4b827a07927a4c039012e3cbc09047338e521ccc1744f478056013a368c7db0da11cc639882e89e8b39dc3ca4f3b8fb61ca2796cf2d0e2d3ca601d8f3a8e271b6c3ec86ce8d7f178c4f146bd8eae025c35f86e48d6b1c4c38d86b50d7a1b0c3aa8f289e871b7c04b46bb812e1b6c36f86b50d761b0c3a88f299e52014a7a0c097078e1b7c79fc7cd0ea13cf638d878f0ea93cee10082389e730e5425183cc9e6f013c00281188e671f6c3994f35887202b2799cf2f012d3cc679580968de71f343794f2f8de63cb63e686de9e571b8475c81188e731af439c4f2980120f1a377c7d90ddd3c9e01c802d017204f4792c04f1df3025c77c86c28e031edc3804f2384422c22790c74d0e0d3c1e78387129e3f06f408c4f1d859a0ce278dc7d90e253c6601f805a8dfb1f6c37e474d8fb21d3278bc6fd1e2b1f6c36e4f138e0e079a782cf050dc53c4604b8f0f9df21c1a786c09b05e51bd637a87b70e313c2e08c804f1e131bbc783c7d90d851ba63ed86e89e0b08dc781c6bd0e353c063f187ad8fba1eb277fc71b012e1af43714efd840208da77dc0eb03191cc604b87311df31f6436d4061807e018277bc043059a081c12447c38fce18bc360c6c10f853bd6012822a9cf3199473c4ef381520e2a778c21104261982777c12b06713bb633286988e7b1f7439e4eeb8156143a774ceb3004d3b9e17289de9dcb08241164ee388ea135a770c4771dbf042c2484edd86c626a23e5c7cb0ca51dce3ea87728eff1f843bf4edb8efe1f843e74ed981a60bca76bc2c904fd1ef6163828088df1a5431687df0fc21ef2232c465013e11ba76ac02307713b4e105820906ad3b461a9835704120b241404ecf807e3b36067805a9d973afc5f483d717b93b260868ec7804208ba762c2e91d871c4c760c7d90e6119c6338868e8e871f643a14ebf87ba0f445f0405d807e03340ab805c9d7b00240028001084e0f4424e83c502363aee3a98eb98f6e1bd275bc4a90cfa141a75ac0a5004d3ace105820d0cc13ac621f84108ce319c433a85069d5f05440f84ead888602b2755c0e909113aa632d84ae9d4f10ec0e785089d4b19cc3474ea3884a114a750c02302253a7e066803f02ba016a3c3c7d90f0d3a760a580e3021d07e604c80a103e907ce0fc809b03e50fae01f83eb00bd3a6e21d846c9d33029c0fa4e978b7616d433986609d2b00fc067805e9d2700fc1f4805e9d23034c17c4e8f81a60bea746c74d1d171f643b145b18ce219e42d84e83858a187a259c4b30cae12b2285c39b1d05141e28580a90a0d3a2601f80d107ce017a743c1cf08761432742c03f01a20f9c02e4e83883210e4204428385960a0a740c20f04fd39fe34385331cfb1f443cbc7dd0f2d39ee1f884d89cf31a1c34b87cf1cef1f843ef4e7581e6062a739caff09722c3a738c47b08fa009a737c47509a939b654e84bd1501) (ReplayFast.packedGroup 6 0x43c621a8545078d43be31482ec9e6706dc799811e9daf0d3476b50ed8b8a1fa61b7826506a1192e3c287e90f061eac2f185c30c961a52875c38b0696410217ec0c901050bd617e809d05e943a61828350a1cf01f40d84a5394a6439c49f85891491439e2c985851271294e529893d0b1a291a872c5130a651e862a987a10f29298e1b18a62a1c711fc27250e181ca062286fc5e30d2d4376221861ea1b7032c23550d98a621e643d750d78196020a86ac41d21a70e6c1dc50d188f21242867c07d02fe06ba866c6830969432e3418336a1930e741dc50c788ee1242862c27906ad171e2f185c6a18714742ea50c18802138a257c683025612ba85fc17f09c942f62908026a1770b241c550b98a42147c01350b788f2138a3a8c2ef0ea1182630480ac905709e42eb481590560d8c40a50b58a3a1502859c27906a142c61048280a15f1f4c3d750ad8a2a1722855c47309b142a601d87551e7e3c0c7a1800f0471429e03584310f25429606380ac8f471e8c2a9503783ca40dc03750a3868e0dfa850c39b0821427e1ef8050a13b03540fa509b8da21d3a84cc39507b6425e1e390959f7e014a849c1cf01aa3f12848c03909461f6475d8120a11f00bc01c80b3211a1f1c367c6ef0d9d42360cc806e86f70abc1c7837aa117148c2ea5089855e0e3c371874706f5421e7df8050a10b0b0c7c75083858a18fc21e861aa10313ec23f84e2a0ff07440758188a0fb18942a285f2a0f701bc81b81e6a0f3033c7495077838604627ecc0bb04a20acc1008fd8a0eb14fc24883bea0e703940e481a103113eee15982011f751cce14581ff0e6541c6033803b057206fc782506f839607da7f2c52b1fc9396e162906c9c8f396c21484331c8d396e72d84271c9141b631f82faa0d714b433050698eae0f1278bc069056a3c5a394c069056a0d1c39450679e7609b2832cf070471418e7b786f5046d41867d583b8a0bf191c17d82fd015601f4235505d9da608ba786c0a71e19416e0fe8f8d1e0e08da080c36902013e3e06b8f8ea0b3190c17d505788521e4a82ac04103ae02b2829c2c305e541467b88070a09f0734056504d8c8e0bea825c2c50c720bda766c03f02aa3b327e9c0411fa541262098070a08f0adc7a150458156119a821c347037e05ba820c38b207f0c141ab503d82b63b3a81dc1db1d5940e62fe80aca06f1b4438450359f560ef2819c239002e0f1a813c443204d40c619783270cc13ab61688eaca05f14742ed502d8dd2040a815c3df00ae40a67a681e6a04f1a9c8074fb18d8e1bac3798fb100a1409605f8199005e4092811c6eb0da2408a65bc3e9196d40961468fbaa04704041b4806ea0430094117501f9d6608ba80ec641018e11b280dc4e90a21406601283baa02b1e4c37286c30eae405280bc3df00ad405602980090789404e08d86ef0dcd404625181209e271e4c789500f85a2187a806ced30455402e0ad8f189fb30a340148fd8a0131a9c2885007868605ba802ceb30461400e7838efc98cf051c63350018d8e014a633c14118cd3e6605d83df1f313ffe09a8ffd819a3c62399c2ab0e6609a234fc2d10d3e0e2a7fdc763089d3fe629f83bc9fef0f3c7c44ff58efe13527f9c53f045d3e2e0658f8a9fe3032c20f80829fb309a47d2804e9f7701bc36b82688e4f01a414581ff0e4d3ec608184b702353eae1cf839d0cc13e9e0e087929f47013c7848f1e9f3318a421584509f2f03340ab8f189f2703542334f91867604ca7c3c13d1e3d3e161ae810086771a0c19a43338666196419d4f83886e3e0a7b9c0371f611c9e15587268e2701943894eff80763bfa796c03b1e593d3e0358f928d7b10b435e46b5807a1ad2793c1b71e4d099e03482669e7310a422a4ecb855e3e1275fc06b1f2d1f860358fba89f310dc27c47dd85723eaa3edc03d1e9d1f662178f388fab01947b947cd8ade3b2a3e5ce6d15751f1e0db8fd88f8b06dc7cc47bb836e3e1a3dcc4271f451ede0328fa68f6b0f7c75f4053806e014a027c037009d015601b805480a300dc0284057806e015a0b7c06702dd08de01d823680e70194039426980d209a20b8c06702e105ce0338172879300f41e443c7807a0f1a037c06500dd0fd603583f4878b00f41e243cd807a0f321e5c03d079508ee01d823a847f00ec11f4239807608e211ec03b0479048601c8120823700e408d411d8072047208fc039023d046601c811887e701ac1f9407180ca01c203ac06500e909b6034826c87ef01ac1fb426b80d209aa02dc04100b51ec63ea87ca8e431f5439047998faa1e623b0c7dd0ec100663e680188f4f1f343d347798f9a1de2375c7cd0dd51e4e3ec8f908d671f6435947598fb21ed23a5c7d90eb11c963a587248f0b1e4c3c247758f261dd23d5c7c50f611e963e287a48f371f143cd46538fc2194a3d4c7e10f551e863f087a08e931d243dd47918e921e423bec7490ef91db63a4876c8f1f1e3c3dc478d8f1e1ea23bdc7b70f191c463db877a8e1b1edc38646b78fb61ada35cc7db0e21194e3e3865280331ae400c46b78d6e0062359c6b300313fbe1a381bf056a0dea77ec03b1df93c7e07080391e3d3fb60628f189fd7035474d424980860922031c03f00c504ce020813287d703441f547278e4e09a27f4c28904553f9e0a481e69f630f7c7d84fe58a52009a7a3c0bb1e8d)) (q (ReplayFast.packedGroup 6 0x337c32191d116de1f345f051d1807e0f643e683d117d141360518099209947361008efe9e530acc7944839849a416a411c82305c620e26cad1cb0176010c6ca8c33005a0a4c3db8f71009d472e16a825119b91f7e3ef8f5ca3572f2c1e88bcea2b3092c8d5509b827e06dc0f54cdf8146026417d481f86ba207a421c24d1b55204e3f9881310911fe63f988490ff2204e26188348ff31fcc424884309921fe408587fb8ff60dac4094b8580862e146eb4c8f87be36d25b7c3df07c63942421c843007e2dbc64783df1959323e4218cdf007e2dbc0218c8f079e029404c846d0c8a211464b4cdf807e2dbc1f18cb090870f64421484584a2200a421c7f3239600fc0218b69079e029404c884922b2337c5b98b710a92162c23688452136210a8acc03f23960f3c8e6803f00862da4020915916ea1544422867f0ada196c2584203840a080c32951cf8ca61f3a8e6c3d116e1472e01f804116ca127441e51c98ea63cfc75c8f43001a046a8e3c51b0a8146fe32d865509612eee8df8bba8ad70ae438d45678ad619542b351c587b238a27fcc01f1ff146c629f91b0983f307c69681951851307e0cc8191183d44de3778118a1d7010466981391901426e2ce867f236d425e33286949bb310042ea4d1b872a0fca674c1bd226d337e01f8b7307a62dba41fc017000e425a40cc5130a612046407835d1031200684d80708fe7200c4008447007e007433b8ce91022204c1f685af19be16b411787f3107e1fe2674c677014602840218041067e0ccc19c86ab07160d248754cdf888e00fc1f685ad10851fce110809901460bec020803f19d22e9466f8d9d02820cfc1b187f299d3028404c8041007e09445d38b79067e07dc5ca813f0ff13376021803f176a365412b8dc0970b010c01f83d107be2ed2418c831096e20f2408c7f9105e20944084801a38a200241fc01d045e20fc40188130442210a41fc043008200fc5d1814119b920be3fc883d097e20c2412c04108ee12c2408c835098a20c2400c811104a01044008d1b107e1abc417483f8082010c674882507ca348412a88029003204424e8e4f104a0504400883f0fdd200619f8800907f010c6ec80a304aa094472a8f8f1c112096020803f170a12745ef4811808212cc4128363102120068e28800905f010425980a5013211b468d8e4f07b2127441748019c6a19dc71380411a02127425980a30d1e1abc41f88251f1e20041728dfca38b029405080410d56143c286867508fe12c28e1c13f16fd318e8e1813d0286318a8e1cc7d0272333a8e0c23f0dea0482413c82706c6204a8dfc24b178d46f602183db04aa375a836c0a3013241b28ddc29705e52dae64e8b6b04aa322a40bc35d102d46e6128824d1b3946de02191b58a3615a28d9c2511bed46c600e822ea2b3029404c9158a35f1b243a983d5078a002402851ad8ba2174c2b1437b83720dea8d5c2ad1dfd1ad635a8238a353196c32f8218a34f03c407381aaa34b0a1c8d1c30506a5468615d8238a003113c8008766a33f0314031519d8c1a148c2b1519b883a46661cd8408a32f037c0ca8170a32b13740c646d7868e0a348ca816f000a004c36b51958e061c0439686d504ce001c037519389a605ca7cdc1c7057a3e6a36bc2ab0dad46460de80e10241463e01c81c50dc546361d18660a31702648c4c39b004d461e0a58132a30b0acc11f518387da0eea8c0c1c3024145fe062805ea2fb0d8c4fb517b888217341d1840a8f071eac3c15179808602b28bbc7d122eb1e5c298517388ee45c63418660a2df11ec1dd516d8c9e0c4a8b5c5150a6145a60e69108a2cf147413985d6a2cb1a0c25551638bc6436628a90d90b85458603e82a2a2bf0ea4013515d9b7a37342df8dd48f831e643e05065a0ca014a8adc0fb18b1456631b846c98e331f4638819317f939fe2c68e7ea2af1e6c39f51558cfe12c28a9c5150a6545462c48532a29b0fc426a4c5998b22fbc0c98c5aa1330fc42e44c0d997e06646064c7f8052013a2aac5550cc1309e2169098983b30748a68c7f032a309a60ecc1d1a55453e01480511ee21eda610c19903223082639c7b10fc930766398199183945360c8819317fd452e163820f049145261609142a28f085410b8660a28b01a415586e2a287081c12451418a1e026c2354fb7885a0e541e68fb707ed44fe1ce8477077e16841dc513d81ae11aa89dc431072a15441e651398aa20f2a89bc0e10dbd44d6035842f0f2544ce12e8dd2a2630ae40e38f42a25f050408f512d81920a64041512b83a60d340c451298cd61a5a893c0d3209d44960699123839e02b2890c2bf052e447e104827e8fbf1f7c3e7511d8b0a14e473ece7d0d0d446e02084b2a23311fc85f51178a2a14da857d0af0b89421e31786c10fad31be84383c498bf319c0a3814118be16fc637511582822fba760cec109ad444e06a80c71809425621383d5212a0f2a888c029221f1054038474989a60fca36bc28d0dad1cbe3a4872e8daf01bc36b8f68a21b3e54228510b9ee201ba824c0b100524274233818f2091442616480aca20f142c601510581ba03845f8510381e2063235bc6b70d891b7e01c86dea20303740ca81bd02de3dfc08d50ff9f4a3da287ec28d04023da287dc1ff051e3da287cc52521ef1a0433050f5813e0274353861ca1e70aac0ff828b04d1) (ReplayFast.packedGroup 6 0x2dfe6318b7f18c604fc5cb4ead8b0e3ab25b7c6810a36158a3e6cb6f0f993dfe06782fa9e8f0d5c14b8ed08f6b2dbc3da8be896df0f645b74ed79d5a2b8c2c989649d5b16542c889869a9300a46a44deb8a721f043174de181e646526ebc03f018a3ab26dac3df08a936ce0fe82b9046d366e06280809b2b0a5c29f8ee49af311e42724d5d83aa43826acc6611f56354629380268f7b083c3de4d498162442c0274d35887e137c2864cf18a520ffc2ea4ce781a607da670c5670662158a30cca9109722aea30bc6170156186266ec27905411e8628990e50bce1e82647c6550cb63bc4624c2c1049130ce7bf8172982b0abc061862b1d15212625d84c1160120f6333851322ee1a1a401d1cf0d0d1fe62a891a080671fe401980f7100620f424b884897af068c0404bbd83fa45625d4c4d10a112e1626f818a970306dc05f86de90273da43969144901302cc81b4803808212cc86384ed10251fde32b865f06791fd605280991f111fb671e8e2f0b7e379a375c1c5006b128c08d40338dd600cc3fc83cf014a02643fb8035028e0f7c1f18e071c16119c5c08c370162010c6e084130fda1b147c691b11b3d1fb605880431b8200ac36880712362063c0ca87f51b3e34f4404905a806b0f3c37587f9006602ec5d48139006a1fb45c08b8504a20ab48d8905b191d1fb61e780a501321fb42338b6e806b2ea409c83cf014a028404c8043006a2dbc40183e31bb63d1c36286d1209120c620c850b21a20ee2401c3e3189500d65d4813901761fdc01583cf006a2e141288f470d861b1437786d10d7246c4647880307be311a401c1fd003e20c41498413044e14bc1dd4035803e00d41dd853f0fea200a01ac03523621fd201ac419082604e405d802b009e1b0c36286ef0da246c46ca82ad106200d43208fea906300740388073032a4764144828d106234d476b8d9a806b00d46248c45038a44d25d4c0bb00560f3c0218041003a339c12883df028e0f8c688804f1a2a1b1436586d10e722e0460a8ba9082601cc1448293209a33825d4c0410086339c15680a50132007c23483bb0c4614fc174829319c12e06052901c96c30d941744831808233846d980dd20ed1fde8e983cf16de029404c864708d91fb620f8b6e8dd700cc37587ed1ac60f8c8e98d828fdb1fe402086eb19a603740218d5901ee00cc87580a100363d1c15686c31ea21bbc83b8d790fda063c3fb8c29183e44ac0c48d5d068643f23fbc7f900661bac3f6818f01ee43ac0218d591e8e1b2c39c82ad04a202ec04c807f05120d9c17347ed8082334c06e80f721d6010c6ac8f470d861bbc83b8d790d8a1ae437486d1017600ac1e7810309161fb46bf801f0772104c20f807118511fb60218d5904a202ec1e78099003e00741f08d831ff20ee41de8d51082614bc0fe8071044e30a4144828b00fe357476b81aa8dd700cc02087f710621fb437581b707be3442375c0330ff202e4015804300821bac6eb8d111c0e094481446eb80661fe40a180b900560f3c021804107c2079c38586c70dd6013c3fa8b811e8e339c5b08dda970301047058cf116c33fe406e88238916040a3f6c8230fda20c43fb80330ff203dc0208d1101ba050c05c802b079e028c04c801f05e6439c8e98e51237a013c1dc86c5091640b23f6c83100661fe40a180f7008200fc3f6483586c60792418c7f700661fe40a180b90142026402180410036063c0cc81911046375c6888c471a9206dc03f818905120d0c4188f61053236d46f58f8d03fa0acc87f4831808234440218dd71c0e2024128871a90470f7c019480980360ab415c82b31c0644ac6f047f78fee06dc01987f90082010c6738143017200ac1e780a50132119c23684130c82345412a804f083e1b1460a86d10fe51fde01987f9079e029404c846708da1fdc4048413028602e401580350c82191c31d882304aa013c36186c50da21fcc61b8c4d055a10648538c449047050c0158c4b1c161fcc7b88f469013029404c8ff68fef029404c83cf08ce00cc3fc80430fee107c61947f78082010c67380dd014a02642338413028602e401581990fe63ec436947f5a39633741268d9e8fdb05843f640338ff2477401947f3833202cc03841f98d060cf2019c3cf0066130c3f984ed223620c2019c03f00822e0409d80f70142006c41a8bbd16c200cc5c7818b03461fd2019c0f7106a0f3c01981f9007e01045c0813b01ee2e640b081910fd900ce01f8041170204ec06e81bd02361bc437486fd177a2d8407b80a5031e040c0b880331752466c5ed84d310122f7a3fac1610fea431c3fb4809807e029405180a1003e3d8c284850d1782431c3568823077201f44044bbd807e01045c080dd177a2e3c0de901323bd2ef6017803f00822e0406e80a30142006c0c5818d031e040c37386eb0dde1b4c83b811b17ae02140db834d00de2e645de8289051a3b645e04835a1a220d28efc02f032a040a8eec03f00822e0424c8849897a1fce3f98848a3b7010c33f8568a05304f4814804ea3b30a4c03951d789e61e4437c51d38c86337a826c53f045921160fe82368ff31fe4826884523a5475605d8251055a1e4c36f86c3000a013a422c4ed223620f41ec804300821264678884519cd474e3fc84ed2236474c24b883ca3a7010401f8b81093220f28e8c3d907be3892826c03f209a))) (q (q (ReplayFast.packedGroup 6 0x16c406780d70f6a4762558c47909ca2ab483f86ab07622abe47188c923cd2ab61fe817f0ff61f32410c03310411f360c387cc95571a143584a6786ba299a54dc2bf050d2a4e0108023050e02ac2084a7d859229a60e9838a9403034402f4955804604422e3c5c70f6717241b1835d14bd1e161ae8a688b93172450246978d5e29022e4c35b13e5171e8ff8a0104ca0fbc9228697155e17243c287b3152625541b18a9b0b8e1ebc3e98f5d0b220ecc53e4a958a7e0a9a549c95506c62a4c9238a9a92ab0d8c54b47858b922abc92282650f6648bc1f7878512aa0d8c5589247155525561b18aac8b934914924922f155e491413283ef0b9225543c2c785166e171c1b190ad158125561b18aad15562ac428a85c70f5e1e6482689548b9309941f786ab152a1e142e4851515870d8c561445f88be02b2917c2752479007e00f923e955f4914423c363156d1a5e50091ff248a09d4132923d0d5a211c5548aaf245e1a5c924c36315211a5e85083ef0f0a1a5c8568ce1964a12e42618b0915ae19fc25584b30b4a196c670522fa45e0d8c54d522f87de1e1459bc3630b9214545624aaf8d5e2abc1b18a98955f0fbc3c290ad0d5e2ca2554c36315512a561b18aae908f28048ff8275248a2a5459b88470972131c586889f09660e6c9174b378d5e2cda922c275247a09949228a3ca48f16148b1524587de288c51987850b92145451c478588e601f41f787848f67428435447858f5e1ecc3b98785215605ac0d780f70919490e0f680aca48307bc088523d80fa0eb491e923f814a1042354c3850d5148f61d68411004e027c054817b035e06b408281f6a1431104850523b8cfe12aa401c5170cce200a354c67d0d511e7624687750f3948e610b82090a8148de14380250821236646c8367141148d69139224a3fb47f43f252338906009a918c12b096548be0928026a443196c32a84aa8d2f19ac2f685cb24421eac1b78696a44311cc28b866b0b961ebc3d987b10f0a0bfc91090aaa45b0cdc915c1d101d6062a914c0d508d9489e1b583631201489646f8367141d429e85387aea447485c470522182d60d4a54ac3631529487e3df862ca43b19ac2f38694a437086c29c52198cea12aa566c0d705f52b1e339856291fb2b342f38ac691b723f446d521786d60d8c48152158bc617b459752138bc617b45265211804e0c34903c4830cc128d651a8a4b1492481c515520d897228a23e6c275004d1ed63e687b4a417120c09790cca40f13bc3ef50cf86d623e27eac58d1fa928068ff83fd07f201f48678a01035e06b42728487241647ec0698f2f03da0442500ca01219e0ff40be84e1240e01f4906920ba4160a9a906c6b1057e0a1c33b9146a40f01f49059207054d482e1049204a40f0afc143867d228d47ee00e80a3050d433e03e83fd02fe09d48679119035a139407491870cae197c0138043240e0442500c3f907fa482c8fd49ef93de0d741b18a5a93df27bc1ad8a00a3f747ec03e81af035a1394074920ca41f029c0fb520da40a04440f69208a4170ff41fc91fb00fa05f40bc9205241300741048751054d47ee03e817f04ea433c88c81ad09ca03a48c386570cbe47ec1a99169039a07dc021920782b20ce22e5c5170bda172a53ac37514e92ef62a880c31779481614392038146009a900ce7723f147fe8fa91f28d2f1f9c34b48e191c20d9c50851fd8fa63d728fdc099004d47e62f39128a3ef072405651f586d623de1b188f6a3e723548f8c36714093cce01c8f32a3df03f407f8850901f00cc40751ed857e0bea8f5c6430a8147a647191dc9417281c1b388d691e7282c1b5836311e5282e46883671401236e46d83671415479e25687caa3cb083c1638286a3c727dc1b088dca3c3039408948e386c60dac1ae88e291fb0d8c1b588fca3bf0b2c30e51dda3ba23261b3835b11914776465836113d147664fe835b13d5473e0e481f4a00302f480046d7855e1b5a83dc0b320f53c5e0df8f16a05702f48154729837e1ca27b9c0bd1ee536d605e8db48f4315c43d0483d8ae620f28d7c0bd235d43be06190eea26300ec8984fe781723f9a8a0c43b2281472e21484f6a12b02f484a5091838a4242851c2b5214541f621a907ca0c70ae483150258556409235ec0bd0d7946f606f91dea36300c48ec51938382464a89cc4352271449e16191269f03035c7c0508d805e4232133c2b504cd3ce60608f389d9702fc7654ebf88623afa3f0c42d0fc113e60e384f88fb70adc3ed47d9807a1f623eac0290fa934d60ea8d34a34307545c247f3805e1fca8c3c1cb230d46562b890e4a13b073c84e47c780721f1a3dbc0b10f6d37860ea8de0991f155c6474e81858e3a02875d0eb010546161cd840a850b10342058025074242fc142517785024566055840aa2a3154435a514582fe139a885c17f21ff139432f8356a1d7027404f8281004a102a871c443059602b2853c7d30d0d41de0bf8d78a0b70c1419a504d8442454241fc577043e439236dc6db00060044637423b907e08ea824c681067240de32e8568a05b04f42b5502981761ad280ec65f0671404e36180509ff30a2c7f14ff788820b2c2e8861a8d6b20fc35a4feb8886076c353850c9f6308048c244fd8cf611fc27e84aa98c713f4871486b86ba0d6c4354b559c6238fc2df8de88cdf19bc334866d16a9) (ReplayFast.packedGroup 6 0xa1430c801f07de22dc4d488e10cbe11ec738841104ea027c22c844122c20d442d8864306de0ec402f87b515d23c0457248e1916e26a403e80790c320a1400f83ef1416479c13a82a511c2086c88b87950f522cc2505c079076e2ca24d4c2850b9523de34085270cc122de14292268f9313bc58842858c3246343568079116e18641f78285004200941858411015211043e4827506a240fc1b7807d076e458415283b10c86081c106856722e6290c47b90a7147523de50b89390b2e28d23e4c619050a0094208844100f222dc00f83ef11ee39fc85391f10f9123ee3de835091ef0edc47b45b18cb641da142c0790c32007c8f380790c320a1445b85b1135214bc47d49a9876e282a142c0790c32007c8f3828491ef442c4d44285850a22de30c88b7081e00941b5801f00f2479c47b49b99b9e09445e748b78d5a491c297807906d622dc1b189b900fa16c4152822f041a0ec418591730f9526e61b189b9076214547ea8ce12143162c4a849b98cca4282481c369137122de28a8363116e240a923c07906c60edc5595225860a45ca8f8c52711c241de32b82450ad92386010830b11c12abe2778b0891f70e6c20e8411054a02a4763903e91ab19741a847fb897a2c223e6c21f1281186603c9077246a1fec03c861911aa23ec83b83fd07f226b423c907709ca499c4068285030a1f3492548d586c601e483b88d5050923ee03c847920ee13941d883f907fa06149338aaf1042492a46ac07908f241dc27283b107f20ff40c29267155e203c92546198ff601e483b91f111aa232c4d6807920ee499c1f792250d5a23ec48186190f5e1f4c1da8f5d0afe23ba46ac36300f241dc46a51f186d647c2912d26b0452497290bc67f0cc145de10e897a916f199445b50cf860a491a3fdc07920ee1fec867922696632cf430c8b30a19f1fec03c907706c61ab490b8665219e14541b588b79faa22da855c43908821922470c6811ab11fee03c9077244a01e483b86ad11c20c1403c847924ce41dc1f78a0b0ff6429c46c868124c235443304f018bda1864780912894130c1433b866080f301e454883631411429e3328573214e186273ec30506b1338673e916a9413288c03cc6ad00f1275e4d682849183088c110891e850b0a1446049ad86c60dac4d649ab8f1e1d523e4ca0906ca26aa03cc079108e28f203cc6af00f1172e1b192728b8f0d94480407980f233842e3839b08221104468924124de496c1f7926f15520da433289d70b961f447ae85811249172e28b84730f021eb43e490ab22ee172a91ec36f21d1171e6708079231a171c8ff4a8f86c62a3a2e3c079247a171c03e8229054933866709270a4e70da44e45271a4de0d8c1b489bea4df49bc50249b186ca26c2937c365134d490673f836321430da44e54e7f93660d945084ce180f22af4920918d24b6199403c91ff0b8e01f4152821b2142338428a83631cfe255a670cb1f19c225ec23985ed0b0239e4401836f05fe0d4292dc3631575490655e8079231a290433291ff0b8e01f4152821b147224dc28a8e7ea31b0e6c2074abd94860d8c55e517784ca05ac17f8356a2170d94503478d8f1a1d5285ec22112553bb628986671dd9085e85e854080f3442c92d821700f249c44d683632217496c10b807924e2230203cd26707f205fc88584e50cbe0d4c164841d050206b403c801d22d144661828681067143ae270866091af0d8c46b49bb86d2270203cc079035a49040d749ad86d2231210bd25b042e442c93888c106d20d8c46248c191820d9446549a387424632468c59d16dd1dce25c8b088c33145c2f685c28807035c179428586ce49ba10bd25b0c321dcc10b836306d226ea10bd25b22ee085c468828508060efa3b9c36b24b618641b689a28c3349c492d86af22ee085c875826507de26b430c877306d227123b9c36913821dcc46246199196446430c49ada4e2496c8bb821721d609941b183ef24e60d944d6527386ca26a44608773a15a05fc0d787af09ca03dc3b98471091949c692d836706d649be1b6899ea2ef00840119176842f0e6c2058eb5042e0824934c5410b560ee292fc36311a92a9e3348aa6a4b7496c934925f23e949b61b188faa4bb0e6c92e526b8a3616742a048cf919e0d9c4ff5269a4b6497c8f95267890e061c2725265844222da931c67f0ac5498618290f88c331864501525f82fe139487f8487074209d492eceb50815496e2e3910b23fd40fe0c5903ea4b312e44875257860a49561c18350a4a708bc150525189722c32927c357249b0d440e9818aa4971d4401382290541491e1c08350a48b0e840798eb5082148fe33d8660a46f19cc2b6522f813a027c91b52098b2e15fc4c1520583c6226a2d8c5b1003e09d48ff91e79ce212441cd8109004d47760838fcc9db72b5c264889a89b33b6c26c4ab1892203948c44aad804610422d8c47907fa0fe42728aad23f616c4558807d02fa05e41d89205041209bc8a39209054e02b406780d70d621a248ecc7b5166f41348ec4ab1956211e42728aad11c52ac623c84e5155a47723ccc7af0f3245aa557c47909ca2ab483f83b10d5e2aba2d8c47909ca2ab48fd83f907fa2ac403e817d02f21ab41d89205041209bc8a38b37076e0a9c05685b1019e035c3da904d86c60d7452b4b378d5a01f48fd820904de451c1db82a7015a)) (q (ReplayFast.packedGroup 6 0x47ae84a82a100fa0ee428f91eaa12b204403e9303212a02ac143802524720ee40858ee10c8211148688506a12b20448fd807722fe4254085927509214c2616492fd83ae0e2a93ac10b1ce209bc05681ed25fa05a284ac81100fa0ee4012839d050e029c84a84e909c6068c0d2850f22fe49d284ac50d21294c1671c86931c3d4256918926e9a7f154484a4811a606147486185d704ee20425dec693177a019c69f4bbd8d26369470e8e1f1bea2ef46e447c98f922c828f3c25704962eca408d0d523ce00cc4085303a6064c14983c63d05414c1616582870c6a48e2981c51d0c6a1502980cbd31bfe09446e952ff82ea04140f681a8a5db1a0c24192eca5b70ebc96cc80f252f39c496d802692c325841ad83631259258696c892e927f24fc1b18960967b2cf494b8b0283f33fac286850703b207e2978d2f106c649da97ec341024e0582777c6831ddd4bee1b18a20a5f301f421052f786ea27ca97ac12b06654bce32f8334a5e32aec54884c315014a5e2618adca51b4a5c94652ef85ca24da57acaf309de2bd244cc89925d713bc44952df9b7e46e45df46db807a1b6a96dc10909211e163c2836306b627e23c2c785141d41c65e88e211ba235146fe8dad017646e40fe9070a12b36b45e88dd11c4e38d401691b92129433609890cc905b19dc416529381ce03a4330524394ce164c96c51a7813e02a40fb50ff81e61982416c3090669207e0e7850e903b07bc921481b839a0e2a40bd0ff1b7e09545df480d8cee4a4a405c33f06691ff62ef83550a3a176c22092df0a820e6c11491a70bf217fc12486af101a102431e82a30ffa01dc01380ad02fa121c272903b03b2073c0d5810524951ff6405881710361ff42c0881e8ffb0d743fe481b86ba207240bc82d102e207c73c8375103520b61b1882c901b18f48b0480b90160d6c40651a78a3a4b7c2a082290bb60e6c22092eb25b61ac4977851d0ce6183c8db8661004e039c8d380f1035e13940e790a4a5df14742ed92df0a8208a497586b107364b6c220861f0146029c013817d09ca143c33a92ed86121982975c39b088210248cd9161058a0bec04c80d3004e439c07281aca5bf14fc150863925bd4ba607684b08e53080439452e786ea47e2972c04101420e2c19952e3890e1392970c667162d49e63438f5d24f14b7e15282a100ee4b7616282faa5b7110432b8487004e028c8db861ea5b30d744a152d586c6257a87fc25304ba2eca1aac51d04f2175c96a817f21fe0d5416886a703b6410296ad2d50a3a09e42eb85db25af11048cc4a8d86c62a3296ac51d04f2176c2eb807d22c20ffc15282c50c7a08a417d809901a6009c0bd81aca3fb47f484b4a319ea21c1a43bca31143612fc43b52d3857e0bda3f4c7e921bd4b465188ee110ed4b3e2c6892892070d8c48152cd82fe13a2965c2931a914b261a08338a44f14542e1496b8b1616342c2896a95db0fc457647e98fd24aca4e3d227138d4b1e3408564a58b16344af479984ca1e6290fc797243d39ee04f8510870f0e1c0bb83529137226c2608b088f071e0c73d52c38c561cc26a8c5251aa14b0625c8b12a57f05fc1a952bd898e217a95dc4c11149356633f8d58a5731db4387491f86c60da448f441780da105a95bcf65089d1e663cc92b290270aac409497d8ae616344be52b5898e12e4449528d911a2bcc25f8ad29feb3fd43ca521586de2bc2760c0970ef613ca47dc30511f6416a578c66d08ea13bc760869895d72bac2778af0a17b48549468b3a93673d148a947cd93660da43e649b3a17a26ca913c363244d271e4e38a0ca56714542e252b1958a0d944f046bf8bda1afa957c36315914ab690985e114a1271e1b489c6a5571f0431952a980420442953c50309654a9622089a30821117e22b845ea5471e0c2e14edd804a122250bca1706c62a0a4d0c9a1254526ee76e89bb140d4a8e48189fc93430d8c4d04edd86ca3b7294bd29715aa12ec44552a1813e143a94fc0a908cd4a7606a81f7253702a4235529985c218ba4d8c4810cc11dfe2f189b089af1dfc26b5297896e131444949a186ca268294ac0b30da24232949c33f0d1d4a4618c8350a51f10fc8c2528d8bc22cca492d28b137e0b94492528b85c60b844ab52898b421592943c43f08152cc61048b30a50b06ac0d780c701054a0e09581f8a50300941dc50f78a3643da93ed27d114549fe26190af898e222a2e5d0af0d0d01e62e58078a4fb131456d527b86160d4293cc66714a149de5208a150986288a93ac12b02c1208621f850e901f208440752739faa0d42937d27524e649ba93acaf3160212f456952738972130c56a482186c62082937cadb096e2c4292ec4bd1429496e2648a14934b26941b28a02923724bc1b2891aa4970d04199524790e213045145227935e0d9450651f1857e032417b5117a22e16442c98930a22f24f42cb8a18a217164c2c08a4ca1db3f541a950a788ee48fa83bd0770982132456a5077911612f44494fd586160c340134f018a42086273fc1ab035e031c0fb4b31857e0a02574c3b7230928d628b85ed21da44a2505c59f0d1d26c68438f5c935309142b448e1860a0e141a948b7860a0e141a84847804e0c2c6ac461988ee486200fc01f147a211c00fc6af003d0a1611182211249007e30c918d050a007c52040799362283a00fc6ad00f2) (q (ReplayFast.packedGroup 6 0x31cc34c537f887e10229bec4f302e21bf43c451538bc6487c8a9462d8c5a1f04298537b86de08d419a47a58f4a1f9a9a8c40709c5465624184b09e8b47e47a291948f5714543cd87ab26a214ca86dc41b21b54de62a885471c5140a6156902886231e5c3b88539062212329bbc27124e14dd60e48188a6e706940c54f9d806e3e729b8c02b01be064405c81711eea01429b7c1c509324c0a9b6c0d1007e076c7e2536b858e02b29b4c42d072a0f129b3c0df036a05c29b2c1bb1fcd468607591a0a023071480846cf8fe61b3c3e351df8ba2477a9b1c51d0bad4d8605d8052a6bf148c415535d9e0608fa9adc5d108154d6632e865506714d5e5d9855117954d5625187c4a6a70c148595351a566086c13282a0a69f1a04257865d06794d36415827911a94d2e31e82a6a6930b2c8a391a48f4319ac3d051af884e46ba877c2b121dd428e0df90a298df04dc6374dd783b6375a464c363119146c605a91b0a11b02cc846518781c6461a7c1c2bd1f053cc601c8f30a11306e4844505f8196417a8e4c03923914d1e2a8913b1e7b3cf411e4c6f836e4c0a3e2c13d235e0f5475c87c5002a00146374ce980ce33a29a2c7970a71182606a8f588c0f181c3045343858a44929a0c09d013e187299fc5d71d0215b299ec12f09614cee0978338a67320bc8385337863a198299ac60324c54cc632b865901e94bc606280828daf02d436b52db8a82147c1dc49eb86ea27aa822c65d0caa0cda7bac6fd0d893ad62b08660952b11cc246480f89c613a484081d5015912be3408568814b4bc41db9271014a49ac11492db25e1029605292f1095e203c00d80a1208a0d047ba810b21a20632407d27125e212bc1d78a9526664a5a052d27126624ccc1aa92f1075e029494b801b01323ad2052d2f1075e49c4998933305e20bbc40780a4a66714841148540814b4c7c1c180a501594cc693884af152b190c54a532fa3ca4cac2b2532da4720a1a995c5f90c0a0a1a994c09d241d4c9e0e4818ca64b06c40d680e502214c8e2a48966979337241268bc8a6431a0c09584b0a4d31484934531f804e05ec876531d860a3bba4d8c68313614b860828fcc8cdf19bc970531b854a0a9c1778286a63308ac1038eee933b0d6c4ce53178bf2175a903c67f240d4c562868d35253f076c1a94d3f814e02a494f8d3ea62720bc8b853118876143a7bac1ad1eea06ba987c15b06814c3632b8568a617191c21052e382fa4b8a8b8c47f22e12c6e0558b1aa613147493585f92242175a94fc09b253d4c160e881329637027c1794b07804208aa576cb0715da2c6a934c02524d14c0e06e811aa5ef14742eb85db0bfa4662972c2c9050d4b7e2df8268a5b30e842044a8f86720cd40eb81328ffb14743fe487f951e2882436c87f06c621b273dc09b1cf54a16166824890432084274527d85a2188293ac4a319d147ee1a388589f233e441994eb59d6a009c23380a31a7d47ae243817d23aa479e94384e8a3ab138c272840b02fa3ad28dbc0ad10ef13fc0bcc17909c920961b192f6895f12bc97883af104a167443b92710b3a49ac03b829b11a21814301835702ee02b434091b690ef19648db8fd4904b49c4257835500ee4bc41d783b7104a21dc114829b053a475432480a508cd47568ea835706a205ec1c08eb50c41475618691d51fa921de41292f1075e150429092d8814b029494b4825895e4bc41d7853f0c860a8413a92d8895f12bc2ce926b104a3fc497883b7075e020c04c809b013e032494b86490042082c2fc8ae910ee0634942848f11ed2096257859d00ee01f4468860308ce20928ecc681105e19828eaceb501461882498c95106c624c28dcc02b00a112be257836506d228123e4c7c9174e46e46c9511b867242be0778660a157027404d838aa12b0f4c1f08bcaa0e31a0c90349b78a3a176c7bb8540895f12bc4df835b136d20be183882ea08b010c05192e49b8b048c0b04d77813a027c31047c9a3ce4b7a257c7c9053614fc14e853d095e43543fe90ab15d11ff63fe85d6905f0c2401347f58876119a257c7c9053640bc14e853f045212bc1d7882f08fa39c475a80a30fea34fe3108648905f34fc76f882e977335dc6e2825d177135de1298255178934fe94b84910142029488d81a51fbd1ffe01987fe977b0b3c12444af8f9214fc03b807d219212bc9378bbd08ce10ec8b24bbda2fe1ed45808b21a15e2b4a257d26f104a119c21d84ae904b45fc8ec4811807647523e4c07d10221f2486a839b15d2103c21f847909ca069424847c98f924bc41d79095104a190c2a08521105f20bc94b487788f213a40d290d0904b1f2497883af0c86150432a8521104a4a5a3e4c81100fa4c0c03b82a10f9248e482286488f93204415091fb25e20ebc84a93030a761f2413792968f93190415091fb229601dc8bf818f10ee34fc6bb81a5034e123c27483410a0e11140568b2103ae2ef483b87c8977b37445e88dfd1a021eec6b94b218a0e2ef4838889909de130459050719c5e38f421890709aef0a1c10a914b09220d0432b92749a7f47ac1434bbd888a34fc0569305036610a45de8dd51b622f547008d77049640ae0a4902a90ef0a1c8f587cb06c621da93ac33926120cd28f5c21522e534fe6e88e271a7e38f2580d27d160141168228286a12b425415091eb0216190c2a0865b0921) (ReplayFast.packedGroup 6 0x2d6c1e88257005a5092a14c20f040e0a929b6c43326da301aa13c1cd19cd509605e80528b37166c1e35423818618ac22a542181861d643b1843507aa1152a0fcbef0f1b0c7c5fe459b8f1a166a397c2b704d21cbc2f943a1887e0e82a0ec31917f93bfe01d86e51dfe1d7c00b83f6a39b01a48e6541b81d644aaa0cc3cf00bd505e74f8bfca82b4e7c601541384a609446048b5b182a46861f58c04982b154421a80c30c52503c5ad8bfd1d3e2fcc61c83d10ece3cfc1e383cb072a305424b8c032342301aa08c551086a3cfc38b83c7002e1fe2a07c0c3057609441ea9150a73f10649cf540d839e301a9b6c42726da3012980c31b17f94196001800f20c949fe07791d8a343077c0db81b517de419e5f881b123411146209845117fe06fc5f8869d1a69114621f8085012206cc353902724fa0e2c31185bd0ba20d0c2288bf920ce1d92877cbff06562fba60ac0110562030c213803d0dca1db460a507da2962fe260ac0c316c318a422a42eb884e00f41e9927f16c243bc12e825316b62ff45fb8e9f06322fcc5ff81b905d643c40088c1485d749fc5b090ef04ba2d6c5fe8e9f17e6094c5fb831917fe06e431480c305620bac1448427007a1d5479f878f1e8641f403485bd0f7a2fe25b0cb6104ba094c5ad8bfd17ee3a7c18c8bf3071e2ffa5b0d27f056218a40618b60a4ff0f4c31480c3084e1cec3b68454a29f2ff40aa8f9587b22d6a7a5c3431ed13b367d5802698e33b345fe4c5b9e322c860aa8bfc8aab15642aa4b0180ee06c24f4cb01164249fc264888c86bf21ac1af836513d12d465a88c70972f2e5c0a08cce953305040a3814918b5283e05c8f4a92032a6448080ff141d21e641790ca90d70d8c1b4835d136921a6435887906c621a2693c13d023d324e05b8415084a2e9c0374c8b836e127408f4c39884e0f4422a4c3580d2349a617c1a7022524e64ac836312713096058914e929b24ec1ae894c977702f41ef84551f2a01425d3cf6508a12dce8a5914905492dae36f91c916c700541e24b5f96be36bc6e9824d17a52d7e5af8255049e2e9a5afcd9304b62eca5aecb6316d62d7c1298b5c96d7095412e8c2e96c730e461a8b62902f205c980485f90be255c0f188ba96d32dac5b48b7304a2324a5d8c0f103112da6645825316d12e8e5dd8bb1184a2e8c5dd8bb1184a2e92a05c92f118225625d8cbbb04b2096c1278bb09747094c5d146cf88261b3aa04c0250779485e23b9216a5470d0419b4d9187e24a8c26a4d27856a3cc2645c25504ba322a63dc6590cba158a611cc7b184606546934c2584aa097412d8d90983f307c61250378cb240daa03c0b7082a1142a02c19303cd500e79f83c69f7b1d5c9e647d98fb23ef48c9539d80461214274939d09c5500614c82c306ae074c056516388420fbc8b153ffa7fa09d493953fd804e061c87653fb8a3a008c13c830d105640bc1ab8441030e10229fcc27919ba4fde15280c90101323e8a58c8f0bad4fd6220900ea7e73ecc2b253f181ba04729f7c41d010145de49b8a39043e269a4ead02107790a16142917713a93c8e7918974a7db1d343bb49ab93560f2a9f5cfbf26d122261b18888a7d30ab411c53e780f60a9a400c0b726d2105440053e583864c0a9f1ca2927c30d8c54e490d89862be244ec4c71139237e48680fd11bd437e26388a09133226445249b39366437a116c27904fa08b22e5c5170bc215e42e553df80ee0a9a3d5c2d50f550e861d084db08214f7694980269abb13a46ae84e2a7b709d41ab53d391064d0e1b18870a6734ce401352ab88864d0a94fd2ab0a71371e0ea929e9b3311fc96c4bbb9b322eec5d74d999b3209441268da29b33366412b8dc69a4306f40e08d20a78706f40da81c119b14c5e01b80bb0556025a8eec479060a061c8ee514d88ee4c827fac66519c111ce23985150a620fc47fa447588ea4532875d0eb06ad3eb622193c29837148c98b4b51a7a62d4460d47358e2a1c5c35c87351f594f6607280e909c94f5e2fc908aa7ab0b2c30453d38332306a11ec2b904794bce32b92f29a7301a40338d38a2a310d48a853d1893a31ba9e7c0b100a54f360dc80c10dc934a6165828694eb2a9453a8b1c984b3004640819318e9306e612819118352d460ca8d2896972d445a553cb833206546994b4b9696261c4cc8571131d2d465a893cb130a15e44c153cb8ae616144c64b518b0216342c98b4096972d445a5857d16852d462bb858916a14f262c78b4a986b094461a53a9805a4ea29e3c25d00ad4f160168050a7870b4430e53c18e1a1cda8e1c14923852de60a4813f16f14efe12483211de14ef6010810ca77700a403753b981c2046a9dbd14704fd4ed621f84df23314ece21f9198a763083c2ad8248a75f13440c553ad855e3c3a9d5c5570cc133160dc8cc4a753095c02753a78e1a07aa9d2c49d09954e8e1ca842d078d4e860148050a73f10e48c2539d83aa0622118c53d04611c9e5fd8bf50e4e2fe29cdc02307753d9e0db8f6702314e6606081e6a72f146c2cf8540a72b033c9c9c2c105f54e4673f81cb03554c160759304a71f03340fb538da1520f1c9c5c011002e3bfa3e1c5e723f215f417287c29d070b147d48e82a7130f4422749ab935617ca9c3c40109d13f467e88230a70b19d434753838a4a15a29c0c65b09ca13a41d1928698e7))))) (q (q (q (ReplayFast.packedGroup 6 0xf241e58009084e015460291fb9d122d6a42ec0a70492156c604809b23f6217460381d9039e2fbc5f98f190e4d21766008433092e51e442e813117dd47ee0eb81db17de12cc603849910b93fe65ad81b3040e2fd4016947b1ff22ffc0e681d703a6076c5f98bef220a301c05c8499009e3c2408d4ff996b6081ca3d820f17f208441b78ff917e607245f8835923f53fe61078bf9056a0dbc5ad820728f601a45fa802d006e06cc05c804f1e4a1b2c39c8ff917f651f479b8c07181207643938beea8fb10cc600547b97ea096c12b8c091e6e2feaa3cc4990366029c12485430ab63004604811f07ae1be43ab8fe2a8ef412c5ad81351ebd4ea63bd8752a09744540a481cb17e53e0e7c18bfa9fc7128c1e54d278e4e30245ad80b917fe349c5fa825717f63cdc6058f3318013cde04d855b2096452c1524f3383660af421a8f330946301c0ea8bf1220a019c7984f33a3923ccc0348e8180222fe41e685432295349e3938c09100f081c7f9472796b602e45ff80a1100e302c3938d2704b62fd45fe820722920c8418a85430abe300433083db28f6301c0ea8bf11f0e1be475c87570d923b34028848700121ee41e38c05085a441a693cb5b017206cc7408bf5005a3e8c0278bf10d8607543778c070932349a740cb5b01722ffc60083db28f6015c60386c303aa1bbc7c38bf08e4f201c6058b5b01722ffc0d980a9014e2fec157838f04ba3f7479b86910e8e1ce41bd8fe305da0d0c14486231d0218745fc85bd068e30043938bf128f60754603480796b602e45ff81b328ee51e45f881d5180e1a4c4038fdd17f53c9e9d48bf4900f2d6c05c947917e20754603947717fe201c12d8bf528f63002403cbff180e1a4c21b80b90366026c0538f370f1e3e0c17d85430d5a45244038f2717e93f7605c838f04ba3f741be547b817206cc04d80a707b6128c21986db0f8a0af415782b5180a302c5fd8bf90c7e0a5c17b5479a8ee2d6c60084351e57038403381b31e5551de054809b01422d6c04382b7057a0ac45fc8bff17f645a40eb81d317e62fbc5f8813d28ee2fd4016825b1f4551de1c191208e7702f47ce401d841e2fe41038bf5003a0adc605873b2076513660384a318011cee15b8c0b05562fec39d944ca8eb51aca39d41d17fd51ae15782bd28d551be15582b728d72fec60580d7087a3eca991c045007a109c05e946b0d861b1c3a68f1b28de4c8c5f7823b17ee0c648a58bff28d22fe211dc3db04aa152411d5323808a51ac361874d28de111c1ed856f063e2fdc1f68255264551ae1ea80bd026a4f1c02b93c517f609545fa8bf7040e0c7ca358beea8e312745f7546f826a2d6c1ea80bd0a861ee400480510d9a1db47d08c03084e0f2c2b7844707da4e2424b8413180e4ecc86890d2a8db10fc603546b817a0b041e98043026a109c18c8321062a09245ff8543038651ac5fa93c50d861d3437787b9002a0462a35c1c31d9a08ac06d8297186a2fe2a34c1c326d9519e5f780cf1e3204d416082fb1d12188ca0b8bf3180a3004a32c0c1191630e43b686f8a8c7034c7e9546180860ca43308fab01de39c4244545f872a0f1aa2ece891809516e0668e9288d310642345459868e05caa2bc1c3007247047a18f490e2e004c11f51c1801a003c8e05455859a30545fb545385520b045fb8201047e1bd48c85451836e514239dcc010ab63024057809f01360274a298b5b01a2510c6028bfb0c560aac145825905d21cec3b68c38a8a730042ad8c090a8602bc04f802d07b6096c0298c270d861b2c6018f5128a61ce45fd82ab051643cc17485bd0c560e6c60284190815514e06b8c052876034c5f980d7180a02bc377874d0a8601a460087b9002a514c04882b517fe0cac5f7813d023142be07690aea8a700dc793879328a32fbc0dc944f86562ffaa1ec0d728793c1e7838052a89b035c602943b1802034c5f980cf16b604f40db8069006e035c60280af07aa1f1425193c5180e1b0c36686c70f261db49b682b717fe302c813862308a93a2e2148e8aa037076c35385d12035512ea0e8bf6a893005400b811b0dea08e2a23c7530eaa3ae4781811b002608e2a22c5430a92187c31c8c08a88700fc06780aca263301c24b9130a8830d0c0c78188a263301c8a7874d164204d405783c5002200245fe8051063e0c6c3638bf722622ffaa1fc1b9055e1e4a9b6c069056a3d0a590cb21287e054c5fe4fb9855a0acc5fd8fb917f12c860a8943b180a2c845ff8c01086a4db41688c0aa87f05a418d8bff164250f6602943b884e3002590cbf31642035c0688bfb16b605a41c7831f17ee09444ab4b21824e010409a8b2116b605a418f8bf71802022404a842307b210d460580ad05960b145fc8bfb0402094411b8f0700ad50e6126943797fa0c7c5fb5435840e3b32a18c31f17dd1d761e880c103be0e5401e842500d600fc83c8bfb276250c43ae87671e8606e40dd81b7036a2ffc6038bef17e230e421286230c52302c81d90f50b7a0fdc26881b1245550ce0ec8132a8633cfc9b48493286206dc0da8bef17e22c849825431a76200f4035842501821e4c3b183951e7e0f1c2a180c11872188c31483e900be16e4605809d013e1aac30f53b185520aac15682b117f22fdc9d88c0aa85f0f1c2a48c08a85b2fec12b80c3056218a48a582e905162fe2a15c0cd2226) (ReplayFast.packedGroup 6 0x1a9c80d84870a21412e5fb82b317f20aec60585d1180616f415c8bff011a0d345f88343012a036c26991930e0a1d7c047c3f7072a3002046cbf7055a2fec01a82a90032510c5ad82b917fe006c8938bf31f7230141598bf90576302c04a808700420a1c85d83090d4e412c60380ef17de4d54600401997ee0ae45ff82a9006a41f41c582bb181611046018c01072a110c603801b1f7230141598bf9055a2fec15c8bff012a023c04680db00460d0c7ea834d17e2134c8c986ff0e0a3cfc3af83f70b7a3d1c5fa81fd003200b45ad907907a250ba83ec2bb181611046018443180e0acc5fc82b917fe025404882a901b600843488611050e0d0c1a68bf109a6464c382879109e93ee615d8c0b006a10f47dc5063a8de0acc5fb504b8d4a173c330502d838e0c6c5ff4ff9838a071c8774fdd83763a2a793c5bf17f116ce2d98b4b181116c618385b111ed181e162860705f51d163488bf3036e02bc5fd82cf006a011409e80d917fa0c645ff946b071e3f741be8c090e8a156c36391431e4d3d6615a8bf8801b070c363803901424db45fc86c30e9a045c00680150f260ae41578bf717f6519c5ad8f5922953e0e0e18039014204f47b78f830d861b1c3a686ef0232005460084270f724db42a1907c9f07028484f4f6f83860024002802d02322fd437c91490eae3d662a187b918013cde21582bd1e853cce5ff81b917e6034c5ff81c317de06e45f9803502a607da795c25126c1396e16294429a4f0b147ac4c8b84a60fac6044ad581720524028491d8bbe035c2b386451d1e02ac1f2846c911716fca0a485d8e3a3c6c3ab86c3078e002402a42b7856e4b7a398c06905161cc23eed1c90789084601a82a90562510c5fd41299e063ec2050c0bd0182217201acc01014200d4602821117de0764603947707a2125c445812915a9028601a8c05084e08445f781d117e2019c0d980a117ee00ec0e58bf30182075c5ff82b9012e1dec7a18f3f03b2301c05480a7079e3a2c311849723960f2c89c86910a86187c6054211806a301421380a117ee12741088bf3282e07240e68b5b17e22ffc05e87dc842300d460281b3018204fc09686f30e164e641b381ea825b04fc6454035a3f630041088bff03a62fc403381cd17e602e40ed8c0703ae2fbc8828e5b006a30240508bf70366029c21984a30dd6204493a8eb917f60acc3648bf91f1a04b45fa4211806a30240538d27209608445f781cb17e602e40d9838f03d608445f781cb17e602e40e88bf100ce076460380a117ee0ae401d81b30e0e51f43c94211a09602845fb81b304223dbc08f8bf103aa5132108c0a117ee00d460480a70dee3c0c10882511a4d08460508bf7006a30240d980a70ad636cc77e80bb17ea2fe45fd812d852e3e0201ac0a117ee095401a80b917e6072c0e481cd17de2fc45ff904b025a418c75c80070d92084201ac91d01422fdc12a81b3180215241ed938d05722ffc72d80351db33c2402b4e5b839a075c5f9813d17dd252e8a38286923b02845fb8255011224744a1d47d180d24760508bf7036607640ed81cf17de2ffc8168bf2916b02fc05d885d97e6505c5ad40358366075c0e981db17de441401a8c06842301541ed8c00825b072c0e48bef1e3e2fc2050c78d0142300445a941717e608446058bef28ce2fec05f8f3328e502865f7812d03662d6c82580a10172252c8978eb90d92015c42cc3d9180108465f7812d014e084442e8c01116a2d6c09e8bf30392073c0e68bf1220a301c5ff8859202122d65f78727a82e04fc5f94211813608443938f1884232d6c45a8bf30422503245acb5b17de077c09e81611ff108461038bf5005a083c5fc8069042204b40d9809b17e607240e68bf106b22ffc1a382b5116a3cdc72d8c09180a0f8405e84291f3922d65fc8bf517f60a7c145891c90b31bc437c8f3b0eae21640fd8207041e2fd45fc826705120a2c76c8bfa90b309242a1855b1802302421983db1fc502865f981cd17fe073c60381c917e204b405380a1049221742a18c0b1e3e10dc15e86f71e561e3c05d8f8281432fcc0e68bff03922fc409680a9014e0284108820f17f20d641a38859103a22d41b38942929712746004727a82e058c09a8bef025a300424e8727096625d2393c321062a0c6409680a703aa1c9c107914b234a217429194390ac51c9e0ea8bf117fe2fe41ac8347129504b604d872717de51dc62d812c8e4f1c9c5ad904b025951e637c875707951c9e04d87272873026c7494d279f1e2fea393c117282e2fcc604946717f63c6409a8e89180230143159464825b06cc0538b5b0e4e3024096914322962fd4a3d8bf904ae50e46058069056e2fec5f78bfd06323e3c6938c0517e650ec05e81c9220a3cc2096c72718121574a3c812d17dd51fe17b8bfa825b02841228329025a3b32a3cc7271812156c6058c01086a2d6ca3c8c0703b6073c6938bf2a8f330042518c0b0a8606cc08f86f90eae3f8c1e6804b002200547988f9b857a51ca393cb5b0366026c053947904b609746038bf517fa2fec8a1831f06320c541908bef17fe1c9c5f981c91db22fc488282fb052e3c7c60d8bf90de21bdc1a386fd0e8e464c0b98f9b180613449528c0aa8f307640ed81cf17de1c9c5f9485d814e09242ad8c091802150c0d983d710ba049c5f7849d023e1be475c87570d92)) (q (ReplayFast.packedGroup 6 0x120c3a28e7a811b50740464fef8d4e39ea046c08d18123fbc05088b5180a2fec1608f8e9fdf0234604855b1802302c638c43518e13ac66008c7180922fbc03381bd01b6006424e8f48811b2ffc0b58c0100922fbc00d80350ade31c416784f91d62108c21380ad180a444c04680d117e61b0c5ad86ef1f0d3ac6024816b0ade31c416784f90abe150c5f781bd00ce300401c801901b6008c00d80350dc61b943c980970e8e1d5c3618eb9202246446038493088602b404683d3078e0e546018eb10d22144424391d89d63428c1bf8bf9068617448f24c71a66231ec2b1865b01e9316e1a68bf8923b04f45f946f58dea2fba43ec051000e08fa393c70300a51c561288f2b0e07001c11b46f58e4e44545ad45fb84aa419479643598dea3ec2047c7030e8e1cb437f87170402099c11b82df1fdd0126600808f0092302c1678bf706b20b2c5fc809d058a2fec77e82510bf50d66047804918160b3c5fb803b01d62fc41688bff05962fe41a38201058a2fec45a8c5b0156019c00c80db00461c5438b8f3b0dfa3d0c1368173085a16f4825404998b6023c0758bf100ce00647588bfb058241f40248c7116b630045fb803b086a1b7405080b9180a24745f94049a0fa1c540478eb117f60b045fb803b01d62fc41618bff057e2fe41a3820101da0d6462d80670032402436e8c010aa21fe46388bfd16b602e40248bf302a621f283ec0eb17e2023c7588bfb05862ffc15f8bf9068e0b045fb820118b602ac00c80db00463cec37e826d02e616f42df904b89a210446014eb19d6250da77fc55d27553ac6758941318013ac6804803b116a316c04780eb17e2019c00c86e30e723c0c7588bff1dfe2d6ca0b8bf31d96189c31491a118113bfe62d803b01d62fc403380191e8630041ec94109d630b245fc82010ff2300262dc08f015602740758bf10032006c04281c1036a06fc6038bf317fe40eca0b9127059a302c5ad8bfb17ee0944600894387b2454239bc3d122a22d6a2fdcc5b16b50bb612a90851811023e047822da6022ffa047c78d17ee00ec0758bf100ce03b400c80db00420dbc0df822d09f20bb4380808f0846110c22086e51802301c601875f09a6464c1ca834720960fda047c2ed0e0208b427c80eb17e206fc1b7878d17ee019c07780ed0032008401a808f0a8615546008c090e521cdc5fc8f8d0bf616f42e88c07180610cc2698efe8e6f06fc00c80db004608041a391cd1e5205cc216871509a2300c79d84110b7a09b2394c03504a609545fd944316b517ee7c685cf0ba219842748942811f006c01a80ad05da1c0411684f901d62fc40df836f0f1a2fdc07780ed01b6008c01085fb011e1ca460187371f1a3ac45fc84d128b11ca6011822d011e300427c80eb17e2019c00c81bf0f1a2fdc01d80ed01de006c01a80ad0bf61b943af86e30e5a0dbc06d8021072a1ca47c68bf904023c5c1b682668e5300ec01a85bd07ee13444a186610b9e1ca24a1c6a309521442047c22d09f203ac5f88067003206fc3c68bf70076008c07680ef003600d405685fb0dca1d7c176870106de036c0108c071286300c2699193068e2fe47c685bd011d250e5f8873709ca104239bc03b0b7a1744394c72917f117ee4a180351802109c60285fb085a300a2fdd07d08c24a1c8bd85fb0cc212a428742ed845a13e40758bf1037e1e345fb803b00ce006404b943b01da03bc11680eb17e206fc03380190f1a2fdc01d84f9012e006c01a8423015a51f460387370e320dbc0108c0522263f1c0688bf317f62d6c1c7825105da188c600842d180641f42a18f2917f217447c6507d8c36187c2e690638d46198227cc01b006a02bc05080ad087a3012116c0eb17e21e345fb801b006a302c11680af014202b4602843b087230046038c0309a6125c27c504b8b7a3e345fc44f9a2764ea427c422d845a302a80dc551180108b68048c0117fa1e345fb8551007603ac5f88067003206fc3718f0306de03bc076802106463ec411f8f2d0cc22fe40fe9413234a2fd45fd851d045a4482804c43518013e361a98286811b301488980d701a22fcc5fd8b5b027a0f6c9e340199f1a302c600808d0032025406d8035061240242a1855b0abe182c3068281181241c4077848717de1444603901121221be460187570ba23f8c5fc83d320c63012804c01905523e6e01082489f1b0af45ff941d0031023600c808d1f36302a7accf8d0241023606d808d087a110c2208c051802301c60183d11eb22fbc25190111f1b3aec9b44f59803203ac077833106562ffc9a48f589d6b0c24075832b06a518868488bee811b00641548021011a0a1c5fc82b528e50236154801b0032008c0108fd5011a0924140c55f1d690236011801b1faa0d0c15480db004200d4077848701e6120c5f7841117e2300c046854318020d4c3ec9009180d02363108385234a39f200cc0870552036c011801b004200d45fb82bb05720ab41598c0b17fe2fec5fc8fb9180a006489380ad28862fcc5ad808d06863f541a68bf120360a047a3875117ea43d430e861b005a093460386a5209603bc2438bef082204f46018f8d1eea464a825c543012a021c3308555180230241ea8c272002300c209917aa0372fdc1598bf905722ffc046834d0046006c7ea80190576302c01080350b9e412c603901b0906484425480f4a037) (q (ReplayFast.packedGroup 6 0x28e0dd9134811b0e3c0f5404981ae349a00dcbf316b604f40448093012a0124021801b17ee2fec0468bff05da1c6a046c0890126010c5fb80a3084615ac39491d31811012601a8049058a3f1a00dc043003501265f98b5b17f604f4044809300922ffc1c78f6703d6001438586c718020f6456a404997e62d6c3dd944a80371eec5fb4019804630040468bf101e203cc00c8423086a10cc2168c0b180e300c26f84110b9a19843518d34803302345f8804917de006406d801b006a05cc60384f9024204a46058203088602b411f8c0522263f5c0688bf317f62d6c09e8b80847f08fc1bd8bf2847f04a46058173180e0d645fb8c010032006ca0b92ab07a22d6c5fd823f0eaa1d5c78186cd0e2908fe600835917ee0f4400d8129181605cc60392ab17f61294a0b8b5b2052150c0248bef003200e427c8121047e080c80a8443011a2fc40119369078a300c00b84df08a21022252c12918160d645fb8173180e006c1bd8bf3282e4aac5ad825117f50dee09081291816080c0b98c07047e13e40248bef0032036c0db84a4825305cc6038121047e13e40468bf1180201245f7801901b6006c01a812917f63f5c602837b17e606dc3e28b5b2886033c21f8f19180604d403586de86f70dec0908173180e006c0468bf102522fec7eb8c0509f20d645fb801918021544a0b912501a60f445ad843f16360bec89c824d1806188c3aa8bf50f1e0a5c79385f286f704840b98c07003602345f8812917f63f5c6028c0106b22fdc2a8823f09f201245f78019011e06dc5f994170e6d04a6600835917ee15440b98c07024208fc27c804917de006400d9413011e06dc5f9941721262d6ca078c04824313e41ac8bf7180201245f7801906f604842e98c0b0aa2515c5ff82c305922fec5fc941328aa3ca4602871d0eae44ec883412189f20d645fb8c0100922fbc06d8085116a2fec16282bf0242302c5fc86f70aa204a22e9c4f900922fbc00c80db05a20b2c5ff8bf903863f021bdc4f902e6301c0468bf100922fbc00c80db09be300c035837b0ba6302c1688bff03863d222e9c37b011a2fc40b98c0709be300c26884f906b22fdc600804917de00642a894571f6e2ffc2df82c917f10dee27c8173180e01245f780db010a22d45fd82c5057e04846058bf90de21d6c0468bf11802134426f87e118050d660248bef180212741ac82c117f622d40248bef059a2ffc0e182c717f201a400c80db1e910d660b98c0700922fbc00c80db047e13e41ac8c0b04063d240e1947286b313e41ac8c0100922fbc06d837b16b60f547cd854307961d4c75c918128e513e6600804928e10dee0468bf101e6300402480230036008412491d90aae3024a3382eb17f50d660b98c07047e30040248bef003600d4602909308762fcc05681b701a22d6c09e849d02e6301c0468bf100922fbc00c80db0dbe01ac601832d89be142a11fc01b006a02bc05080ad087630120b9c17317ee08fc166804917de071460084a3011a2fc407980f10032036c1ac8f4900d201ac5fc8c03069a47942e9832d0cc10d660108358847f05cc5fb8021047e22d45fd82c106b318242a18248847f2ffc11f8c0101b601245f790110de605cc5fb81c5094602345f880f1007200647a4936d17f20b1c1018c0b066e432c33e8693108108fe60080db00922fbc80886f90eae1bcc0b98bf7038a128c01c8019047e3d249b68e80847f02345f880f3116a2fec16093bf0a8618220b9c17317f6300411f8c0b0aa20d640248bef038a128c00c80db0c1247047a44359980201245f780db057e2fe41ac9010847f05cc5fd804917de071460084a30032036c16284f91e92080e0468bf100460084034806b17f2080c601417380922fbc0e28c010946006406d88b502e62d6ca0b8bf306f6302c11f84a5827e1b7a11fc02100d201ac5fc8c03047e0f362e88d2886f722d40248bef038a30042518019068f1544a09808e847f02345f88c0100922fbc06d8343069a2ffc8088fe106f505ce45a804917de071460084a3011a2fc400c8023004209440478551181605cc034806b17f2300c1658203888217441438187082105ce0248bef0032071460084a301b6445436f408fa1524e2c1e6408d811a080c605804917de06f40338c010032036c00d8035058a13e404780ad2886034c06b8b5b17e6301409e84271e61023e1018c0b00922fbc0de8067180200e400c84230882110c21e86e51806301c6028757072a128c1e883c4811b2fec04788b5011a2fdc7588c0100922fbc00d80350846109c0568c0501a2444c5ad87bb17e5023e45a8203181602345fb804902d64cc45f781bd1802006406d8023006a02ac16882cb17fe2fe41a3808f1d6205cc219842d09a2301c60184110c264654288420384062fec45a823e8407080c600808d17ee15440248bef057e2fe424e9452847f31c46004203980210d40468bf70aa201240b58bef037a019c01c801901b6006c01a830901ea11c430486e30dca3cc47a48f2d1e061d5c25184a5282608fc6038bfb002e07f41018fc7078e1c7c602804d07a6098a304cc0100922fbc06d801b006a02bc05080ad180a10ec21c8c072122300a046c021011a182445a8c4917f518260b58eb1180201245f7801b006a108c21a8433084e302c6038c05059e18247e380ad0612034407a8b5b090e) (ReplayFast.packedGroup 6 0x128ca184173825215246004129803a2d6c094804317ee0954402801d16b604a40218bf704aa05cc0208bef003a2d6c01a85c10fdd05ce34080430ade40dc02083390ace300400e8b5b264641b46024129803a2d6c00c812904aa096c5fb8bf517fa081c1908736825308442b781290ace04a41088c0b0ade00d47d98423180231ec0b98c05087210eca3a8c03180e00745ad839502421d5c366806b07b600d43408ff904761aec02a80b9026a339c5f94173803202840b98bf5040e1a047664129803a2d6c0948bf70b9a45245fa820302e63002101c01d16b61e3410146e59de209220b9c01d16b60f6c0168423184e014c60186c3087e1d346038fe3283d04a61088c0b003a2d6c01a82bb025202b40b98c01086a1882094c2bb003a2d6c055842302523004310c3db0d6904a600e8b5b1e7a04a2108c01d16b600d402482c5180a02b40508423088230046018fa10eaa3c0c31086a3184e00b45fa914904222fda351c01d16b6095412d8bf722922fd2310c0350092301400e8b5b0882300c6008fa10eae1b343aa8f030886301c21183e1014208445fb856104761e340288bef026a1706673891c847700745ad8019000a00b45fa82071d9a0ca43104211803a08ec5ad401d806a00fc1088c0b0dca00742e08bfb058a1cc430180ac8b83517400e86e50a8630041088c0b0d46302401f8035084e0f4c3158745059e02b422085c118061d9c1ca9402803b1b941088c0b0d46302401f8019019e2fec38f8bf70ac2007412c8bf517fa081c39bc3151d99007638f8bf70d4630240678bfb01a230143158c0107a6109ca0b8bf3003a2fbca11876b0e723b2ca27401d8e3e2fdc3518c09019e2fec0688c050c5630041e98427015e1b942a1803d282e2fcc01f8019036e508c3b3876b0ec63cfc39c83c707963b2c008839517fe1e4c601801d23111c7e60086a30e3e3022372cc010d4630243728bf70e6e1c7e04e809f019e03443948bfb0e3e301239bcc010d4630243728bf70a920844605941717e600fc01a87370e8a2fec02482c50dee30140568c03084e0f4c2218395180e0f1c7468f388e8b2fdc1088c0b0d46302401f803504a61d14056843d093e30123a2c6a31812094c60085490422302ca0b8bf305960b445fc8bff1e523b0c765473798021a8c60486e517ee15241088c0b282e2fcc01f80350c461cc45fd862b04a6301421e80ad05a22ffc1c7895a8e63084496e8c0a8dcb084460586a31812505c5f9803f006a0b3c8a58bbd228651445fc8bf50dca02b402f843d079e3014a1487310c4618aca3f47318422302c21e8c050886301c0508069180200f474582ab16362fea372c069180200f43518c09015e033c0688bfb180a0aac1458259084e4b0a108c6a3181208442a28c0085d30a2c174421184225172371c2b11e850846398881518021a8c60483d30c4a028421a803d282e30e43b3876d1e7e0f1c1e58395092e12746018c0717de1b8c21f82110dc91cc660086a318120bac5fd80cf07a6189405084350bbe00d42b38fb318721d9c79f83c707960e5424b946d18051c9e1e9842703d64ae4a11471f855a109c1e9854928461d9c79f871720651a8e600907917f64ec41f58c050142505c5f986a317de174e21381b7027e0f4424e85d300222daa2e9c13f07a2174a37bc4411cb51b8e5f981bb036a419c60346a387d22ff40aa80608c1306245f845d3836e12743ee45c1a82e2fcc213844118061d741e894231811127e6008bf7055a00f40508423182a302c22084431806301c035839507a2127c7a184a19e7e125c1e2449f83762fcca0b849716b64da43aa87571e061b343934345981611046018443180e0f441ca806b03f600f40508423046a081c1078bf517f20aac1458ff90e621b8c7a188130c561cb479f90f3078a0f1c2e084a1093e128c3d18bef068a513a2e6c0351f6613e60698bf301ae1296602845197fa0c7c18c8bef1f062ffa1c8c02d015e2b540298bf304ae034c5fd42ed855a1b1c38b8714847f00b415888b522a2014c5fb86c300863d4401a82b121e645445fc936b17ed00ce17680d116b608fc5fd8c09087a18dc5fe803308a22fdc1288bf310b20f941c8895088a302742ad861f063e1d145f742ed98122ff411f8bfb05da3a4c5ad803317e622d40a4885900ae1b2438683e5116a10f401a87ff015a0b445ff837b83720232176c43d006a0bb45fb825119162d6a019c43d006a505c06a8b5b006609445fb82ed859e45e2019c0d5116a18dc21e803306f62fe43618f5106b22fdc16782ec86f7505c5ad8019006a216402b8053026a4454016813317ea0c8c18b83e50a7e431c81a43599e363bf2019d41716b6035421e803505964f547e9803317de300488a849d00ae3efc9b48c030ba24e7a176c0350086156c9b591430c362fe45fa85bd21e508fe60482c51f1d080e6008bef093a44545f788b517f602846028035008a05cc60083db011202140438203180e3f1c21d804317ee1ca42a49449288e0f1a101d11517de01140b98c0107b60224042820302523f8c021854917ed080e3a98eb9023d05ce5ad88b517f6022400c8035058a0b0415f8c0b17ee2fe42a382551e521c743ab8c0107b644e442e8493026a04cc88a4129806a02bc0508c05116a2fec6938c0b015a300421c8121072a300a090c3db21e1)))) (q (q (ReplayFast.packedGroup 6 0x36545fc82b31802109c36d831b1e65014e020803301a62fcc06b8c05015e00745ad83df0292015a019cc0117f61e345fb82ad003a2d6c128800f0926014c361874d1e361a8c04780330472005c1e4408f801e124c02986c30e9a1a8c5fd878d17ee0ab400e8b5b04a23c6c6028427078a005c11b4053803a2d6c5fd878d17ee003c249804101320064341808f180e129c1ec839117ea014c7598ecc811f0ab400e8b5b04a20104219808f03762fcc88983d104221c5400490690e39023e02080af003a2d6c01b808f006630141ea901500060842007d43701422fec6008019006a04cc5908135008202bc04f801d16b600dc11a8251055a04a42a880331816301406c83d503de054c02b82ed0d863c6c89882370a1e003c353867d1e862ffc82d81bf0c1104a60508bfb055a00745ad82511802006401a813316420104057914f0d69028611680411802006401a8133164204d4057809f013a00745ad878d17ee0ae441c8bf50142150c2a885491816302431c94450a7e1aac2d940a1808202bc00e8b5b057220e45fa80d317e606e406b8c0507aa00dc2fd8c091b2a17345fc404180823002029c31717f9010600c803500a6024c0b9804109262c84099405380a62fdc0948c0500660284156801d16b6094445a85c080671544019404182e60104136842d0476300a136c129180a02840298bf7055a00745ad8251116a023c1a380338a9200cc605423b8252301400e8b5b006a3cd41ec8129180a02840298bf7055a00745ad8251116a45446058033059615245fc8f290e3a3c6c3ab86c307920024795417382523014050805317ee0ab400e8b5b04a222d401a8bef02e6150c11d8c0b006610f42b783db0c4210cc603849d04da2ffc353903b0a1e46fc8ed426d84a208f438c8f1b1d721b0c8c080051e5508ee00e8b5b0142014c5fb82ad04a222d44a141738142014c5fb82ad003a2d6c12888b502e6302c2a88435102a3cb20b9c129180a02840298bf7055a00745ad8251116a00cc2a483db1e9e300c0b98bf91e523c6c361911500ad05ce31d8ff6825302840298bf7055a00745ad8251116a00d4a07849f07aa109c60586b50a861524604812917f20b2c056804117de05cc3f580371e863e7438b870282e7070c11d8bfe8253014c5fb801d16b6028412882ad084e22d41ea86b50a9230242a1940f1816127c0948bff05a205cc11d905517dd08ee0e28c070c6a409a0b9c05317ee08040348427003a2d6c05082ad04a222d401b8f048253014c5fb820100d2109c00e8b5b01420ab412888b5006e3c14213801d16b60f54050805317ee0ab412888b5003200d40e18bef046e1c7478d86c31e56015c00481350266124c8344053814222d400e8b5b02520aa416782c7059a302c5fc8bff02e6301460083d505d6014c11d8c08847f009c1d4822e82e704a4050801d16b608fc0b9825d04d905ce1678c0b02e6189c136c3e5181105ce15482cf18160b1c5fc82cd17fe0d141e780ab116a00745ad817304da1b0c02b8bfd063e4452136c069116a00745ad8037006a3d443a587590f2617d40e381bf0d220de46038bf10a1a09b469a84d1002e3afc6014173859e4024605405380d200dc0168257051607fc02986c30d963d4439c90f31ed205cc17383730bca1e4a11fc129058e2fe41678c0b014222d400e8b5b047e302412e862705d22fd439983458b7a222a174c23f1812010c00c82072312081c050801d16b6097409482c717f20b3c60580430032300c2df8027073e30042ee83db12d108fe6008129058e0b3c11f8c03273e0e6c20c9363077508fe09482c717f20b3c60585bf0156028400e8b5b05d2201c5fa86a3047d0ba600e8b5b04ae08ee4038bf48253010c05088b5003a2d6c01b80350476301479a8c0300d63004094842d072a097412b803317ea2ff4605914306320c7c158854317fe2fbc0e18f431e7e0f641e3412984763014021803502523f146034129803a2d6c1ec842d00d608ec6028043014222d400e8b5b025200cc60582b11ff21aec7ce8543005a450c5fa4129814200745ad8035015a10f4605854505623d3c0948bfc8477010c050801d16b600d411d8c0904ba0f840568c0105d6302c2218441180e300c7fc941f09463d649b480050eae1b34108423b814200745ad80351802109c11d85430ab615742ab8c0b056218a45fe942106320c7c2fb85f317fe0c545f785bd0d2619840e18c070d7a300c21f84db1f3d08ee60080a105aa00745ad803522862fd4016825704221b2c39c942d04920d148bc417385560ba2050c0a117f504a681681c517dd02860948c09014219140b9939317ed05ce0948c090142191411d817318060f942344173980204a40508033181610d4604864502e60e5435183c70e9e3cec17d82f5057e0a245fc8201056d1a8e00e8f948b830f6435a40a198023014213801d16b6028411d8129181200dc01a8fb317ee17043518bf905f6080c5fe82c318162ffc799936d0e2e1f6a351c03519be3cba2e6d36d0e2e3ec22e0c1290c863022228c45117e508ee09480ab20b23022108c3d5284905ce0b98bf702523024101901b1815080e31c92dc82e7150c01a82c122f22dcc58d4129803a2d6c09485430d4605cc5fb85cd2292080c5fa802d180215141ed8c0b00a6110422186c31806301c3a6936917fa) (ReplayFast.packedGroup 6 0xa6c772435f85120d7a4c1c6a71f5908c6106823092d302c49d0495580524f3a4a1c2c31035247633f9382923310e486d48f78882477a462c13b26dd230e0c893668cdf1a1433741a7834e17322f2c1a10bc922d60e88efa913b00fc774488d887e4c52445c309223507e622181f890f702fc844485d85764d1a42cc1491ee519be332866e90930c1c47b48418b16482241cc4e1248920568eb93029023031c5eb480f81665012402c1bd27711ffe12482a91e611fc62da92370b751fbe14693ba88d310e423447eb8596174485847e18cae40723eec60311a11f6e0848d508f8b1c5c15347bb80b201dc06c47a5a2960d423d1c24504311e3e2b8921d0a2645d43f1478da4560d4a3c1c67d11c20c141c2922c8ebf421c343475d888618723acc43d011d1d262d38ea48e8b2c8c0b689188e6b092c0fe8293016a00c439a4743901e10148db473d843a087c52347378c16422a143c5230a4e0a1a399c5e3243e45aa398c5db0baa1ca6165861e8e3f01a478a45538bce47e43d285528e3b0cdc19c82cd0dc904f66ab8ce5027a2eca38dd2010f29170e1f887830b850e7e23b83bb073e12c418b91728e333bd441793188e2f3df411947159fca176a381c2d10d4e076c1c581ad02fe3faa37ac4270f891b8e0db81e68dc305149cc46bd82864dc235dc309060e457a35ac6b5118a0d6c46146b586ca1b82351c955077919162f192b28c7316ac85a462d8b561502310c2971eed182606691688bff10cc24b83c527da132a2fdc42f0e9117de13c93fb06aa493a2facfc924fa0d422f9c0e50315179607281c90315173606380808b83176c1528441233516ce2d985710af625922d9c9670b0e260a2b5c27905490e8e1d1840e8a671e5c39e916d0a6515769eb91ad183513e633b868e894b17e49af449f8bfe40e2228c5250ac5103618a824520e23b321e4c02302190f0e1e180fb01fa23721e1c90b01f228921b9c84906e6131c57943918872106c206437f913a2bea1bcc43f22450dce4248b10868f228c95a888c868b195c32f833685f32ef42eb42ed9a462fb409c8cbc85d715c4289862c85d3010ca1a428ba3862e5a136c6ad014908f6260887a84774924511423984fa457a11bc58d12e908b605286b082e7076c287412984f2176a050c4010bb5026632e86550669025621481c70f25023e168904e811700fc94b4053883a4632020c0e526e500d605f86e28067330c0c98c10803b10a405b841509a605c438287010ebe1b541f9800900e1006e162863f05f100660609056801f185c30f84410bb50036019801917ee51cc02080d7180a00645fb8035001e2fbc00e8b5b00a62fcc09e801b012a02440578f6f009e1b0c00691368033003c5f7801d16b6014c5f9813d008202bc0458bf5005a006c15c8bff05662fe401a80191f462fc40d8912a8117006c15c8bff055a2fec1598bf90576302c02080991f72301401a800f17de00745ad805317e604f40579121052e0d3417a8bf10c7230241f080571e123e1a01ac01b0082027c04e801d16b600d45fb82ad05760acc394824d17f6302c5fc8c0917ea18e414b82f4806b014c5f9801b003a2d6c01a941d17fe0abca3584a517f5014e02080d300672fec00d82af17fe0ab4a25401b806630040078bef008200742138435086630148898c0b0036301a019c05317ee50740194053801e00745ad9115011e2fec0298033001e2fbc020809d003a2d6c01a808b014206f40e281b717e2301c5f9911302521b0c78d8c01281e302c353838b1dfa316a094c041001e2fbc0db8bf3222602bc00e901716b502860478bfb00a6003c5f78041015e00745ad80370f263d0c79288110d861c5c003805704720f0c600408b801e2fbc02080af003a2d6c045871a811f014c0078bef008202bc00e8b5b01a62fcc0db871a80a7003c5f78041015e027c04e801d16b600dc1288729049a2fec6048bf501ae034c6028bf3027a06dc02987930d86023c0028f30811f0104057801d213e2d6a019cbff00662fdc047801900d22fe4107806b1806462c020408f801e2fbc0e18041015e00745ad80370f263d0c38386f3011e003c5f781c3008202bc00e8b5b006e006401a8c052226035c5f98bfb1f0e0e3c8448bf12882283a047c00f17de070c00e8b5b006e010405787930d86026400c8447011e2fec06c8bfd062a0c84a1a8bf528563002047c041003a2d6c06984508067003c5f78bff03860104057801d16b600dc019856b107209541288bf518122fec06b8c0500a61e4c79886c3000a01441ea8c0080a701a46ca8bf880671bd4007c041003a2d6c01980d317e605243c68bf700a6023c020803301a62fcc057801d16b600dc5fe831b17fe06e415c879300d2003c5fc4053808250f4019400f8f1a2fdc00e8b5b001e09345fa825518123654019400f8f1a2fdc007812b011e3c6c3a180410066034c5f980d7180a02bc00e8b5b006e014c3f88efd0d8e2fe4050834326022ffc0dc823d05723cdc1bf85430f26302c3488d77084a174460140a18f1a2fdc0478f1b1dfa2fe43c380410066003c24980af003a2d6c8908bf5107236cca1e809105762ffc60590ab0d4e1a4427b8c06811f010400e8b5b0066023c27c8bf6811f1b0c020803301a62fcc06b8c05001e124c057801d16b6014c12a824d18122fd45fe83df0292)) (q (ReplayFast.packedGroup 6 0x3cfc368945f196e42346284c4b9a2a0c7c7144b6188562d8261ac43528f104761988e89079e081c01f811d1972394409d849d27e208bc37c83a907661d5c9b48e5d231223c475a8efb16de4d8c8ac8248823b0f3c103803f189631248a58249250a2ef404e80ab1e3204d411783a907664d8c8af840b01b6047472c8e0b1bda390c21580c3038630d208ec11d084e00e437c86f30eae12749b48def1c223914061946898970f3c2a18c4b18a61be43ab8df098a7337c2af8c530662081c01f8c9d19623ff409a822f18f212749f84c799d7631e2658cc8701ba04ec08ec49d0239327624e91909897337c2af82470a86314c19883cf040e00fc6c18cb1019a3a7c09d822f07520ecc6998ebb1a96375c0de8f1f0df21db43ab8e4b084a176c06e813b007e327424c8c4a9baf110420488f10085327606e813b007e176c7258c9d189739542218dd7039e429478880b71895375e6eb89831896188ca034c9d8276327275dc3a922be03cc8ec4d3387660ea409d8681022e3b2c478915f23b2392c19b80f3084a40ec6a58d211caa126464ec4d31029314e19883cf036e314c64e914b0a8634cc3e386f90de61d5c3858ebb0dc2063c0cc8c4b05363d5275dc5431be134ce65884271e55340e24e9478993b0f3c62981df022e0cc41038d032286150c66f8c9d1d9e04d4117816307520ecc18c8f7f21d2188c3019309081634cca328cb09a6703040db80dd1a65327664e8f529a671f1c75d8f10993b0f3c7448c531a06450c2a180c1036e077c08b8331007e34cc78c813502c60c6464e80dd0f8e1be43ab87ff1e2337c46f68e431c96109461a4df1884e3ca2699c0c50545340e7448c5305520b3c16682c11e3a03040db80390ba637b47218e5900d20e3c2158f112135314e74483cf1ca212741988cb927a21be43ab93691cba077c08b803f0ffe3b3c78c8fed013a314c8a1908f0d020a246f891ad0f791ffe103918906120e6c11781630a7a0ecc1908eb51df619849b1848723190cc67448d330662340c09f87ff1e5a056c71b4f2d81d20c241038f19013a3c3c8a147ff9a06039406d8d33066206dc10381190de61c2c3ff8d4b2732203c0c78c4b018a020469cc3b3045d1ffe06d81b7018203941848207084e3c9c8a58d390ffd3cae79487531d7204b2794c49d07953c7678e8e0a9a07081c01f823e8663081c01f83311a06038c11f4d0399f240f46814f2781d23c3e87b822e86633c3c1988d0f0632340a198c03f06613c3e01f8f0f0663038c194833128693c3e699838f055e06e405f8e89040e00fc68e8d15084e00f46818f0f045e450c19083150a364a4ca1a4f25829a038c7af81329e1f02741638f1900b633b409a80691e1d3c762e98e149a673e5c699815b1ae934ce7cb8d831d12362c2138207007e3b3c78c8fed1ad202740578c2d2286019411f80db0612038c07280e919b634cc140849d037a363c1588f4899bf2dbc7e74ca9893a3d6264ecca9197232c464e82af0ba51cc656680ab19bd183e30787309d57123c7554d918a2e17846c845cb8cce172a474c129088220aa467c8cf06c623a259cce7316713c564618f75009d3b6629582770bad34ae0a08ed90235331666281bd036e070c6954cc5998a06d40df8cd0998b331465f4f0984f20a8a782c5ad27093bf685e8b348087010c0138249090e43da77dc441177a466424382809d9711049ad4eb5a2961a0441791ad23ca103c75a81871d87121c07a4ec180ce3e9a75fc4250182028c7fd4eb1813602a42364b2b948613bc5144aaf955e2caa746c01f216d3a2e01f93dc9d0304140d44d8d8786214c07f88728c1305ac304803f019a3634740865d0caa0734745815d271d3a2e0e6803f019a02b41668f5b06713a060b5803f019a18246c6808f0bad37c66f88c53051a385272dc82f266d36ce24e8dca9b1b101427384e92076196c2ee4609819a00fc304840509ce13a481d865b0ba935ae87b8248809f00ac05c8143009d349e17a8dfa9a3701a41558f4299bf035c2364adba0ee2b6a645c5ab13f531fe13c936298e3125c24c8d0698b709dc10c4c3986123f32613d0b5076616e260ac3b724ed302e066805e96cb16848e349f98882102246fc9f911be23aa57bc13f16c92a0e7508160946f2bdc07f8a3694e309248a582c1053d29be09780f491db1a0c4764a27944e16342cb8a82944f42844ac460f8c1e422a4fdd33322bd23b62588345059a1f8242ac82f10a9237e07f8a6e912327ec47680ff14e121e603384d3085e3b0243ac0bf05ce4f040f548558d063c7443c4713816231fa07dc415084a1c4a07cc85511be03ec07c8a2690ab224442a80ff10e9302607a8d50980f39dc8944c05980a359c3138d8c980b18ac3128d6a94db197438e48f18612457a474c36b11e10ae653688e901fe27da15ac2b9056a36f2601cac106c6291a600c6590cbe252a5ffd1e306ba0dac4744bfd8cba196432f914723ca34a42b24a7f86c628f2509ca7f06c6284a5fdc4ef15792fe60838026901f06d4407475981aa1d625fbc2ad21f91af60da86bc97eb169499a4bf388663f8a2e9c0c10ba52fc60608c3897df0ff49ce4bd780d24c5a5cbc0bb278d2dce0e781f696d700848f54b5b8cb64c3236bc1bf0dad2c8e1289132964310b468d4609807e1822579c29923e1114633f8450941f) (q (ReplayFast.packedGroup 6 0x3e5c75d833701ea40ec04784830c2a1f7430681dd054634a41a1825f0c562ce212fccef1bee34ec6fc87d91bf907767a3894282db081c01f83e9023a15843408cdf1f9e0ea48af822b0512036c12383b31bae157c2a18135079e3aec740816d0c4618ac7458163272a0c6466288cf089a11240ee82b90232097c63042b98df21bcc3ab870b0f8e079ca2f8d6484bf3334607802f20f5077660f8c2306e231640c88cc082db00fc1038fcf075220bc8af856102da3c9c0b1416d840e00fc1f4811d1f9e457c740880d076a01642b08cdf075220bc11580db048e14bc2ef8543026a0f3c10d8235008a056c18c80f51d860d4c24182b905460b549ca86030c023ecc0ee84ed02da097c47288e7097223aa12fc35d06b6232a0b6ccc5183e3074213837118b205b42cc83751202425c3f2872106ba097c497459991be425c3f187e50f021c8412f859b1292251c1ca8e6e82db31640b6889086e3340c08c416d98b228dc0b68c0c8573150c8d2932b0c161ffc60f8c1d084e29d424e8c590572181c1b883750b321d1465f46078c0e24023ffc8ff06c623723e3cd631a7a203c61b47a7897225d2378c62b0de2330208fc5611d12047c63446f18c5633dc6308ccd181e33cc36bc1910039166606084550ece1d8c3d38599097220ec485883703c21e4a310cc050c56189467d85d31c191586103803f0ac1181e25c8a968ac308bc091915e823f081c1f480f7023e181c31086d7026a3a2469c8cc719ea342c6628cd70ac2037c0c8838f017e4bc414d81e519d61c2437e90428daf3a247ad8e9f19fd1886744832b1859181e1f480f7023e3a241e78207007e033c7679149058218847a988090a8608bc5b7828911e20ea41d9915f1bae0d5c06d81231a2e331c6888ceb182e10b40ca945f0e9e1bf43689043211a342c66b81cd0c0e3daa044c6d7007e081c08f8d391d120f3c06e8089058208bc5b788f10752375c19b8e9f198a35fc6548d86811304dc2a1811f1d120f3c01f87c71d3e30f410381350112127471240898de202240ca8d428de320149f28d46811300bc37886f90da21d5c115828900de022405a83cb1c0d1f1e09a8d2f1afe35ec6158d67093a02d41578ce9085a1ffc6c346d7807e081c08f81371a7204d42a18e89079e077c662884f035230845828321186a1f1c0f28c190dae31bc45c8c431c0a1bc416f9294986b03741e7820705823d4c117828907522dbc8478dd7188e32a46274b059d12047c61081df007e15846638d11182e342c31080df007a02cc3ff8ceb1e2e10b468b484f823e077c1038d390356366a3e3c089017e381c24e947927a11b5e06e8e89023e077c6628543079e0e3c60c8e07160a31447ac8e0e86431c2c37987c6826f047c74483cf007e3ff47678f191fda1a0405781a906420cc42b08c35198a1b5c3e3813718421bcc38581e5081a213c60ccc19093a0e3c703440d8d0245548df840d06891b5e66280dd1a5e35fc6b38c2b1af6065409d849d0dae44044278f591abe0d0c8aa847f1b0e46b49174c35879e047c1908e891ffa3b3c7f683310ac2037478c80af0d0200fc192943501ea196c2b18c51186a34bc6bf8d87037a32a261ac1b70f8e04dc379870b1842079a2b0c207198e33d460b8cd7036a05142b0838f1a1630b618c8cfe86631a04103803f065250d40778f0e86433ff47f681a91d12081c01f8c77190a00340c9832118d20c7c6514321836a32b408b80e1093a04fc7ac884f196a45542419188823f0f3c744811d06420cc46348cad093a047c103803f045e14f475d411f840e09249428bbd013a329c65d8f190386151421a813528f2047a190c207007e08bc29e83a922be03cc1908f19013a47648a14321840e00fc117915f01e203cc29e83311d120f3c09a83211d3e3aec8a58249177a02ac6298cff1c4a12749f886f90eae4da47164c199a161274720432182c60c843304b57840e08bc0b1853d11e2457c19090fe960b33d47038e1727a2127461a4acf95824b1456740359a2233ac67a8d0b1a3e00f48788069037210d479f80348663081c01f8b56823b3a2408e8331160a34725abc0eb047d2c16744831f1c6d202614e8f528ac306440178fe910110cc6103822f160a0b3c1038bbd0abe150c2b08c2d18f20f3c198811d1896109c01f83a907662d5c478915f25da010c75d946118da346467c8cc928be030c3a786d1190e306414d92f0990f00bc0ca910e96af0ea45828207177a157c6168c79023a312c01f88f122be49fc8af83a9177a157c2a182cf084e00f41e78d1919f233b497680431d7601aca2f80c30556332479f8f43036634840df84430a221a9c6874b05985a31e408e8e89040e00fc3248cdf2296092404e8f19045e203429e83b526c6457c97681231a3233e46928ced0b7e18a45ab8b1909722c1263ccc5118f1314e1cd8c5298f30e6c1038cdf22960924055822f18a70ecc9b1840a98a30e6c01f8207231220bc77d83b31f9d30b6103803f22920b041178cdf07520ecc6eb811d18a20cc4103822f1ea60a248a48cdf0abe0a741608c2d0c463dfa616c3cf007e30b47ad8c6d1832346475d802f199206546494c2d879e321c6168d891d7600bc9e58c9298a30cc4103822f07660ea47a982892292337c2a1829d0c4204746258427272a188c3018c1b08162fc41e787670eca) (ReplayFast.packedGroup 6 0x116497c83fb087e0fe43b5801f26351dae0108275264d1d1e06991ec8e8b0914963472781ae3eca390c0e302651bc685781328daf0cf432f84b08d9f109c1e2460d8af21832310c4d10811185626881708c1b199c2f0875e8c1701f41534085810a0142303c1bb03cd166e6d385511b61144e28985710a61166632f80350aeb09f41ab4561860a4312288c4791ce9136e330834f276d113622684db1686163c57244db8b0615dc571444d92da261c2ba898e881b0b24600437da296416a1b9d293091e3ba21b8c521040e15021a3c9d109722732198c4150f6d0a16142917686430c840ca819319090c86006819118550ae65958a32847f248c25e892082db45fc00e82a6807f00fc4b58ed715c2165c4c2403f807e2b9c9e48998807f3ab476b858912d9007601f8207003a017c030809d22861a0411f855f0ab6302c143816d045e0ae47d586611d1639c40b1833f24dd0ae618a882f1d4a0ebc9374287865204ac021946084bf2a141b18a18847f007402f809d2286201c66f41dd89b610fc96c41c393ce0b7c56841a9886a0f2a0b6c683096246fc32f811e826f109420a844f1eca01ca08fc9b1267104761b9834681f717844cb4089807a10d47a040438cc200d62438034807345542409232806b121401340338cb6302200ec207007e00d478c809d22861a040449435038600e401a8f19013a450c34083e9007e081c044943501b63eac7f68ffd026e0cc407d8fcf066e14f45b78ebb00864bb46288fef199e330c67e8c111a0200cc0da801c81f70fa408e80351e3202748a18331026e00e4340803f040e02247679435015e027c04d8fed1ffa0f3c18c840d01f605b408f8cdf0502121c34e851082db0fa463c411f8632047c6868c6519a2341c6848c1318e200bc0cc8800823f0c6406d8cdf050203cc2438cc50de2047c0b68c0f19ee33cc66086d718c105b61c7816d18d6344c0a2872682db0e3c1578f390ed61da43a3870d06fa07a40f5915b15e9047e6668cd319aa336465f82af007a125c43c40fb840e0ed41174039806a3c6404e9143040e05b41f480351e3202748a1803f040e0224340823f026e045ca1a80db1fda3ff42b1866125da314423e80f3090e00e419b8fef023e077407d411f822e06dc9e181c51a6103ee1f48ea51fda06a42a183cf01f60dcc42840fb81f6307a01cc3cf07d2047401a8ffd1d9e3fb478c809d007e081c04491430d0250d401c823f0ac6314433080f3035204dc08b80db0a860c646628c1d03ba0a1c315811f0d5e245208fcecf1e3202748a183191ffa3fb460e81a9040e097c8d2811e81f70ae407d42879c060ae464a425f8bf2245c45d8593122908fe78c809d22861a04103803f286a070e949816d8a3608ba01cc03f040e00d40448f19013a450c340943500724a4c28d8fce807300fc10383e9023a00d478c809d013e450c340808906de3eac0b6825f286a036c08b840d0386150c0578fed1d9e3ff41e78137047e00e432d80f3090e158c0d491a50bf2182c73d8287183e0c8409d8853113218ac7044321801a31d4655801d195d0a1e0e182b9038603ee1b8849d027e113201cc0390a86476414090f7050e3f2c1a1828901f60c840328561211e21ec64f8625027e51922b0c1c3093a0ae4226cf5919050c860e1800d057304ec1b840fb807203ec6148c37188a01ac43d40fb838600e415c8d63190235f4157802f01f50ae6032803910f6423c64b425fa35a1ef47c6883912964ffc208423f87d200d478c809d228604dc0b68681007e081c0448fab286a070c7f68ffd0856109c0ee8c511d6a361462686cf196507762128427195631146be819906421b820b6c0351d9e3fb408fc2a31ea50226184823e806b0fa408e8e89040e00fc2b0808918924a145de8649101a2d2c1d4882f006a3a7c19b867d0c921ac2047d285229643a201ac207007e0fa408e8089101a3a245de8c490c922d2c8af80db0a7a4a1412480ab25da452c1da8c53055215841e7808f198a047c59c8c0502da07741ca8ca90069077672f86271c1d05b670386271ca5047e73e83e91d121924310811f020a2ffa08fce890c4239f41f4864903562ffa047c0e516ad02262b0805907d2081c01f8fcf07520ecc8af882f0456022414d8d9b020a023c4088b56811f041401f8cdf048e1a0404783371d3e06aa047c31902c6023c0e6861520810226103803f07d23f3c8af80db19be091c1d483b31bae20bc2af86810a86158409a8e89079e05b40ee8e9f02b60c6475d80f5023e331424180890899077612f816d040e00fc1f48fcf22be036c66f824707520ecc6eb882f0abe1a042a1856100b23a2419b903b1d763a2c08f8163011e185430681dd1c1e381c8488e1284bf05b4103803f1d120fa408e80590d02337c7e783a922be20bc11582470766375c1da855f101a0b541518ebb25da3a2c021811f01b6091c2a1820704be0ae47c68d29063240ec1a18e251c5a38d43ec8d4285731a042fc919d0bee02b497f82b90ffe11241b584b9145d11366568cb5085a0dc2224ca9706c6289215cc59305720d7449984b912690ae64a384b91289097e123868104be467405692ff2469097e1038f8d06323894716849d15d905b61f4880d1f9e0ed401f8207023a01642b0868119be0ea48af882f0456036c12383b31bae157c2a1816d1d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9494146b592b60d8c49d460186ce256a25ac97d09690d8635a8c0d06c20db44da458ba296450c15044b5896a25ea2b9c3450dc9157e5578b1e896b1604592433788fe21da192c8410ae6210456f8964850328040b342378136027c28641d381364a82083c4790cc100ce11b8acf0d0a180414083370066076c616832480670cdc2c5823705020c9401982450abe0cac18c81d3039a0e9c50c8162806700cc567858b046e0a0419b83250c0a180c2b783ed095e40dc4cc80590246041c51380ac83a700cc567858b050208dc19b83250c0617e430286ad0d020e2c18284b51d1a198473a81d311310e8e0b0831b02d1074e1d1835680672b3c2c5823705020cdc19286050c06118c3ac905500660c64744816680670cdc567858b046e0a04192860511c6074c301846320aa15bc25790371332041c01943378b1608dc140856f066e1eec093934f074e09142af8c028f772b3c2c58281066e18ec30186050ade2e5405643a384ea275a19bc281046e0c96340856f0a4a158a140c237066e0e8c3dd8245064a226414047bb959e08dc342860107460d042b784af2092196c0eb813301c612421d1c2370746091444c858b046e0cdc1d1855f074e259a1d1c68506821a042b78bfe866f1a141a08acf0b1608dc30086810ade0cdc1d18c2b0acd0e8e340856f08b6118c61a86ad0a1e07648228562866f162c5678685068208dc30086810ade1ab446480ab0152116c8ce87bb18f6007c1c58337260a35e41d883a291932b3c2c586810ade310c6158c37159e162c11b86810ade118c5fa8563181e2322621c56f0acd30de3428acf046e18041a086810ade31ec2b18337260a21ec46487db2721300e44c8966980322643304601a29a11dc91d8c030c0a18046004c0388ee45542b78c030acd30b630086030a1d238e22d84630159232646488e28747180c3dd83a30ac512d625a92708f77180c22244b5903a02b43a887ba846f12d4614823682ab0cd40aa833c846f08dc4b9858d15f108de3b984b9046d30a62b7812b17f346fc2578245007112d62c58681159e15bc5fc8685023a30b425a865f0652455225acc2d096a1a042b78c290ac630dc340868506820cdc7f5847f050130de2538280985330b45678c370ade30a42c54c378b1630b412384b50d022b3c3428463015a04c40ed92a2985b12d45678685185a30dc3568172986f1ab428781d9249530d60b981db071202b2616c56f0d021a142579037259204bc4cc4bf988b6180c5fc8c2b8ac630a62af83ed1d9e19225fac38117e912d625a8c238d0a047260cc38306a529965328a3c97eb0e0c05644b5959e162c25a922117e912d63408c191846197c19484b4984730641228c230abe047a611cc19048e2b3c2c5920b0d0215bc931865b1d52433405684630c92518c7da8751022230760d889d6983315bc91084ae91c7238c60c494192820d8c4b14c19925e16345034c17913212441d58a188a4b149c2924c138a0e143c608c1d509d1303e32d87db0921149632d85251432124243dc30510f530361b386b4944f074c019458b944e162a600c47718120d046004c098abe4554098832922e23d5a600c56f1802076c7f5838b21a2446491287db025e0432601c2450ade11440978026944f0d8c5134c018d022ffe81b833497f3180c2b3458b942a162c51c4b6fa5762c4a59cc1db01592b3e59c85850d0a2dbc5674b9580b20fb23c6c78d06792de61d38a1890f721ec1a94b6f86c6294a5abc30506a64c1419e4b43848a12ba59ccc030b261a14529836312b12cae1b3836b140d2c1607183389117222c54749978902265a57ac0e5021d2bb603e81ac95a32b4403e8ae295bf160456f4ae791321242572c09d1d31140e28180ac95c74344248847d0f792b865bc8ae10282332a570cb7917291ef63de81ae95a345bc2484a8195020d8c50a4ab185420a94413c0c905f50a1e41382868b33209c2cc4373904e0dca54bc82721c528de41391f68087209c0214035904e00d2019c8270065047e413811e8073209c01c4a25904e3ba250cc82717f127ee4138c8a93cf209c72d4855904e21524e6c82713f51c6641387188fb7209c3ed4743904e1d0a3acc8270eb108e641382388d77209c35d4379904e0de24ccc8271aa1265e4138d58893f209c24f498f904e3cd24c3c8271d990126413804892db209ca00496b904e4ffa4b3c82723b1252641393fc9287209c85c4933904e49ca490c827263d2076413881c9217209c9894901904e4a5a417c827105d117e413845e91ff209c7ea48f1904e43b2423c827108d085e413821691df209c55848eb904e4622473c82722bd2396413916891bf209c79748dd904e449246ac8272211233e41391268ea3209c3a848cd904e4292465c827212522e6413903a815b209c0564027904e009a44cc8271ce1135e0b584d70f2922460bf88e088e713b4239487ba60a0cda43cc7c71055214e42988ef06d627f2429c36306ce2332427c64d0a6120ee291933e907301f415247ab8d821eac31745738b1a15cc4b3483787e24362408c0211db91c564139387030e10041a68714901309e446a8128900f197c96648018b7215023ffc827006a4d4401347d98f8e198235bc1fb0d6d1f1e4138fe48f7b4c9c0d8476b839206840f842ef904e01f4152860b05de0bc487381af23ee) (ReplayFast.packedGroup 6 0x41e414f4cbf93ae4fe48f4467b890619ea65dd25d145119ee33d92e9247d32de8a58241156132d631a8643218643541534cb3a2964a425e4cbc91b4920560e288149963026c94d4caf959a138497c45c184ee1702655c9430085276e33082191131219643289da85a70e241694ca992e62b32653c5230ad9184e759906a8c23184c30880ac92132424428490f921e214257ec8e70b71243e260890e9303494457e486590ca13044e847a78f4e260244fcb0d0982227a458c47f247d22be45788b0920f112c4834c9f8caa1a6c2ea45018a0205e2108c02d0421325e24f85d694d73d149bd87a0939329ac25c8a7283c7078c48b45c78b8e27242e38c96993b0fec22248b3923a48a2457c8af0bce22ca56bc09d013e187a486cad7121a2ca264bc367118d32569fb82a08b8f0db42e341e383c62aea1ffc3ff0bb5324e21f85d89907131c4524adf8bc22b7a410c82109c9265670a8ddd049636e233fc67f133215b24b8c97113292f962698be4932f481c4cb8026907717e441d4b1199062eca56dcadb20ee2c42645c14119c91cee39d8f9d016230f2643cc870a8e15247154c879b9615146ea4c8598364d8c2db4c839b960f546e74c81801e175a63dc7c70bad0a3e6c98c31051e36f2598c297166100360158029001925e605c81ea8b7f39ac6f985bf1cc1232646489789623228c25f8b1098f347448d54c75876e11924bccbd31c6e0f54714497192e20fc44bc4c719c5637542a48e3e95b32b6457e84b7161931b64a1882f22e5311623c8c45073613a25f7c30517de20ba635d0f91332259a634c6670cca2cca632c6690cca4b42548c17d004d213e44184c715211936326848c86231e5c4278310960345fc5d941ef83de2c0252cc35d14b131863a893df015931664fd826c98a302747c64c4f817a0142626d17f20f20a9a625c9010b724cca624d20d1445311e0858a19061609d41ab92550be5311623c91e71af1310e1b3925e986f00cc6704c35876609b2616c1e3122930ae16f89d298530b844de4a9b8c161d1c41c499f854a2a6c15348c191d64be2447c36b24c91596460940b043e267a1e1cd8d0786223a282c5651485140e28285029227226413a91a8889b244c9028ab2864b0c942264b6181862d823f7c0b10fdd13de21484f6965703045954af981822be237ac0b90de925462d0895095f7123c57d47458a4e1d12606c39d1d5530261618e9096e703545b94b6b80462daa206c34908191cd615687348b8317042eb4bff83824df23a1c47f0e852de605f943e803306ec00c44f7837613da595c42727112be60dd81e8953f19847d5848f0771247e26493d29237247c48d48df91be0d42533cedf181e4c32439c88706c621ca515ca2b06c62a7a506caf914ce283257cc35b22f929865598363147121de43b8a6106ba281a17ec29d05f928be5178aa495bf178c5a248d991b20dac93648f982d2038c0b348d79656235c47c4a2f86c628ba531c36312b527de5bc849093eb081c150499d86ba298a4afd2c11605139e0c2895f09ce197c6e3495f830a13a23b9c77315f121ae0ed81d709650d7e435835f133a267a484c4c7121108f611e8a7292a319fc8da492d9dbe2b6a429c29d10a5232684a8bcf07b638922c8c0e3286515e69b1902f0c221022143d14b119100ce143803317fe0e14496403380662ffc2bc40338066146c2c883a912ce20bc5ff856f13ea27340798353125b25444af835b125a164c4fb495f925e164c506495186c6490a2c8cbff222e0d8c2c8457995be15e22c8c95f0b2225422bcd10b0af12b7e1b18adf0b2616045644bff8d5a0a1a5cac4830afd2b3e1d78ace92bf25442cb895e96b700d42714b25860a28d257fd0df15fd12ae28d86810ade12aa58fd28325da0ba2542c483267927d654280330ade1a04115c9f504552bee074811092774b5449e4579927615e449e4adf92be15e44ad48c991920922526d2af149925ce04e80ab08d51e9e3d38972950b00cc28d856f0a8125464a8859315092b3e28d8c02944f091c30e4287850e2aaa4dac0e506a525f62bf810c8fbb1474976456593e60dd450242f9a2960be2143c28700660ed43ee828700660ed44be8565136928064ab8363126d25f601982870d0604ac4be92708fbb15941bf8581257a1f724dac7dd09722c2c2c0897492fb46544fd48c985820a823eecafb0b0225ca2b2c56500660a1c93583b50d761a14464811c8acb0a1c019856f0a361594340926b136a1f744be881d0c0a239c4fac371236918160828dc48acb1a0430282470ac925f60198287076a30a44be8964936b00748da497d86ce22f24b2ca9d09722a4245ed259121115fe341933c850f0a1c342857f0065214e7c58648842f0eb410b416382ca302c0b1460186e20cf22bfc0a510a6165c2bf860111791146230845901590a1e228868500660294935896520ee146c340856f0956146c340856f25020ee486491b5003a43dc7508287062a05924b2c4510d0a00cc1db926e923b027c05481f488a300cc28d856f123a11441d7847712cd247693583ad105e232628d86810ade43dc97682e916b512ae1d78569048a300a228c6810772432448e8451181212aa43bc35b06c627d2420c39b14311eee1d389008f4b00d42754759a1a235e49ec907f26ea059a25ac3050eb100ce01984b48eb3)) (q (ReplayFast.packedGroup 6 0x134c5c64b67827e05045d04b63894e12a47594af78d5a11aa05ac0b51a350be68a58cd105f12a9608a8c7c86970d2c88148878dde1d34251843316c61baa433c8111d65218e443886710c52a668d38ad7241e187a4a9c0a712a525de54c8977027605145bb497795322bdc5b3486785ca0b7c433488785c20b7c443495381360bea491caa51246254c1718976954b30ac6148aa4996b02ac7d44ca7a34e3e4a5becce7014e3a3a5bdcb69194e04ec0a38b7d04a62dea653c13b028e2e1a64ad1a7245130ae1728c2a990700dc01e8bca960b10dc21a8e2687930f24086882f160931de0d881af03924e3a610c43d0c3d1c6e32b871a980b372c2198dd0930b00cc73c420180760802493c92705be3b9a493c92705c62612430cc051b16363c3148d6890af218442b82e310b52d2613a87a28e3f0ea442a88e684030804159871e86430c846978321184231da537d14b250a0d4248ad333004d24164828907920e245238ec683105e1c740134855825e273c42a8248939f1a0c64145538cd6154a4d7c30914dd167628e8c8084571a042ce822b24d524f62288420925316b440648c7840e0be2420c5e7169114962db805f16bd00fe17a803f0b76368a1a2c345096103fe4e780ff118d0e2e23c88491595088e35786770d1e16d429282230d56124432f847d08f6058c0938899048a406419a8b030716337c81f81ef05f64582202c2e505be26ba111c52508f2434476f8849141221046ae421f843e1014494421f843e088c49e45738cbe0c1c18484910f760432199c6770ae60cca641c3092675222e4d1840e8e37196c32f888a8a271c6c2894acb87562402527cacb06c6293a57fc67d15fd31a618283852165316e92d8cce8fc304ac8aa8039048a1f822e0c67d0b812a9e3328aa698970c1463545658a5e1592603d213147929be2418a6e96cb09d493d4b5b848a2a3a5a7d2e523ca0cd20f7c10b03dd2c0e168856c95ff0e1482d49f7913227da529c7170c15172e52983690b9527fe13b8838909f213c1b189fe95fb01f454d88390c16439c0d6827304ee2b3407282fb231610824b2c96506c63122556cc83160529ce13e8c8094db2ab40c64a65a2c2182c104822e944733c42eb827d004d27fe43884c714452026490827d12651c5620081291012196c38a49c9a1ca301c3ca49b5a2aa14b24b6c52312cd0b2605382c9192d24b62ef8ca68f47149c3d143ff8a520ffa484c92d24dd21ee0608fdc90330c344da408b874e022a400c0c912d91f2e8b58819169d1cde09488e9081118b611093448c0b371c28745cb8b96161496745cb924e164c4ef4405844226ba123cfbd078908b6202801e840705d45b2851b0d0a080c1d7882f0b96429c3e5420382ea146c938926b16ca150411685cb04062d94869873684074a04340899f19d23254150807705f6080c123856c8b9705d49358aaa845b05d45b2822c8b830e1443d422d8d0223ca10cc8eb16b505d611683b5045a0ea4316817524e2272441786851302181433e85c1023a2bfc1bf8341067204bc4738943043209942e58a648b83181433e85c124e205d44c0822d075218b44e4882f1212008440049098c0a19f42e0927102ea260411683a90c5a20bc01988e7128608641378ceb0cc211c4484812b254e20740b080f713fe1a1c333899d933a28ea4ffc7d10ee212344f749c9845a0ea4316817524e21474417898118b6047c484480182460cf41c492e5054a0a8403b82fa8c5b1704938822d0c0a0e1466688b68c0b1a1435881758b8249c411686850c5a49a44fd865b0cba19544e48175100204720bac63926361ab431686550cba196c4fd85ab02464b840ba81a3050e181419e83e70d3e3db432449c982f64b8499e811c921325941ad89c8845b1704342822d24e227fc484822d8d5a08b238ec12f0e3908b6342822d0b8127fe1d78c4a930332dc1434137816e04da484c68519b123ce18290608f07459432f811e8cdf0d6c4ff45c191e61704923836b121d17068f4866f0cfa17044848385060a19f43c14909860a47744a181068f071e34659878291e717048a6897c8f971f2c1b18cba8cdf488c337803315f92006097834114d919be28e85c1075e20bc8b983b50d0a275c9fc87cb197619bc25e904c8cdf0d6c539437d8cfa0e141be88b68b8323cc33785c1197e32d48f488b704ca12e473989810b962c2a337c5c10cde00cc65f8cf28b83275c3428cb50b8231a4400890906ce213a400c801096a04ac1d48c95105e479494186a1096531a634289d7196a31a42e0d0b50a3a1f7435884fd0b812bf657e8f5c99eb1f7c911480199aa200265ac6ad196a31a60198c6919e72bf43434cb5996a275a592cf6b054112d61c284b495fb1f443e787ad1cee236c91191e9164a23622e0c5c115f933b60558ef294db196c536434786da0d1a675c3e90a8115fe23b857f18db0ebc6364cd399a62b72674c68125020ee41ce926123ca34a42b64cdf84ea300a3d1c3070f4525f623b897d218d33662dc92da99ab04ac8df4cd3897a2c4a668c2411901333e65d8ee110e1333613a8ccb87522482664c27d12011ffe97187fe847b0d7411e4cb5a16a18e465a48f982d223e408948bf86d622fa663c0cf054d33162258a14998710046ec80a104ee009c01a84e9218203c48314875855e0e3c43a4cc1a2fe) (ReplayFast.packedGroup 6 0x632280c17d21ce2bb407281c888db20e40e4c3ad0c7d05f60e4817d0a3a07b4949810502120ecc33b89e883db0eb431f89ff004d07261d6807d035e07240be83b7139214741aa81ed0d62330c3de910301e6198491f869b193e459c1fd881d023907b603e81af02fa0edc4e4851d076627f407580f301e2302c33086750d160594946417d80fa11b40f6850108420eb435081af122a08a431f817b02fa270454980ab22c22724747491585de2a6a350c46d075a041448a86a10b5230d2350c46d075a04144fe45018a021a8429f85a915351a861d6891508da0eb4280807d020a06bc07583b30d5e1a840b14501875a30d43508e890a011a86236807d02b206bc54d863f0a7e05ec1d992290e6202ac99691608a030eb4280846d00fa245408281af01d60592280cc35140d11b64e4807d234e11b44f583ad0822281c9998915006a05f49718501035e1a8467381f701ce31448b049eb93921ac44e491a708da0eb44f5446da5f2035423649eb939227f48d389eb0821281e29f8a9a93fb18fc54d49eba34e01f40be848725c606bc40f81cf01ce19d467386610a7a182a4e4c6af1869270653683ad152111b697c83b308d922367f5888d0bb126a6763863d10f1263613882a288bf117c460477588be4be2326c5370eea19324afc41908d240649cd918a92b302e4789491789be4dfa488c43b167123ce03490468bdf17bc1fa48f189a2141a463c3ad040522f63428c5b24ed22ee3398a0a8fff09d493847a78bda27223bfc681159e23ca204c0330efd0db61668b02801b0f54006422388120db419f8749044649c23a3cb0f05ca25d2207c927081d10260f984090b4e168c1b6865f0f4e32d417a8747119e0d4456847a78812169c1b6847b11320eec3ff87a708111ffe104916104651e9e2d18a9b24e1103e560895905c22702204c47b08fa11e432f865b0cae469c0f986ab0d5e2b8c0d7817703ee339c04e840f0f4e102466485da8f4f195c32d89a91595103e30e9271246e0ba4153436d8cae196c2cf856908fa197c174939682ab1e9c50d412781fe0e6c093840f081242d4055809f08824bdc8dd8648824f0e6c07f81270c9211048bd840b0a8217e446380ff024e19248bd839b105e242c1b68ecb12661abc2ef86ad0ffe22ec1dc83ed02aa195c27284ed12be1e1245dc4791dbe47a23ffcadb0fef0ed408e47a793d627f21b6c0ff024e19241cd86ad22f634d4765893306da4b8c8f4436d8a820bce31f835e824f0bcc09386ad1a6a0e6c1b692e302fe448431f8b1b0816147431e85d68c7f08a4013436d87360db44b591e886db0bcc093836d1e1a2c1c0c4436d86da049c3568d3524ce007c86982390c7a31ea231c67706810036006805086db049c27086ad1a6a0e6c1b690bf12d6275a1b6c2f322420e6c31e936308160db41148b1a86db049c27088ee85e715041cd90b50816148409384e10d5a34d485a809f23aa2524040899f1635049e17981270a810d1e45e891685e714749c041278c7a049a0c1c90b0265049e1cd88f12242049c9b180ab013e10fc62284e521a6121c4e682f2824f102c28e85d711e2448207fd39f087246644c68bb5024e03fc475865709ca118c28e90b50306281a07fd39f0a3a2ed41da84392332049c33b839b12161e9c9cf898d176a42d421c919908c61ffc1cd851d1216049c33b86570412325c0bc83e7040e4d8c31f83b50042044c3fb88bb04522da49cf851d076a10e48cc839b12160d1c520836d01fd22ee85a83b50042044c10493630c7e081c1f385bd11762dec5a78b5d117a125c48847f7864607440e58b51102e22ea093d0b50736147448586bb08c60ed435786610086081c10487f7192e049c08e47ff8106020411487fe976b4e7c5da86ad273e147485a84392332434c23c898d1af2299c33b80a5073648e44a491e8976b18ec9b14b5d97722d746f98beb1bbe3f6470c4b4f969e2f045f0825317692f0612e82511bb52d3e7058bc104aa3702533c6611d6603c4475498d887246641cd851d131a1ab44859310940f238c24f8c9722ce3dda4fbc0b900ad263621c919909be073c31d898c92bf00cc8fe895e931b029c85a839b0a3a175c478911f053606b48f44845855a092c42246d78d061b5a41dc0e31f56289239ac1fd0e6a092c9f445478c4e151c129898c8acb1594a058a07043a270231bc4b1096611fc11b4603854a0a9c1c5c2bf1efd07be6168ab8811700cc340852f071618dc938808b03de2d244fb88992736312a0f7c52f0c6e4084938808b03de240413a927b17ea180c2d8456d8ada190c8f29252811718dc04592710a5e2b442d287bb048a299a31bc08b107618da59bd16b0e5f28f41b1822112b918de35690c716de3fd444f408b8216042441d852f0d0a123c62583410c6e212411788eb0116188c397408b891e042c34283411092022c0848c4b0b4a190463c8b368e5f150c6d7872f17fa2d3a397ce3f1c6210c46f48b5503fe28f41b4872e8c6f042c342852f091e0d040848c4b109218f4117808b0c6a36bc6ff8bd304ae2582045c10b011601821c5c38b181e18dc1d589668c6f20ec32f8637113209145e692a50ad92f3697c92708c6f22642d882450c6e12ba41dc52318361a0441d827d060a30025c6c3631cd920ee9eb839b0d0217e441d85231db2300a5bbcbcd17a2))) (q (q (ReplayFast.packedGroup 6 0x1c8205ac0c5186203346ab87f3191a02bc04d8071016a063c0c984d105af17cc69b42119b7e364c1088f7123610a4669b819da76a373205ac0af01361fcc0388b210d35028e39980931b9e02bc6e987df0c564432008c0931b9e374421487331b960044618819d1aae03340698bb31b7e00a400b8dcd082a1ce409b82d72001005e0668bb30052034c6df80a30126373c2148733015e005c22790010eca1f2436887b705120a34345401781a636fc0668bb300ca00f40498dcf08521ccc057809f0136104c250917b1b7a0e6c8cc82ab081616f400b872b1e761cb436386dd231e25a40e08ce5026a34dc0758182802f0a34155839b007a09a487981fb002e364c4758487052202d40e081c51a6e03ac67242919e7e1b1c1e287df0926128c83a918719c906760518065007a024c6e784290e6602bc04f81bb033a21ec00c8f430dba1d8c1738f3b089e2ecc2098415019e37346df862b1ba60fa42dc419d8146024c6e784290e6606745d980cf1b7e0abc1558dc91b7a0a443b387651e7e1d6c36883cd1b9a0e5420a93690bf60fcc2518d3709a233941a688b4879b02bc04e85d1094246c46c9820921620f34144834d0fd601d2250c41307363b2a148c7330126373c057844f08aa508c20984150c46374c2ac8dcc833b028c0498dcf08521ccc057802905ce1b4c3b3844f082610546e6839b1d9636f4148819d00dd0b9e01487330d8e2b52051c03d0126373c2148733015e37540518dbf01a6033c6ab8bb305ce37341ca8415089e3afc3b3876509421d6c2f742e79baa028c6df80cf1766034c6ab803d0e66024c6e7809b05ce1a9479c87670ec61b1c250878712d217c427b8135027a050c24985608d4b028c6df80d31aae06ec0678bb30126373c2148733015e027c2f485eb09421d9c3c5844f09ea104c2e7c4d123311286399809b1e7e1b1c0d48bf312d2124c672813502861582173cbb30052355c03280931b9e1ccc00c86c315a9028e032803d0126373c2148733015e027c16a82b10c522d8443d87670eca1d8c6ab86c70da21e4c04a8ec1019a08440e28dc91a6e2ecc39c8ce5005225a46e680eb05ce04d42099305065e366475988ea8023372c01e8dd10e66024c6e780c9018e36fc6ab80111b9a01ac0518dd5056218a443d40a39ba237341ca80c71aae06ec0648dbf007a024c6e784290e6602bc0518dbd0942346a051cdcd018e355c0648dbf018a2ecc0498dcf013a028c108829b21623b9429f89b684232ecc3e482111b25028e1ca806b037600f40498dcf08521ccc057809f0136027436186c90d9a1d340518b790e1a1db47d083c51b9211542a184930946188c16e8ad70c3633940f586a50b9e04d43784011818e355c0dd80c91b7e00f40498dcf08521ccc05780110d861b34363874d0eda346c3dc844f16c236f41c984131d963752008c0c71aae06ec0648dbf007a024c6e784290e6602bc008844f08aa508c5b084130c46374c6ea85591b7a346c4088f3f0f7115667658ff70ab2268a408c0c71aae03145d987331017002456a47b98e66024c6e780c91b7e2d846ea8429015e113c209917b08aa188c0638d57037603145d9809f0f72150c7fb8ad71b7a1a445eb877b09ea134496c867d0cc100460638d57018a2ecc01e80931b9e10a439980af0ece1d8c79f880b00321ef47608011026a04f469b83c509264c12405c0c91b7e03145d980931b9e027c15782b1055637246ea8dbd0ba2107420580250726268c1e687b90d4a150c2fa47eb832634da3efcb2312a91ef601b87670ec61b1c00c800300a11ce65d98029006e36fc03280931b9e10a439980af013a105409b844f20020a2414687630f9236f47608095223e34dc1a68dc88e67024c381cdcf0d970f446e5469b991a1a263508dcc8b730e6c765840b077636f42de853f21e6364a049c0af019603446188bb3005216e404981e100a1024e0688bb303c2024a1b9cee51b7907861ec8dca81271b0c3a68f5103c237540658c3101aa355c3448091012606ec0dc81b5036e37446e48d3719ca1c0c83f941b068636f487d8d9306e6372a344c1e11baa03440658c3101aa355c06b8dbf015e1a6c34446a1831e064c69b80e517091a6e36286d10d8e2ecc01b939f0a1617446de8d1b0fde30140c984df1a6d1a2e3f58dbc8d1337346e586c30e9a07846ea80d1176600dc0658c3100ca03546ab80d71b7e10b49b493a316f2125c2a18dc91ba218ec81345b981a22ecc06a81491aad0b9e0398071051a063c8958dbc83c3035c6df82b101a22ecc01b80cb186200a403280d51aae02bc6e5843507b22b5436186c50d961d345bc87930da21ce46e481bb036a06dc6e88d3719ca0dcc6c98fdb052607843e482e686e703ac06880d506e605a49828683064e2d8c4c3437381d60dcc24984a9094e0f141c98a2486e703ac193832f130e3eac1068eb306e6137440845618e423232280c7630e0e02ec0f582e51b69111e03e9163088e1cca236c17f0ac10cee01987de842f19dc40541ef84660bd46d141ed83de22820e4c82f067505f60be90e715da0394236817d21ce2bb407281c9139205f48738aed01ca182c0f683ad004e09d434541ed8c160afc0be8aed21ce039410b89c903da05fc657894a842f27240be90e715da039432b86550a02085c34483b3075a259c2dc468b92a6) (ReplayFast.packedGroup 6 0x23346188065019a2ecc01480d31b7e024c6e780031ba210a439980af0f92364c4aa873b05261b1415882ab0da237546de833100e612846e640178006004432f84d109ca005c0c78011013603c41828188802f02546ab80d3019a001c61880031ba203b404887391b96005c6e640ed815e024c6e78733000637442148007186202546ab80cd1766034c6df813d002213cc0768ce5064e37241578196827b00a43c587890ef61b1c368876912aa01bc1708454812b024c6e780031ba210a400880af037602546e4832719ca03b427987910e1e04fc0f340ed800612646e84095800637440498dcf000e30c404a8af9071e36fc0679365176502560018dd10376024c6e7806508521ccc05787070e1e1e1c3b684f51e72113c34886930c4610546ea93411b9a174415a8793006300f46e540078126373c0018dd1002202bc06280c9018e2ecc6df8d57006e001c1938dc9071e0abc57c870710520252003c0031ba2031c6ab80c50e6602bc672813d0dc61c1c4438dca800703b45d980c51862033c6df8011048e355c10887330126373c057809b0006063c0c981e91a6e373405a8bb1084a04dc1a1834f0002001c4098dbc8007000c0768bb3018a30c400882471aae08440498dcf27321c3c3b6832f00620e6c6e58dcd082a2caa197c0931b9e000c1238d57002208449cc87090da203b45d980c51862033c6df80af20f601c419782e7882a0e6c6e64211837206dc1088dc88063031461880110cb2197c018802f1b263234073889c8007091c6ab80030022197432c809b026a04fc3788ce481db091c6ab80931b9e03b467282e71b9507a60cc81e885cf127437a42958d7a34da076c045048e000c00880ed286605a400880ed060e0c9c6e48045052a091c6ab87330126373c8c5882f1b9a01ac21282e7031e044c1d38a8085cf06e40498dcf20564e640ce870b1b7e0b9c0648c30852b091c00180110cba196404d81350de204f2123c0030022197432c809b019a2ecc123809f013a23746df809b119a30c40668bb30022196432f87330126373c4b486c31ea20a5420984151b9a0e6c48b92871a6e16f419787d5032a32340738027144a08546c990f31b790cbe008809d05120a4c1468d931b7a082c47f827e852b1ccc4b486c50da200a400886590cbe02bc04e8c25236201c4144828d016a364c0c78dbd1a6e082c802827f032a23fc1d78ea11919091e09a86f1191502d6008865d0cb2197c04e8289051a02d2001c0931b9e010400140b589b636f2001c0030022196432f80b5096108461938ce4816b0c9c00840038926004432e86590cbe1ccc0498dcf013e02746e48003186202d46ab80cd11ba2ecc6df82af032e06fc69b8dcb048e25a4361874d0d9e4da41c98dcd122e299c2098210848f051c646830520e5065e5d980291b7e01940088733015e3e7459187c904163fca05acdc9016a2ecc0678dbf055e000c61880650926004439980931b9e372c417803d0726091a05ac1b9000630c4032849300221ccc05780370052052456a86c30d921bbc3c9870d056a203c7f3912f1a6e063c672834f20fd000e39980931b9e02bc06280c9018e2ecc6df8d57071e06e442c80a300060672051c1491f5e2b52008c7330126373c05780b51766028c61880c9018e36fc6ab81490082065c0088ad51b921b241c781b9274d01062138dca802301040518c31016a2ecc0638d570292024c6e780c91b7e004439980af032e2b545dd86cd0c4618a4315876d1baa374c2279027082644fc2aa41978082124c0518c31018e355c05a8bb30022024c6e7802b005a32346c98dcb0dea339425484a71075010605a8bb3014630c40638d570292024c6e780c91b7e00dc0088733015e026c6e58427032e3754158862916c2174c5dd876319ca000c015802d16f21e4c6468d931b9206d4071832f1a6e3eac51284dd0081065e0498dcf1b96109c0518c31016a2ecc0638d57029203246df80110e66027c0cb8ad513ee000c0ce8dc90d4e05ca0cec149006e06e45bc8500832f024c6e78dcb084e028c61880b51766031c6ab8149019236fc0088733015e1b24366870d0eda508c6da8dd30c46065c1bd8dc8832f027c04d86a71fde403c4c185550d3e13742cc40a3832e027c008809d033a355c46e8dbf016a2ecc39980931b9e0a544b48c250d9a0a24149828d0eda364c6de8f991dca42c46ea853f0ba2028c1e6c4251b990a560cb809f002202740ce8d5711ba02d45d980931b9e026c09a8c8b028e323439080e30952129c7d58a250422372a0cbc09f002202740ce8d5711ba36fc05a8bb30e66024c6e78413082a37341cd928f2766245c69b83cd052a065c3ea43cd816a2ecc09a8c8b028e32341e680e30f8d0f3604d80e30305067605a8bb30052004439980931b9e2b540a486c50d921b34368870d0eda203c69b83cd082610540ce43cd8e66024c6e780af01361fcc038844f191a109434441e98d42323205acdcb018a30c403280cd1aae033c6df80110126373c05780b5082610546e6839b03ba4a3c9d9891709a234dc0c981b503d2230c0b88c8d01b603843ec8ce509520534a1941e9884e00f438287010df61db404b870717e20b740f440b58126373c21380cd1aae031461880110e66026c59587670eca3cfc3ad86d10fe6323405a8009078a124c24e8ce5029a)) (q (ReplayFast.packedGroup 6 0x440d28d37036a4e6438587090e1e1c3436386fd0eda2b54002817109a23adc6e583ed235e2cac29f84930826283c119886705fa494a032cdcf000201940c7811719ca016c5d981571aae050c24b8dca82af001c08b8ce50297038c0a58110828700449b2870d235e372a08bcdcf0112045c0a18bb2822f126408b8065031e373c2768089079e00446e584b3032e224c0ab8d5680cb373c2768089000e00440328d571d3a339424c81431766055c0ef4143879e00446e580bd038a3af4443901280cb373c27680890022019467284990286077e25988928287339424c81df09da0f3c008816707d2372c2598dd3110e25d43bb84cf0ec6164c79c40a3800e004457a87eb10a101960dd8dcf018210a404483cf0022000402d8bb3006e085479c844f0c46104c0408c3100ca00a44b480a30d86050c00c42158376030400887670ed21ef4363870d12d2015c9e2897918620b6c6c98f611b7d065e06088870e0e1b8a0c2cf6316bd050e15482dd05f636fa044c0011b96065c0448dd1092e050a044c007032e49bc355928d1b9603dc27681a11b9e0f445098185093a126c24a8bb319ca02f40a581d91aae143c21f844315a620cc56e8dcd1baa123435783950ede097c73b85e70bd61a640dc808883431aac21d9311103e076414041978926065c6e58007002202d45d983d9042a104c0d08eb9048e373c213827f017a355c15587570d9a25a46178c308557104c6e5800700224da41e28dcd001243540288c310d8a02443688d3700e220140c78e9d19c909fe21383d916561d9c79f86c710160f12123c011083e106461881371b9908566e583d9000e004400083b90736373409b936918621d4c0d38081034a1c346ab818f1a6e4d940da8dd127321fd46e742119e424da20cbcdcb000e004407480e301ca3b546728d37082606f40cb8493100a1be43798eb90eda1c2c258867524ee06845d9805d1aae2cac6e7841f1862064c059883483431b2400883d9235e25a46e7841f1861065e0718ce51b96000424e814394260f640a1409181ca068408940079b9602446e783d1000e2a020c2c49d030a053467240078422001c1e780911b9e122c00880010762123c1d383e91766372c0cb8c3101023b7c0c28892832f00444b486c90d9a1c343b68197092e12746e88ce5230e355c4078b2b1a6e105448b8dcc832f00444b481970d91084604880071b96124c1e78dcf091600441f48bb3235e065e38884ca800f024400382111b9e000408583b1010230c405b938508ee374c1e7848b0022372c1f68427076a0534672915516964e943118779032d0846003810b1ba60f3c0488dcf091600440008dcb07da109c1d883b5010205346188ce5016e12749d28b0912ea1de42c481978ece11520c2c497093a37442c88ce4800f024400383ec827b22041b1886e812736cc672409181260044000848f1b9604f41e783e707ca0ed41d38dd30122142c9cf843908d61abc0cb81e9042205e46bc818503a21d642568892842306cc5d98011122e34dc0e781d909fe355c67281670172038444a88970b1a34aa0f4c6230b7a372c00080ad093e0aa46ea8c87086a26aa0cbc493093a125c6728dd103b21ab49884091827a0f946e983e717660f3c04980011b96123c2458dcd032e374421d846b0d5a0244249850718224c42048c01126d21d5c3668b970121065e1ca80110bfd04f6049800108ca119c21e86410279050e02f8bb2827b374c3578567190e00cc527413787b203b2078c8051a6d03b69f5896881270ec404980b58002372c54083d71d26374a049cbb31b9601d61ec8a808023000409a80111aae01d45d9906f191502463238dbe80eb04d40034073858a11047e94067851204da00bc0b7174e01c2008c1350002052478c8bb2800f000478c4003882a113a000c0110cb201cc6ab8001186203145d98007031e000c09a814307923232001c001186203145d98037019236fc0018dd100e6355c0dd80931b9e005c21480110e6602bc04d80751b7a019c144829b0f9227dc43a86c30d921b346e4870d0eda0d2c0f58f391a6e0b747604075806e06ec214806905562f5c68d887b0e1a1b1c0f582e513ed019e0008c31018a2ecc01b80c91b7e000c6e880731aae06ec0498dcf0852004432e86590cbe02bc04e821504fe136c1a48d371b92019c1c793ac800f00040038c308003000c6e880731aae06ec0498dcf08521ccc05780650122113c3b287630ed21b4438680b515f2079c0388135000200a400c8bb31d9e36fc16c8074816b02d464680731aae005c04d818f03260b5a05ac0931b9e000c6e880731aae10a439980af005e06640488095a56e01c2048c0170126373c04f8413082a46646e6407380063744008809f0136027446680d3186236fc0488c8d012a1bfc0398289051a02d46de8d370382085413f819501be401a039c0950da6026c04e809f119a30c40668bb30052005c0498dcf015e0cc40398dcd0826466204ac091191a026c04e809f119a30c40668bb30e661b1c0a389688123033406980170006374400885e51a6e0704048820b012a3fcc40b409580220244105809b013a027c4668c3100ca03345d9802901a636fc0498dcf00063744214873312aa1cec36282af05620aac3688dc91baa36f4206834904fe174414483311b99024604d809d013e) (q (ReplayFast.packedGroup 6 0x560018c8d0056004421c8dcd1b960f6424b93eb00a1003600580a30016000c646802f0022000402089690faa104c36186c505121d3437d86e900ce36fc0068d37237a122c1188fd10036000c64680df000201248908b31057e0d0c2ea898f036605ba006cdbf0512000c6468011001a005c6ea80491b9604841c9801510460efa024cdd526c64e7c6e68dcb072a048200bc001003500366df8289000632340088ee51662082429e81010006323406d80dd11d633942ea81d10091002e008806d002e2ecc0058dbf001a205c6a480678512052a006c00b1b7e005c5d9806d002214fc58887d505120a341b9400b802e2c4400b809505122ecc0368003191a01c406f8d3701ba339400580db001a373c05b802f002200040208969082610543638dcd073623ac48b82091ba236f421480891aae01cc6048dd51b92071c47940178006323403880dd19ca037c69b81d1001a373c01780011d26374c02f83cf002e18943158dd51b7e1bdc1628dcd00ce0bda00bcdcf000201c40018c8d01ba339402f8dcb084e3d6c6ab83cf005e055c173801680db003403680011b26050c144828f05264b4c6df41439b9e02dc0018c8d005e01bc3698f3f02e2374c0a1807101ba339400a80110002017c7ad83cf1aae372c83d8427078e06e40dd8c871b9222e46e84171828600047494143801a050c04acbb300222c443ea4071801a373c0018c8d005e0044038839b0d9602545d9804112d21f5420986c505121ba4081848b02863f441dc853f07d9052e1468f771b79050e144806d0002052c969828e812b373c03886cb0006323401780111b960254209814302061b9c37686fb0efa05c46e88497099505c61cd8003191a245c9d992871a6e134446191971aae06fc3048dc88287373c006807107360254209848b07720fa46e981430c4a18ac6ea8dbf058a3dfa0a1cdcf1b96109c36580b700063234017801108aa1d9c8118764812b373c6e584270d9602dc0018c8d005e0252038cdcf0006323401780110002373420a8127176650640018c8d005e373c6e68415016e01c436c876d084a113a093c3df008100363118dcf016e000c646802f00da00446e583d1084e005c20984151b9a0e6c0ab8d570286245c0ee93b3250e34dc24884d1024e2ecc032800c824f0e6c30483bf077216ac09341439b9e372c21383d10c4600440008dd1177611545d98763110e050c6724157884e000c646802f07a2005c20a8dcd082602dc0088bf10ed21c340f3880f037634dc48b8dd082972ecc6c980111b7e1f2496540538006431c0008003029610741cd83bf1e0a25440ab8dcf0102020c00881711ba210a40c1805325ae14742598dd526c63b647bc88eb0c7205d4092867b115d060e6e884930006323400884d108fe0cdc97184e5102a18fc4a181a319ca33ac0b4818282e3000420e808307360efc040891727664a1c631874304e61ff20abc41d010602041cd84390a164e7c8688743077e459c31d846a8113000c64681990111052e86390d480cb000c646819501be1b0c36286fb0da205c40018c8d032a00040e081bf1ba2372421f88e5119e01920a1c1511e31045e0018c8d0322045c08d8bb2817f004416282d11b7e02fc6e4411b87360f9c4184117800632340da86e11b9e142c6e584d107b21af205fc0bf1f85043e0018c8d01be10cc24b8bff01ff134428540f18006323400881d9039e07546728d571a6e064437140a39d122eca048c413083a0f342274089816200444b481170d923744386860680cb36f43f78dbe80b706dc371849d000a1c1a020c96901624142004cc491481001e15480ac8007000c04483cf000e00441f383e51766372c0048ce5093a01046e680ed26d230c43a98f8b1d72069407840419766372c672849d048e374c000939f073610e41df846b01fe1abc0f481cd10d6059c08e40098112000c1f280070002038c004939f08320e6c21c87c708d60efc07f82c920a9002600080070112000c0a58d571b960f9c5d983cf0022373402081d100b6063c0d28009186237444b480ed08761b0c24985090a1e1d2c35684d11642104c235405b83a200447c5907f186203b424984971ba22bfc98840419b9a001c044800307ca052c6ab80e31b960f9c5d983cf002234dc0208f8b021e30c40768193092620341a340418002001c04480030296355c69b81b51b96373421683e7176602e41e78011031e00246e8843b03b202b415486db09261424287838925e613a2004c49704224d92001cdcf000e000c0a58ce5008236cc00180071b9600240de80911a6d00266e78089079e004475e80050d8600246278bb280133e5c001cdcf01120f3c00880011aae000c1f4805b1b96374c672849d084e174c0db82a9000a1d8c5f894230c463dfc6df40058e9a1bbc1e280150235000e6e78d57018201946e88089079e00445d98005001230c40518969022e059c36681d90eda1a846e68425000500260608011000201fc0408413083a37340358425089e1d9c3b286c70eb62b5402b93c50012364c1fa8f61053645746df88b9033a3722002cbb31b9e355c06080651ba202241e78011031e045c61881a51a6e06d49cc870d0d924f146c9800502ce4f4a08bc0c1002200a44b486c50d921b4438680712222203c2098290800b063c5d980651ba2373c04483cf000e) (ReplayFast.packedGroup 6 0x1c0298c31002600c401b8b00806300340038dcf0182005c6e6842f037601ac0018c8d002200c40cd8f12806300c4672804f002b001c6e78dcb07a2005c6e683951e7e001c6e780150d9d013e0038053186200346e780c1037613b400b8dcd0006323400880010e161d9c0f381eb1d46063c0c882dd00fe34dc6df8299053a03ac91582192352138a018c2a9000200c46df8f0b00063234003800d1b9e030400b8dcd085e114c3b386f3118900c60018c8d01ba00340038dcf0182005c6e6842f0022013c22980310ecd013e0018c8d01ba00340038dcf018206ec00882dd03d61c2c018cdcb0de61baa009cdcb079e001c0298c31001a373c06081bb002e37340088001072a125c36787531e7e1c343b380132731005624b800c800f00340dd8003191a0044018800719ca005463786f31d721c2c364805b0552021c0f28e891766013c16d8dbf0c8e2b3202dc00d000e339400a8003191a037402d83cf002e373421781bb00d6004436f8b81017236fc74a8bb2802b128c6e5400780623a245d980671a6e074405c8037002e3734006842f037601ac0088001002a001c4ac4067976602e40018c8d005600dc01880171b9a003421781bb00d600442698f1511861c0437d86d5012e1c1c15481e505b636fc7c78403030a0a240378c3080b700c400681bb00063234051802b15aa3d347f34031800632340c78199005f3e2c618400d802e3734006842d1b9500360068703001a0784051400d805e37540068dc90372374400b8dcd00d6000c646800100622ecc01580b915aa01b436482b50e1a03c454b4031800632346e8802f1baa00040068dc900e200c403382b5152e075469b819103b23394008805b1b9501c60608e891b9d019e6e8802f1baa110c0068dc90372005c6e6806b0006323400880010f261c1c03381911a6e075405682c5011a36fa033c1b9002e373403580111e2500be0068dc90372005c6e6806b0006323415e8067186200bc059805300e2028c036c03700d901c6038807383c22eca038c0671862014c6e583d707d6374a033cdd10002019c1e786cb1b9e10ec7c44067801a372415e81b9002e37340358003191a019c5d98037005602e4036cef915a9019e0068dc9057a37440008dcb007a019c6e7843b083e0f9c23340678372005c6e6806b0022000406093cd1e261db4009c18f01220202006c0670146078405c8003191a00ac6e881db0002019c21d88d51b7a2b5436286d1002630c40cc806f0fde0a241478dbf001a0b0c7c08dd280271b1437486c31ea2000c646802b03b6000421d88d51b7a005c6e680111fe23e2c45c89110512063c6ea915d05520adc13580131f09019e6e880171b9a000c64680110002373c02980c1186222e46ea8067176600ac1ef8ad517761b0c36686291ea21db46df8091010644b417e82891b7a364c0ff82b680cf373c0008dd1117237543658dcb002e37341ca806d1ba60fa4033406d8c4a01b4878406780a6019a036cf3f0ece2fc2033d17f1861014e0018c8d0332002a024c5d10505006e2688410802f006c618800127de019c6e88dcb092e301400b8003191a012469b80df003630c40c78053083a046c6e786cb14262ffc1f484d11ba64b5c64385671615005e0338dd1009234dc00d8c3107de005c6e78dcb1f16063c0874067803630c420e81dd087e012400d8c3100060004029808307364a3c040849103560efc1bc81cf22ce18442874065861a431403f4049803630c40248dd1087e137c8cd404980ca373c00d8c3107de000c6468011002e01c403381a31aae06ec1cd80c103ce1c2c383870f0de61de43b688c519ca0744075841d0d963ce40368031009101b600080ad00da102a033c01b18620fbc03280671b9d01c60328dcf003630c40c783ef00cf005c20e8d9a802f2ecc05e801680cb006c61883ef0002106c0328dd100ce063c6cd8bb3002e02e48e78d5680cf019c2708001003630c4032807102f23e2a038c001003630c44c78f8b00ce000400d8c3100ca374420d843907de068c9718d5703760e6c205806d176602e400b406d8b7a0aa49788027051209cc0fd8ed91b7a09a451880be80cf006c61884392335019620d84df03aa245c1c880230a520634041882b0c223d5a00dc003191a006c6ab819900ce002c6e88065065a34da032c01b1aae000c64681990016037c0da81170e12142c37e86148037000c646801100e22ecc6e583d912d2006c69b819500ca03fc005401b80e20fbc00d8dd109be142c03640718006046c036c003191a067c005406787de006c0018c8d0332046c005401b976602c400bcdcd000632345d9802b006e004400b8dcf07be10a40288bbb0d861b24388801b00931e1c3a684291b9a00442208dcb1baa125c31281a90a9e179c36784cf0bd21a1c27883971d82136200dc0171b9e2ecc1ef84290022000c646802b00a21b343b6844f08261b0c37788c519ca00dc000919909a2434400d80ad05523b0469b80eb00924a0447540499766373c1ef8003191a004401580510d861e1c3a684291776372c1f684970ade1b3c1e584f309e20e640e385528037000c64681cb03a20a546ab401789da000c6468bb30056004400084390832119c23583cf00a21b0c3a686ef118a33949cf83e51b9630146e9849703d20f2c0d981d7190e1b6c6e485d10569))))) (q (q (q (ReplayFast.packedGroup 6 0x13a432f93db006901ce1fc807109be01cc3a881db234501ce03983fd00e2137c03f8ed311d501fe1508275004d01ce039840100e20e841fe83f909be1abc010830d1292371c1ab88d50ea201ec23082a70d5a01fc0b9890b0d0604bc4d780d90a7a184c987801d223101fe0f98c39061a1ab40f9881f12161a0c0ac853d0fc2184a039c07107f2137c0be807d15da073c3a88a5280e31c5400f84e700e218f43a88647088901c68a284e3090a01bc4b5836f00f61ab4357807117ea01cc32485df246a261491140738c6a1112038c4e308fe42dc357845d24dd01be273842126162634228406d82fe178c322922704ca0fbc403835680d71ffc034c27108bd019e3428c270405016e1d9820280b31474094822927f6101c0134053986e28f2027c0e5034a0432020d35d0ea9002e0058992807f2f541288e00806f4d5c5ea403186ea2612015c2f50466271c142803106d200dc6ce834105ea08cc14289c7006201e401589bb06d200dc01f83cf1b463bb409a8539223a37ac94f879f07d219a421587251b3e2e9448d83cb017a09843aa875705763c0c366887c806f0b8c170892e806326fc1b189a6805f0b9448d402b8b9601e200bc01712a200240008037005e00cc5278549006201040158c3a808300bc00b8001001225440198a4f0a92004412a8bca8057005c0088951005e00cc0048001149e15245e5802f002e000400489510066293c2a483cf0056378a017c037002e000400883cf17a600bc0188c41005637a201bc011002e273c4e68ff107d900c600b8951000e082438f402f802e273c0038011102e00bc5988239224100be01781310256005c008881712a2001c000803b139e0f3c6f48069056600c431186bb1f220b0ca1388e31aea38dc43d8e3b16c61c7a018c017139e273400b801105ea205a017c0170d061aec19c402ba006255200bc0170a36001c10392ed11cd005e00382070e3d005631e8fc9054100460088007972a001a008c011172a250c4738209004a0ecc00a801d12a2005c3568d7712164bda00bc011172a250c473820b004a005400e8f190d5a242c0fc9230802b00445ca801d139a239c10583e70c92033c7679053250500461d483b3002201645ca801d0012239c31f8209002a005c17a923105a6140a00bc0590416005c00e928324620dbc276833b2481005e041802b002e06c42e3402b82ba1c6200bc15b0e31005600e801107660ea45ca863f11ce082c29e8951002a26dc48592d6802b4a0c00a923080230ed45ca8f190752239c104820b0766250c04f809d003a25440048341002222c42bc861b001a0dfc527401180123c645ca8341076a0444473820903f6027c7fe8ecf1fda00744a88ad718a6003452780331aea32946208b551bd240946ff400d80024de4638400b8bce178c4c540098cea2a14004837111cd00261da93850012002c4e68e9f07664bc460e4007800e1502005c15b0221002633a83b50d564e1435783ed0766002c259800d0012053c088400d82a64a72004c6ab0d5e19d4004800b87660fb421d846b0c6e239c4a184a71d661502004c3ed12a21aac35783b312e630849109219096615044e6865f08fe435c28581b1218648ac76883ed0766435c0d88360800f14844734003813a0b149f94001800e355c006800b0002054474240019b962ecc1ec8003191a002c0008009002e37346e5801101da4da461887570d9a46e405d905f1b7d002e38180071aae373c006802b017a002a015c0171b9a00246e593690eae1b340038d57001a000c64680112372002e7ad8bb28003001c6ab800d03960004757802b1b9e005c6e68dcb085a2ecc588800a8057001c6ab8001001a072c0f880071aae00240068dcb002e37340088151176604dc0174009800e355c00681cb000200240fa400b800e355c00b8dcd00063234008802b017a0144366876d089e104c20a85cd186100266e584971ba200c45d984930012372c1ec80071aae00340e5800b001a03bc0018c8d0056063c0038d570396005c6e68dcb072a00f40358011006d002e0c780071aae000c2488909251a1aac0d08507001620840d18c308013001c6ab800d0396000424980311b96125c6e881f717660f640018c8d0056063c00b8dcd072a00f403580110246002401bd2f3006e30c40d18d3701be01046e780bd073a014435b802680834c441c488ca806f001c6ab800d0396005c6e68dcb072a10b40088001001625a421d8ea726221b0c47284d10d4e1d2c8ae83f68013372c24b8dd100622ecc1ec8003191a00ac0c78493000e355c00681cb002200040048c310016010421d931108262bda004c0030922001c6ab800d039600040fb81231b96125c6e88495093600c45d983d9191a00ac0c78493002e37341ca803d00d600440d18d3709d2037c2838ea70d56373c1f68009017a15bc02886c30d8a1d3435986e9274607ec28c83030206239c32984b90f2a14c45944031800e355c7ad800d9b96339424e800c802b110c353927c80270d34972400d802e37346e58ce500264da41e780b50019004e0018c8d00221d4c75c93f0801b33946e580171b9a000c6468011176600ac049807326d21d4c3ab8eb90d9a02149814005805602ec1ec849d00a2001436140078022000400681bb000e373c02980c11862004c2098081031e079c00a870a8027) (ReplayFast.packedGroup 6 0x25c4840801482ab4cbc9838562810b0c1c18480bf004e31b41d3914d233e0eac34283410116021476d40d98b6e18d42b6408b88ca16ec4648a80810b02fc1838309004e31b481091ff00ee00cc34283a7229a467c475806309260a24311808b050e16dc29280011b5e2f4c7148e31126206e442e8e3f010a232205fc3070612009c0318305017e40844cf40bf861231b2031c1ab06120c1c47581ab0cba0c1c18490c7038203dc18282ff0d0611dc2ea85db04e6009c63683a726420e7c8b284b1021a1a74221813106520c9c54b8077038603640318c6118f2285c12f8931179202fc0aa40d98cba17542ed8a97052e110c34e830503863f7c839806101b1070e31d846483830eac01341bf8bae27e42ed4063a33e331c03141b981760ab4762884483572e5434184770fb103e607c8c7c8353078c4514199889a16240f6409396ce066203cc17d23d1001e355867d075220bc00380790a7a2c7c04940798d560ecc003820300f106865b2927080f30ea491a80790f0a33344994007870a001c97683a90d560bcc1d982030f09001e29e853b000d024e29f8092833f16845ca80fb11cd06760ce85770afa22a20cec8a70b1222b20cdc1151fda3e5c9924199970e052466d419784420c4c39f87410f3619320cac141028e31720c9c5bb0b6e17e4642405380a625920c8c47d08f618fc05a40538322014c1da8a6083232e3465d4053a4e2025c09a81910326280c1b3835b11a627c476f889900a609d445b8c648327025c019836b06ba0d8c52e8aa311ea3b7c44c8ce104ea22dc55341918cd2000c1b18c37156d025e61180970d0a41dc44d9247016a0da41b58865121e08a43dd4097913e06449238685012e08f20c8c0331fea2dba0c2c7fb142d060e44282e5115105e617082e5138905d612b8da682e336846e1824f132905be49d885f10c105764218bce82af0b9416f89d882a305440ab8d5504b2356a0abc24f049635a20a8cd4f1a9a094c6a9414b86c6000a0a1d0bd165904a65618a4882430eb4810411b80661a1a08bc571107e1f0494c410f85161f24059c0b310e1040e277878e82030c2497040ff887e08b207dc527168503c61f48c4c81231204258408d87d23302036c315196501ae1b1888e80b3146c9998305132d00c618280590bed000e49b80031472023451e8091147e01ac502858900d9000e50280f1011a01ac0488a3f147a290c6218031147649c449b82e5081229042cf8003001227345b580fa800700c451d8091147e023451e8a05126e0b940788a43081229042cf86730a36178c0358a1f142a331423285951c2a39a44a98cb50006187207dc08d147a01ac50f8a3307e203c45218091147e28a415c864b08e903c63558031147619e40468a3d012228fc0358a1f140a49c4520803300da28e428d820301e224dc10d87d705ca1c8c36082610c6618bc11a8cc50bbe4a22046ca05188617240358a1f011a28e40188a3b0a4649c40488a3f140a20ac09485df07de24dc2c482e50c5e37ac3df821b0ec2105c2b5408d940a49c41aa808c81732fd49a9406b926e01ac0488a3f0b2a162450a83b3147101ae05c81010b9202e45028c4324e222dc4708305070e05ec03588bc8173290c5028091147e49c405c8a3d188605f42238a38817302e42ef8091147e28149388c4302fa2bf451c893704360b946f540b9806228ec938935f0b91024693880311476024425285c88123024435792770d5e281405c8a390d5a03ec62140b98d5e29040188a3b140a022c6214091817228e43568a430d5e024452040b9806228ec93889fb017228a4097848322a902e61da823b09721a5a018c0310172290449b857d0d5e28fa05cc581126d02361ad80bc8063150c04680ff148249e43e887ad148628140188a3d020626142ef85c924e20c1441590c50cb61954621817b0fb100c628b85ed0b8a00c473c8265247a02f2046c0ff1486150c50286af147e023497391f9017a040c1828a3d146a1eb43df838d017102363f386c101fe1abc51f8543140a023451e92ef017102365218a05011a040e938836f26a6141207fc0ff0d5a28fa080c6ab148103fe3558a410b9203fc51c8667140a49c449b82e50c1a1d7c51e85df18fd03fe355883d148103ee1da80a481e3146c01986850d0e19a451492ed01e2080c31f83a9142a49dc8a6891e81e30ecc60a408d8f8624da036ca1f011a01b4621408d8bc6290c35585bd143e2904621808d145219a4029408d8bc6290c2f08a3b0bbe22f4046823b098e21c427e923108e628ca046c5b10f7501b61b2916b134e1e5441b87a914661724046806d148503b60e1899a81bf0b84171896281bb218c42b40db9326002c07d40c197ea237a05fc589044214e48ab8312817b27cc1b18a5e81734ab431740b7911221c205ac3b7040502ce1b1885a81470d8c442409786821702004c5ad0011025635780a481270d0400b40918cca014a046cc69116e1e6451e408988f24322043c087085e10dc72640879c9210c472b4085a10637fa041c3050f1901fe7008db104ae2f5201ac03524e101ce126859a80e31f344c489e1043a292a037c33525060d0201ac6ad00e601bc038803500fa1abc5f7835106de13b403f8033246901fe67a9234806b01cc0378035030e139c03d86af04ea09c401380ad074a42041d5926e806b)) (q (ReplayFast.packedGroup 6 0x363578079001a00441a08015002e27a2006c01100f21ab4009801f00860c1430284430d5e0d040068053149d007e35680350025004635680130022007a01ac0350cba0c344fd808e806b01e499986050886234453740118d5e004474381eb2139004603c80350d5e073c02c823703ea029400883ec80b300d40e7807909f607ac3a881f50c9201646bb4035839e074c28381f50d5e07aa00fc0130d5a007c283803513f60c3424381871b8e2082021d0370ace110c302403580261ab400f8507006a074c3fa80790112025407f8443259a19242748e95030e250c0c380790a8218fc1d78ea1150605a4191831b008502562838089230a304a00fc07926660c1466a811e8027004c03c9333060a047c5ca8942802701e404a8115011e004c34091b48027045404a801f0d5a0c140778013075e0e747d58a0920620c740528ea102c6025a009c383060a01e42a093330c7e0404009835702f603cc07580e51412279c07a8053016d03d61788d7710a60a8a009c0790a8218fc1c08383060a4ccc14d80130d5e029449e8ed5113240c44f380f5188e025e03081f3012d03be1828079022a02542a0801f0d5a4ccc8d186af06a20294138829705360584077863f01ca060449e8ae71da903be01181211a7e062a047c0792666023c03c8541003a4ccc1828681006243dc567877f130e4a4c07980ef02fa0d4c18c86af02ca03e20b0d2670431045603c80950752150499991ff13f6332c47f817b06ae09c414d81ad035e3e5c0e688e307d904060c387a4812b195428f8101012a146c32d865d06a209c4372896b0105025632e810106a61ab404a4101822a1abc0b0863d020209b402992348203196c04f807926660ecc4fd853d05420a9c009808102021fda0b0c01f022a1abc04f84450c8e116c22c826d0a7a07c208ac65d0a361ab403c85f507061d443248bf5019614f415340798a7e01e205bc05f03ea02da03cc1f900f207fc0be853b075a0edc07888ff0416058408a811301d24784071835313ce059a0b0c1f9076e16a40d481f902fa01e40ff83ad11fe082c0788035041a48ac0b0420d83f205f403c81ff075a23fc10580f11b8a018a105cae5123a28dc60c81f483ff0bc49f3407980f207e62d48203246a16ac2d4826c83e3020415341eb93922dac62c41e995420d8c516409582f627ec04a41e5816a146c182811f0061064628b85c2816b08a45a4403180621a1493781eb03ca146c34083050cc200c40c8823f006207ac0f2851b0d020c14330819103d208ac0f880b50436001c3eb86c10e4600cc4818053097a248c131826107be08d4496863083e3097c25e89d283d70da40f441e583d20794018836306ba27bc52e84b714ad07961af81e5016900c61da80310a36016c2d081e90d020d7c18290f71dea2c1c24481eb1da205fc4d641eb936e08e4875403180a6016c1da81eb03d20d741d9803114b612e452e41eb86c607a662483b5197507961148ace83c701e41af411b8cde27b2021c30512d60094021403989de248a003c1e3023619a40038053007207920f1c1e5000e014c08d866906d20d8c1ae89bd18d2297201cca03134a0d6c63489f0800f00e400a80331eba490401c81e3000e00540f4891f134107a68a6803883c700e400a81e303cf1a140154039909e079c0f2800302560d7405e8385034200e20f3c1e50236199c1bf84b5133907960198f5d1579078e356803303c6014c08d86670cd2198c7ae8cd3162e16942ae41e38d5a078c00a80331eba49020f1c0330236199c7ae8685167a2ab4599812b0b4a2fe20dcc1b916f100660dc801883c306e436e41df83721e4a0afc1b91e8503b629f8daa816f2dfc0af80b681bf03b406f89cb05ca24aa0eec681095e289c2b141dba40609220ebcad70c2e308421e84690c1d025e1458097016d065e11081970c9e19443ce853682a70cf40a781530361075655480028393068449041c5879e3c1a0e1c17d22c226a441c41a9876627a207cc11503e606a407c41c184ea226207ec0fd047506e60a58828836b156c5de41ab836a06ec6a2406f88fa11e423d806f004d06961b18a1c82ab0d8c55c41418aa21cd206cc28b01b10436037822e81b331e443640bfa03e0a82048ccff02822f3a045cf7b054d01be012852b04ee06fa031c02711fe4f6a00ac683002a11dc759857f045d00568a6868308ee018c863897d02120e9c0138015228e22dc3d9401580c625f41d38477218e042434180271de2022c00a86832592018c4be8477074e431c0848027011600543418131228e1a0c0378b2506ae0694152406380c6431a042c2211b71018e0428091017e1a0c23b801522e6018c2bf8ef1136902fe00a9173010a022c1a09358812302143418090810b15fc00a868308ee04bc7d583bb004e451c41c8084811715fc8a686af011611dc34190c7203e00540428fab1202451c41c83bb05421a3481e8ca907d9022e00a86831f5645cc8638477010a04243558027041a451c10981c905420a949ac82c3009e04c48204085972a043200ac307061202fc013914d074e0eac63680630d0611dc00a90c70c3212c4027813106520c5c3558c450d5e3d5c33f85b50ce100560428307061202fc0138c6d20420e9c8a6919f075623ac182865d00c61a0c1a0808b0d5a03640aa8325050e293c7188b5f001a) (q (ReplayFast.packedGroup 6 0x29624381d4812f11fc0ea4095860a0302038c47900e1020e05a817880ef0e740b3407188ee3032034c54301b5019e014812680171a44005405b8f6a2a02029d17f00c205340d8404b8aee1e9a015c00306c600aa003c0070251011e003893e806b001c91a4033800e1332015c0071575005e1a68a7c802701e4041400d88f20752003c7b3001a001c35680130d0a31a40158067116d001e8ff800d000e005c02d835500662c1c1d98034802f003400991ff00d20c1413c8077218a433c92b8f0902f6025c3a885fd10f1001e8ff818f0026003450080170d0a2a042cb80530b6e001c18287d70e4601c4144846d04f203fc03b9353219e086c76390211e120b5413082630096011c04b81c3111a02549108736812f1f1c64040958b7a22342af8df31f763152038c05323fe0034038852b0a521a1400b8901121901c60068053060a005c03885d704fa047c0c24071a3fe00340298685005608cc18280130b6e28045408597002e177c2fe80ad012a0dbc95f8809046e26c42af91fd00e236ea04ac017130a4ac2029d1ff002600343428355014a014c033859d26c60b444994031a2fe3a547be401f803e278c17289c2803f0b7c1708ac88027004c18280b68027007c04a81e70026007c00686810a4619849eb86ad07de11c400387d10f02005c0188107012e075205bc017003e21da04ac00d0026007c00b80950ee6148c340806f0cc1025e2af84d4812b003400985230d02198400f868500620ec444c8277032603ea018c0170ee5004e00680310a46485c0098277023d004e00680130d0a306c358403180d2007e0068031033e2a043ee8c6d003d014e77a88c6808700840118854801b010c0299271001a1eca021c043155501a600b89ba8087010c029c01714c1010e8ff80130f660c141c2835302f6250c04a9270806b08e405b403382fe403200bc0f30436010c9388035002e195c03484790cbe01bc445803308ee196c15080f31132276c3d189810d5a190c31e850700a628f415c85be80a7010c019847104420d8c187895b1006257200bc26501e6005c0038035008611e40ea927100d201bc3e887ad0f9e11dc23880530a2a1cba029d099147a0d8c1878a9d0cd2194a021c04301e6001c3e8879700662cda021c035092249c402191ff01fe00d400a810b10d220f426084c903d22a0442487ba8087001c3e887970066486a00bc01700d200d4938801500a6161400383050fa21f5c3e98781012e010c8ff887f11c222440b581d50f56177c35484ed1dc603ba04bc0690172025a077c1a5150d02e693880690a5e47fc23680ee80a7014c0348a8880a7014c03486ad0171014e029806925f5014e00b803524e200540298033006a49c413c830526a643141b78e790bbe3b6441585d90cb623ba00bc069002d010e332804281732a3451f409794fe2a2a035d03d1fda0a9a034c0691502007c938809700d6000c00387d10f2e00cc8b5862d268a086c45f883904ea2b2a04bc06b0006001c3e8803301f20d740f2934480d7001c3e88033035e01ac9388afd24e201ac04b91e880d701a4938852f00d602e408e86a305dd02e6342806b00d249c400a8ada80d749c403582f1020a47a405c811b07f617f422c8444820b20e4177864704ee0414460406ba4e2182c66e91e880d300cc00387d100064d1403583b10026001c3e8803324e21a140348177035f086c9a2417785de1ac2034d2710762004c00180070fa20d7403487ad00661a1407b81050a661ac410d883904ca182c03e845d26164d2c46083ef1db21ffc85681e480d30ec400180070fa21dc4019927103d607c403480f70a66086c41c860b04e205dc8d18aed0706233c11d877507f22a540ea417782f60442034c07d21ce06bc0bb8ce702ee05ec03e9161011601a20f8c3b10006001c3e8803310d207c407e853283e30ec4001835d10d20884263894483d7000c1d8836306d608ec263884c823b49c434291e904f20c1486284a507fe0d0402c871524aa39d438e811c83cb08844a741c189c607520dfcd7903a906a65228363157d021e723842d010d062e25b8a808303433c5584179860a08a413a89811e01059e24783bc82cb1abc232416382f227920b0c15b00c1054e18a903682432f440a48d7282374d4c13c80b91172324a08aca8100060dac48340398072037a086c4c5150104062bd8a8081ff01dc2b540f9800e1f443cb803322d503d65e991c5150103ce00387d10f2e00cc29c40ef80ee04342b540b78a3a40bc1cd81be815b0c145fa835106a609ec0bb80ac8143112c540409799ba09e42b590cf104d0166295802104fa0c2c02c80a124990256182867d116e0704330408f847647bc001408998f22a0203cc0790bda17845a64083967e2b7c5a0407990822d1a03bc07726a60c145fa90c511d205ec3e340438bc61ebc3f287e88027010c00980830a5e01e2041c08f24e2010c33e808923d20e14182837d11c20d4403682750106061c655408f8086235a033cf7700cd0226044804324e207948f440898086004c03cc033000e1f443cb88db22d6235a009c0430026275a02cc30b0ae9010e3d98385008649c40be82030452213c33e88b7060a07941be9377053609240a9404394c200d611d8003000e1f440198310803f130c11d401782360d8c52c401398d247a2008c5511c49) (ReplayFast.packedGroup 6 0x407a01ac035092e389201ac02b011a009c71b85ad043607a401a8dfb145e00ac54e867705ca25044bd893506ba29ac1828946806b3a0c8a48e39002300440004027805615bc27c40238056008c013880c805f24ec0f2897a804f00ac04686af0b5a009c6d5803505ea15946fd8927005e087a01ac02b004e023435587490d5e01546f2914b0002015c05280b11c72185c39488f721ba09e4676803525e603ba058c02b1bca023435589410d5e24ec3a4800b0bce09e44a640a58056023435589410e921abc13982cb001638e202bcdab049605741c58dfa80ab009c046805500ae018e00083e902b9015e0158027011a1d24357898080ab00ac013808d0e921abc02a89810001015604680271b5602441ac86c300860fa45e74043805a0152013c02b011a16b404890211d8e08cc031802703f608241038de5000202945e7804306b21b0c02b8713017630f414e8dfa814b0fa4046404380560a2404686ab0d5e350c0488bcf137237ec4a9829d1ed630f470f80b10052099c7d28050804700ac046809110e202cc11880ed0086008c2d785ad014a088482e8daa814b024405988a91156060c4538dfb0bce3a0c71c40238046010c0158e37012202cc04686af01ba27340ce404381da0c140158673011a169c6a18231270a04bc04880ed06860d4c021865b0ad20cac67f80e1037a30cc08c4023805603b4118808d061a008c2d39385025e0d4c052804381f203cc21f8172804700ac076830d00460084118808d012219dc02186af025e037405290c50cc214b42d6868e826b00ac18480210cee092419c92fd105903b60488868811b00ac04686af117603b48bf80310c0600ac04688bb01da00c41428daa806300c411940ed979e01d4712408d9c4a01d45e7917f005605e403a8bcf0d561abc61e805f1c6e41e46fd809d15ae16d471c80ed0a7e0a4c0a08001229602342ce80df0d7e058c005412f812208440b4410d821a08ea048c145179e02440a48d70812305145e781350122090c00a812f028e04446514243812205145e791870485024604881459ffe35c409a813f028a33fc65180e31e4a00540884243828e328a06ec0dd1a4d08fe8a38a25053d08f65d780751b6d08e60068015203e451c55882a5014e013c07c4127914a049c589421987860862116c66b0cda07a20c9c0b50472064c116423997be2f6c2698b8e846f2db40c38ca0846b013408f8be881fb03f400142318d5600aa116c11d172108ae050896e845300ac1ae80bd12ae19d49c280090b4e298455a82211e8a1e841b7823520b508660f981ed154908563e18f451565012e59a8b3b00962c9a108d2eb114901a60058069132100e617a8da3007236ea0b2c02b076a0592035c15b00d508360b0805a8417393c03a8be6840724ec1108a7883cf003407983b712bd0706053837882d323c471a410f801a0702053c0a71dd503662698d4080fb0eac2d1859f0b4e1a3403e84911092009c60b890101ce3b1c071806103e63bfc087873101b101f634686ab0b4600542cf85a70ce6196c32f847d00ee2264101807d13b603c4489826f16b605a440d821680fb197c44c85a70b3e01dc32d867300fa0db419a407d8b3e169c018800d08fa197c339820b02d2085c111881b00fa079a105c01516b5080e174820f04862ac20ffc9f524a507e601a8b77030e389c6a084d31c4507c60f484ef166505be0f9816e83d72dc465c817f1959079e010830b1da6082492a93ae823b2f8c2698be6802b00549384035806a38b2082c6af005502d65f58be51725011e0238d7f1b1605fc5ce4047808e061c0c98ba0808f2e640c28d82806b38d42698d42800f001c01a86af03cd00d600386af03d600d40038673016a20bc0238c0f0cc102d61d383ab08c900d60f5856f0069011e2b781eb006a011c0f580070ade3a9435783b112e63e2c2488105016a027c21e8ac70ace26647e7831910320bec153835e820b15bc40640b5800e011c35783b1092244f47c58ec9054e49c2023c0470876001c0f586730d561abc758846512be143c08283ab1fbe11dc86380b521c1011e00380470d5e22ca023c1f1008e15bc4068006808f011c08e41f1800e186474486af03e2257c0df81f903fe05fc6be84d31a5907fe5c584d3173507c60238eb103e24ebc01080e515cd07e65cf817f1b0107c600380471d6214444af81c10d564c4205ac0b5108d0476226811d03d9011e3578006806b03ec44c4007806a07ac003856f01f61eea003c1f1000e059c02341f1895607aa0d4c1a903ce2d2a0f5c1a90055079e1da8c74835306a435781e7020224ec1da8577164d079e0d486af165d06a60d4858903cb15c435a41a983ca0ed40d4857d12710796311811f08ca0edc2d941d581ee05de0068490820304040bb893a8387073c5d44055879e0152028c3cf00a1015e1e7805680670f3c01941af879e0f1a0d2c3cf0789067e1e783ca83270f4c540418d87a22a020c3c3d5150106161f08a8082ff0f6c540417b87ba2a020bcc3d7150101360268a8082ef160c54041678b1e2a020a6c3df150104a61f18a80824f12fc540411f8b2a2a0208ec5871501041e2688488820b134428640ff89a2063207cc4e503a903ce27481d481df13ac0ea40db87f20752060c40103a902e620381d4816f13740ea40b5830e0752056c17f03a9)))) (q (q (ReplayFast.packedGroup 6 0x1243f8405581d20292022c48f0462008404f80250066034480c80c50842006c3e3809d008a23fc13e80710aaa3202022c033004e026c01080ff018a033c04581ad13ad00ce02a8033020a16d4082804500fb020c938407180421f1c13e85d680db004447c808f046d01ae0a6818d1795015602a933324e101560198045004e026c0109409002a016c06b80cb000e022c07480f9014a08cc03681331746024c0594045820a015407c803300aa08c4022805b2156009c04d8021026601aca0481a9012621a2035c02501d220bc3004045802a0114a0440558066015408280450b6901560198055020a0edc2da4055820a0054012882f01d2008480c894300aa2a7c0bb40558042027c01284652032250c41780e9004e026c07f8ba90b9e07e402180a3153e1bc44bb8231042101160f1928080670914012882f01f60374010899901c2009c019866100ee01141d18146808b00d438d403381f6037400a9408805f18743a24027819a035402d80d5019a08c406380d3013e0274013802f020a187c0199409020a14fc010894325020094074882f0cc2041c21080c1006a0044022807f217a2b62022c941001605345ea4033804e08c404f809d01aa00bca0481050c3e14fc01089432502031c069802501ce0a9c4178661012e108400d8a2306bd00be013802f076e041400a80d5019a08c404f809d103e010c0198177037e043c839918504fa1672021c20b029a06345ef403397f64f8a017c027020a16d2013c0c701ba5024424807702b9008e0118011006a08340214023802202440118043016e0042011c027008600bc7cb80230022056c0598015027e35fc24e8974804f0044021802f02b63fb47cb8023002a3c9481e83b519ae217c08487bb08c60094247889d047e0a146714023808a010c011806b004e0ec40388b8300aa00cc5ce4071802a00440a780e3062e1c84982943308c602a45c881bf023a268c3104033891604fc5ee849d00661ddc377812c80ab2edc02a801102b2118c0828b7d1786092c5d58071203d009e021804500aa00440ad903d1fda1c5c01180110086056c231806b002a3c942b9833d1fda3e5c81e804500aa009c03e8231010901f603e83e902a102160d68017053e49c203ed1f3089a0fa4042406b8086004405b802f81220042013c56f02e2009c01740238086008c0228055008600447e7806b24e1008e021804500aa00447e78bab00462f0c12c803517d1008e02a80111f9e2eac16080a3063e04145c18e8f173a04fc0118870805701f40154009801200aa0aec2230055051e10b802a828b22ec0154141866600aa097c92900550466782802a82231d2401540f9901a00aa077d385005503b6752802a81d319dc01540e78cea00aa070c673005503762cf802a8177169c01540b18b5a00aa052c68f0055015601585ad076a029402a802b0d5e02c45f48bab04b22f0c16082f5104e4ccc9cb8a7081630044805809d02b6044495480e901ce35aa052c02b00220ed42d680a5016202de0ad819a81632fa45db825317850296008903d07d9028e19f802a805b094405d802d038a2112022c011008a024601a83ec80ab00ac1038fcf0a7a0ea402a86732526239a02ac02b040e076c33b9292808700ac0218054811b066442f405599722804046805519310236129825d04b232445b8801d1911018e29f89d480af00ac008833f00c1015602b83ed00a9015e0158011019e0cfc78c40559d2a07aa021c68d002100d6346802a805f094c6cb40278022009c6ee825b04b22edc81e8170804f0044127824d04962fa481e8e148047088405140118056023401385ad0b4e04140118dab0d5600bc01a80431c7201541108b45169a2b1400982e50021015601580431c72023401386ab006a00bc2d3810514a2295450885e105ca28f4008cdfb191e004201ac02b005e023435580270b4e04140118dab00aa08840318057006a38e2031c02b011a009c2d68105004636ac17a8565080a37ea02bc02b020a023401385a7004636ac01780550442301c2ef8ed900c600ac04680270b4e008c1434055805600bc04686ab004e16b42d38105004636ac0218e390026015439e8a471582277c76c80571bf63374125820300020dd49428e1e80af00ac04680270b5a041402a80231b561cf44ef8a470b4e323c1ae80010406015c0c04055805638e404680270b5a169c08280231b56179c5228abf043a0b944ee8dfb06ba32d453b856b10564d3432e8800808700ac017808d0d56009c2d38105004636ac01ac6171d0637ec1258001036a084c17c402f8056023408280270b4e008c48d8289130200041f4802b1c4a008c6d581fd020a24ec04680270b4e02445e7802d00861b0c3628f1b0d721fe4112822705d6298a013c02b020a008c0468e37004e1d24347802f0caa1502013c105004636ac12c825b049e37ec5e793950001008e01586af005602343a4802b0d5600ac011808d004e38dc2d68ec704660a2401a849300aa38d471284b3243210cc11781d1012e07ec104820701fe3794000834316ca0acc7b4872b1e7e06940cf83950aa238b49fa8e3880ab00ac0468675092616b40118d351c5a08cc1448023011a38942168395045e06940fd8209040e3acc3a78de50002378479d82b31e9500d6015808d004e38dc2d680230cee00d471a88f1016e) (ReplayFast.packedGroup 6 0xbe401d88fb0f6500c60148031028a08cc0244031808a006c0778105002a092401885b4809300a400d80ef020a08c42ad8557048a014400880490652265a028c14505ea06347158df71b4e18a402b4029808a006c077810500a202ec0148f7f02d901468a1898080530414014801b00a232d4029c7270111014600a8105003603bc0318981028a0f045ca8029054e182c03d8113083e07d40364045972a006c07382c111da0b1c194804505d20a82022c01b058e433c1af403b9dee260493840298262039c43583448037006c43581310dad006e077801b07d2006c08c802914021f2481080451402005400d8119020a00ec593844910e603f40cb8002807700ec00d4045905e3bba00dc105046203bc073804522fe3a2402f806128b6004400d863700a6049447584210229011607780150052018c3e4810500b224ea014c105005200f639880111d2a01aa014c1050076283401d8105196a00541188029012a2df410c80c9264900ee001802506c608a2014d2f5263a3daa012c23115790086000803f006e15448d9401788ca04446548019001e15441f78017092e07a200fc5df084a0fbc0138111020a08c46fe80c30c520ac449d80210002452c00f87ed1bce17640428b59109623f41bb837505be078479d826a804318a449d854704a238ec1f48bd0802f009c0888105046245044b98dfd184238f400f80170001007e71e8dfd0462452c2c591430fda176406f8dad180e002c10e8162802f151c1f28e3a801f006401e802702220414118803b00e2007c8a08973196238bc007898f12322c1415880af01a2035461f812117a2020401480510d863d440ef81b9036e06ac7108d01002e29a41958de706862fdc000401f8462009c0828111003200ec0388011003e008400082ad004a003c0e980451c66070421f80810a1e174c0ec8d04801f38f4717917b11ee003a012c231004e04140888021014e38f471788f727ea03a482d8335014a0c1c058925306bd00861188021014e0b3c71e40218222452c08282490042009407480a500aa31ec71992871c79007e0088231004e04140888019007601c4314893b00fe020c00080850b16007c491849d00f1021605382cd1c41020e3148551149901fe0138111002201fc04081050c5224ec118836f0106127403c801f15922d4c042837514f603a482d4079804e0444008807f010218a42ef8105046215142a880012296021404581d3014e073c0e081f7228636a42ec812f043e01e2045ce3b016208cc207821f1b59021601381110462162c05393291c5e3404091824111d5020e1b785df03d2248c58e8a750bda4d3458c4081846235cc6b780a7087e05cc28781d9028101fe08286291276177c088823100062cec5878ab9165e3bf41168495071e055c2a585511db231cc00082ff06024a1485980bc80e337e46fe843f03a645040e0804502e6143c0088d611c0237d40ec82bd0ba633ba01dc0190067125c9f1402b8032125c54e81050e8d00660138111020a08c46fb8019002245044b98cb11c4e30847158b05056200ac7118919131e30ec05780d101aa320c5e58d6d005206ec0a480510d8e057a015c111020a0fbc4b98231184238ac1f280a51c52195431385d51df900666fb8027020a08c4061802b0c5618a47148e2b0176015456b80450002389c01d82ad085200cc945807f1c4610540388c3b1ada020474981bb0032063c5e587071fcd01fe30b85bd11ee4fd46f18e1d038e0802038c3ef082a30ec04081a301b2388c20a8c3b034e068c0bb80f30cae0e7405280b1077d00ae001810502a9009e118802b22fe041401384650022063402f8061013e074c00d8df71876389c01980a1082a01c45878e2315ce2fec8c280b9143100ce577896f05ca2a22013c02b04623a2402f80610022074c00d818d182e009c01989d500063c8c6d3402b820a00ac03ec0890462119420c841f00fa009c086807103d2040403f85b50a76075c2ea8ad90bc238ac03a8bd480ff38c46208e29026e2f4a03ec3b7035216d407a4071804e2c3a015c231028a03b403e893b00d600447588465262200ac038407d81da0514118802b00d60044758931100b21194038c41f054e01c45e581751bed01c603a8bd1177e125c491405980d6004402c841f054e01c403a8925177d01c64928df680b308ac2328010805740841dd82330056275202bc21f081d0156118914b036a0b3c109800e8093039c31b8e9b0965011605390dc806700c403080f90a761e0c74a806101f2041429f801101e20122018d28103c6041403e401b820a00cc0678045018a022c00d806101a2004411880cf00620126024818d1bed01260138922806303a40958636804f062c11d401b803605dc01393bd01f20094010809b0066006c0bb8231004e005404f850f037e062447f93bd02b6043c006809d0062250c574814514e500c601085b513323a5a013c01b02ee042c0308032803700cc013801b0216018200dc02701ee00cc068801b076e0454011402780660314068801b076e009c04d849103621444018890500ad011601a80f900c100c660f818d0641006e019801b02c200cc06280270362033c04589d68037008404f80250066034480c80c50842006c3e38027019e02741188055008a12440d8808b00b2012463d8c810ab600c48d44049841e)) (q (ReplayFast.packedGroup 6 0x5c00283b100c20edc00a800b046615940068011003a08c408284ef007204a45d64011820a00141d8801700c200741db810f12be016a006c017000a0ec403080150b222b84441400b802e00141d88061003a0edc1188105002a002c05381d31d36164417d8a65008e220c04680928017003400283b7002e08c407481050016041400283b1001a03a41db901f002e018411884ef00221cc400f401180c20074153841d009e107c008400d802e2bea005c1bf021e08e44774005820a00140a58ab8800b000c1b18957001a004c2c4802d0016005c0018a89044202840028fed1d9e1f1400e8105124a07ba002c0030b12005c00e80e9002a00141ae8093017a009c0158b56801b00b400b801d020a0064006846500c208d200cc231020a00548a088f103aa008a006c0130b120064012866d00160074001822122a62adc00684ef020611bc6dd8ab50f66177c9af8232801b005c074800d02ee06fc0728020805b005c9e94019800600549f0401394c2002e00b801d076a01840b2805a800b0064082817707620e9c1da800b234e173c00282311531001600a8177234e070c0f989010762124432b8105253a197c32d8471001608c40438013036607340e581c9005a2df419e82072296177400281f1042200dc55e803118be00d2002c231000a21a40348033032a2eb2002cbed1cae0bb465e8d23000a386a009c491020a00540bb91a7046207cc480932907624a7423e800b02664e3c46683ed0ade00bc01b8ce7271e124423e8015026605dc8d381c3046207cc005803b00262f1464d8cf702722292009c47101be004c76c8e7f09ae1f2a01dc1772652469c466849103e6002c01d8e7f15c605ac90a81a08027004c037840e8077005454e81e90bce17b458c836500de274a01bc1f1157a13bc2f38b0e805f00540bb91a7038608c40f9818f253a1244238800b005e0bb401881f118ce134c5758191157a00d600a84ef161e2c244ba8b0d022e01bc4e8402f846208445f68e6718ae00bc73140338026088451e8c07144229446c88a5480632dd409d8b88805f105403340199f2e0062000c20d000100b674f800080570c7c0004029862e0002013c31b000100862b987d8803300641d883a7076a00748c1800102b20ec4082929c800f001c007401d806a000200cc00100ba007400c401f97f6010a00ec001003a0174247815901aa10640038b730ed603cc01a800e803b00040ac8ca70039003e05a8075001d0076000805d003300d402d400b800200d4005401183260044732817f1c9d002e0009271020a028c5be81f3003e000400e80a303e600640058105253a0fb200ec0010032038405181f3020a2df4938801f02a6418200cc0010146469c0f9810516fa49c400e8019003f05f45324019820a303c118801f0032124200fc06f03b90076000927101c2041405181f3181e469c9948231076215cc330889900de00ba00dc01b1c2a04a45e1401b829a05ec5e34019800203a40a98a9e802f028c00040118326061c0c2800f9c9639542698d4a80173fb40cd8c76800349c400d8025046200740748001014a04142b78027022202c411680290152108c65a800b0bbe110c30b8011001e00641ca80330d2a37f43f187e5055a1e5c00b8495003e1a7c19a82ff0f6215341028041035d007e4748cdd0a5608ba00bc39503d206942a687551e06211429a8a2a802303a40828231004e044400586170052110421e80a9013e02ac052801d00360ec497c842107d20e940fa88f9105e2a3c19c813501d60192005c0e9020a00a465a80a5004e02c42b7801b004a08c400584ed0022115c01b844507f6036c20e802109de2abc587916312fd004600584ed020a00a465a801b003a0004007802b07de380400b8444801703a405280270052027c118803b19da002c71e811b07d203a40828029196a380401d836f004a006c0138111045a0294058856f003a00040108bd5005a00c2005c0e9004a006c0138111045a00ec1b786990fc608c40148ced013e0294058856f020a004422b800b02363272008c0e9020a00a465a809f014a009c05881110ade006c00e8001004a08c400b800f0022007c08d800b8016004c3168c06807703a40828029196a02ac05280270162007400d905b25e6026405f894b0baa0fbc1fd800e805300a401bc02701d20fa40524029805200dc07480a5004e02c40888105003a08c4807872925e602fa01bc02901d2029401380b1003a00dc76c925304f2258411787c8806f00a45008021804e0444082801d000208c401f8021028500c649d897b136625fa014c23101d2041401381111d060294058801d000200940148031006e01cc12690211d8e36544178c7b066a0dbc10a804a8063006c013811103d2009400e80e9133a416c182880106de233c46c81ad02d62bc4056402981d2029401380b1003a25ec014836f20b62582014c1051276009c08880250a261ad2013c01b00523a5401340298052006c082807c8053041407680bb007a03b405d801b004d007600e81050052254c65a8fb48053007401480e9014a006c0ff80b1004d00a60748105014a006c8a58af30176009a00ec01b01d20294082801d229602ec0138953196a4e54029401d854a0a8c00e8953196a1c9c8a48011017601aa00dc01b020a08c40738045005200c408886e50cb6) (q (ReplayFast.packedGroup 3 0xedc08280150002001c4ba813d009a002c08f81671629002e54e8017003a024c0138029260a0d4c4128bd8800f08c40934001800a005c1d88231002a049c006800b001a041400283b10756005c030801d076e08c4074801500ee20bc330800118d61f6c4b680e5000e029c47881d30eba0bec0f3816f0036011c17281ec800f004400b80050762018400e83b70462041400f895f000d0006074801d000a0edc1d8800d00ee407c00b8061020a000439881a9083e08f41538284801b041400283b1002e018400e83b7046200540bb849111e2226432d847d001a016c75881a912be107c0d893af001d003600e8b428017) (ReplayFast.packedGroup 2 0x105002e000444193430003000c00080fc8007000c938800106c608ec4ab8005032e2aca002c00106c647d411d817d09762a74004800508ca008a002ca8901422ae2000c01d020a005c00283b100c2000464a805a8003005c00283b100c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34376 : (runProg 6 (evenMask 217) (s34376,get4 s34376 0) p34376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h64 h66 h69 h84 h90 h91 h96 h98 h99 h108 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s34376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4154 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R (R Z5342 u90 90) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1905,(R Z6894 u99 99),Z1905,Z1905⟩,⟨Z2856,(R Z7696 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z4829 u96 96),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1072 u69 69),(R (R (R Z5591 u48 48) u96 96) u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2123 121),(R Z7075 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z461,(R Z4989 u96 96),Z461,Z461⟩,⟨(R u57 Z1242 57),(R (R Z5772 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2443,(R Z7254 u28 28),Z2443,Z2443⟩,Z3446⟩,⟨⟨Z637,(R (R (R Z5176 u48 48) u84 84) u112 112),Z637,Z637⟩,⟨(R u91 Z1590 91),(R Z6757 u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2675,(R Z7471 u99 99),Z2675,Z2675⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4422 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,(R Z5372 u90 90),Z879,Z879⟩,⟨(R (R Z1974 u110 110) u118 118),Z6927,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2877,(R Z7738 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4886 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5620 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2206,(R (R Z7130 u28 28) u99 99),Z2206,Z2206⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z519 u27 27),(R Z5061 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1376 91),(R (R Z5821 u48 48) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 Z2542 121),Z7290,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3510⟩,⟨⟨Z679,(R Z5196 u90 90),Z679,Z679⟩,⟨(R u65 Z1703 65),Z6791,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,Z7517,Z2695,Z2695⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4619,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z954 91),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2019 71),(R Z6999 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u128 Z2921 128),(R Z7777 u99 99),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4921 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5640 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2252 44),Z7177,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3335⟩,⟨⟨(R u44 Z555 44),(R (R Z5087 u84 84) u90 90),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5854,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7355 u28 28) u99 99),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3569⟩,⟨⟨(R u7 Z720 7),(R Z5241 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R Z6832 u99 99),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2738,(R Z7581 u99 99),Z2738,Z2738⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4765 u84 84),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R Z992 u28 28),(R Z5515 u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2072,Z7042,Z2072,Z2072⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7840,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4951 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,Z5695,Z1195,Z1195⟩,⟨Z2339,(R Z7208 u99 99),Z2339,Z2339⟩,Z3386⟩,⟨⟨(R Z594 u108 108),(R (R Z5125 u84 84) u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6724 u99 99),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2657,(R Z7434 u28 28),Z2657,Z2657⟩,Z3672⟩,⟨⟨Z761,Z5302,Z761,Z761⟩,⟨Z1837,(R Z6867 u99 99),Z1837,Z1837⟩,⟨Z2826,(R Z7636 u99 99),Z2826,Z2826⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4214,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z5347 u90 90) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u69 69),Z6899,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2860,(R Z7715 u99 99),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z306 7),(R Z4836 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1076,Z1076⟩,⟨Z2131,Z7090,Z2131,Z2131⟩,(R u128 Z3102 128)⟩,⟨⟨Z473,(R (R Z5014 u48 48) u112 112),Z473,Z473⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5796 u48 48) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2449 u112 112),Z7259,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3470⟩,⟨⟨(R Z646 u69 69),(R Z5182 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u91 Z1597 91),Z6763,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2679,Z7477,Z2679,Z2679⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R (R (R Z5383 u48 48) u90 90) u112 112),Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z6939 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,(R (R Z7752 u28 28) u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z331 71),Z4891,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1129,Z1129⟩,⟨Z2234,Z7143,Z2234,Z2234⟩,(R Z3263 u125 125)⟩,⟨⟨Z526,(R Z5070 u84 84),Z526,Z526⟩,⟨(R u91 Z1381 91),(R (R Z5841 u48 48) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2550 121),(R Z7297 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3519⟩,⟨⟨(R Z699 u94 94),(R Z5202 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 Z1741 98),(R Z6799 u99 99),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2703,(R Z7525 u28 28),Z2703,Z2703⟩,Z3799⟩⟩,⟨⟨⟨Z158,(R (R Z4666 u48 48) u112 112),Z158,Z158⟩,⟨(R Z966 u84 84),(R Z5406 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2033,(R Z7019 u99 99),Z2033,Z2033⟩,⟨(R Z2927 u118 118),(R Z7820 u99 99),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4938 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5644 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2262 44),Z7186,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3355⟩,⟨⟨(R u44 Z564 44),(R Z5107 u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1484,Z5859,Z1484,Z1484⟩,⟨Z2623,(R Z7378 u99 99),Z2623,Z2623⟩,Z3613⟩,⟨⟨(R u71 Z733 71),(R Z5245 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1789,(R Z6839 u28 28),Z1789,Z1789⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7588 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4785 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5519 u96 96),Z1046,Z1046⟩,⟨Z2079,Z7048,Z2079,Z2079⟩,⟨(R u57 Z3021 57),Z7848,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4976,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,Z5707,Z1205,Z1205⟩,⟨(R (R Z2346 u110 110) u125 125),Z7224,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3413⟩,⟨⟨(R Z598 u108 108),(R Z5134 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6735,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2663 u99 99),Z7442,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3692⟩,⟨⟨(R Z782 u48 48),(R (R Z5327 u90 90) u96 96),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u98 Z1860 98),Z6876,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2832,(R Z7650 u28 28),Z2832,Z2832⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4278 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z5351 u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u69 69),(R Z6907 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2865,Z7721,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z314 7),Z4866,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1084 30),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7102,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3211⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z5027,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u30 Z1305 30),(R (R Z5800 u48 48) u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2453,(R Z7273 u99 99),Z2453,Z2453⟩,Z3489⟩,⟨⟨Z653,(R Z5186 u84 84),Z653,Z653⟩,⟨(R u30 Z1620 30),Z6774,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2683,Z7490,Z2683,Z2683⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4486 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5389 u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6961 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2903 u64 64),(R Z7757 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4901,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5631 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7156 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩,⟨⟨(R u91 Z538 91),(R (R Z5076 u84 84) u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1387 91),(R (R Z5845 u48 48) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z7304,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3545⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5206 u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1749 98),Z6807,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2713,(R Z7530 u28 28),Z2713,Z2713⟩,Z3806⟩⟩,⟨⟨⟨Z163,(R (R Z4744 u48 48) u112 112),Z163,Z163⟩,⟨Z976,(R Z5411 u90 90),Z976,Z976⟩,⟨Z2053,Z7025,Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z7825 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4942 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5651 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z7193,Z2295,Z2295⟩,Z3373⟩,⟨⟨Z577,(R (R Z5115 u84 84) u96 96),Z577,Z577⟩,⟨(R (R Z1495 u94 94) u125 125),Z5866,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2632,(R Z7404 u99 99),Z2632,Z2632⟩,Z3645⟩,⟨⟨(R u71 Z742 71),(R (R Z5278 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1823 44),(R Z6845 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2761,(R Z7594 u28 28),Z2761,Z2761⟩,Z3859⟩⟩,⟨⟨⟨Z269,(R (R (R Z4792 u48 48) u90 90) u112 112),Z269,Z269⟩,⟨Z1051,Z5550,Z1051,Z1051⟩,⟨Z2083,(R Z7058 u28 28),Z2083,Z2083⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z430 65),(R Z4980 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R (R Z5737 u48 48) u112 112),Z1224,Z1224⟩,⟨(R Z2422 u48 48),(R Z7241 u99 99),(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3424⟩,⟨⟨Z621,(R Z5146 u84 84),Z621,Z621⟩,⟨Z1555,Z6743,Z1555,Z1555⟩,⟨Z2667,(R Z7448 u28 28),Z2667,Z2667⟩,Z3708⟩,⟨⟨(R Z805 u96 96),(R Z5331 u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1879,Z6885,Z1879,Z1879⟩,⟨Z2843,Z7680,Z2843,Z2843⟩,(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z5360 u90 90),Z859,Z859⟩,⟨(R u98 Z1951 98),Z6915,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2873,Z7730,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4876 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5615 u96 96),Z1105,Z1105⟩,⟨(R u44 Z2196 44),Z7123,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z514 u27 27),Z5055,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1372 91),Z5811,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2522 57),Z7281,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3503⟩,⟨⟨Z663,(R Z5190 u84 84),Z663,Z663⟩,⟨(R u1 Z1675 1),(R Z6786 u99 99),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2687,Z7499,Z2687,Z2687⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4578,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R (R (R Z5397 u48 48) u90 90) u112 112),Z940,Z940⟩,⟨(R u71 Z2007 71),Z6990,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2911,(R Z7762 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z339 7),(R Z4912 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5635 u48 48) u96 96) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2245 44),Z7165,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3321⟩,⟨⟨Z548,(R (R Z5082 u84 84) u90 90),Z548,Z548⟩,⟨(R u91 Z1391 91),(R (R Z5850 u48 48) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z7341,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3550⟩,⟨⟨(R u7 Z713 7),(R Z5235 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R Z1760 u66 66) 98),Z6815,(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R Z2717 u84 84),Z7559,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3824⟩⟩,⟨⟨⟨Z185,(R Z4754 u84 84),Z185,Z185⟩,⟨Z983,(R Z5510 u96 96),Z983,Z983⟩,⟨Z2059,Z7037,Z2059,Z2059⟩,⟨(R u121 Z2957 121),(R Z7832 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z386,(R Z4947 u90 90),Z386,Z386⟩,⟨Z1184,(R (R Z5689 u48 48) u112 112),Z1184,Z1184⟩,⟨(R (R Z2320 u46 46) u61 61),Z7199,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3380⟩,⟨⟨Z584,(R (R Z5121 u84 84) u96 96),Z584,Z584⟩,⟨(R Z1499 u125 125),Z5870,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2644,(R Z7416 u99 99),Z2644,Z2644⟩,Z3661⟩,⟨⟨(R u71 Z749 71),(R (R Z5295 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1827 44),Z6854,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7615 u99 99),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨Z288,(R Z4813 u96 96),Z288,Z288⟩,⟨Z1058,Z5574,Z1058,Z1058⟩,⟨(R u121 Z2115 121),Z7066,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3055 121)⟩,⟨⟨Z452,(R Z4985 u96 96),Z452,Z452⟩,⟨(R Z1232 u96 96),(R (R Z5768 u48 48) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2427,Z7246,Z2427,Z2427⟩,Z3430⟩,⟨⟨Z629,(R Z5170 u84 84),Z629,Z629⟩,⟨Z1569,Z6750,Z1569,Z1569⟩,⟨Z2671,(R Z7454 u99 99),Z2671,Z2671⟩,Z3727⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5338 u90 90),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1899,Z6889,Z1899,Z1899⟩,⟨Z2852,(R Z7691 u28 28),Z2852,Z2852⟩,(R (R Z4022 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R Z5343 u90 90) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1908,Z6895,Z1908,Z1908⟩,⟨Z2857,(R Z7698 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z4831 u48 48) u96 96) u112 112),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1073 u69 69),(R Z5592 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2125 121),Z7076,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨Z462,(R Z4990 u96 96),Z462,Z462⟩,⟨(R u57 Z1244 57),(R (R Z5773 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2444,(R Z7255 u28 28),Z2444,Z2444⟩,Z3447⟩,⟨⟨Z638,(R Z5178 u84 84),Z638,Z638⟩,⟨(R u91 Z1591 91),Z6759,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2676,(R Z7472 u99 99),Z2676,Z2676⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4430 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R (R (R Z5375 u48 48) u90 90) u112 112),Z882,Z882⟩,⟨Z1977,Z6935,Z1977,Z1977⟩,⟨Z2878,(R (R Z7748 u28 28) u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4887 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5621 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2207,(R Z7132 u28 28),Z2207,Z2207⟩,Z3254⟩,⟨⟨(R u91 Z522 91),(R Z5064 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1377 91),Z5836,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 Z2544 121),Z7291,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3512⟩,⟨⟨Z680,(R Z5198 u90 90),Z680,Z680⟩,⟨(R u65 Z1704 65),Z6793,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2697,Z7520,Z2697,Z2697⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4650 u48 48) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,(R (R (R Z5402 u48 48) u90 90) u112 112),Z956,Z956⟩,⟨(R u71 Z2023 71),Z7004,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 Z2922 128),(R Z7780 u99 99),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4923,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5641 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2256 44),(R Z7178 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3351⟩,⟨⟨Z557,(R (R Z5102 u84 84) u96 96),Z557,Z557⟩,⟨Z1447,Z5855,Z1447,Z1447⟩,⟨Z2613,(R Z7357 u28 28),Z2613,Z2613⟩,Z3606⟩,⟨⟨(R u7 Z722 7),(R Z5242 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,Z6834,Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),Z7583,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3829⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4771 u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z996 u28 28),(R Z5516 u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2075,(R Z7043 u28 28),Z2075,Z2075⟩,⟨Z3018,Z7841,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4966 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,Z5696,Z1197,Z1197⟩,⟨(R (R Z2342 u110 110) u125 125),Z7210,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R Z595 u108 108),(R (R Z5126 u84 84) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6729,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2660 u99 99),(R Z7437 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3689⟩,⟨⟨Z770,Z5304,Z770,Z770⟩,⟨(R u44 Z1838 44),Z6869,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2827,(R (R Z7645 u28 28) u99 99),Z2827,Z2827⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4258 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R (R Z5348 u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u69 69),Z6900,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2862,(R Z7716 u99 99),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4842 u48 48) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,(R Z5604 u96 96),Z1077,Z1077⟩,⟨Z2136,Z7096,Z2136,Z2136⟩,(R u128 Z3104 128)⟩,⟨⟨Z479,Z5018,Z479,Z479⟩,⟨(R u121 Z1279 121),(R (R Z5797 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2450 u112 112),Z7260,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3471⟩,⟨⟨(R Z647 u69 69),(R Z5183 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1603 u96 96),Z6764,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2680,Z7481,Z2680,Z2680⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4451 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5384 u90 90),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6941,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2897,(R (R Z7753 u28 28) u99 99),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z332 71),Z4893,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5626 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7152 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u91 Z529 91),(R Z5072 u84 84),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),(R (R Z5842 u48 48) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2551 121),Z7298,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3521⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5203 u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1743 98),Z6801,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2704,(R Z7526 u28 28),Z2704,Z2704⟩,Z3801⟩⟩,⟨⟨⟨Z160,Z4709,Z160,Z160⟩,⟨Z971,(R Z5407 u90 90),Z971,Z971⟩,⟨Z2042,(R Z7020 u99 99),Z2042,Z2042⟩,⟨(R u57 Z2939 57),(R Z7821 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4939 u90 90) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5645 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u44 Z2264 44) u48 48),Z7188,(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,Z3357⟩,⟨⟨Z573,(R (R (R Z5108 u48 48) u84 84) u112 112),Z573,Z573⟩,⟨Z1485,Z5860,Z1485,Z1485⟩,⟨Z2625,(R Z7381 u99 99),Z2625,Z2625⟩,Z3620⟩,⟨⟨(R u71 Z736 71),(R Z5246 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R (R Z6841 u28 28) u99 99),Z1790,Z1790⟩,⟨(R Z2745 u61 61),(R (R Z7590 u28 28) u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4786 u90 90) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R (R Z5544 u48 48) u112 112),Z1047,Z1047⟩,⟨(R Z2080 u112 112),Z7050,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3029 57),Z7852,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4977,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,(R (R Z5718 u48 48) u112 112),Z1206,Z1206⟩,⟨(R Z2347 u125 125),Z7233,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3415⟩,⟨⟨Z599,(R Z5135 u84 84),Z599,Z599⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6737,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2664 u99 99),Z7443,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3694⟩,⟨⟨(R Z783 u48 48),(R Z5328 u90 90),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1863,Z6881,Z1863,Z1863⟩,⟨Z2834,(R Z7668 u99 99),Z2834,Z2834⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5354 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z6908,Z1924,Z1924⟩,⟨Z2866,Z7724,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4869 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z5611 u96 96),Z1088,Z1088⟩,⟨Z2189,Z7105,Z2189,Z2189⟩,Z3231⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z5036 u48 48) u112 112),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5801 u48 48) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2509 57),(R Z7275 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3498⟩,⟨⟨Z654,(R Z5187 u84 84),Z654,Z654⟩,⟨Z1659,Z6777,Z1659,Z1659⟩,⟨Z2684,(R Z7491 u28 28),Z2684,Z2684⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4487 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z5390 u48 48) u90 90) u112 112),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z6964 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7758 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4903,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7157 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3317⟩,⟨⟨Z541,(R (R Z5078 u84 84) u90 90),Z541,Z541⟩,⟨(R u91 Z1388 91),(R (R Z5846 u48 48) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7305,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3546⟩,⟨⟨Z705,(R Z5207 u90 90),Z705,Z705⟩,⟨(R u98 Z1750 98),(R Z6808 u28 28),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2714 u84 84),(R Z7532 u99 99),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3808⟩⟩,⟨⟨⟨Z164,Z4748,Z164,Z164⟩,⟨Z977,(R Z5415 u90 90),Z977,Z977⟩,⟨(R Z2054 u48 48),Z7029,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7826 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4943 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,(R (R Z5665 u48 48) u112 112),Z1177,Z1177⟩,⟨Z2310,(R Z7195 u99 99),Z2310,Z2310⟩,Z3375⟩,⟨⟨Z578,(R (R Z5118 u84 84) u96 96),Z578,Z578⟩,⟨(R (R Z1496 u94 94) u125 125),Z5867,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2635,Z7409,Z2635,Z2635⟩,Z3647⟩,⟨⟨(R u71 Z745 71),Z5282,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,(R Z6846 u28 28),Z1824,Z1824⟩,⟨Z2764,(R Z7595 u28 28),Z2764,Z2764⟩,Z3860⟩⟩,⟨⟨⟨Z270,(R Z4796 u90 90),Z270,Z270⟩,⟨Z1053,(R (R Z5552 u48 48) u112 112),Z1053,Z1053⟩,⟨(R u57 Z2089 57),Z7059,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z431 65),(R Z4981 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5754 u48 48) u112 112),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2423 u48 48),Z7242,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3425⟩,⟨⟨Z625,(R (R (R Z5150 u48 48) u84 84) u112 112),Z625,Z625⟩,⟨Z1556,Z6746,Z1556,Z1556⟩,⟨Z2668,(R Z7450 u28 28),Z2668,Z2668⟩,Z3710⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R (R Z5333 u48 48) u90 90) u112 112),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1893,Z6886,Z1893,Z1893⟩,⟨Z2848,Z7685,Z2848,Z2848⟩,(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4394 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5362 u90 90),Z864,Z864⟩,⟨Z1954,(R Z6922 u28 28),Z1954,Z1954⟩,⟨Z2874,Z7731,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4883 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5616 u96 96),Z1108,Z1108⟩,⟨(R u44 Z2197 44),Z7125,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u128 Z3242 128)⟩,⟨⟨Z515,(R (R Z5057 u84 84) u90 90),Z515,Z515⟩,⟨(R u91 Z1373 91),Z5812,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2535 121),Z7284,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3505⟩,⟨⟨(R u30 Z664 30),(R Z5191 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6787,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2689,(R Z7505 u99 99),Z2689,Z2689⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4579,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u27 27),(R (R (R Z5398 u48 48) u90 90) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2012 71),(R (R Z6994 u28 28) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 Z2912 128),(R Z7766 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5636 u48 48) u96 96) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2246 44),Z7166,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3322⟩,⟨⟨(R u44 Z550 44),(R (R Z5083 u84 84) u90 90),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u91 Z1392 91),(R (R Z5851 u48 48) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u98 Z2589 98),(R Z7343 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3551⟩,⟨⟨(R u7 Z714 7),(R Z5237 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 (R Z1761 u66 66) 98),Z6816,(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R Z2718 u84 84),Z7564,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z4755 u84 84) u96 96),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z986,(R Z5511 u96 96),Z986,Z986⟩,⟨Z2062,Z7038,Z2062,Z2062⟩,⟨(R u121 Z2961 121),Z7834,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R Z4948 u90 90),Z387,Z387⟩,⟨Z1187,(R (R Z5691 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2332,Z7200,Z2332,Z2332⟩,Z3382⟩,⟨⟨Z586,(R (R Z5122 u84 84) u96 96),Z586,Z586⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6713,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2646,Z7421,Z2646,Z2646⟩,Z3663⟩,⟨⟨(R u71 Z751 71),(R (R Z5296 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,(R Z6863 u99 99),Z1828,Z1828⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7616 u99 99),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨Z289,(R (R Z4819 u48 48) u112 112),Z289,Z289⟩,⟨Z1064,Z5578,Z1064,Z1064⟩,⟨(R u121 Z2117 121),Z7071,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3056 121)⟩,⟨⟨Z453,(R Z4986 u96 96),Z453,Z453⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5769 u48 48) u112 112),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2438,Z7247,Z2438,Z2438⟩,Z3441⟩,⟨⟨Z631,(R (R (R Z5172 u48 48) u84 84) u112 112),Z631,Z631⟩,⟨(R Z1574 u27 27),Z6751,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2672,Z7456,Z2672,Z2672⟩,Z3729⟩,⟨⟨Z811,(R Z5339 u90 90),Z811,Z811⟩,⟨Z1900,Z6890,Z1900,Z1900⟩,⟨Z2853,(R Z7692 u28 28),Z2853,Z2853⟩,(R (R Z4094 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4170 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R (R (R (R Z5345 u48 48) u90 90) u96 96) u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1911,Z6896,Z1911,Z1911⟩,⟨Z2858,Z7700,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),(R Z4832 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1074 u69 69),(R Z5595 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2126 121),Z7077,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3071⟩,⟨⟨Z467,(R (R Z4995 u48 48) u112 112),Z467,Z467⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5783,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2446,(R Z7256 u28 28),Z2446,Z2446⟩,Z3449⟩,⟨⟨Z641,(R Z5180 u84 84),Z641,Z641⟩,⟨(R u91 Z1592 91),Z6761,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2677,(R Z7473 u99 99),Z2677,Z2677⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4434 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z885,(R Z5379 u90 90),Z885,Z885⟩,⟨(R u7 Z1981 7),(R Z6936 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2884,(R (R Z7749 u28 28) u99 99),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4888 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5622 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2209,(R Z7135 u28 28),Z2209,Z2209⟩,Z3255⟩,⟨⟨Z523,(R (R (R Z5066 u48 48) u84 84) u112 112),Z523,Z523⟩,⟨(R u91 Z1378 91),(R (R Z5838 u48 48) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2547 121),Z7292,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3515⟩,⟨⟨Z683,(R Z5199 u90 90),Z683,Z683⟩,⟨(R u98 Z1739 98),Z6795,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2698,(R Z7522 u28 28),Z2698,Z2698⟩,Z3789⟩⟩,⟨⟨⟨Z141,(R (R Z4654 u48 48) u112 112),Z141,Z141⟩,⟨(R u91 Z958 91),(R Z5403 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2024 u99 99),(R Z7016 u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2923,Z7785,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z361 71),(R Z4924 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5642 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2257 44),Z7179,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3352⟩,⟨⟨(R u44 Z559 44),(R Z5105 u84 84),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1458,Z5856,Z1458,Z1458⟩,⟨Z2619,(R Z7359 u28 28),Z2619,Z2619⟩,Z3609⟩,⟨⟨(R u7 Z723 7),(R Z5243 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z6836,Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),Z7585,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4777 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5517 u96 96),Z1023,Z1023⟩,⟨(R Z2077 u112 112),Z7044,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z3019 57),Z7846,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4969,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1200,Z5700,Z1200,Z1200⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7217 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R Z596 u108 108),(R Z5132 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6731,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2661,Z7438,Z2661,Z2661⟩,Z3690⟩,⟨⟨Z779,Z5307,Z779,Z779⟩,⟨(R u98 Z1856 98),Z6872,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2828,(R Z7647 u28 28),Z2828,Z2828⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4262 u90 90) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R Z5349 u90 90) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u69 69),Z6901,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2863,(R Z7717 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4861 u48 48) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5605 u96 96),Z1079,Z1079⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z7097 u28 28),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,(R u128 Z3115 128)⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z5019,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5798 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2451 u112 112),Z7262,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3472⟩,⟨⟨(R Z651 u69 69),(R Z5184 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u30 Z1608 30),(R Z6769 u28 28),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2681,Z7482,Z2681,Z2681⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4466 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z913 u66 66) u84 84),(R Z5385 u90 90),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u7 Z1990 7),Z6944,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7754 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4895,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1135 7),(R Z5629 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7153 u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u91 Z531 91),(R (R Z5074 u84 84) u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1385 91),(R (R Z5843 u48 48) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2556,(R Z7300 u99 99),Z2556,Z2556⟩,Z3524⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5204 u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1744 98),Z6803,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2706,(R Z7528 u28 28),Z2706,Z2706⟩,Z3803⟩⟩,⟨⟨⟨Z161,(R Z4738 u96 96),Z161,Z161⟩,⟨Z973,(R Z5409 u90 90),Z973,Z973⟩,⟨Z2046,(R Z7021 u99 99),Z2046,Z2046⟩,⟨(R u57 Z2945 57),(R Z7822 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4940 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5647 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2266 44),Z7191,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3359⟩,⟨⟨Z574,(R Z5110 u84 84),Z574,Z574⟩,⟨Z1487,Z5861,Z1487,Z1487⟩,⟨Z2629,Z7398,Z2629,Z2629⟩,Z3642⟩,⟨⟨(R u71 Z739 71),(R (R Z5270 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,(R Z6842 u28 28),Z1791,Z1791⟩,⟨Z2757,(R Z7591 u28 28),Z2757,Z2757⟩,Z3854⟩⟩,⟨⟨⟨Z247,(R Z4787 u90 90),Z247,Z247⟩,⟨Z1049,Z5548,Z1049,Z1049⟩,⟨(R Z2081 u112 112),Z7051,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z427 65),Z4978,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1207,Z5723,Z1207,Z1207⟩,⟨Z2401,Z7236,Z2401,Z2401⟩,Z3420⟩,⟨⟨Z609,(R Z5136 u84 84),Z609,Z609⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6738 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2665 u99 99),(R (R Z7446 u28 28) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3696⟩,⟨⟨Z785,(R Z5329 u90 90),Z785,Z785⟩,⟨(R (R Z1869 u99 99) u108 108),Z6882,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2836,(R Z7671 u99 99),Z2836,Z2836⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4295 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R Z6910 u99 99),Z1928,Z1928⟩,⟨Z2868,Z7725,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z316 7),Z4870,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1090 30),(R Z5613 u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u44 Z2191 44),Z7119,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z5039 u48 48) u112 112),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u91 Z1369 91),Z5804,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2512 57),(R Z7276 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3500⟩,⟨⟨Z657,(R Z5188 u84 84),Z657,Z657⟩,⟨(R u1 Z1672 1),Z6779,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2685,(R Z7494 u99 99),Z2685,Z2685⟩,Z3775⟩⟩,⟨⟨⟨Z88,(R (R Z4562 u48 48) u112 112),Z88,Z88⟩,⟨Z917,(R Z5391 u90 90),Z917,Z917⟩,⟨(R u7 Z1996 7),Z6969,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 Z2909 128),(R Z7760 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4907 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2241 u99 99),Z7158,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3318⟩,⟨⟨Z546,(R (R Z5079 u84 84) u90 90),Z546,Z546⟩,⟨(R u91 Z1389 91),(R (R Z5847 u48 48) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z7313 u99 99),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3547⟩,⟨⟨(R u7 Z707 7),(R Z5222 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1752 98),(R Z6811 u99 99),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2715 u84 84),(R Z7547 u99 99),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3818⟩⟩,⟨⟨⟨Z165,Z4749,Z165,Z165⟩,⟨Z980,(R Z5416 u90 90),Z980,Z980⟩,⟨(R Z2055 u48 48),Z7034,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2955 121),(R Z7830 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R (R Z5673 u48 48) u112 112),Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),Z7196,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3376⟩,⟨⟨Z580,(R (R Z5119 u84 84) u96 96),Z580,Z580⟩,⟨(R (R Z1497 u94 94) u125 125),Z5868,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2640,Z7412,Z2640,Z2640⟩,Z3649⟩,⟨⟨(R u71 Z746 71),(R (R Z5292 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z6847 u28 28),Z1825,Z1825⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7596 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨Z271,(R Z4797 u90 90),Z271,Z271⟩,⟨Z1054,Z5556,Z1054,Z1054⟩,⟨(R u57 Z2095 57),(R Z7061 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3047 121)⟩,⟨⟨Z436,(R Z4982 u96 96),Z436,Z436⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5761 u48 48) u112 112),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2425 u48 48),Z7243,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3427⟩,⟨⟨Z626,(R (R (R Z5158 u48 48) u84 84) u112 112),Z626,Z626⟩,⟨Z1557,Z6747,Z1557,Z1557⟩,⟨Z2669,(R Z7451 u28 28),Z2669,Z2669⟩,Z3713⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5334 u90 90),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1894,Z6887,Z1894,Z1894⟩,⟨Z2849,(R Z7688 u28 28),Z2849,Z2849⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4402,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R Z5364 u90 90),Z875,Z875⟩,⟨(R u98 Z1957 98),Z6923,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2875,(R (R Z7734 u28 28) u99 99),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4884 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R (R (R Z5618 u48 48) u96 96) u112 112),Z1114,Z1114⟩,⟨(R u44 Z2198 44),Z7126,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z517 u27 27),(R Z5059 u84 84),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1374 91),Z5815,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2538 121),Z7285,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3506⟩,⟨⟨(R u30 Z666 30),(R Z5194 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6788,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2693,(R Z7512 u28 28),Z2693,Z2693⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4594 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u27 27),(R (R (R Z5399 u48 48) u90 90) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2013 71),(R Z6996 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 Z2913 128),(R Z7767 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4916 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5637 u48 48) u96 96) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2250 44),Z7171,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3326⟩,⟨⟨Z551,(R (R Z5085 u84 84) u90 90),Z551,Z551⟩,⟨(R u91 Z1393 91),(R (R Z5852 u48 48) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u98 Z2596 98),(R Z7346 u99 99),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3564⟩,⟨⟨(R u7 Z716 7),(R Z5238 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z6822 u99 99),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2719,(R Z7568 u28 28),Z2719,Z2719⟩,Z3826⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4759 u84 84),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z989,(R Z5512 u96 96),Z989,Z989⟩,⟨Z2068,Z7039,Z2068,Z2068⟩,⟨(R u121 Z2962 121),Z7835,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4949 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R (R Z5692 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2334,Z7202,Z2334,Z2334⟩,Z3384⟩,⟨⟨Z589,(R (R Z5123 u84 84) u96 96),Z589,Z589⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6718,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2648,(R Z7427 u99 99),Z2648,Z2648⟩,Z3665⟩,⟨⟨Z754,Z5298,Z754,Z754⟩,⟨(R u44 Z1835 44),(R Z6864 u99 99),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2771 u125 125),Z7625,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3875⟩⟩,⟨⟨⟨Z293,Z4821,Z293,Z293⟩,⟨Z1067,(R Z5588 u96 96),Z1067,Z1067⟩,⟨(R u121 Z2119 121),(R Z7072 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z456,(R Z4987 u96 96),Z456,Z456⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5770 u48 48) u112 112),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2439,(R Z7251 u28 28),Z2439,Z2439⟩,Z3443⟩,⟨⟨Z632,(R (R (R Z5173 u48 48) u84 84) u112 112),Z632,Z632⟩,⟨(R Z1578 u27 27),Z6753,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2673,(R Z7468 u99 99),Z2673,Z2673⟩,Z3732⟩,⟨⟨(R u1 Z814 1),(R (R Z5340 u90 90) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,(R Z6891 u28 28),Z1902,Z1902⟩,⟨Z2854,(R Z7694 u28 28),Z2854,Z2854⟩,(R Z4134 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4187 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z5346 u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1914,Z6898,Z1914,Z1914⟩,⟨Z2859,(R Z7713 u99 99),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z305 7),(R Z4835 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1075 u69 69),(R Z5599 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2128 121),Z7080,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z470,(R (R Z5005 u48 48) u112 112),Z470,Z470⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5794,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2448 u112 112),(R Z7258 u99 99),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3469⟩,⟨⟨Z644,(R Z5181 u84 84),Z644,Z644⟩,⟨Z1595,Z6762,Z1595,Z1595⟩,⟨Z2678,Z7474,Z2678,Z2678⟩,Z3750⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R Z4442 u48 48) u96 96) u112 112),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z887,(R Z5380 u90 90),Z887,Z887⟩,⟨(R u7 Z1984 7),Z6937,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2885,(R (R Z7751 u28 28) u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z330 71),Z4889,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5624 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2228,Z7140,Z2228,Z2228⟩,Z3257⟩,⟨⟨(R u91 Z525 91),(R Z5067 u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1379 91),(R (R Z5840 u48 48) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2548 121),Z7296,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3517⟩,⟨⟨Z689,(R (R (R Z5201 u48 48) u90 90) u112 112),Z689,Z689⟩,⟨(R u98 Z1740 98),(R Z6796 u28 28),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2700,(R (R Z7524 u28 28) u99 99),Z2700,Z2700⟩,Z3795⟩⟩,⟨⟨⟨Z157,(R (R Z4658 u48 48) u112 112),Z157,Z157⟩,⟨(R u91 Z961 91),(R Z5405 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2030,(R Z7017 u99 99),Z2030,Z2030⟩,⟨(R u128 Z2924 128),(R Z7818 u99 99),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4935,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5643 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2258 44),Z7183,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3353⟩,⟨⟨(R u44 Z561 44),(R Z5106 u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1461,Z5857,Z1461,Z1461⟩,⟨Z2620,Z7365,Z2620,Z2620⟩,Z3611⟩,⟨⟨(R u7 Z725 7),(R Z5244 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,Z6837,Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),Z7586,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4781,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5518 u96 96),Z1044,Z1044⟩,⟨(R Z2078 u112 112),Z7047,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3020 57),Z7847,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4970,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1203,Z5705,Z1203,Z1203⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7220 u99 99),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3412⟩,⟨⟨(R Z597 u108 108),(R Z5133 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6733,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2662 u99 99),Z7439,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3691⟩,⟨⟨(R Z780 u48 48),Z5311,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u98 Z1857 98),Z6875,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2830,(R Z7649 u28 28),Z2830,Z2830⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4266 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z5350 u90 90) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u69 69),Z6906,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2864,Z7718,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z312 7),Z4865,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1082,(R Z5607 u96 96),Z1082,Z1082⟩,⟨(R u98 Z2171 98),(R Z7100 u99 99),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R Z488 u66 66),(R (R Z5022 u48 48) u112 112),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u30 Z1293 30),(R (R Z5799 u48 48) u112 112),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2452 u112 112),Z7263,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3475⟩,⟨⟨Z652,(R Z5185 u84 84),Z652,Z652⟩,⟨Z1614,(R Z6772 u99 99),Z1614,Z1614⟩,⟨Z2682,Z7488,Z2682,Z2682⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4478,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5387 u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6960,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7756 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4896,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5630 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2238 u108 108),(R Z7155 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1386 91),(R (R Z5844 u48 48) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2560,Z7302,Z2560,Z2560⟩,Z3525⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5205 u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1746 98),Z6804,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2709,(R Z7529 u28 28),Z2709,Z2709⟩,Z3805⟩⟩,⟨⟨⟨Z162,Z4742,Z162,Z162⟩,⟨Z974,(R Z5410 u90 90),Z974,Z974⟩,⟨(R Z2052 u48 48),Z7022,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2946 57),(R Z7824 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4941 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5650 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u44 Z2267 44) u48 48),(R Z7192 u28 28),(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,Z3372⟩,⟨⟨Z575,(R Z5111 u84 84),Z575,Z575⟩,⟨Z1490,Z5865,Z1490,Z1490⟩,⟨Z2630,Z7400,Z2630,Z2630⟩,Z3644⟩,⟨⟨(R u71 Z740 71),Z5275,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,(R Z6843 u28 28),Z1818,Z1818⟩,⟨Z2758,(R Z7592 u28 28),Z2758,Z2758⟩,Z3858⟩⟩,⟨⟨⟨Z268,(R Z4790 u90 90),Z268,Z268⟩,⟨Z1050,Z5549,Z1050,Z1050⟩,⟨(R Z2082 u112 112),Z7052,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z428 65),(R Z4979 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R (R Z5735 u48 48) u112 112),Z1212,Z1212⟩,⟨Z2413,(R Z7238 u28 28),Z2413,Z2413⟩,Z3422⟩,⟨⟨Z620,(R (R (R Z5141 u48 48) u84 84) u112 112),Z620,Z620⟩,⟨Z1553,(R Z6741 u99 99),Z1553,Z1553⟩,⟨Z2666,(R Z7447 u28 28),Z2666,Z2666⟩,Z3707⟩,⟨⟨Z795,(R Z5330 u90 90),Z795,Z795⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,⟨Z2838,Z7676,Z2838,Z2838⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4370 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5357 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6912,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2872,Z7726,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z317 7),Z4874,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5614 u96 96),Z1103,Z1103⟩,⟨(R u44 Z2194 44),(R Z7121 u99 99),(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z493,(R (R Z5040 u48 48) u112 112),Z493,Z493⟩,⟨(R u91 Z1370 91),Z5810,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2518 57),Z7278,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3501⟩,⟨⟨(R u30 Z660 30),(R Z5189 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u1 Z1674 1),(R Z6783 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2686,Z7496,Z2686,Z2686⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4577,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u27 27),(R Z5396 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1997 7),(R Z6985 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2910,(R Z7761 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4908 u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5634 u48 48) u96 96) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2244 44),Z7161,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3319⟩,⟨⟨Z547,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z547,Z547⟩,⟨(R u91 Z1390 91),(R (R Z5848 u48 48) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7322 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3548⟩,⟨⟨(R u7 Z710 7),(R (R Z5228 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1755 98),Z6813,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2716 u84 84),(R Z7550 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3823⟩⟩,⟨⟨⟨Z166,(R Z4751 u84 84),Z166,Z166⟩,⟨Z982,(R Z5509 u96 96),Z982,Z982⟩,⟨Z2057,Z7035,Z2057,Z2057⟩,⟨(R u121 Z2956 121),(R Z7831 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4946 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1183,(R (R Z5687 u48 48) u112 112),Z1183,Z1183⟩,⟨(R (R Z2318 u46 46) u61 61),Z7197,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3378⟩,⟨⟨Z583,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z583,Z583⟩,⟨(R (R Z1498 u94 94) u125 125),Z5869,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2643,(R Z7413 u28 28),Z2643,Z2643⟩,Z3651⟩,⟨⟨(R u71 Z748 71),(R (R Z5293 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1826 44),(R Z6849 u99 99),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7613 u99 99),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨Z287,(R Z4798 u90 90),Z287,Z287⟩,⟨Z1056,Z5572,Z1056,Z1056⟩,⟨(R u121 Z2112 121),Z7063,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z440,(R (R (R Z4984 u48 48) u96 96) u112 112),Z440,Z440⟩,⟨(R Z1231 u84 84),Z5767,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2426 u48 48),Z7245,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3428⟩,⟨⟨Z628,(R Z5162 u84 84),Z628,Z628⟩,⟨Z1563,Z6749,Z1563,Z1563⟩,⟨Z2670,(R Z7452 u28 28),Z2670,Z2670⟩,Z3725⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5337 u90 90),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1897,Z6888,Z1897,Z1897⟩,⟨Z2850,(R (R Z7690 u28 28) u99 99),Z2850,Z2850⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R (R (R Z5366 u48 48) u90 90) u112 112),Z877,Z877⟩,⟨(R u98 Z1963 98),(R Z6925 u99 99),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2876,(R Z7736 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4885 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),(R Z5619 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2200,Z7127,Z2200,Z2200⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z518 u27 27),(R (R Z5060 u84 84) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1375 91),(R (R Z5817 u48 48) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2541 121),Z7286,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3508⟩,⟨⟨(R u30 Z669 30),(R (R Z5195 u90 90) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6790,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2694,(R Z7515 u99 99),Z2694,Z2694⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z943 u27 27),(R (R (R Z5400 u48 48) u90 90) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2018 71),(R Z6998 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2914,(R Z7768 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z342 7),(R Z4917 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5638 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2251 44),Z7173,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3328⟩,⟨⟨(R u44 Z553 44),(R (R Z5086 u84 84) u90 90),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u91 Z1430 91),Z5853,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2602 98),(R Z7353 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3568⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z6829 u28 28),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2735,(R Z7578 u28 28),Z2735,Z2735⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z4761 u48 48) u84 84) u112 112),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z991 u28 28),(R (R (R Z5514 u48 48) u96 96) u112 112),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2069,Z7041,Z2069,Z2069⟩,⟨(R u121 Z2963 121),Z7836,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4950 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,Z5693,Z1193,Z1193⟩,⟨Z2336,Z7204,Z2336,Z2336⟩,Z3385⟩,⟨⟨Z593,(R (R Z5124 u84 84) u96 96),Z593,Z593⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6720,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2652,Z7429,Z2652,Z2652⟩,Z3670⟩,⟨⟨Z758,Z5300,Z758,Z758⟩,⟨(R u44 Z1836 44),(R Z6866 u99 99),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2825,Z7630,Z2825,Z2825⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4826 u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1070 u69 69),(R Z5589 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2121 121),Z7073,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z459,(R Z4988 u96 96),Z459,Z459⟩,⟨Z1235,(R (R Z5771 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2440,(R Z7252 u28 28),Z2440,Z2440⟩,Z3445⟩,⟨⟨Z635,(R (R (R Z5174 u48 48) u84 84) u112 112),Z635,Z635⟩,⟨(R Z1579 u27 27),(R Z6754 u28 28),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2674,(R Z7469 u99 99),Z2674,Z2674⟩,Z3733⟩,⟨⟨(R u1 Z817 1),(R (R Z5341 u90 90) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,Z6892,Z1903,Z1903⟩,⟨Z2855,(R Z7695 u28 28),Z2855,Z2855⟩,(R Z4142 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34376 ok34376)
