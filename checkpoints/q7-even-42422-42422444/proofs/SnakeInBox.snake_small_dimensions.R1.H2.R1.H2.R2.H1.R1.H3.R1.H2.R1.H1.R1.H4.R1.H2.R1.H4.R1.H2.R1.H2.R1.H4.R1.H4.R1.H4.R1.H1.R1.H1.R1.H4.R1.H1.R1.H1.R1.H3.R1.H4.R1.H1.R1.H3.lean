import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s21809 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848888547246108) (lf 155653) (lf 155653)) (node (lf 1342097980609806346) (lf 9150611993433217990732) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 65427317907527) (lf 7231817313704694988822) (lf 65427317907527) (lf 65427317907527)) (lf 3309867)) (node (node (lf 1155085) (lf 1026919677798563892) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1103490770423824406) (lf 1499191) (lf 1499191)) (node (lf 123160269373598) (lf 909828290939273254) (lf 123160269373598) (lf 123160269373598)) (lf 3375473)) (node (node (lf 99516339626117) (lf 9371972910223507357750) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953567408) (lf 828739306377019400) (lf 12953567408) (lf 12953567408)) (lf 16175194343) (lf 105562176553024)) (node (node (lf 4228112411) (lf 8855355995265201438784) (lf 4228112411) (lf 4228112411)) (node (lf 981896882577490058) (lf 8781623031379431981064) (lf 981896882577490058) (lf 981896882577490058)) (lf 2089087) (lf 139648178307130))) (node (node (node (lf 1597575) (lf 8855256909476329340980) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 1117024657037197398) (lf 3154468903) (lf 3154468903)) (node (lf 12691792317210438565960) (lf 1071957876451164182) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211591)) (node (node (lf 81605370723245044590002182) (lf 8855464075059188760628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953526455) (lf 1103492970386636836) (lf 12953526455) (lf 12953526455)) (node (lf 6778806307) (lf 8191237171017337569328) (lf 6778806307) (lf 6778806307)) (lf 3187075)) (node (node (lf 6715326495144419672198) (lf 116553870278714) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8338874188302428700867) (lf 8781316786604770230280) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175194289) (lf 1117009264881107028)) (node (node (lf 53330676293649) (lf 8486511185782886891584) (lf 53330676293649) (lf 53330676293649)) (node (lf 990904631520952460) (lf 999876089398689804) (lf 990904631520952460) (lf 990904631520952460)) (lf 3318163) (lf 954875281389813836))) (node (node (node (lf 9463472261) (lf 864790090273521716) (lf 9463472261) (lf 9463472261)) (node (lf 1369155862660497424) (lf 1103478674856214536) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610379350219) (lf 7969885237237047148570) (lf 122610379350219) (lf 122610379350219)) (lf 3391829)) (node (node (lf 3288604689) (lf 7822284278442500816950) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 1103490772168654896) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808365607) (lf 972888582535184458) (lf 61029808365607) (lf 61029808365607)) (lf 100065759780918)) (node (node (lf 1269787) (lf 1144030862041055290) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839618) (lf 7969732104954111623176) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1859763) (lf 1080949682677350428)) (node (node (lf 1351717) (lf 1080976068271767624) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 7969669061156398088212) (lf 5839167571) (lf 5839167571)) (lf 3244303) (lf 810733698726395932))) (node (node (node (lf 1237127) (lf 1116991671688036404) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 1103503963892465676) (lf 12148170915) (lf 12148170915)) (node (lf 15101304989) (lf 122058139484192) (lf 15101304989) (lf 15101304989)) (lf 3473761)) (node (node (lf 14161207443) (lf 9150503894947532996662) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117023) (lf 1103503967650562116) (lf 140200686117023) (lf 140200686117023)) (lf 2040039) (lf 98959939239947)) (node (node (lf 18143888187405) (lf 1144040757645852730) (lf 18143888187405) (lf 18143888187405)) (node (lf 126457193447558) (lf 882806691161735176) (lf 126457193447558) (lf 126457193447558)) (lf 7986798647) (lf 100065759150134)) (node (node (lf 10847144907794593103878) (lf 1035947767908483144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311307530437) (lf 882806691967041556) (lf 119311307530437) (lf 119311307530437)) (lf 3244315) (lf 954848888547131420)))) (node (node (node (node (lf 286731) (lf 1026906483658915868) (lf 286731) (lf 286731)) (node (lf 11879669901) (lf 1117009263874195540) (lf 11879669901) (lf 11879669901)) (node (lf 103367511432038939215151126) (lf 891795194289324054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244337)) (node (node (lf 10537279629) (lf 1144013269855027252) (lf 10537279629) (lf 10537279629)) (node (lf 11437512784544503578662) (lf 134701314785312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 7969849215037097885734) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 105557948629050) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5033730115) (lf 8190984947447971807240) (lf 5033730115) (lf 5033730115)) (lf 140203907735727) (lf 112159514787912)) (node (node (lf 6375858207) (lf 8486457142587358347328) (lf 6375858207) (lf 6375858207)) (node (lf 182524098199564) (lf 828744804203675660) (lf 182524098199564) (lf 182524098199564)) (lf 1720444884563509310) (lf 1026926278358106176))) (node (node (node (lf 1597587) (lf 918833285130829876) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 9150612004428334268512) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930329) (lf 8191237156723686408214) (lf 136904298930329) (lf 136904298930329)) (lf 3342663)) (node (node (lf 1433745) (lf 9150620987438333214772) (lf 1433745) (lf 1433745)) (node (lf 12953526453) (lf 1103478676869480486) (lf 12953526453) (lf 12953526453)) (node (lf 1892579) (lf 882809992917844030) (lf 1892579) (lf 1892579)) (lf 3383707)) (node (node (lf 819742003734659206) (lf 125351037042746) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530505183301) (lf 7305586267904576503816) (lf 55530505183301) (lf 55530505183301)) (lf 811091) (lf 1026943869403299936)) (node (node (lf 1335331) (lf 8855464081656258527296) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 7305658327697637818380) (lf 6375989319) (lf 6375989319)) (lf 3178761) (lf 1026937273474383956))) (node (node (node (lf 10000375941) (lf 8486367063997741006900) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607919) (lf 1103490769484300296) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245001371) (lf 891802890870751264) (lf 122610245001371) (lf 122610245001371)) (lf 3359063)) (node (node (lf 1187977) (lf 8486367065097252634678) (lf 1187977) (lf 1187977)) (node (lf 532533) (lf 134702926594110) (lf 532533) (lf 532533)) (node (lf 15504007367) (lf 7305793463174249873470) (lf 15504007367) (lf 15504007367)) (lf 123155503964256)) (node (node (lf 120407060603027) (lf 139646433148986) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026937276964839556) (lf 7305658325498614562824) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2007269) (lf 864790094702706740)) (node (node (lf 15369281699) (lf 1008922871206674504) (lf 15369281699) (lf 15369281699)) (node (lf 14295916739) (lf 101165002129428) (lf 14295916739) (lf 14295916739)) (lf 3178773) (lf 810733700605444124))) (node (node (node (lf 1188959098322862084) (lf 8265060178308352278580) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 819754100241744018) (lf 1103473178103300116) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8265136760400524181660) (lf 972886377069330464) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391845)) (node (node (lf 46732801187861) (lf 9150539923744552026166) (lf 46732801187861) (lf 46732801187861)) (node (lf 1144019871287656622) (lf 1103512763877933126) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 2040049) (lf 1008905281637974068)) (node (node (lf 121506572181645) (lf 105558888218688) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166948361) (lf 999900281473581064) (lf 48933166948361) (lf 48933166948361)) (lf 17114783975) (lf 1144014371111813174)) (node (node (lf 1368229) (lf 1035951066443415624) (lf 1368229) (lf 1368229)) (node (lf 119311307415701) (lf 7969849205141493235732) (lf 119311307415701) (lf 119311307415701)) (lf 3211553) (lf 1080949679992553500)))) (node (node (node (node (lf 548899) (lf 8265096193911231774748) (lf 548899) (lf 548899)) (node (lf 11812552844) (lf 9150611997831264501844) (lf 11812552844) (lf 11812552844)) (node (lf 66526426882133) (lf 7231871356900223533078) (lf 66526426882133) (lf 66526426882133)) (lf 3359031)) (node (node (lf 13758472325) (lf 9150566944242804670516) (lf 13758472325) (lf 13758472325)) (node (lf 105015642841239) (lf 134705073340448) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457315872) (lf 7969885243834116915238) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506547)) (node (node (lf 7822230220957683957892) (lf 981890277923356730) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13356277955) (lf 6124985639985762959368) (lf 13356277955) (lf 13356277955)) (lf 140203773452463) (lf 125353386082376)) (node (node (lf 12819095703) (lf 981890277923536960) (lf 12819095703) (lf 12819095703)) (node (lf 13758980237) (lf 7305604284502109274124) (lf 13758980237) (lf 13758980237)) (lf 140204243271902) (lf 1144019868669952064))) (node (node (node (lf 1409359877) (lf 1008905279020417076) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 9372026978707803340900) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007576) (lf 8781623039076013375510) (lf 136354476007576) (lf 136354476007576)) (lf 3162443)) (node (node (lf 1433759) (lf 918834384642457654) (lf 1433759) (lf 1433759)) (node (lf 16711622837) (lf 1103490771497566246) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 909834889216999492) (lf 1876069) (lf 1876069)) (lf 10201653259)) (node (node (lf 119309428007063) (lf 139646433034298) (lf 119309428007063) (lf 119309428007063)) (node (lf 97926090784102505085681668) (lf 828747002958528520) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2023669) (lf 1117019160485757030)) (node (node (lf 6644080675) (lf 9372026958916594040896) (lf 6644080675) (lf 6644080675)) (node (lf 15101173905) (lf 8191147079233580695564) (lf 15101173905) (lf 15101173905)) (lf 3293449) (lf 1144030863786229844))) (node (node (node (lf 13221666949) (lf 918833285130944564) (lf 13221666949) (lf 13221666949)) (node (lf 12953460881) (lf 1103512759717183496) (lf 12953460881) (lf 12953460881)) (node (lf 990912328639266970) (lf 999890383049900064) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359067)) (node (node (lf 1812111379) (lf 918834384642572342) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 134704671424600) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577781959) (lf 8191246189211708604484) (lf 16577781959) (lf 16577781959)) (lf 136349643497592)) (node (node (lf 981870491076804746) (lf 1144034160575987770) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 47834058006599) (lf 7305676339897124077576) (lf 47834058006599) (lf 47834058006599)) (lf 8523817079) (lf 98966247751732)) (node (node (lf 12148056197) (lf 119852807929928) (lf 12148056197) (lf 12148056197)) (node (lf 981901281160872082) (lf 8191093040436098662420) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162391) (lf 8486313007608072929308))) (node (node (node (lf 106507) (lf 8265096207105371308084) (lf 106507) (lf 106507)) (node (lf 1387137825643986964) (lf 1103489670777962516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701911) (lf 8191246171619522560036) (lf 69825498701911) (lf 69825498701911)) (lf 3359079)) (node (node (lf 99516339626131) (lf 1116992771199778870) (lf 99516339626131) (lf 99516339626131)) (node (lf 1144019320927797406) (lf 1103503968992739416) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15973761226) (lf 1116991671687872523)) (node (node (lf 990878240020267148) (lf 1035933474257174592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 7969849198544423469064) (lf 1663051) (lf 1663051)) (lf 206716307161176) (lf 116558433779770)) (node (node (lf 11879620745) (lf 1117018059967332424) (lf 11879620745) (lf 11879620745)) (node (lf 9002984002601856041108) (lf 8191237155624174780436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162407) (lf 864776896133988380)))) (node (node (node (node (lf 1204357) (lf 9150593952646429409308) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 1117012562409111638) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 855785094336987158) (lf 53332287332425) (lf 53332287332425)) (lf 3195205)) (node (node (lf 647185) (lf 8855446060660679245876) (lf 647185) (lf 647185)) (node (lf 9076626847213796245654) (lf 134702523777060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305049) (lf 972878686393663536) (lf 15101305049) (lf 15101305049)) (lf 3424633)) (node (node (lf 10256777044239291965446) (lf 1080969471201902650) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13624729795) (lf 7305577260705321746440) (lf 13624729795) (lf 13624729795)) (lf 202317723713584) (lf 1026932874287022156)) (node (node (lf 35736342749213) (lf 1144019866924793920) (lf 35736342749213) (lf 35736342749213)) (node (lf 14832738501) (lf 101164465258508) (lf 14832738501) (lf 14832738501)) (lf 3162371) (lf 123155503644744))) (node (node (node (lf 2483134469) (lf 1116991671687921716) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 1103466580228128776) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 828753601236353050) (lf 52232909840411) (lf 52232909840411)) (lf 3342667)) (node (node (lf 2214731789) (lf 1026920777309962294) (lf 2214731789) (lf 2214731789)) (node (lf 136902151184537) (lf 1103503965905731626) (lf 136902151184537) (lf 136902151184537)) (node (lf 195719848296484) (lf 909835988728627270) (lf 195719848296484) (lf 195719848296484)) (lf 9060401163)) (node (node (lf 972861642219094152) (lf 116554004594746) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377182403) (lf 909801896485847048) (lf 125908377182403) (lf 125908377182403)) (lf 2023651) (lf 85772108103708)) (node (node (lf 12013838499) (lf 981896874993221704) (lf 12013838499) (lf 12013838499)) (node (lf 15034056848) (lf 7305793435686459179020) (lf 15034056848) (lf 15034056848)) (lf 3260685) (lf 139648178307158))) (node (node (node (lf 188423) (lf 1008905279020531764) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 1103486371706159116) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 999895880608120864) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 12013707411) (lf 1008906378532159542) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 1103500668712976446) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711999717) (lf 8781623065464292442182) (lf 16711999717) (lf 16711999717)) (lf 85770967367708)) (node (node (lf 18143888236557) (lf 1080989262411497530) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 7305703361494888349704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523800679) (lf 1035926880543096884)) (node (node (lf 15369412773) (lf 131948912230472) (lf 15369412773) (lf 15369412773)) (node (lf 1531272257522516036) (lf 7969741118750436147220) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293463) (lf 819740898920677404))) (node (node (node (lf 1155211) (lf 9150539922645040398388) (lf 1155211) (lf 1155211)) (node (lf 1098979476296319140) (lf 1103473178237517846) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195679) (lf 7231916401692590342182) (lf 123710025195679) (lf 123710025195679)) (lf 3244399)) (node (node (lf 99516339658901) (lf 8855446061760190873654) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477601) (lf 5534653800828964536328) (lf 4362477601) (lf 4362477601)) (lf 1957999) (lf 9328721978)) (node (node (lf 2214846487) (lf 7822338327135587500096) (lf 2214846487) (lf 2214846487)) (node (lf 120410282221763) (lf 7453376393276635529224) (lf 120410282221763) (lf 120410282221763)) (lf 16711884985) (lf 125354526933050)) (node (node (lf 1515697) (lf 9150539935839179931724) (lf 1515697) (lf 1515697)) (node (lf 52232775720983) (lf 8191246162823429537812) (lf 52232775720983) (lf 52232775720983)) (lf 3309863) (lf 8855301932278463594524))))) (node (node (node (node (node (lf 286725) (lf 85767678918684) (lf 286725) (lf 286725)) (node (lf 1342104577880973322) (lf 9371972922318135263308) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 52232641372183) (lf 7305604289999667413014) (lf 52232641372183) (lf 52232641372183)) (lf 3326251)) (node (node (lf 9887580933094851559428) (lf 1035926877187522612) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 30239992635415) (lf 1103503964563554326) (lf 30239992635415) (lf 30239992635415)) (node (lf 1144037465621479582) (lf 972878685722574886) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3408241)) (node (node (lf 117108525670533) (lf 9371981917422762115126) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953518256) (lf 7231754255613330292744) (lf 12953518256) (lf 12953518256)) (lf 17114734831) (lf 105562176667712)) (node (node (lf 6375596059) (lf 9371864829330008408128) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 828743704692031500) (lf 1679437) (lf 1679437)) (lf 69826438225983) (lf 105563317403712))) (node (node (node (lf 1204363) (lf 9150404814656219037748) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 1144046255204073558) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930389) (lf 7305793441184017317910) (lf 136904298930389) (lf 136904298930389)) (lf 3227975)) (node (node (lf 1187979) (lf 9150611980239078457396) (lf 1187979) (lf 1187979)) (node (lf 12416639129) (lf 1103500666968145956) (lf 12416639129) (lf 12416639129)) (node (lf 1876195) (lf 7969885249331675054128) (lf 1876195) (lf 1876195)) (lf 3219847)) (node (node (lf 711652314142883974) (lf 5771952186) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1613893) (lf 675614713043927048) (lf 1613893) (lf 1613893)) (lf 1974449) (lf 123154362794070)) (node (node (lf 10625612834976808796176) (lf 8855446067257749012544) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5302214727) (lf 6125057699778824273932) (lf 5302214727) (lf 5302214727)) (lf 3482023) (lf 1026932875427872844))) (node (node (node (lf 10000343173) (lf 8043645206227906461748) (lf 10000343173) (lf 10000343173)) (node (lf 11216124835161333678096) (lf 134702523547656) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610379350171) (lf 792723697592205344) (lf 122610379350171) (lf 122610379350171)) (lf 3424597)) (node (node (lf 9731940489) (lf 864791189785149494) (lf 9731940489) (lf 9731940489)) (node (lf 532539) (lf 1103500667773452336) (lf 532539) (lf 532539)) (node (lf 61029808136231) (lf 999917876880851032) (lf 61029808136231) (lf 61029808136231)) (lf 10201653320)) (node (node (lf 85231410240267290920763402) (lf 125351037157434) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 954875284410613892) (lf 6494001586253917896712) (lf 954875284410613892) (lf 954875284410613892)) (lf 1728691) (lf 1116978479696379932)) (node (node (lf 1315079680977813508) (lf 1117004865827602504) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 6107603027) (lf 828747003763834900) (lf 6107603027) (lf 6107603027)) (lf 3260687) (lf 7084360458003596869660))) (node (node (node (lf 1368199) (lf 1144013269854912564) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 1103512759985618956) (lf 12148170899) (lf 12148170899)) (node (lf 14832804045) (lf 891820483057057824) (lf 14832804045) (lf 14832804045)) (lf 3490145)) (node (node (lf 12013756563) (lf 8265096208204882935862) (lf 12013756563) (lf 12013756563)) (node (lf 140200551833775) (lf 1103512763743715396) (lf 140200551833775) (lf 140200551833775)) (lf 16712081637) (lf 864790088797028363)) (node (node (lf 2214830101) (lf 1144050653250650170) (lf 2214830101) (lf 2214830101)) (node (lf 48933166964805) (lf 891813890416492552) (lf 48933166964805) (lf 48933166964805)) (lf 7986667575) (lf 864791194214334518)) (node (node (lf 10847144912193109417990) (lf 1117012562409111624) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117112149942421) (lf 891813891221798932) (lf 117112149942421) (lf 117112149942421)) (lf 3277083) (lf 981870486714007580)))) (node (node (node (node (lf 548875) (lf 1035913683047874588) (lf 548875) (lf 548875)) (node (lf 11476967565) (lf 1144030862041071700) (lf 11476967565) (lf 11476967565)) (node (lf 1777753) (lf 972859988789952534) (lf 1777753) (lf 1777753)) (lf 3260721)) (node (node (lf 13758505101) (lf 8265123228703135580212) (lf 13758505101) (lf 13758505101)) (node (lf 11437512780695877238806) (lf 134701985955872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018337) (lf 7969876236634862157862) (lf 53332690018337) (lf 53332690018337)) (lf 3359091)) (node (node (lf 7822122132367603810436) (lf 918839882200645690) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 5033746499) (lf 8781280757807751200776) (lf 5033746499) (lf 5033746499)) (lf 17114718439) (lf 116553870278663)) (node (node (lf 10671579287) (lf 8855392024062220468288) (lf 10671579287) (lf 10671579287)) (node (lf 1495237412451287052) (lf 7231799293808627335180) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 140204310388959) (lf 1035933477612863552))) (node (node (node (lf 1597603) (lf 954862082686664756) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 9371972933313251541088) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007636) (lf 8781532967083465801750) (lf 136354476007636) (lf 136354476007636)) (lf 3408201)) (node (node (lf 1302667) (lf 9371981916323250487348) (lf 1302667) (lf 1302667)) (node (lf 106115288703129) (lf 134702523793446) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007363) (lf 891817192172601406) (lf 15504007363) (lf 15504007363)) (lf 3441023)) (node (node (lf 84122774184073) (lf 126450682888250) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042054213) (lf 7453160220494521352200) (lf 55531042054213) (lf 55531042054213)) (lf 811059) (lf 1035951068658057312)) (node (node (lf 2617548835) (lf 9371972915721065496640) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 7453232280287582666764) (lf 7449731143) (lf 7449731143)) (lf 3211529) (lf 1035944472729141332))) (node (node (node (lf 11074117765) (lf 8855301945472603127860) (lf 11074117765) (lf 11074117765)) (node (lf 1581233) (lf 1103492968507588616) (lf 1581233) (lf 1581233)) (node (lf 999920078253867210) (lf 101166210138144) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424599)) (node (node (lf 1450129) (lf 8855301946572114755638) (lf 1450129) (lf 1450129)) (node (lf 532509) (lf 134703329247300) (lf 532509) (lf 532509)) (node (lf 16577847527) (lf 7969876249829001691198) (lf 16577847527) (lf 16577847527)) (lf 125354527219812)) (node (node (lf 711654513434574986) (lf 1026940568519524410) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630279) (lf 7453232278088559411208) (lf 1630279) (lf 1630279)) (lf 2007253) (lf 98966247637044)) (node (node (lf 1482917) (lf 1035944469373550664) (lf 1482917) (lf 1482917)) (node (lf 14295916691) (lf 891794094777696276) (lf 14295916691) (lf 14295916691)) (lf 3195157) (lf 8043591149838238384156))) (node (node (node (lf 9740205138888510980100) (lf 8412634130898297126964) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 1103478675661520916) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 828753601907441700) (lf 1826911) (lf 1826911)) (lf 3424613)) (node (node (lf 10182836931262867980292) (lf 9371900852629469298742) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1144019871287656606) (lf 1103500669518282826) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 136355549855972) (lf 1008905281906409524)) (node (node (lf 86321998758028) (lf 981890277923422272) (lf 86321998758028) (lf 86321998758028)) (node (lf 1477229061188665412) (lf 1071957875511640072) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 17114783927) (lf 105563317338170)) (node (node (lf 1450151) (lf 1117015860944044104) (lf 1450151) (lf 1450151)) (node (lf 121510330671253) (lf 7305793440084505690132) (lf 121510330671253) (lf 121510330671253)) (lf 3244321) (lf 1116978477548388380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486457122796149047324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11409850508) (lf 9150621005030519259220) (lf 11409850508) (lf 11409850508)) (node (lf 53332287348809) (lf 7305658333195195957270) (lf 53332287348809) (lf 53332287348809)) (lf 3309887)) (node (node (lf 13758603405) (lf 9371927873127721943092) (lf 13758603405) (lf 13758603405)) (node (lf 100617327796375) (lf 134706147213344) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556769312) (lf 8191327237512327004198) (lf 193520556769312) (lf 193520556769312)) (lf 3252619)) (node (node (lf 7822230220957885309060) (lf 1008911876090232890) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 13624713411) (lf 6493920521460625080328) (lf 13624713411) (lf 13624713411)) (lf 1144046262788341934) (lf 136348502523976)) (node (node (lf 14966579351) (lf 1026926274868330560) (lf 14966579351) (lf 14966579351)) (node (lf 121509793849541) (lf 738667307118886924) (lf 121509793849541) (lf 121509793849541)) (lf 140204243271870) (lf 112160387203144))) (node (node (node (lf 2483101701) (lf 1026919677798334516) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 1103458883646619656) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454554264) (lf 738675003700281370) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3195211)) (node (node (lf 783713206245867654) (lf 954863182198292534) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 136901614280857) (lf 1103500667102363686) (lf 136901614280857) (lf 136901614280857)) (node (lf 55531981545509) (lf 972885284000301124) (lf 55531981545509) (lf 55531981545509)) (lf 85771235328007)) (node (node (lf 119307280490633) (lf 954875276826345530) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681079912863791333380) (lf 7969687068957837836296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2007267) (lf 810733705034629148)) (node (node (lf 2886000675) (lf 9372062987713613070400) (lf 2886000675) (lf 2886000675)) (node (lf 16174915729) (lf 882806691430170636) (lf 16174915729) (lf 16174915729)) (lf 3178765) (lf 125354526933078))) (node (node (node (lf 13221798021) (lf 954862082686779444) (lf 13221798021) (lf 13221798021)) (node (lf 16174817457) (lf 134699569905676) (lf 16174817457) (lf 16174817457)) (node (lf 999919527894007962) (lf 101166881308704) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391835)) (node (node (lf 1812127763) (lf 954863182198407222) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 134705074077790) (lf 69823350956091) (lf 69823350956091)) (node (lf 15503777959) (lf 8191327254005001420868) (lf 15503777959) (lf 15503777959)) (lf 139648178380926)) (node (node (lf 981871590588432522) (lf 1026943867054456890) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687899719) (lf 7453250292487068925960) (lf 56630687899719) (lf 56630687899719)) (lf 8121147495) (lf 981883685014552628)) (node (node (lf 15369412773) (lf 123151745466440) (lf 15369412773) (lf 15369412773)) (node (lf 1744981) (lf 828753600833699860) (lf 1744981) (lf 1744981)) (lf 3211543) (lf 8855247889082935050268))) (node (node (node (lf 221195) (lf 8412670159695316156468) (lf 221195) (lf 221195)) (node (lf 101716973740181) (lf 1103490770289606676) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364451415) (lf 8191327236412815376420) (lf 69825364451415) (lf 69825364451415)) (lf 3424615)) (node (node (lf 117108525670547) (lf 1144014369366655030) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 1103512765085892696) (lf 1581121) (lf 1581121)) (lf 15973761194) (lf 864791188308672519)) (node (node (lf 120956816359564) (lf 1080969471201968192) (lf 120956816359564) (lf 120956816359564)) (node (lf 99739700883462732043010058) (lf 7305793433487435923464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 25233924214) (lf 10201251898)) (node (node (lf 1450149) (lf 1080990361923141704) (lf 1450149) (lf 1450149)) (node (lf 9003002017000365523092) (lf 8781532965983954173972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211559) (lf 8043645193033766928412)))) (node (node (node (node (lf 1335429) (lf 819754093060210740) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 1117015860944044118) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 882806692101259286) (lf 66526963769429) (lf 66526963769429)) (lf 3227973)) (node (node (lf 385031) (lf 9150593965840568942644) (lf 385031) (lf 385031)) (node (lf 9076653868811560468630) (lf 1103486373316771876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095064) (lf 1071957878195994672) (lf 123709958095064) (lf 123709958095064)) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 1116998268757737530) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161600707) (lf 7453151213295266594824) (lf 14161600707) (lf 14161600707)) (lf 202317723713584) (lf 116557292945492)) (node (node (lf 35736342732817) (lf 8412697187890150195264) (lf 35736342732817) (lf 35736342732817)) (node (lf 13758931085) (lf 882782497342226444) (lf 13758931085) (lf 13758931085)) (lf 3195139) (lf 125354526933064))) (node (node (node (lf 4630618117) (lf 864790089333997620) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 134699301470216) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 882806692369694746) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391821)) (node (node (lf 3288473613) (lf 1035927976698921014) (lf 3288473613) (lf 3288473613)) (node (lf 16711622809) (lf 134702523875376) (lf 16711622809) (lf 16711622809)) (node (lf 15369543845) (lf 972886383511928902) (lf 15369543845) (lf 15369543845)) (lf 123154362793995)) (node (node (lf 972878684850667668) (lf 1008922871206674490) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 125908377247941) (lf 972852292208558088) (lf 125908377247941) (lf 125908377247941)) (lf 2023635) (lf 954848893110747164)) (node (node (lf 15235063971) (lf 1008918473160097864) (lf 15235063971) (lf 15235063971)) (node (lf 16107798672) (lf 7969885229540465754124) (lf 16107798672) (lf 16107798672)) (lf 3293453) (lf 1026943870544150624))) (node (node (node (lf 319495) (lf 1026919677798449204) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 1103489670241091596) (lf 3691421747) (lf 3691421747)) (node (lf 14832853149) (lf 107764488110112) (lf 14832853149) (lf 14832853149)) (lf 3375457)) (node (node (lf 14161191059) (lf 1035927976699035702) (lf 14161191059) (lf 14161191059)) (node (lf 96114251527134608588390430) (lf 1103490773510832196) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1892581) (lf 8191327257303536304202) (lf 1892581) (lf 1892581)) (lf 1008892087498440732)) (node (node (lf 2214830107) (lf 1117018059967332410) (lf 2214830107) (lf 2214830107)) (node (lf 13356253318) (lf 7453277314084833198088) (lf 13356253318) (lf 13356253318)) (lf 8523800663) (lf 1080962876816883764)) (node (node (lf 1368103) (lf 136347495612488) (lf 1368103) (lf 1368103)) (node (lf 1531272257522515988) (lf 8781397857995132813332) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326231) (lf 9150404801462079504412))) (node (node (node (lf 1269899) (lf 9371900851529957670964) (lf 1269899) (lf 1269899)) (node (lf 1098979476296319124) (lf 1103478675795738646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862815) (lf 855785095410728998) (lf 140202833862815) (lf 140202833862815)) (lf 3285391)) (node (node (lf 117108525703317) (lf 9150593966940080570422) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115624272048) (lf 5682227753418909384712) (lf 106115624272048) (lf 106115624272048)) (lf 69826572574823) (lf 116553870163979)) (node (node (lf 4228128799) (lf 918839882871832640) (lf 4228128799) (lf 4228128799)) (node (lf 13758980291) (lf 7969885227341442498568) (lf 13758980291) (lf 13758980291)) (lf 1121531563521802424) (lf 126454038577210)) (node (node (lf 1450121) (lf 1117004865827684428) (lf 1450121) (lf 1450121)) (node (lf 48934106488855) (lf 8781541973183208931348) (lf 48934106488855) (lf 48934106488855)) (lf 3326247) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 155655) (lf 981870486714122268) (lf 155655) (lf 155655)) (node (lf 1433771) (lf 981901273039814740) (lf 1433771) (lf 1433771)) (node (lf 65426780905495) (lf 101165136347158) (lf 65426780905495) (lf 65426780905495)) (lf 3178801)) (node (node (lf 81000833945388945089052676) (lf 1080962874132316212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 1103490770692259866) (lf 34638307581975) (lf 34638307581975)) (node (lf 139653010940062) (lf 999900283486847014) (lf 139653010940062) (lf 139653010940062)) (lf 3441009)) (node (node (lf 117110136348821) (lf 9150666024534118629430) (lf 117110136348821) (lf 117110136348821)) (node (lf 1597507) (lf 7305541231908302716936) (lf 1597507) (lf 1597507)) (lf 16175194287) (lf 1116998269764829248)) (node (node (lf 4228112407) (lf 954868679890862144) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 7305577262904345001996) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563640414) (lf 105563317518400))) (node (node (node (lf 1597579) (lf 864790088797077556) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 9150612001129799385178) (lf 7449468971) (lf 7449468971)) (node (lf 123709622493337) (lf 7453367393773962166294) (lf 123709622493337) (lf 123709622493337)) (lf 3260743)) (node (node (lf 1187975) (lf 9371972909123995729972) (lf 1187975) (lf 1187975)) (node (lf 16711622839) (lf 1103503965503078436) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 8191327243009885143088) (lf 15369789635) (lf 15369789635)) (lf 3416479)) (node (node (lf 819738705199775878) (lf 119852807815226) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 46734143692867) (lf 828744803935240200) (lf 46734143692867) (lf 46734143692867)) (lf 974947) (lf 131950455947350)) (node (node (lf 10625756950164884652048) (lf 9150593972437638709312) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6375989323) (lf 828753600296828940) (lf 6375989323) (lf 6375989323)) (lf 3514795) (lf 116558433796180))) (node (node (node (lf 11074084997) (lf 8265006135112823734324) (lf 11074084997) (lf 11074084997)) (node (lf 1450159) (lf 1103486371437723656) (lf 1450159) (lf 1450159)) (node (lf 121510733373595) (lf 855774093314916384) (lf 121510733373595) (lf 121510733373595)) (lf 3473749)) (node (node (lf 11879456909) (lf 8265006136212335362102) (lf 11879456909) (lf 11879456909)) (node (lf 483381) (lf 1103503966308384816) (lf 483381) (lf 483381)) (node (lf 13208400242012121219142) (lf 1071975470918910040) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 116558434197588)) (node (node (lf 85232590831888008332066826) (lf 126450683002938) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878448541828) (lf 828753600028393480) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1108019663920054450) (lf 1144000077460652060)) (node (node (lf 1351843) (lf 116554004594760) (lf 1351843) (lf 1351843)) (node (lf 6107619411) (lf 7231817312605183361044) (lf 6107619411) (lf 6107619411)) (lf 3293455) (lf 810733699665920028))) (node (node (node (lf 1630343) (lf 7822338320538517733428) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 1103464382010146836) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 999906875724562464) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 14161240211) (lf 8486457137089800208438) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833759) (lf 1103500669249847366) (lf 140200551833759) (lf 140200551833759)) (lf 1974501) (lf 98965106786356)) (node (node (lf 2214830093) (lf 918839882200711232) (lf 2214830093) (lf 2214830093)) (node (lf 40136939708425) (lf 909828288926007304) (lf 40136939708425) (lf 40136939708425)) (lf 17114800375) (lf 100065759264822)) (node (node (lf 15503646887) (lf 1144034160575987784) (lf 15503646887) (lf 15503646887)) (node (lf 121510599237829) (lf 972878684514615316) (lf 121510599237829) (lf 121510599237829)) (lf 3326235) (lf 1008892084880883740)))) (node (node (node (node (lf 286739) (lf 1116978477548503068) (lf 286739) (lf 286739)) (node (lf 96768433094796) (lf 9150566961834990714964) (lf 96768433094796) (lf 96768433094796)) (node (lf 53332287348821) (lf 7969732112650693017622) (lf 53332287348821) (lf 53332287348821)) (lf 3309873)) (node (node (lf 10537246853) (lf 8412697181293080428596) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957911) (lf 16443179040) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520556818520) (lf 8191237165519779430438) (lf 193520556818520) (lf 193520556818520)) (lf 3391859)) (node (node (lf 7822230220957885309074) (lf 954868679756480570) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 5570617411) (lf 5534689829625983565832) (lf 5570617411) (lf 5570617411)) (lf 16040911023) (lf 9060401224)) (node (node (lf 12819095707) (lf 9150539929242110165056) (lf 12819095707) (lf 12819095707)) (node (lf 13758980293) (lf 7969669056758351577100) (lf 13758980293) (lf 13758980293)) (lf 140204310388927) (lf 1080969473886650432))) (node (node (node (lf 7158066364012550996100) (lf 98961818337332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702699) (lf 9150666047623862812768) (lf 11879702699) (lf 11879702699)) (node (lf 123159866671256) (lf 7969885235038023893014) (lf 123159866671256) (lf 123159866671256)) (lf 3457353)) (node (node (lf 1302663) (lf 9150666023434607001652) (lf 1302663) (lf 1302663)) (node (lf 136902151184565) (lf 1103486373450989606) (lf 136902151184565) (lf 136902151184565)) (node (lf 1859779) (lf 972881985465417790) (lf 1859779) (lf 1859779)) (lf 3473791)) (node (node (lf 119307280507029) (lf 131948912115770) (lf 119307280507029) (lf 119307280507029)) (node (lf 55531042086981) (lf 7969669054559328321544) (lf 55531042086981) (lf 55531042086981)) (lf 679987) (lf 1117015861950873696)) (node (node (lf 2885984291) (lf 8855473088855513284672) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 8191102043237306908684) (lf 7449862223) (lf 7449862223)) (lf 3227913) (lf 1080980469002928212))) (node (node (node (lf 13221601413) (lf 9150449850652492824628) (lf 13221601413) (lf 13221601413)) (node (lf 1450129) (lf 1103500665089097736) (lf 1450129) (lf 1450129)) (node (lf 999920078253867162) (lf 882796790993436704) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490135)) (node (node (lf 1204243) (lf 9150449851752004452406) (lf 1204243) (lf 1204243)) (node (lf 434205) (lf 134703463465030) (lf 434205) (lf 434205)) (node (lf 16040911047) (lf 7969885257028256448574) (lf 16040911047) (lf 16040911047)) (lf 126454038847590)) (node (node (lf 8043492070650799079562) (lf 1080983764853276730) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 47833655337027) (lf 7969741112153366380552) (lf 47833655337027) (lf 47833655337027)) (lf 2007221) (lf 918833290231250996)) (node (node (lf 1351813) (lf 1117009263874179144) (lf 1351813) (lf 1351813)) (node (lf 14698569923) (lf 999880487445200916) (lf 14698569923) (lf 14698569923)) (lf 3227925) (lf 8264952078723155656732))) (node (node (node (lf 10268844169) (lf 9150503893848021368884) (lf 10268844169) (lf 10268844169)) (node (lf 3557187605) (lf 134702523645972) (lf 3557187605) (lf 3557187605)) (node (lf 53332690034775) (lf 1071957877390688292) (lf 53332690034775) (lf 53332690034775)) (lf 3457381)) (node (node (lf 10182981046450943836164) (lf 1035927976699150390) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1144019871287591070) (lf 1103503968053215306) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 16040878283) (lf 1026919677798285323)) (node (node (lf 120956816408724) (lf 1008911876090298432) (lf 120956816408724) (lf 120956816408724)) (node (lf 1477229061188665352) (lf 7231979435594699227144) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 16577781943) (lf 10201137210)) (node (node (lf 1515687) (lf 1144037459110920264) (lf 1515687) (lf 1515687)) (node (lf 9003002018649834406084) (lf 7453367392674450538516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277089) (lf 864776895194464284)))) (node (node (node (node (lf 1106053) (lf 981870486714236956) (lf 1106053) (lf 1106053)) (node (lf 11812503692) (lf 1008926169741606998) (lf 11812503692) (lf 11812503692)) (node (lf 66526963769431) (lf 7969741119849947774998) (lf 66526963769431) (lf 66526963769431)) (lf 3350935)) (node (node (lf 7526974222789667537028) (lf 8412724202890844700724) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015642742935) (lf 1103473179177041956) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321437) (lf 882806693846089776) (lf 15101321437) (lf 15101321437)) (lf 3375481)) (node (node (lf 10256632915856606773254) (lf 1026926274868150330) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 828743704423596040) (lf 14161584323) (lf 14161584323)) (lf 1974385) (lf 139647037456456)) (node (node (lf 14966841503) (lf 1080969471202082880) (lf 14966841503) (lf 14966841503)) (node (lf 112713566560397) (lf 747674506507845644) (lf 112713566560397) (lf 112713566560397)) (lf 140204243140798) (lf 116558433779784))) (node (node (node (lf 4630585349) (lf 1035926877187293236) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 1103463281693196296) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 101165404782618) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 1187857) (lf 100061329965110) (lf 1187857) (lf 1187857)) (node (lf 12953526425) (lf 1103503965637296166) (lf 12953526425) (lf 12953526425)) (node (lf 195719848542276) (lf 999906881764573252) (lf 195719848542276) (lf 195719848542276)) (lf 112159246352395)) (node (node (lf 119309428007061) (lf 981896874993221690) (lf 119309428007061) (lf 119309428007061)) (node (lf 117111747289283) (lf 101164196823048) (lf 117111747289283) (lf 117111747289283)) (lf 2007251) (lf 85772107989020)) (node (node (lf 3422871587) (lf 954875276826345544) (lf 3422871587) (lf 3422871587)) (node (lf 16175079569) (lf 891813890684928012) (lf 16175079569) (lf 16175079569)) (lf 3195149) (lf 131951596798038))) (node (node (node (lf 1105927) (lf 98961818452020) (lf 1105927) (lf 1105927)) (node (lf 16174817457) (lf 1103472078054785036) (lf 16174817457) (lf 16174817457)) (node (lf 15101305051) (lf 882802288551657504) (lf 15101305051) (lf 15101305051)) (lf 3440987)) (node (node (lf 10134659219) (lf 100061330079798) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211759) (lf 134706147819630) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870067985174806694) (lf 8781623064364780814404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85771235688476)) (node (node (lf 1286173) (lf 1080987063388209210) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 828759097586614280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121147479) (lf 1008905282778824756)) (node (node (lf 15369281669) (lf 125351037157448) (lf 15369281669) (lf 15369281669)) (node (lf 46734814781461) (lf 7231871355800711905300) (lf 46734814781461) (lf 46734814781461)) (lf 3227927) (lf 9150395794262824747036))) (node (node (node (lf 352267) (lf 8486457135990288580660) (lf 352267) (lf 352267)) (node (lf 99517816152213) (lf 134700240994326) (lf 99517816152213) (lf 99517816152213)) (node (lf 105784551419033653416149022) (lf 828755801064947750) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457383)) (node (node (lf 117110136283283) (lf 8855419040162426601526) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592289) (lf 1103512765488545886) (lf 4362592289) (lf 4362592289)) (lf 15973564586) (lf 105557411708939)) (node (node (lf 1302559) (lf 1116998268757803072) (lf 1302559) (lf 1302559)) (node (lf 12175202411205714526218) (lf 7453367386077380771848) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 206716307161176) (lf 119856968712250)) (node (node (lf 1515685) (lf 1117019159478976584) (lf 1515685) (lf 1515685)) (node (lf 9003002018649834291348) (lf 7453376399873705295892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227943) (lf 8412580074508629049372)))) (node (node (node (node (lf 1597573) (lf 8412535051706494795828) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 1144037459110920278) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 891813891356016662) (lf 66526426865737) (lf 66526426865737)) (lf 3260741)) (node (node (lf 385055) (lf 9371954894725486215220) (lf 385055) (lf 385055)) (node (lf 106115288719541) (lf 1103489671851704356) (lf 106115288719541) (lf 106115288719541)) (node (lf 1859683) (lf 7969849220534656024624) (lf 1859683) (lf 1859683)) (lf 3473785)) (node (node (lf 100615582834835) (lf 1144019866924613690) (lf 100615582834835) (lf 100615582834835)) (node (lf 15235342531) (lf 7969660047360073564168) (lf 15235342531) (lf 15235342531)) (lf 24696987696) (lf 1008922873824018516)) (node (node (lf 53328528777233) (lf 8855419045659984740416) (lf 53328528777233) (lf 53328528777233)) (node (lf 14832738445) (lf 891789696731185164) (lf 14832738445) (lf 14832738445)) (lf 3227907) (lf 136349643374664))) (node (node (node (lf 4630683653) (lf 7527136372163099492404) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1103472077786349576) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 891813891624452122) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457357)) (node (node (lf 2214731785) (lf 1116992771199549494) (lf 2214731785) (lf 2214731785)) (node (lf 9150449853405433594008) (lf 1103486374122078256) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1099004218327990436) (lf 999907981276201030) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 85772107743239)) (node (node (lf 972878684850667656) (lf 1035944469373550650) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125907840311429) (lf 828752500516749320) (lf 125907840311429) (lf 125907840311429)) (lf 2023603) (lf 1026906487148806172)) (node (node (lf 11476983971) (lf 1026932871938015304) (lf 11476983971) (lf 11476983971)) (node (lf 16107962512) (lf 8191327223218675843084) (lf 16107962512) (lf 16107962512)) (lf 3162383) (lf 1144039659879252068))) (node (node (node (lf 581639) (lf 1035926877187407924) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 1103490769752735756) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 108863999754272) (lf 15101305045) (lf 15101305045)) (lf 3408225)) (node (node (lf 10403111059) (lf 1116992771199664182) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117047) (lf 1103492972534120516) (lf 140200686117047) (lf 140200686117047)) (lf 16712081639) (lf 1026906486007955484)) (node (node (lf 15944730714125) (lf 1144039658134208570) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457193447558) (lf 7969786148149640167432) (lf 126457193447558) (lf 126457193447558)) (lf 8523800631) (lf 1116991673835913268)) (node (node (lf 30239724199971) (lf 139646433149000) (lf 30239724199971) (lf 30239724199971)) (node (lf 1531270608053633044) (lf 7231916391796985692180) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162395) (lf 864776894657544220))) (node (node (node (lf 1400971) (lf 981883680853770292) (lf 1400971) (lf 1400971)) (node (lf 1098977826827436180) (lf 134702523662358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202699612319) (lf 882806693175001126) (lf 140202699612319) (lf 140202699612319)) (lf 3309935)) (node (node (lf 99516071190661) (lf 8486529194683838267446) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115624272048) (lf 6124949611188743929864) (lf 106115624272048) (lf 106115624272048)) (lf 62129856897071) (lf 125351036928011)) (node (node (lf 6375612447) (lf 8265060184905422045248) (lf 6375612447) (lf 6375612447)) (node (lf 14698520779) (lf 8191246156226359771144) (lf 14698520779) (lf 14698520779)) (lf 2007261) (lf 131951596798010)) (node (node (lf 1515657) (lf 9150566957436944203852) (lf 1515657) (lf 1515657)) (node (lf 52232641470535) (lf 8191264177221939052564) (lf 52232641470535) (lf 52232641470535)) (lf 3162411) (lf 9371810766343270563868))))) (node (node (node (node (node (lf 155659) (lf 1008892084880998428) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 1008922871206690900) (lf 1400995) (lf 1400995)) (node (lf 103367511432038939215151174) (lf 882787994900365334) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211569)) (node (node (lf 9887797105876965343236) (lf 1116991671688151092) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424633159703) (lf 134701180551200) (lf 65424633159703) (lf 65424633159703)) (node (lf 139652943790238) (lf 1071957877524906022) (lf 139652943790238) (lf 139652943790238)) (lf 3457393)) (node (node (lf 117110136283269) (lf 9372062982216054931510) (lf 117110136283269) (lf 117110136283269)) (node (lf 4765294659) (lf 7453115184498247565320) (lf 4765294659) (lf 4765294659)) (lf 140203907735783) (lf 112159246352456)) (node (node (lf 6375596055) (lf 8265096213702441074752) (lf 6375596055) (lf 6375596055)) (node (lf 182524098199620) (lf 8191020978444014092300) (lf 182524098199620) (lf 182524098199620)) (lf 1720444884563640382) (lf 1008911879848591424))) (node (node (node (lf 1335443) (lf 98960878813236) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 9150666044325327929434) (lf 4228243495) (lf 4228243495)) (node (lf 136903762026649) (lf 7969876227838769135638) (lf 136903762026649) (lf 136903762026649)) (lf 3293511)) (node (node (lf 1302673) (lf 8855473082258443518004) (lf 1302673) (lf 1302673)) (node (lf 136901614297241) (lf 1103512761596231716) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 8781623053369664536624) (lf 15369789603) (lf 15369789603)) (lf 3359103)) (node (node (lf 819742003801809030) (lf 123151745351738) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 46734412161093) (lf 7231799291609604079624) (lf 46734412161093) (lf 46734412161093)) (lf 974931) (lf 136348502523990)) (node (node (lf 10625756967207516225552) (lf 8486529200181396406336) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7449731147) (lf 7231871351402665394188) (lf 7449731147) (lf 7449731147)) (lf 3383707) (lf 1008922874964869204))) (node (node (node (lf 13221568645) (lf 8412580087702768582708) (lf 13221568645) (lf 13221568645)) (node (lf 12953460911) (lf 1103489669972656136) (lf 12953460911) (lf 12953460911)) (node (lf 122610245066907) (lf 882795691481792544) (lf 122610245066907) (lf 122610245066907)) (lf 3490133)) (node (node (lf 1187981) (lf 8412580088802280210486) (lf 1187981) (lf 1187981)) (node (lf 483357) (lf 1103512762401538096) (lf 483357) (lf 483357)) (node (lf 16040911075) (lf 1071978769453793374) (lf 16040911075) (lf 16040911075)) (lf 10201653334)) (node (node (lf 120407194837147) (lf 131948912230458) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276495052932) (lf 7231871349203642138632) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2040053) (lf 98966247522356)) (node (node (lf 12148056227) (lf 981901273039798344) (lf 12148056227) (lf 12148056227)) (node (lf 14698586323) (lf 8191048004439824875540) (lf 14698586323) (lf 14698586323)) (lf 3326223) (lf 7822230220953321111580))) (node (node (node (lf 1122313) (lf 8043699249423435006004) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1103472078591655956) (lf 12282388627) (lf 12282388627)) (node (lf 14832738461) (lf 909835981346619424) (lf 14832738461) (lf 14832738461)) (lf 3375461)) (node (node (lf 1220629) (lf 8855392018564662329398) (lf 1220629) (lf 1220629)) (node (lf 864796144030826654) (lf 1103503967784779846) (lf 864796144030826654) (lf 864796144030826654)) (lf 2040037) (lf 98965375221812)) (node (node (lf 86322065875085) (lf 954868679756546112) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964745) (lf 972878683709308936) (lf 48933166964745) (lf 48933166964745)) (lf 16712130743) (lf 1035927980054724662)) (node (node (lf 8486322024707295297670) (lf 1026943867054456904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510599237781) (lf 1071957876316946452) (lf 121510599237781) (lf 121510599237781)) (lf 3178785) (lf 1026906483658801180)))) (node (node (node (node (lf 548883) (lf 1144000075715379228) (lf 548883) (lf 548883)) (node (lf 11812552868) (lf 9150593983432754987092) (lf 11812552868) (lf 11812552868)) (node (lf 48934106603593) (lf 828753600967917590) (lf 48934106603593) (lf 48934106603593)) (lf 3391797)) (node (node (lf 112710479093893) (lf 8855419039062914973748) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091735) (lf 134703328296992) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457315872) (lf 8781532975879558823974) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424627)) (node (node (lf 7822230218758660702340) (lf 105558888153146) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6644359235) (lf 666607513789169672) (lf 6644359235) (lf 6644359235)) (lf 17114718383) (lf 123154362794056)) (node (node (lf 14966579355) (lf 9371900858127027437632) (lf 14966579355) (lf 14966579355)) (node (lf 14832738507) (lf 828747003226963980) (lf 14832738507) (lf 14832738507)) (lf 140203773386943) (lf 1116998270905679936))) (node (node (node (lf 872488965) (lf 981883680853540916) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 9150666049822886068324) (lf 12819243183) (lf 12819243183)) (node (lf 136354006204568) (lf 8191246163922941165590) (lf 136354006204568) (lf 136354006204568)) (lf 3490121)) (node (node (lf 1433735) (lf 100060390441014) (lf 1433735) (lf 1433735)) (node (lf 12416622745) (lf 1103489671985922086) (lf 12416622745) (lf 12416622745)) (node (lf 1859747) (lf 891820490707484740) (lf 1859747) (lf 1859747)) (lf 3506559)) (node (node (lf 119307280507017) (lf 136347495497786) (lf 119307280507017) (lf 119307280507017)) (node (lf 55531042021381) (lf 8191029983444245594120) (lf 55531042021381) (lf 55531042021381)) (lf 1666396739890462770) (lf 1144039658134208519)) (node (node (lf 3422855203) (lf 9371981922920320254016) (lf 3422855203) (lf 3422855203)) (node (lf 16175079629) (lf 7231916387398939181068) (lf 16175079629) (lf 16175079629)) (lf 3260681) (lf 1117009266021957716))) (node (node (node (lf 11074183301) (lf 9371810779537410097204) (lf 11074183301) (lf 11074183301)) (node (lf 1974449) (lf 1103503963624030216) (lf 1974449) (lf 1974449)) (node (lf 999920078253801626) (lf 891803990382395424) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178841)) (node (node (lf 1543675923) (lf 9371810780636921724982) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 134703731900490) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 7969885260326791331908) (lf 16040911015) (lf 16040911015)) (lf 131951596986480)) (node (node (lf 981871590655615114) (lf 1117012562409111610) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 56629748359235) (lf 8781397851398063046664) (lf 56629748359235) (lf 56629748359235)) (lf 2023543) (lf 954862087250280500)) (node (node (lf 1876133) (lf 1144030862041055304) (lf 1876133) (lf 1876133)) (node (lf 14698569875) (lf 7305649324896429572116) (lf 14698569875) (lf 14698569875)) (lf 3277077) (lf 8412526031313100505116))) (node (node (node (lf 684626317392527492) (lf 954862082821095476) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3557072917) (lf 1103486372243030036) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701915) (lf 7969849213937586257956) (lf 69825498701915) (lf 69825498701915)) (lf 3506533)) (node (node (lf 99516071190675) (lf 1080963973643943990) (lf 99516071190675) (lf 99516071190675)) (node (lf 9371810785588483047582) (lf 1103512764146368586) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040681643) (lf 1116991672695062580)) (node (node (lf 120956816408716) (lf 1026926274868215872) (lf 120956816408716) (lf 120956816408716)) (node (lf 1477229061188648968) (lf 7305766411889671651336) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 2039929) (lf 112160387203130)) (node (node (lf 1368201) (lf 1080989262411497544) (lf 1368201) (lf 1368201)) (node (lf 9003002018649834406036) (lf 7969876226739257507860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195173) (lf 7822284264148849655836)))) (node (node (node (node (lf 1138821) (lf 1116978477548617756) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1080983764853276758) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 7231916392896497319958) (lf 66526426882121) (lf 66526426882121)) (lf 3178821)) (node (node (lf 385041) (lf 8486511179185817124916) (lf 385041) (lf 385041)) (node (lf 135802505322647) (lf 1103478676735262756) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321433) (lf 891813893100847152) (lf 15101321433) (lf 15101321433)) (lf 3408249)) (node (node (lf 10256777031044682629126) (lf 1035933474257109050) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235326147) (lf 7231790284410349322248) (lf 15235326147) (lf 15235326147)) (lf 24696987758) (lf 954875280248963148)) (node (node (lf 999903581552459926) (lf 1116998268757917760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 121509793849485) (lf 792710503452639244) (lf 121509793849485) (lf 121509793849485)) (lf 140203706269886) (lf 10201251912))) (node (node (node (lf 1409392645) (lf 1080962874132086836) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 1103464381204840456) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905995) (lf 891797393312579610) (lf 52232909905995) (lf 52232909905995)) (lf 3260747)) (node (node (lf 1140957193) (lf 1008906378532044854) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 1103512761730449446) (lf 16711688377) (lf 16711688377)) (node (lf 195719848542244) (lf 1071964475802632260) (lf 195719848542244) (lf 195719848542244)) (lf 116557292929035)) (node (node (lf 828746454143238280) (lf 1080976068271767610) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907840311491) (lf 891787497707929608) (lf 125907840311491) (lf 125907840311491)) (lf 2007219) (lf 864776900563173404)) (node (node (lf 6644097059) (lf 112155958018120) (lf 6644097059) (lf 6644097059)) (node (lf 16107962572) (lf 972878683977744396) (lf 16107962572) (lf 16107962572)) (lf 3244301) (lf 136349643374678))) (node (node (node (lf 73735) (lf 981883680853655604) (lf 73735) (lf 73735)) (node (lf 132504104607889) (lf 134702523580428) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853205) (lf 891809487940616224) (lf 14832853205) (lf 14832853205)) (lf 3211615)) (node (node (lf 10403094675) (lf 981884780365283382) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 1103489673596534846) (lf 69823350956087) (lf 69823350956087)) (node (lf 16175128805) (lf 8191327255104513048646) (lf 16175128805) (lf 16175128805)) (lf 954848891969896476)) (node (node (lf 18143888236565) (lf 1117015860944044090) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 7231916385199915925512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147447) (lf 1026919681288339508)) (node (node (lf 12148056197) (lf 126450683002952) (lf 12148056197) (lf 12148056197)) (node (lf 48933972254741) (lf 7305658332095684329492) (lf 48933972254741) (lf 48933972254741)) (lf 3277079) (lf 9371756723147742019612))) (node (node (node (lf 614411) (lf 8855392017465150701620) (lf 614411) (lf 614411)) (node (lf 101716973625493) (lf 1103472078725873686) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862875) (lf 828759099599880230) (lf 140202833862875) (lf 140202833862875)) (lf 3162479)) (node (node (lf 86321931657349) (lf 9150566945342316298294) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738356162593) (lf 5460866824533992112136) (lf 35738356162593) (lf 35738356162593)) (lf 15168258218) (lf 9060286522)) (node (node (lf 2214846491) (lf 1144019866924679232) (lf 2214846491) (lf 2214846491)) (node (lf 12175256455500754599946) (lf 8191237149027105013768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 25233924184) (lf 123155503644730)) (node (node (lf 1351817) (lf 1117024657037197384) (lf 1351817) (lf 1351817)) (node (lf 52232775721031) (lf 7969885233938512265236) (lf 52232775721031) (lf 52232775721031)) (lf 3260711) (lf 8486367050803601473564)))) (node (node (node (node (lf 1204359) (lf 8486322028001467220020) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 1117018059967332438) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769417) (lf 972878684648833046) (lf 66526963769417) (lf 66526963769417)) (lf 3162439)) (node (node (lf 647215) (lf 8486529193584326639668) (lf 647215) (lf 647215)) (node (lf 12416639157) (lf 1103490771363348516) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 7969876242132420296752) (lf 6913040483) (lf 6913040483)) (lf 3506553)) (node (node (lf 100615985504407) (lf 112155286896698) (lf 100615985504407) (lf 100615985504407)) (node (lf 14161633475) (lf 8191020976244990836744) (lf 14161633475) (lf 14161633475)) (lf 1974511) (lf 1026937272333533268)) (node (node (lf 53330676293661) (lf 8412724209487914467392) (lf 53330676293661) (lf 53330676293661)) (node (lf 121509793800333) (lf 909804095509102604) (lf 121509793800333) (lf 121509793800333)) (lf 3260675) (lf 139648178307144))) (node (node (node (lf 4630814725) (lf 7822284277342989189172) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381430800) (lf 1103473177297993736) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1558295504352788506) (lf 7305793443383040573466) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375445)) (node (node (lf 3288473609) (lf 864791188845625398) (lf 3288473609) (lf 3288473609)) (node (lf 4228341787) (lf 1103489672657010736) (lf 4228341787) (lf 4228341787)) (node (lf 1892455) (lf 1071965575314260038) (lf 1892455) (lf 1892455)) (lf 85772108619804)) (node (node (lf 972878684850651272) (lf 1080980466318344250) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 125908377182341) (lf 7453223270889304653832) (lf 125908377182341) (lf 125908377182341)) (lf 1859795) (lf 1035913686403563548)) (node (node (lf 8338730055520019054755) (lf 1035940071326974024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728595) (lf 7231799298206673846292) (lf 1728595) (lf 1728595)) (lf 3211535) (lf 1144040759390879846))) (node (node (node (lf 1122439) (lf 1080962874132201524) (lf 1122439) (lf 1122439)) (node (lf 12282405043) (lf 1103500665357533196) (lf 12282405043) (lf 12282405043)) (node (lf 15101305037) (lf 118759604551712) (lf 15101305037) (lf 15101305037)) (lf 3440993)) (node (node (lf 12013723795) (lf 1144014369366540342) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117039) (lf 1103500669115629636) (lf 140200686117039) (lf 140200686117039)) (lf 1974503) (lf 1116978478555529244)) (node (node (lf 1946378261) (lf 1117019159478976570) (lf 1946378261) (lf 1946378261)) (node (lf 15436669062) (lf 855785093397463048) (lf 15436669062) (lf 15436669062)) (lf 7986798679) (lf 1144013271600185396)) (node (node (lf 10846928735012479320070) (lf 1008926169741606984) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1531272257522401300) (lf 7305703368091958116372) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195163) (lf 85766739279900))) (node (node (node (lf 1663115) (lf 1008905279020646452) (lf 1663115) (lf 1663115)) (node (lf 1098979476296204436) (lf 1103489670912180246) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139653010940122) (lf 891813892429758502) (lf 139653010940122) (lf 139653010940122)) (lf 3342703)) (node (node (lf 117110136316053) (lf 8855464076158700388406) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953567416) (lf 6493884492663606050824) (lf 12953567416) (lf 12953567416)) (lf 110621361578709332299202606) (lf 136347495383051)) (node (node (lf 2080595991) (lf 8412634137495366893632) (lf 2080595991) (lf 2080595991)) (node (lf 14698504387) (lf 8191327221019652587528) (lf 14698504387) (lf 14698504387)) (lf 1999068) (lf 136349643374650)) (node (node (lf 828759099600830600) (lf 9150593979034708475980) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 47834326425623) (lf 8191327227616722354196) (lf 47834326425623) (lf 47834326425623)) (lf 3195179) (lf 918820090991411228))))))
set_option maxRecDepth 524288 in
private def p21809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16b40344d4f86220d1a300c0830c020802354c0ed081e045a18bcd4f00d10c5618b83150a891a96331848c8d47043c232816e8d3702ec01c869a8d430b14075469b80e2358a349c0711ae11a3602d868c8b07016c2c14691817235ca021c04300dd1a3e0bc8d588d170e946b4468982f2368233fc1791b2119f60bc8d648cf701c46ca4221844235aa034c05700d101ae02b806a828701cc0a141df80b6077a043c071010d080603a8200828b01cc0a2435780ba0d5a041c07101050dd603b837486ab01741aa435980ba0d620f1c05b03c5045e02c81168233016408c411580b204521b9c07706e50216038808486ef01dc1bb420380ea080a33bc69b0d1d19ce34d86728c971a6c325466b8d3619aa31dc6a50c751676349859c8b9b1a4c2e645bd8d4216f22ccc6a10b31199635086768c631a8431846638cca198a326c6650c99191e33286468c5f199431746758d1219d231ec6890c7918b6344862c8cdb1a24336459f8d52167a338c6a90ce1185630a867e8cb3196433e45ed8cf617b22cdc6a30b35186635186188bdf1a8c2f7452f8d2214ba2cfc68b0a5d004e2cf80128b3b1674009459b8b36004a2ccc5990025362605e80571b11355e06980591aad36b60bb8dac9b6703241de427d8a9a09f20f3c06303cd0fbe2a583ee82430184090412980c204a204ac0790129048e0308122897b152425e43f58a960fd21f8c54b07e10fb62a583ec87e7152c1f9427b8a9a09ea13fc54d04fd09e62a682788af7151c2bd4ce980f633a20a6c07b0299052e03d814a82a301ec0a8435f80ca0d7a6d8c31906b506f603181bc9b5f08ec0594d899b1201a26d6c07301a2055c0a14dab895a00b2092c061024936a61cd83ba9af302fc6bc412780c2049a6d1c21d1b4534f6020805f1a790d8603283609b4f140c2cb46138cb2184a31cc6150c71177635085dc9b4b01c405d80390105368e06082f7047d3686067811499f300a400c83468b87011c67c41e180b60782037c05f00dd02862e180a09b3f093c1dd4d719ae2021a2e7c67b0b9d367617b81a29b37187c2d44d9380c6364a6ccc0cb0165160e2c180a08c671a8c319422d80fa08b40594d5d8142357408b4d9783860b2411f4d51850a35426cac02f010d364e269835e8b8f171c0504d9180ae045a6c7c2d1034516f62de80a09a830954180468d9a8207822fcc6a50d1a14ba2ddc5bb0bf1362e02b8d8a9b1b16b43044d8b806601a26b2c0bd043635426adc0571a99354602b8d5b0cb217e40ef800d000635426adc0570b6217646b245839ab6078a16dc58305b5186e349861a8c5318543144d719ae202822dfc5bf014136266be81a29b0f16b42db4d85878a11b421e46018c0216ee32c85ba8b4b169432346538d4a194a34cc69b0d3117162e280a09b07193433286ae8c831a943204d818ab611c42c44d2f831a0bc2353c6a90d4e34ba2e5c5cb0d4616aa2fec6a10bf935fe0ca80b28beb1a4c2fa4d7d8bd616b634985ac9af7055c0d14d7980b635e208dc0590142357408d460780e20e0c04345ff8bfe181c1204d79806201a22dac6a30b69181630282409aef12dc6a3c52f1a8e199a6b5c07500b606cc6b582010be635d635185fe9ab7356c2fa4d7382ee056405080851ae316f435085b29adf02ec1204d6d8322018405945c18b820282311c6930c4535ae0d981e09ad30c2c20183589acf02cc01181229acb01a400081149ac7020c11f8d618b6a181e35186069abf01fc059460d8c1a02822eac6930ba935762ea8d5b8d261702306c5c31a0204522d0c5a10c19174635085d09ab3016401980bd1a9b01a469fc0a11a7e16a22f1c67b0bc517c66a685f09aaf05fc08a4d558d4217c22efc6a30bbd187e350861e9aa7179c0d245f78182068c0508d3f0bcd053e03d814e8baf175c33d85f69aa304540348d4f8ba2353635085a89a9717a46a4c6a30b95351e354868a9a8b0a841814d438b4217e26a0c5f9014216842e2415380f603740a946058142181469fc6a10b791a1e05482f08b47168c3434d3d818601ba696c5511a5a161a69dc07b02a533b62a88cec85d715442b942e985d602c41744d398a0e164a324c41f1a21169e32485a70cb7196c2464d3787b634d632385750b4b169434f4d339a4a34b669686a69a63154c2b84d2f8aa21622307c6a50c1d34b62d386950ae934ae2af8353080d34a62a885749a4f06e40164643891e0f0432f864307b534962ae85888c231aa43084d23891a1904352865c9a4311642bf4d1f88260d4c66c4d1d8a8e0adc2bd468f8d1e14ba321c69b0c85346e2b285928ca31aa43284d19880e18fc68bc6a90c91095e180824984ae09240594d158a6633ca689c5850a2e1a9c35486809a2315c4687c48d1a1b1a6434d865e9a17103c684c3c107b1341e00c80290685341618c83809a07029c2404d018cf6175a67fc4c909a215120dcc1b9037615121adc06506b533f62a385650af50e0603f838099f712542bf4cf780fe0c4c67b435d80ca0c441ae4cf980be03240374cf7871a0e0267ac53519e7119c2bf4cf18ae612dc34b86698d4a19a2677c45f0afd33b62b985870d2a33ae35486a699d303940a64ce78aae15d2672cce505860b2c3f44ce58ff20b1c48c423387920f2c01641bd837a08cc0f34ce388da33861e2843a99bf104c66ec35306d5) (q (ReplayFast.packedGroup 6 0x16c470885b50b4232e41218391033e02145da4d69804200546b44f1d9dc2002c1ac4f1b81da0f4c2154bcf83ea2f3a6dbc02f1cf2021261bc1611b6d2e465c88c3702ba2e725c8c16102ae2e4278cc4591e0d3c5e2a885849e2b0df42784f13883e104c3934f119dd610c2787c1ab1dbd3c36775842a9e1704d42184f0986160dca783c0ad003e33cc0a64efb8042005427283468cb3018c02f8b4d00aa2e0477d82290cb136de0428db701d93c16739806a9e0700d403583330c3216aa780c49f09693bfe22c8e2a9dfb0b1437b4e0389d21c92387c3071c051c36387840d08321c32387c70f081e1c8a77dc06500be2e042618b7a9b1b363412046c38d921b0c20986c6965f0194030805f16fe2cbc1fd8b7c9df302941de4d21814a34841dc4ef787ce15fa77ac0a51ae60ee2779c5890d4b1a943574ef188b615fa360c2850d813bbe36686c306a61b1a776c1d91c9609e2775c0a51dd313a41de4e319d6a38c26b2c55f1aca34aa773c3c10b4e34aa772c0a51d413b8e010838f088a0e02770c21b0c4d3b7e10d868c9dbb062c09781229db70c1c1b183549db306ac11481e087e300740108025005608cc1f84ed7872a3b5618983809da715ac2c94ed1843e02ec2e04ecf888e34ea766c0a501460c4c028802c9d9711246824ec980a20d12089c16702253b1e0b78e0501ae34ea4a3c5550aae3b1c4ca82c3128d3b1e4778ec585ba0a8417f473d8eae1cf407487a89acf01846b34ec38d2e19a425a4ec18a0e3afe2b485909d7b0fbc1fa8ebb87920d12152c567054a15ea295c52b04e13ae62b582dd0b293ade19484b49d6b1064759c32b1c893ac6341851c9d5f0df41d04ead84c603d413e4eab812608426e7c07f00fa373a65bccb716d60d9465f4ea9968a31f41b28c7e8cd719ac3424ea780f201f40ec82129d4b072c13f45f18be201aa751c0a30779102668b84089a7315a469c4ea18a3e0ef274fc07f00fa370403c8025002e3a7a5e4c52f1787191c1ec4b8397922f0c0ac8b829d33115474c4e9f868e0e8274ec07900fa084274dc3a70cb313fc32c85c49d3301fc03d8477089d3a5e1e183da8d4701e4011801700f61a8c0b544c7898e151274ac66d09693a4e03e80791d25377e03f807d1bbd3a4e12582109d23072c1094d87805e01ac6c3867a9d1f01e403d846102dd146e11e851a9d1b016c0d585989d17034c6ae4e8980ee0e942de4e87844e06242e04e8581fa09fa38cc18d0295161e2ac85868d4f1a9c34a4711878610f2383c7110e0e0cac38c4711865a0c9c3884e838a323a062d1869c97b7086c10f8bda9cff10e41b94e7d809e043a73dc5e30b72021273ccd590b6d39de6c380829b2300f46c84e7580fa08d405945cb86d20f5c03585cb01d939ce2cd85aa9abb01646ae405380a600b2738c4ab0ada1512737c219035a0802736cd61048139ae0c580dd025139a60c6823505cd34ce16c8d329c7f119c71f4e6789f6344a321c40d0c85399624f84b69cc70f0420683da8ccf19c43334d77893e35da730c6630d5d397e230849a9cbb0ae472dc24b060539660e582789caf11742bf4e5588ba0fb2089c0d70295043608980190219394e3298e309ca3108c7244e4f857215ea1a4c31906c10d061a0801d06913936026839506260d0a725c5410979392622b83c707dd391e2b784ea9c8b190433484b50a520f62721c3c707e539060ec827c9c7f024c0b94e3d855609fa71dc33b097938e634185169c6f128c2784e3588b20df42254e338c8211c4718c65d091938be68685749c5b1a7c2ba4e2b8a9a15fa714c2550605389e34b85749c4b15242bf44a78cba197c320869907b6149c2ba44a5894e12940164e2388360f6c07381729c430f1c2254e158a12385270fc10504f9387607d83ee9c37074c13c4e19856a0c0a1c4c07700e20e2217ec24b05f9385e34c85749c2b0ed40594d2f846a34ba313c05b0c4e188c6a18e138b82002600481e09c2301dc1d385bc9c1f01e40b74e0d88b21142705c04d012938260b080829c0f12a42784e0588c205ca701c03506ca0d5c6cd806a993f0d941b38c9e9c03010404a4dff80f611dc059801f029937f60c580dd029537ee2238ce89b8b020c6e281a49bf3038c0a54d8985ee05ec6c44df7830a0a1408a414f8296053c072844a8bff06b42ff4df58322048a6f9c4990afd37c629083bc9b5712bc6d54def886a12026f6c4631bd7152c2bf4de988ca15fa6f3c31d063615122f8c5f103c1379623681a49bc7097c13c4de19b0e02126a9c5d11aa5377e28184f49bbb0e742bf4ddb816e00bc0344dd9844a17026ebc19505cd375611781951b31374e0ca8dae9ba3042c08980d904f1373e25484f69b9b03540944dcb832201846d74dc9824600a41ad4dc7834a02146e2c5b50bd1370e14b82910a89370625184f69b6f17342db4d7d9afa0692075cdb701d51aa62d685cd0baa1aa403546018182058401b86008027045c68080129b7f031c0b4839d012936f6188835a9b7700ac1a24db98a8e15fa6dbc5d10b9136d62de8d529b4308ec2894d95864a03b26c8c3d701d935ae6b582e69ae7118c2bf4d718a9a151c15e4045808a01ba176c58f05d935ae11d85908bff08642ff82009ad312ec1a34d658c9a14ba6b1c0d302ee16dc2dc85d50bda04540d1828105e60b9a001c0031ab3) (ReplayFast.packedGroup 6 0x145420f8e030e4d197e5948b3707f2122c3914283983a0fe414143bf80c2017c1b38c1f08060a0e09e86c680130a0c1df80090cbe1ba41b2836716361c1c24a8cd29637197c374800906ca0d9c589c57f16231b7c56f472987220e02374c00900ca1ba41df82830cbe1ca45728cfa8dd3197c1b483bf0506002439484950dd2019457bcadb0afd1ba61df82830012197c37487288e631b7c2bf4721882e103c390472b9cf219ea394c06519ae2b9c1b48cd10d8215fa38fccc303f2329238ec1851aa11c5e35382ea8e0f008400a83eb0ddf117c1a1465f85060efc004865f0dde33ec032805f149a29241b18a468ddf0efc14180090cbe1ba667d86df804200542a58549068d197e032805f16fe2df41b18b770cbe1b06010801507320fac1a14009877e002424b84990cbf017c527857e87ff38ac00f80151bd6043a0dbc7070e2e0ca438f4009877e06dc00442778a96395a0dbc36500ca125c24c8ae70afd00261df82830012125c0108015036e319413b83e91e460d0a13bc13518c106de0328061003e005405e81b719a232f461783e9026a05e4087810b04ee055432f8c70836f02f4205806300c21264360842508460fa436386b10da230a465a8c8d06a60d442aa83ff0ae21a540da81b704361b6e0fc8ca08d831b04570857e8d83008400a8e25068d197e6be8d8a8c2b125c65a43bf877e002430a872b0c6b137c77c461586a61c8a26bc365014a018c6458ca309ae0ef21dfc0091dd61cb405280650c2a0efc38e841d1e1a333c19586350e51185601080150c2a0d1c052863589ca0ef230ac30d073237aa1dfc00905061b2407d80ff0db60b34374430d814a0ee2141c065050629cc5fc8cfb00120a0c0528eeb0e5a0ef41dc84e509be1ca4395830d082e1c8a186ceeb0e5a154c2b8869d0d2a18b468b836b06460cac38e846307e60efc695872285070a0c1b2830d1e25135e26184df0e550c36141836506ce0c34056806500c6018402f8495092e2fbc5ec8bc102723bbc26b8e4907de121c29d853f0a8613542c78be905361b0226bc021002a0f8626d8346861b2fb45ff8bf109322f3405e830f07060e341868bfd178e0e8c1858f07086a112c1b983e10c6a35a42d68d8b17a10c3e0528021002a0eec1a1834509ae1094777430d817a0e0c1cd8b87050f05646db428380be2c7c30a82831dd61b0c2188b1c8507017c0308b0d0c4a125c58e41b782f21a320dac1b7036a167a08dc4c3045217043118359001e0c3c186811b050e0a0c2b8859f0d2918961fd86c68c2b017c587805f163e018409c849700be2c7c00480ad1dd61aec3918485090210ac1a983c708ae1cac1f9858100c2017c586817900c62c440528055077a0ee428a8507071a0e6c5908b1b15ee08a405c8e9a801302b4052806500c6018402f80550912002477586150cbe2c645868b1f163a0ef41dc8383161e05e4215848108c610d41e383f3071a0e6c58d8af700ee0e8c18583730172148c772863916262f6c2e3400780c2017c5868179014a0ef40318b1100ca2c6402a85231dca2c4c5908bdb01820eac261800706b2002c0078d5c800f18943118d010b82001c08b465f8c2a1224775800900ca017c32f8b631e162dea30ac4890c29197e77586ef0cbe029479283b88cbf3bac00480a500c6017c32f8b45077a3b943988b6a8cbf04d432f800900be07d45a046998aee1b4232fc0091dd61b7c37784910cbe1a6402f8b810aee1b4409a8b349703002477586ef014a017c52683bd07723b946b98b808dbf02941de8eeb0a461b7c78581c100c6017c0ff46df814a0ee436f8f259bda3c8e00f8015021e042c78fc54d19e51b7e0528009077a3b9477586df17032e0420f84190e412e06031805f17022d34398c4c309be3c7a36fc06100be04f405283b91dd603ec23182b50e620c8c36f841f179f15dc1b787058c5e1a7a36fc6df033e1c12398c0ad00be0fb41e3848116fe0d8c5bb400980122f3c5f98730985b01cc3484bf39dd63c2a398cc2d06ce2fcc3984cd5844e3542398cef9185a3bac26f873106a61c9a651cee519a930b65e78eeb185a1bbe20f84190e421b4407f80fb0dde0b3436f4c2d80123bac0528065077a3b942918cd919462fcc634806500c6324405f822900c230b405780ad02f219f43688d5105020ad41738ccc9e3f2fcc3984bcf8012029478f83bd0772148c5e781c11e460e7410a4f2380ca3c86539857e970b0e445c24bcf80ca2f3a78fc3651e272fb45e24bf39a1e15da5f6c021002a152c2a4834714e12f1605283b9077a148c772867917e62f7405f8bc51dc22fb25e2c06317aa08a41d58061177e02941dc83bd0a2a02b402a801f00ee18142bf8d2102fe119c0a68bc49dc30e3c2bf4cc5805e3532004c0a500ca00245f18a6d07720d945f08679873215fa30aceeb1e25002677580a500ca018c030805f00aa002409e86d10d62107c65d8c1f1906317c1b28179077a0ee405e8cb30aee145428f8523071a1a546628c99198233ac1d5822909860c2c74d8d511dc236041ac40099dd610ac1f4805f00ca3b9465b80a5077a148c28a83b9015a018c0308055048632bc65a8c7d1836316c1d584c3090a08a405e81790b0213fc33c86150bea00242e3424387060194031806100aa0d9401a8c7f183a317464b8229017a05e403485a90b56))) (q (ReplayFast.packedGroup 6 0x1941418c5d000e07e462b4325830a3352003c001000e0a0c0328c5d064a018c6278d790b62168410d80bf059608fa192c06500c230240678063189e35e42d485ab1a9216d405f803101da0f4c3618c63064e0c940428b9d03ea312474680770d6a0e4463346c380ca008400a834307060e6c0428b9c8333066411f46bb8aaa101c3268e2c85070a0c0bc806100ca05f4617817718062a0467d806100ca2a0405283b90c6b3c642bf4283800e000405e8031015a0294032801f05060ee41de83830c6a1aec361857f08c6119c22c8399029a2e4436b86c50656139436e46c5815e02b403280611772308c61f8691019e358c2db8cc90baa37da361c0e700ca01842a4857d0dbe2a0456d8a5d02e6033c0b08c3706561b7235dc0a5077201941cd839d0afe152c2a38adb06d210ac5724635814a0ee400380650002018c55886351bba2ea231ac06100ca018c60980cf014a0ee41c180bd006205843488c370b6e0f4c3548f0d19210a0e0038001017a00c41418d590bd50a0e2448007017a06940568155003e0194000800705062e440a6845502c2019452e857e8507055c0aa8065015a029400f8015012a117c1cd8283029a2bdc0528015012a0e4422f806506d218d429a8ae5092e112a31ac0a5002a33bc04a428380ca2a142bf400780ca017c00080070c6a2dec35d849900be019414146bb80be01940308b290002001c59b8179019e045c2ec85a10ba6017c0328b37014a0ee41de85150d7600dc01e8b0507362dca35dc3830b6a017c03280611652033c0318b4900aa1a44582839b16e60e4435d8b7916a20c240d946bb80c6019402f8b4904122d6410d80c104811a460b08690836701d40d9859a8d7300dc348c0b9010918d602f80610816039c2e3c1390d8d100601b815d01d90ffe2e685e087cf008400a845d0ddd0a1e0b08dc6800f001c14383e687f300dc05c8c3687cf017c03280a50776117c14142878002017c03280071492039c6f983af00be01940308b29002a2dec09c83f9082e103c5be86d10d8a12542718ebc800f017c0328b6300122dec05283b9000e10ac2318283949215fa003c2bb000d002620984171dd61cb2003c06500be1b0c5bd842d14923bd2000c0a500ca017c004828300020ffc1dc828707ce001c58c81350c69001e030805f17e62c345878403000d0a1e1ff80a5077a0004143800900ca018c030805f00aa00545218b1516c62d145928b610752061c20183071dca148c65b8b5509860d643148401160236fc2bf440180e2086c05d85c687ff0004141805f07fe290c6f943ff8506126414180010afe0f9e02f801f002a15342a58a35026a043a121ce810a2d0006141806500c600041218c7f17ae2ac409a857907ce15fa121c00105060194121849907fe2b342bf43ff89320194790813507fd090e0008283048610040328bf317951006000806518b9090e05283bd0a2a0ee4200803500020a0c004806500aa02f40be86911dca148c0348cbf048616a41d682290d7616f2348c17d017a02941dc806500aa2fcc36c8ee517f60eb403485a91d1216f45fa807117090f9e00f801507ce042c23084328c6b3bdc7914401850e00040328283195e2fac09a840b06d615e40dac62d0da21a742bb411b84361a42000c72106ca00241d4828705060294032806300be01540da81870806100463e811b077a3b942918cb7192a130c05f8f1d0001046e0318c7d0806061c1d4840b00aa0ebc3638c5b085202f439286b916361c9c08d8e830aed10060048283050e0d9439081b500c6100409a8bd503f22c6c5ee440180120a0c14383650e4206d41fec4030d8d06d61d4840b00c6018460d8bbf182215e409a86b10da218d436785770d3a1a5460385a3017a05f477784bf0d8e10041fe81b51dbe147231ac13500c2018c60883af0a3e30ac26186350d991c8614183650e422c4c3918579085e0f9c1ff4b1385060d9439081350e470d941438009014a018c0308c1b18fa0eec58d852319291c865f68df317891c6e1c1870d816e00bc39547038356077a36cc06300ca2f5c10d81f917bd0f9627d84c485670e6439842878dbe15fc1418021002a0f941cc834285070294010801505060a1c15986d907320d0c22e83b88db3019402f86c1877e2d8c1b48cae877f0d9c1b18b6085670a1c141806500be2f945b38cbb0d820d9465942878506008400f8015050e117c230845d06860acc1df8111055e042a2d2c5550ae9129e2d283d88567007c00a84a70222042c15987210e36107439344a780ca017c2538b1906d22faa253c36706c62c5a143c283014a018402f83b907320a1c1df81390d850efe032805f163a2fdc1b28bee850f0a0c05283b90afa3484783839d08ce118c1cc83830012018402f801f002a3c8c08882b305560efc14384a708062cb41b28c26894f1c8c38d86d90e4e1c0c253865f833e124a1dfc70d0e421c6a143c06500be2dec6348bbb188202f414342838cbe0024141870700ca0efc5898ae50afd2c4e1df836516252c6e1d48055030e100c35c8001817e086c2de8d5d0b52000403443bf8d861ba4209841705761cb2141c65f00ca002414183bf19750a0e032800900c2017c1b382828cbf002458d8b1f0cbe0fdc374465f80ca018402f865e963f017c526857e96370024383c46b09351ba605283bd0e46) (q (ReplayFast.packedGroup 6 0x37ca2edc17900be0e0c1c885db01320ea41438b088bb7018c02f80550bb62d0c0ee8afe8bb705e4067806300be03041438afd0bb62c22306c17900c6017c5a38b5716ee086c0608403075235722cec05f1476082e0528df31dc20ee20d9c007015e02741a886dd0002033c031805f00aa167459c8b4b16ea2d6c0bc8307007a030410d81af0b6a166c0d981ab16a62cfc1058e09160d171e0bc80c11ab9167600380af013a0d4436e8001014a16742e383b90742118c775842b015d171e24c84250afe017c2a48a47074206da2cec3a3019e018c02f859d0b8e125c6f98a4f147628fc52085db830e100c060821b1ab9171e05283b91dd610ac2a586348b3b1674031805f092e37cc5278a3b147e290451c81870806030410d8e8a8b3b02941dc839d0afe13fe2a584d78a8e10aa1a8c35100ee017c26b839d0722292c2bf44d7814a017c1dc86b5084a37cc35b8327148d0d46039807700e2017c5198afb160e3b8c2bf41af8ba606bc2df4317819e16f42e48f1a835f0d4408b409d815e0904003800106ca06bc04e8437062e07e462a431780c610dc6268a8f019e02946bc85a90ba21bbc6328497036337741dc409d835e001c1b28001006202bc031809d189a2e5424880b707061caa04ec24103f206bc0578241000e00040d8809d016e02fc5cb409d89220e341c18317013912460528021002a0ee42128342813b00c40678055172e02740fa8c42862f00c40678d790b52007c5cf81f500ee0c2c7468b92803f033c6bc85a90ba237dc2d585b50062015400f809d010a05540ae81f5188a1c6461941b1835e001c1b28001006209040678055173602dc04e81f5188d06be0038365000200c405780a500aa02f40bc81af09320ee41de838307320e7427f84910a460c5c5d741af800e0d9400080af0482029402a81af092206c41de84d70a4610dc55f857e89af02941de805509220d943988523069e2eba18bc1611b6d06c60bc80bd0062033c01080150912125c212831709ae0d0c1c1828703621bbc0fc8bb089af05e406784d70baa17ac0d2816103f22eba18bc0bd086e0c5c26bc6ef0db510de36f8614835f02f40038365000200c405780cf00c6135c24b8425085206bc0d886ef156a185464641b1817a0c5a0d7c0af092e12240bc8001019e001c03181af174e32340b08d530ddd06be0578497091205e42058001019e001c0318055004200541a18383071a16746b4828717562eb45d183a30616100c37787270ba6176c2bb86330b3618a434b8373036206bc34584370aa617e226bc179017a00c426b873109fd16760388077175513fe05283b907060ef40318055174e3b9429180710d22323c63c85b30756087c2de44d7814a0ee4031839b155e15fa253c43506e512460bc80bd019e35e410d85a90b5a17446aa867f06a60d44709434f817a00c40348161017a00c473b409d80e206ac04e8d8b069a39ca04ec1ab00e202dc6c585a90ba235547468117069e02740f043fd8aee0f0c25340af800e124400080cf015e017c073806102720ff426b836706ca2c4467d44d7800e0d9c1b28b110002039c66986d90c2a001c000803106ce09040318c93177a336c38f8071061635e42d48e8d03ea31ca248c4910002039c030805f1dd604e43684491800e02bc1b38365162202941dc84910cf2135a248c0a5077a145400080af000e0d941b380cf00c6148c2488c9f1916328c6bc821b0756130c2d485d10cca1bbc6fb871709fd124600380af06ce15dc34f8663014a0ee41c183bd06ca2c4400080e7015a018c02a86151df63924240859d069a100c1a88c93177a0774248459d8b3a0002057c001015e001c1fd859d81ce018402f85c6815f000400380e700c2017c09c80af06a21b1a057c05f0002039c03081390d622cec0318b4d0482001c2ce8281050a2dc40bc806300be2d3406780ad014a01540fc8b5d043603040508d5d0bda100c59780af077a3b9424285150b021962057c0af015a029402f8489034e0694179815502ae0bbc6ff8b328b3b1ac40bc805f019e0154312860d0182167236ec1f904811896031805f169a086c2cec1f916b90efe21286c68483017c12080070b3a0efc5b3800100c2039c09b86251e21167602f8241148619e436e41dd806e01c406781790d2202e42db85b30baa16742de81dd02291b7605283b90c4b017c0308241164a001c00080e7026e18943638b670806125c5b44615814a0e6c1dc83e787ce15fa120c241017a02fc6298241017a02dc0038365014a148c1dd8b990736316a120c001006201a412085a90ba216ac0008031000e0d9c073806300c2017c02a81370d621b7462f8c1f19061b643448179019e33041d1830b0c2a166a36ec05f0002039c03081370dbe16ac2da800700620d9c0528df307721b241c1839b0e3a1b742358eeb1a1e1a6238ecc050d222e2236ec05f0002039c03081370d6216a42e88007019e1b7463086ef830e100c08b46dd8002033c2d485d10b5600c4003806300aa19fc3448179069a100c1a8859b190a18560ee85bc848316a42e8800706ca0d9c00080611966306c06782410c2a316c201867e8483001c1b285b10b420294032805f077a3b9428a8523196e325410f82408db3008400a86d7871a33dc366ce4906851b160c381148d87086c05f871c85070cac2078cce800f) (ReplayFast.packedGroup 6 0x191258cc5571a6a06ca588c3270365286e00d802b0685283e20d841d0f3123962ab855311c9272647d841911b9238e47189869157154c45546018c02218444d841910f118064e48601083e214a4e4c859083a21c2471c41f12cd1b6e471841d11b11a2e4e4868b0db62c62503c9c90d162c443d749c993922c6c50d49c9940e283c20b89c89637104420e89d2943727ac2078a1a9633282420989cc962f36142368e52962b1d2c209875096272c4c449846d11112c4e238846f10f92c4620a841f0f2d2c3e03d807902e12c362ba85570aaa230a585c3a11613031c1de4b0781da352c0d24b0588da394c6714b0388e63c5a57fc4fb0a2d10fe0a0843e8c97101c325865495fb0b5c6c04afb88ae0f1c1f68e4906263b2257cc0c11e1d2bde6878d28950b2f0c3374a1987822862540c32d1c8928e6164899e8b0b11c42c249db8a7616524cdc49f0aa633c24a8c25b0ac2167a488c5650b2121162a98572907f012c04a483583ca1352415c0c701291fde16487f6904b0cb46844817858e1f123f0c7bb083e1e6a3ebce2f091d16ee3eb85ba8fbb154470b47d785920b14484471380021c4a380c0010e011b4e16286d28fa300a400e810e8f970b0c41747c788361c9c2bb47c3858620d2365c83105862112364c6c9058a1b2a3e0c2c90e8b0b144884743858a254239dc2c913351cc620d85710d2e1c9c3348529096e070435c472d849e0852395c47310fd1c9e23386970c82388a392c2c70f951c8e323866e8e4315a426a471f8fa20b2c424471d89f634b2372c18b01ba0532296c52d07b51ad637286b48dbf1a5c2bb46b18dbe1ac2374c55909f61612372c2cd05921fe236fc2cd05921ff236ec0e90e891b6e20a841f13891b6672286968da70b2448d46d1827204f2367c25104291b2e164890c8d9320ac161883e8d8f124c68685768d4f1a9c2ba46bf8656342a35cc24b04291ade32385551c591ad63e982cb10951ac63eb82cb109d161e27d85868c4b0b3440b45db8c4a176a34cc837058e1f4a348c5650b291a2e20c841b081a276a344c2c50e6919fe12682148cf7199416682c50fc919964188659858e1f3231ac635058a0b343f046358f8e0b1c415462585920b3416287dc8bb7176c30ac2cb05861f02306c0010dc9180620c841b10c1176e3e182c7104916ee41d82c3104d16762308ec68b331574699450781723712250c1930251027605c809c87cb15641f2449180e23b4221bc05b1d0d10c605e81a4880b086430044018192010a02fc07900bd0f9e0688400810f00e404343e188b23aba1dfc0cb1b3d0dde01b8e0886a30e9c1bb434d806e1a4218bc45f1d3d0c3e06e8edc861b0b5c69242b380b21a22143c0b70cf502660c780988483063c6fd420b846e02ca0eec2c9058a1bd20dbc24b060106d628e823d060506c6211857a835f0b747694139824e373409f411b832a163c24140e5858a0b0c3a440c38e761ce420e8742814b11741f74055805e015204cc0e51d9d017e02f80c31b5d01960978d3c80c7030c7004061899a0d8202ac0b71cee01a2010c4ad06f613c200ac4610afd0026023806e800f154c24f8ec30ae50006052806300c200040038241002a0084004836700620d9460a8c27086e2e3405b805507723b941c18c31098607d460680870b763b6202ac021002a001c000806100120d9c1b28c2700be10dc5c680e70272302c0b08e050d7d0026030805f146e2cb41b18b2707ce0024374402180c2017c00a80070042015459180a507720d940d780610732301a02ac021002a09040038001013200c41b28065061a06c42bf838300ca0184031805508b23c1c1cc838f18222e2c6008c2503f201c41d1811b182d06c6186839d035f0d94032857e8133008405283b900020054030805f01322be401b800707061a442d98631035e0e641c78b2716560c1c1d18374835f017c0308a370afd02be233817281330054010805f00c228dc05281b080430054003802106ca37cc032c0610dbe29fa010c06100be005451b8df2803f118c1f94015813202bc7888099015e090400a85790da1005604c8015015e102c003800101ce0194031856f0d8e3bbc2178403080a11741f985710a7614fc34e869509aa168c67584f90b0a1b4c28385170d9d005604c80af0816090419185790da22f3c05782410af202642188015017a000401880af048215e404c86d10d620c8c20580cf000e015400f83bf1dde0d3420285710d2e19a403484db0b521b2c2cc84a10969007e05782410af202642174015804200540db83e1015e09042bc80990646102c00f81b506dd007e0578001000e0904031843703f206bc1df8497061e100c1c18c5118b22e8405f801e835f090405780990af2102c0d78d0d0d3106de04c8eef000d06ce1e183d8835f102c24986c8813b00dc1434099815e027404c409f810a055438c409d8566124204cc09d015e00040678007014a018c02f80550dba0d440d9859d02f206dc1dc8383072202645a38b571606086c06081610d7216d40d74099814a0ee41c8838302f2033c02f8055060e00f477581dd013e02641d581af0b6a1a447728b0a83bb02941dc839100be0774519820a83bb02941dc838302f2018c02f805502c202e40ee83171686087c7728b4e836f0d442ce80cf0912125c212860d060e00f42ed81b70a92)))) (q (q (ReplayFast.packedGroup 6 0x22ea483c8bd16fa1e4245ecb950ed11ec645e89068dbb1b743d840e581ca1dac164874699831de41628756989b02dc6c345e380a2044208bc17f1a02178c2f681171bca05125d1c04d1899003e0078354972b2e8c3b146dd8dba1d7a4ccc0c7073a0ee24a0c2d7172923ae475894105a2263a4a4c94911e60b444cc4cbf85960b0c3ef414381a616dc2d985b90baa17742f68d571b1e050a220c42908fd0e4e1c984411da92c3e0828465161d32de1e0841107b532be03c807d1d213296231833b05312e6e055807f00f62e6a651c1590349328624b83bc993f072c4e44c0b80520f347068c0b0895326603e807f1b81031610980c5012932560e5820e9927152429985310a8e13ac647c1eb09a932362a4854703ca13aa645c4d509d5193e30f864e857f0afc21e4c799b362f72639c391018e0eea638cd470969319e114821b158d31960d58c6384360782630c5b50699316e1cd8340947328e444a4c598736382a62bc49f12a131560f381fe98a7314c56d8acb06ce07f45234c5386c60da456681fd149131462a3854b0d15313e0748818989b15242a58d4e989312a427942fd856e0bf2623c54b1bd131167228e268037006c6dd4c43817e362a620c50b035d30fe231833b07d930de28589108d370bdc10e869a986b24446ea8d1a986715542368d10960f033c0bc8b0698631154230814c984b01441f64c1b9a120f0468c4b8f984a306c5c746098be617d42f786091b2d30be23283f298570a7c6f14c2989f615646894c278a02381a612c161171d078e11381e2984726bc48b82d911910fee1fd8bc297332eac2ca4b8f9732055c5c74c1b82ba30d2305c5ed0c15305e0698116982b034c0a2414f831a053a609c02f00d530462ab855511a9303605383ba84d300641344c0b831e052a604c193024d301e2ef85e884d300a41a2402b805600a41348314980b1d543a884710ebd300e407880708de2012091c0dd02451a360938125014e004600c806e8017002c008868c98030eb4246428b80b2016c1454bff9a7a07fa5fec37d1c192fee22a847708992fe611e851c97ef03fc13f46b78d6e3422355c4150d552fd65c8802d01de09ea5f9c475028a177c32b466b8a2e19ac25a4bf1859e2fae2c38beb0d592fbe27d824310892fb61d98d7e8ceb19d43564beb89f62ef25f4c37f089512e621c8c3887bb19a432084b904de0f725f2c03101a2055c05e8145174e01aa5efc3a91db52f761d1830b06a92f6e06881770289172e01885ca97b3032424b83b897af031c1c88095003a0e025eac50309e52f462138cfc8c5719043154bcf99060a146564bcd86e213c2306c4651c39169630680011df9101e1e08406881310242d2451b8b46146a5e5c40319092f1e5a284c316c52f160498b7696671194599405f832a017a30ac2c90c29021e05d808686ef02e41bb414988b60522153c567054e2eba5e1c17913d5091e128824701652f060288d0702152efe2a5842f15a12ef62d185168a2315a428885929777032c1814bb989f2145a5d8c565175f10a42bd4bad85fe2eae17082df01651b3e04486ce975301ec707429980f201fc1d0411d823a0a625d3c5df0b552e8e1698760934b180416488e28db71b6c4d24ba1878e0f2c69d4b9f82e605bc06b8e7c821f014408749b384ce34ea483c90713652e7643881b3111526164c28411083a25a25a7c33907920fca502c07f169d05260a48a04973712142274b97814e0ee2091c18b024504860c580dd02412e4e0c68d3a969f0c4c0164a199432249c20e893a9433106c5c949eb819e045a4b1c2530429233619389ea863f0c7c1c046db8db6107c466490792c60b4448348d9969e286450648cd91a6236420d88dc84cb15b41328544917b22f44664b9585a622ba250c4a1026d2e4e20f892081e303c40164b9184c2098c016426584ca2e4209ec19302792e46133802c971b1e5420d8798919b246c16c88cc97173ab413e8261005928561ec81b3078228525c4c3c508e634aa5c3c465046600b407983ee939303e413f48b585a60b5c45a49a5939223a2471c8e312ea263420c89a491c7238c20e841b12d92e1620e892297031d4c239875096ff32b464c82f718bd2df61688780921b243416c88c0917b0b5c16988bc96f7116c0a3845081b711846dc40d981b2036c2a24b7988ca05ca5bbc46707412dd622d844a96e702cc044859c940b0f3c22648ab8ae60bac45547af88160a923cec79d0f5d1e9620e87a4930b259c20b89848f6f1edc20e841113a11ede5028417138d1e763ce840f0f6d285e1e183c1142d2d761548e2896b72d2413c4b53865a2d4a5acc42f09352d5e6a38e6496a70cac4e14b51865a0cac4dc4b4f87860f145044b4d876202ca124c2490605287650e841713d92d2e19a83f28fbb13e42c846a78aa21a9a355cd810fba1aaa204c4090d292d260e381d1005910ee235837108752d1e15a8e288ca319443884b438c6216ca586c69716192d0619480068a5f158c12d852e811f023c057467784b6158c33b4b3f883238c259dc62f0cdd2ce62068824966f119c6dc4b3381f6109c1f74b2f9d6a38e2596c02b07a12cae236848e9653379c1b04b2789f211ac48840e181c20492591c5690b252c86729843a963f35243104681864e106469181b28ce319c43404b1d864e342a58dc3870c7a) (q (ReplayFast.packedGroup 6 0x15862b08c708f5f0cb4492892b0f5e3c0412c866f0c8e06cc2058e0d1aa616ea390cb5303ca24a416182c5058e25bc42d8809055a072c35c81691d49079627584a90a1608fc682872103da07940f58b5096a736e45a947af878624a4495832d093e3c04638866f0ac2191c45787af03652d4e5a984eb09523414285872103ca07b42b4807f0b4a164c5d6873e9c3b24a449788af124e155c6224b518ad23afc2c983030e7d271e4e389e313c22d443cb89d09c2f0b1471588529c271534707c2c510b538362b28d1c975b00045dd8bac9c1724ac3cb89229c070b0c4b34be9858625ba5a9cdb90afe14cc278850b09d5053e22c837d029e113a4f8c9cd16a627c21e6c001079a2fa40164e0188aa11dc29f8539089613b46fd4dff833e1e626d5c0011b5537ee23b859096b700045ad4df9865a259a6fbce4f0ed937c623b849a9bd3248c20889208bf300d405e8f048b4b142c75f4335866a17e2078c001020203c2000c5a5049600026f3c1d9042916962d2800105520c0a6f2c46b1cbd378e24685170fbb11ac3ee4c33882a30ca052c0a504f91afe195849f0d7d02962a180a4820b04146174dcd88aa15fa5e7c4571c851c0604982148def1bdc32246b788221ada37bc49f1d29199e5e78c1e87cb127c1a984b50cce0f92000c70100020b0c37b4ce9878e33a26e2c1f1026d265e07f8996962707a4645499785563a921f1c46507e903662a580d907c6328a4c6c1951d7e0ba2395cb130e56222a4c2c985132e103c4c648f38aaa23ca6e0c45d07e936fe16c8918879b0f3c1e64dbb88c205b21e6c3cd005936de2c984869b5f128c6cd47d5858e0b143ea4ba793ca2e9c17f44af895e081c2794d9f892e0eda105c07d0415353605f8057043e0eac6a6472b8e5622723a0c46f08da277226acdb109a903ae3a080e90eb5038e06780eb1aad02b66fc80e3015a11646058b9085ff00c405e8068853b0b7414e82fe9693150c1e483cb1692387a685c40f1a1618ac1b54d9b839e12f26cbc49f1d6d363e1be8e069b170b8c2884d87987e14fc71d4d6588260f142368d649b03127c6b7c32b179135860438d611add182e4a08930847f142c703420d80f208320e6c029003a04420e2c1c5039a00b20d3c0c1047e182c0d34227912a1f3c0cf88468447089c1118c74972b018c0ff42d385a61a9a5becb7d17291fa648a82cb0fcd1a6634c82c5059a1fa20c8c0df03212e365c6845081c7038c0a84d2b85b23602693c881058a250a448c2c5112123ce2ab855111e50bd635382f50fad327e2378af6982f05dc60b42db83120b6a5f2c17717c916162ad858498170de46054c5987463c224ccc0cb1be1010e0998042892b12544cc4b4b88c62d2a609c2af193d2f7e05b8c1297b70fdc5ef49e582ae2f6a3cec4571c41054e0c581528d53031c62c4673819e1aa21f9c6730f390c46188831b07e5277e4e889e508e2277a692c4491a49328e0278d26982f02e4651417f82fe305a16dc22b05b5337e0c68e74810702ec73680828f2f127c2088796988b0cb420d8c448d8f0be436346d98db215da5decb3b19bd2ce632284f917791c8e24f8b390e4634aa6bfc4711de51c7616c871c8f2f1e5c6844d7d890a33b605383bc998b0aec5d846bf8f2e1afa306c4250c19224e449834496230ad472d47a5883a2c423cbc72309691c5623b89108ceb01c402b80b7198918260d580bb0072182223ec0b308fa2e6227bc49f0dd219d41f2423789ee13c411b85128e2713ec33546738ce6105c3d246738f2a10443cb45f988c60fb2160cc75058231ea247c2790a7a15ea241c6530cba058c24742ed84ba17e2150c67307c9046e08d848305da163c0ca823b05e20a845dd411b8b1e046c16784f90e25046e08d8db885db08ec0ca82ec8e2700043898ced0e2935e60bc81a48237116c230811a8907163c0ca8dd300f605bc747845b09052e360a58151031e112a3d5c3a717191cfe11c8dd68c9f1cfc3d580e90eb1108628181ae86ab0ea424583f706aa193c2104d6b9ad616526b9c2d105b225da23ac3a5091611d22e5c0d10b9535a61d28e7e9ac7015c10d8d4c9ab30aac7144d5385623962252c4a503b212f2415c0491055354602480949a9707645c5cb8b1c9609f2461c8b51185351e01d80b902b239ec0a244018266100269cc2af139134d623f81951a7114ae334860f0a5612da396c1cd0e5934ce28185928a0b14140594d2b865a12d2615c1cb1855224e014801d02111d0e3a188929a4b063c240466b893e19aa691c0cb07792e2e19c833f07d62e2a2f8c0330be134861a2804d02e5343627283b6920f104441248bd8a6215fa0ebc1d7020e09f22ebc0c11a190ace45e890705ae0b643b541e3850a0acc2eb81e29a3301345024445888a15fa689c4cd06bd343e1c683ba9a1b087c2e04cf19a5e0bea66dc4a309790c76266835d00c213ac18e84bc99ab0c440304cd38776117c1de4cd182fa3a22313c2f7034d002e313800b06b1333e1188d989987125c2404c23817a01aa100c22504012e3e22e83f2832306440944b8d86120dd2265c17b043a16f2029c31500a5131e26584c6941f02240b947a7971a283c20f87a69707093c64a4961971e2e0a481cc2312c20b444814b95920226ac168895c96fb2df446382d912292df616b82d3117122ee61182d705a6) (ReplayFast.packedGroup 6 0x4059402d800200b2119c00104650ab6074874a84930cb43c9415b88ee38d2094c12909d2056c12484591c560ab42418249084204a2124c2ad02b61f1437c812902b60ae40008ddf172e0ee4063824903ea258a15cc0011bbe11dc6d383b517550aae16182c70fd906be28184771bf638046d3853b0ad62f547348bfa8253056c09484591b7206ba0dac49f0abe2d5a094c129096e0aac0d782ad056e33f416282c710a62004609842c825312dc15581af055a04a423581b5056e33f420582b90e122eb215cc32d0572276441286450cda3c0427089f285732a0432e832d08d61cc416e86450cda3c0427089e8836b27bc4f389d50a36103415c848d0cc2168c0da41298a4a0aac0d7869105c23ae448884b70aca0ab40ad85291c9e0ae4205843b138204a416387fe825326dc1e084f9029204a4181823d0a321a0c32082c507b621440738dc5139110ee21d89d90e62274a21dc32d104a1914336843b1e021cc461b89e88a5310b47064525855606bc25b82ad1cba146e216896b19f912de15581af0aca056c23b859505c23a6438a82b70002333c181443b9e021f1a16ec825091a274a155c1af055a056c2a382c3058e3bc43f641af855a0aac0d7859c853b0b0c4ba41af85560ab40ad81af058a3bfc42f41af85561494156815b1016201421d846b0d160b1429484b705ba06bc27c851b0aaa0a7442a44b79822344221dc68b1d720b1421d84b70aae3bfc40d44b7858a14a42b88eff096e120a294ceff10b112de04986970e4e19a429484b70382348c10a480b8002056c15584771d3220141d88b990a7638d2402c15b05563bfc2dd42ab855a056c15587c5858e200422d8e1685570edc292815b0f5e102c15589c113ee251c40b89f68f5f11546f842ab82b611543d78525055a0b1416382ab1c562182155c4770556102c2088e5f10050aae23b8eb90dbe23443ff85571cbe15c434e85a3036a10bc15588508f5f0ab470186f98a4a0ab437c82c312ca25d447184b512d91be60ad84551c5616ea292c15b055a0b1c404845b0f5d0ab615684e90a490ab629289211252056c49686f9055a247c22c8db88f2f3bfc48f42ad8aca0ab44938731081637da398c32d1c8a1974341848d164e145a156c32d08aa37c4491840b1a1219143368f0105591be6292854712121f14292815b076e149e22a8db88a4b056c37c85251dfe209c21082cd0fbd14960ad89290df224bc490891f0a4a2484196892f08ee3b047054525924e286425ac32d188a14942938a8509691be6497892902b624b440588050df222bc16e8eb9035e11dc27c8a191246155428dc5710d3a146c18046f988b2248437c85570f2e209c166857f0fbe024c4698731124d234e000853108ee0ec45cc479792421e5c1e08922900b202c490815b123e201475c8477076d205e5408e26901716ec0ad8eff1242056c48f8c2b100b24a4196892f1c3a11dc00385a512551f5e0af87de8e232d1c50346e7968e1db2328c2c71019190e1628860887f0dc46134421800233cc1278e9d1d5614c42818d33040a2fb42c8417181262f140b88371087d0796164885a82b707940ad86e6863f00045a642ad89c224aa0adc31f0842151c0f28cf302b60ab4241c2c5102d0ab6210831f055a396a0adc54719e61f7c0ad815f859a209a0adc54719de249c4928cf30fbe0ab467e840b124611b40af8e970c8618fc0ad865082bf057c24187108f8f30dc4f947c599e632fa210c1e508421b9e490843b858a0b1c4298f1f1001108618f81e508421f5c21d859d858a0b1c4308f1f101910ee0f2831f08421f5c16282c70876215c78f880488770b1c16281e5078610ec37387c5012633cc298859d0f8e21622cec0010b3910ee14e854d07860b1c78f8cef0fb2201c2ab841b0ae21a5c32982ed093e202c11f843b0b491f5e4978001124a0f0c37c8797104e0b343ef809319e61f1c29889270b3b1674053847b17311e5e14e88af0aae153478f8cef0fbe28644938d370ae2039c0b186970eda1f5c3348e3d08d607042d28e65125510860f28929058a0b1c42d8f1f10110c7e0f28421063d15860498212863f0c7c0f2442185860b1c2dd8f1f0fd90c7e48485bb1e3e32fa0f2c31f09d2079218fc1e5063e26e448f89b50ac2259426f89c3137e154c4de849f0786108446882ed0d2e26dc2088d308ac30b0c48f431f83ca0c7c4b884df13a2271c4e88561138a108446989cd1396127c47282ed0d2e34c434583f30002377c12a82b5076a2eac17d456188420cb41e1879713ea237424f825d0ac11e5e210850307860cb43cb88db04ba155c638849d09e20dc44eb8b1b120d1e5e196849f0aa61e5c638825d11a927461628b5d10b525c618f8e0303ca137c4e8832d13c225d44b8879712d12786161831e93a32fa418fc1e512522484492892f065a0c7c49084211bd22c64457431f92420cb449289211bd206cc2dd86470a9a1a7c6988ce7125622bc2b484a9184e097c18f8544938b0f144e2496b855a383a3d7ce130afd1c860138b2c8dbf2a0436f42598822248a0f2c1e509c2079412c891f05862d444b2425983ca096449082c316a2259a12cc1e50e421ebc196825913c23c04161866f12d6191c706840b1a12274212cc1e50e421ebc16183c3065a09645a8c2b71cb509664b885bb093e354c6158259117e))) (q (ReplayFast.packedGroup 6 0x37e23f4c2c512151d163a288428f2f1524778433f867e104420e8854884b248420b8938867f21bc20b885281f703ec21241d98f2e3a9c0ec81d783ae39045a7833f0a5118361578ea4884b11840b9808d1c7e18342128ebb07c51f9e236848c8f5b2fe438040eb81d61eb23efc43315a11f6612784a4851306f40ff410585120412252c20f042a06f45ff41d79d5a129425e854103ad1f3e1b0831b07d912d620d84b4852311646054191852206423e1c3c91695182610d8608830302fc6b1411781a6045a0a1c18102851e860c18bf28ce700c4339447582fa11d2265c0c109951e5e75387ec894b3a9c252476d85861d1a39bc77108221dca39ac7350ed60b1c39b473585960b0c39a467f83f21c02045c08b0cfd1d9619583290f411c7e475890d05ae0b0c459471d8e3a277420889ce8e3b105c20e8a0a804f0abc29480268be31fa416185f0804f1be40138b5a8e2f23e420d88e68d6f0cb435b4711942e0f62373c71f059a1fda237c46f13291b7e44082c913251a9e3e188488c1f0b14164891685e310e45d3427b9176240a0e3c841058620b2080c5530c1d03c608081d1038e03c2080c27904fe040429440f181e214a413d42578152029c17882568c1f15542ab88ec8a13074c69c43cb8672098407a40c38366223a027c56f0185012e025804f02e50b8e17185091da508ce11983ec83930f2c0e4452d96ea37f20eac2c7102507260ea81c9005909c62ba86970c82183c29682708ca32644164887c8c170ecc05942ab8ad60b94472429d85560a722f8c2c70fe911461e38457171a035c22845998a960f1c2a242658a9608cc132453f85c602ca07ac10701e912ae242818f08a10d1622e853f095615741a28e548abb30941f7452b832a02ca0a8c0d702a112ce161893e8907120c16482c3106d120e48c82c5109511be164888481eb03d4016415f82be1f3c16287e684cf0b144ae411d84ce0472155c2c905530b0c419429d922a0b14423415f858e0b3441940f9856a10ca06cc29d01870aa406180d9058e1db44cb815e81b303e415480c30fbe1ce44cb84828187036415480f90556030c163852a81871f7c0618d5909050aae23782ab01f2036425982c701b203e415482ab08de12cc295c2cd104e35643b644b38aae04a440088090fbe16642598807180612d43ff8eff090512ce1d788170ffd11be07c81290fb10aae07c871685530aac07ccc4701f1096607d825881f314ac06c80f90e22036407c852b08de12cc1548b470b3204a42ae845b07b91576694869519d638ac3cc8d2b0ab90aa606c80f90a5612cc6a082cf055114ae295859f88c237aa2aec2c510a914ae07c80d908de12cc3738b4707e61664235842f1cbd12ce094893116ba0b14431446f81f2036445782c516ba206a1eec9df08de11cc4e94289961e202a07cc12905a203e41ee8289058625b4355896887bb04a416880f905120aa649386ab12450a262dd81db88c238aa07cc12912620b0c4bb40d981b224bc1ee865081b30f743eb812907ba1f6415580f90aae03644cb84b304ba0b6417586950c220a240ed82a90396092c5ff86b8896703641ee894705550f7662380d884b3236c0498b7881f3036445782c3058a22fc40d89970ec9036606c880d01b204a407c8483058a218c429885b10be206c2a882d907ba205c38e8d2d04b2214442e84f91b1e215a1eec40b0be2180212cc3c30aa2205c3538d3710a211bc07380931c0a216207cc0d9025224a449088af104e24c42ae82cd04b60bac3ef86970d2a03e44928259102e235207cc6530786167c1ee84b306460cb4305852a81b3235c4ba812911ae1f6438b80f90dbe0b1c400880901b2157440b8eff0ffd1b7e49489211bd21b7c3cb48d781f2116c71548d5923e3914191809307c1203e22f8e2a8fb324c4163880e8e2f1f64457460b923e039c0b845f19bca1c5a07cc97101f105c623381708a1b119c19180e702e103e607c82aa81b3036440042d38a1a02ca07cc5f1055e04a41698d3901f20abc230816d02a607dc09b45f182520b4417483f3085e17c465642d185a2182c45f42d38d1610ac17482d30c1632b22f8c4eb03f207b40fe81f5097e32746448b7118de086c0d580bf0be1182e1688d7312110b4e46f88dd117e22bc46b88d508e60b4a168c60b05a2250446f44d589aa381a4bac651125d1f6616387d8928f265c3b647d789061f5a094c129058e0b344a38826825304a44a384830fbd251e4a389718552396a4b5c3c518ad251e09482aa9257065424042b9848a0ae2155ccbf05562422472c47b0b29236e23283ef07ea0f2469047af8f5e397c180847b05be1492469c2c50ed923467078928853b0a74497480d8c8624ba401c0b3018e3812094cc4702510266232860d01f6109424d809902d90ab6156873881b3203420888028003000406c420b8002082a412c0011945202e0008b48838b00040e248058002337a23ec00108f91fb60008d4a894b000425247c780022e2a12bc00104ad141600085048f8b00046af479380023462029c00100a51cc60008cce84cb0004132472780022e6238ac0011869091e00082468e1300045d546f980022fd2330c001140916760008b868a5300045c8452580022dca116c0010459146e0008e74896f000470a443b8002374a16ec0011ba90ae60008d988167) (q (ReplayFast.packedGroup 6 0x13ac2a6857f029e042c0df80fd1856072c04581bd020e09346694197922224ac68d410b832e06fc13a826303a6042c0248215049a1cb41dd41d3829e029467e8423038713a41db41bf829e3a920cbc14f1cb1056e23d82e6829f07e40fa8215029e065c0fc81f5042a053c044829f0102153400a827d0a82056c7158503071e13c20adc14f0a9a00541db40a581ea25c4052415189e613d4256838081eb30ac04080f5095215a4285815103d613520a8c1cb185603d404084df047e31cc10a40f582a203d40e5854d049e377410a41519856072c0a8815b13921f6407a415b82b6093c07a415b82a230ac0e58215051232520a8cc2b010215344b8814f002a072c07a8e2b0a06093c5c18215040a2e5c24a82e70b2d053e4b882af0e6904066eb859081eb15bc2758caf052203d419b833d0a5239640fc8de7073e389207ac1cb05221394657814f00a203d413c826104c6198471b81010a12237a083c1cb172a379a080c97118560a440e5814f01ea09e4130805104c6198471b84f90a8632bc1e5832309ca15bc2a684a504fe08f415c8015140e04042b886970d3a19042d18b7b0a32041a07ac291195e0abc0fc8de7192a081c07a8bc102d238920a7c97105220c8c2728caf0ade1534752860d03b239040fc8a1b1a0e150c6f38c950f26081439a80150112281c05985770d2e1a7432085a316f615bc0ec8a071c6e13e428b81078f4a1c4425940f5867203d2082c3af0d1503c628284f281b300941a3829881570ebc215409188ee056c0a789da810302042728090810302044b88023055e076c39a4081804625c415782b30102008c4b882af0f0e0b0c01182af0eed020601182b112e20abc3c78023056225c4040841f01b1020601182af01020b0c3c082c30d561dca040c97100460abc048824f03960854055808101e226ac4c1891d119e0b1c67387fd0d2e18ec0828007071610fc4d7410592e20c8c1968105131d03c64b88023055e1aac3c240ab81261cd2048c0230122136c0e981f90522326407881d70a9a02aa078c4a31bce393411b40ab87d615fa052c0a505860b1c3fd40a58fd60b2c48d409180460ac4275802303fa02440118dcf0952072c0fc82150e0202246398c0d05a613c2048c091038615346f94091804607b40fa81f9038625c415882af0156029406c82e9056602441a080f10992133426884d4812309f406c82b305d20c5c10a80910a521aa401084cd01e102ae01181ed03ea070c15782b112e209cc0a881e1068a114422e80ab037e041a055c0ab1161041e22e854d116e03d408384c7062613c2124c39b042907862548dcf03c206fe10381be83c322dc19a80f482a30ba406c82b302a203c442d835a8387008c15884eb004607f425f8023056225c415781f903ea07b41db8249140e10cc13582e90566322464e8c6f16e2086c0d5803303c217cc2f781c28493118c71542338f2a09243cd415190b62212083c107046503c60a880f111ad05466648b6d06ce332a09ec13d0da103c61b4836316dd008e01181db004605440788ba908ce028c1dc41518046054416cc4df05b105460a88021076d0c762a1883685b3072c60987d88523074c66d41e7899a13aa0a8c1510046072c4cc870083a302a4289419782d238aa095c12b1291054628f83b68257230c16c88b5121d009e1b687050ae1008e46d81d11cb2150401184e509b63a9c7768027062608da011ce59004613a40cb88db03a205446578027039604ac71585410a860e64413419789c2008a0a8c8db0396008c27483b7025710a424740c5868239642a085431c5611a41bf885c8047008c4078e5904c2072c062824f1706085410284df00c63152062c8db03962fdc7528e5903a232bc01384eb018a20ac10a40c58a8214f42a180c51c0e0c6464740c5868222bc148408b818a083a011cea511b6396413081d1063a008c0a888d51706072c12781d1195e009c0458e5904c23a944b882e9105a00841028c270a0a079c0ff812b08fe065a46ac1cb063a1be604583bc864323944758a10863b072c18e824f1706085426f828980c60a2218ec8db03a232bc01381cb17ee39642a08e2b08d20dfc278854303960d04148c31d064107460e88e848047235414880230df123ae193832b14012396194832b13f1237e3548c0d0e6208523c7c78f05861dfa46dc9710e690f2e1e58e1a88a32bec22847839bfe1e0a46bcb7106ca333246ac29108b22e6c01648bf89a607fa3e3ced5046d075e3e381d6917704ec69e48b99db2078410d8ca6916f150c1e480f504f922ce26781fe9163121c24d482d80fe0dec01346c18d8220b2457c4ef06f60312447c51309e522160288346871f0e3c1dc486f87320d0242ec35f0641216e014801d021509fe6e8827e8d0f1a1c1dd485399da1a1c1de474199a6126a1eec3dd13be1d044f6460983561824631485188e232f241bc541064120b64168cb29067139c094482d96ce0d9465d4827876e0d7c1c783208fbb2cbc3ee8b3e90370c9c40bc3531a15204e4be832d130d202e45988b7117212d445842f588e20bd2404c41b092517de28b8493091a1474600821f02fa17da403c411102d200620a847115ed1fde1e186010a1b3a5c28681b2842701f403c82128fe7210c16687f28feb01f403c824f04211e964c5897313021e944ce47ed8652) (ReplayFast.packedGroup 6 0x15240e786790979041e083851284d3257c16280231151071658886b90fa2071200dc38d19ee343c1db801b068209a47668e50884b02f46da44158f6200ec5be441189760d02204c4710d4a16121fec44907010fbe2dc8376821f0fa4087407580ea37621f5c1fb16d6130c0f58b44879b034421c87a08793152467941d983b20f221e5c2bb17a10f26011885e873f0e7c1e4427b8496073c13d43c9804621521cfc2c512450e3e1558d8b01650e2e43182c512610e2606786c486ff017403b83a30b810dbe10d8702868b2d945b4843916610d0e2a48cee867f0b3440c400f8ba2187c20183a9001e1bba19ec0a907710cd668183bc8643015c02e8b62863b0eb41d58cbc862f030c07242e78f3e1efc1a987b885a3266438a42a198fe0ea464240eb81d61c4c327427b8e02075a106c20d0da620e20a7c353029d09ae0fb84bc84b3360c37441b18ace06c20e4c27b1b0e072461f424f88e208fe2468e610dd1083616182c51099081e1948bbd1b2d076e3ea8839059a1faa0b9c47109ed047e6d88dbd074103ee0ab8d8481ef0a8434240f3840e01fa06cc2e50c15023e046817281070cac1948978802f005c06c4055823e04da027c07d041900ee15880930076119c16c8155049e1c0421082e90a2a147c2bf81f503ee2b5455d8a4314ae2b24115802f010500ee01d840b03b60ac4258804f004600ec19f82c5047d00ee0ed82b109620b9c01d804f81f609ec01186a31c7e023c079859d038a081c2b0403b85ce0ac401181db05b215bc18b803b057a096201dc2e70562024c0ed848905b2119c0aa84b101ee38fc0b780d71b560ec402782d101020cd467d857704d61a7469d862d02ea0c745db8c5f0a0e015401d836e85cf0ac462382b10126008c0ed82d908ce15bc71f816f01ae0b4404082e7057a043c1f08b931be60acc56442e78126055417383211be6295c02a8a4283b7008c0ed833985b2039219bc60f0d4d09665688cf283b70ac425883370816096416c81da866f0ac40aa809319e60cd41738a5700aa0c84521433595a2297c0fe805514990c860998e3e863b07d433f42e7826a38fa16cc023011101fe22d814900fd0b4e233809302de01ec5d641039d2e21f2044c2b1188e0222047c103011d0b462b784b109d50226158808905a2119c7498d1519ea024c71f816f01ae0b64169830085b32e4c78a858f1c690b4e45e85950b26063c39842d185620224049846702de0b44697824b1d550b4615880890126119c12586b905f60ad45cf40f781ee023a135c37d1e2a094c169823684a7119c1be8147089d03d61358ae48113094c04482b1188e0ac41258e1908161e9c1258e8f0f5d0226168808916220b143b740898112311c158408981120b442bb86970d3a168c34a861115020b6434f866305e60ac40aa82e70aae096c14580f5058a24ec37d85f681eb12c416280f485cf12c4162880a85b32c4416282770ee10b461588c470aee1a5c588874d15021d3a12bc69f0cc61a742d186970c760e242fb4253849602241808c0d0d0d022604482b11d2635043848bbb01e307d436740898562311c15887f50ade022412b83b881132d1c12984610602005429980f10d9e02245cf40f188c203c4059819516b10ac601182918522176a157c12912ed03c6058823501e10a7e011815e85331e8c3d483270f3508ce3b2823285232c44144c02304ff0984126427d87de157444983ec84f70f2419a427980ae17e203fc07f079902b603d80ac84eb156c6bf427382ee351a135c36515bd098e162893a84c30b34344424d8e660b1c3a3407f80f601fc227423f884a10445c241d789ca075c1db41db8ade26920ebc1db03ad0816161883c83c3145c1c384f917990766162892c83af01340cf41cb943a105420f89dc82e711940818172809b0134061c24b1a8901360268c470396008c2b78cdb0646078410284e503ae1b6c2bb80c3058a07620ebc8e70e2e0ff447a41cb809a311c66d832303c2155c011856f040a13942b986970c82072c1628a1903b2075a0e5c60101871a5c32081cb02b6030a102c7970099078602681db8a9200520ecc6970c82056c49a81b31265075e4a681b3127d030e061887683ab21c44348859064e2e720adc69d0b461a5c31d815a839721940d98866809b13941db8023033e1ae426d824b09ca072c2a48dcd0946336c0268e4d06860c0471b802b0b1a1f1a0e9c0230d31072e27283b70a92395a0d3c21d05ee069a0dfc12b05a20d4c13d419f8046176a0cbc19f12c9056e1c3851706e213e471b414f864e306a0a5c5550811041e64c810682170b9429f40ef89521352016c0ef01fa00b2083c50f0165040616f851081eb255449b8959096a24fa052c777082a1dca045c2e10295008e01184e112e203d40528c130f1d02062858c490b4a2c8c102815a8047008c78f8c2b0046040415884e712e202042748cfd06be102c6a98caf1bda3bfc752880f04c2098c21680fd105a00b418e83230be2065c27c812919ca145c33586831d6607540454101814a3c7c011408b8cd23acc780893c8047008c0a7808b18560b62045c3b703b6008e0a7808b1856008a07fca0914260d4c4e640c5864227c2045c10b037e03bc07f80fd029e25c461581cb1cb214f41308caf011600b41028101020e139c5d880c48203140c0808d32820f))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc2f5834d1af20e0c0b6415d805a2f4c5e18d0107dd01c61c18371071a0e441178c7d174a16dc2dc85b500e202e42e685d50bda05fc61c8db102b905fe05c802d17a6058413c840b01a2305c13983e707a62c140bf8c0f025e10b20aec15d031e112466142a19786303a0aecc7f00ba00b45e98001190a0a840be81230b7e27ac10b8c0f03161f12069cc7f00022aac06982c1168a2f641dc8c8502ba0c565d282ff802a018a160c0d318fe00b45e98067017a06ec2d485af0bda0a5c0aa8161174a2f5c35484491d5232140078dfd181d0a5e00083b904f3122424b81a502fa32120ddc02d05fe2f4a069c02d17a630e4068815702ee034c5a28031017a09e42f585e90b5a177c035814503763aa213cc0d3168a02f40168bd3187205dc0ab8001034a05b624483b881a730e4016800117b20ee4642849901a62e94020816d012907360168bd302ae034464181cd1b222d14120c04718f908be0168bd307060e44116c34d174901ce00087c5005a2f4c2f08dad00e631dc116822f058101ce0bb80010f8a0904643819718f608d40398c7f063213cc254836080e705dc039805d0756175a120c231047631dc0cb8c7a808f0c4c02386d6839b00b45e980bd0b9631f46de8cf718fe10d41b38be4837305dc0168bd301a2303c0dc8b45017a19cc2e585e118fa05140ddc43519ed06e6016840b0276303c5e980d10b8631f46c885c90ba20fec0d4cdb118fd065e0608d9c82bb12246258071075201740168bd3000205f405c81611b6a069410b85eb0f8a17540c58c0f080627aa069c02d17a600dc244818302ba034a0c8cbdb163e3642091c403005e048c6074169800201f421d8c85005a2f4c6258805018205f461c81570872069460389e4805f0fdc201802f190505660978dc8821f00d4611402d805a0ac207ecc87043e31da016c02d08c20352069c5071895021e5ef80b71bc1010e10b80b2805b312c0008191008606ec0b28169010e00b475481b9015b13741af408782ca31f400083831aa20a5c5d2402d832205a40ac8971010e04b460781bb073e00040218b45017a059463e80ad005a26ec0cb87fe815b04a425884d91e060d7c1838c7e810f1e0c39c402d82ca31f40168307010d00b60ac810f032210b407e800100862d140b28c7d006a02f403585ab0c3216a431881690816039c19883c107b618fc68b802d18fe36c464080d3187202b40d483dd074a129a0d4cc7f155632141af824119fd034e31885d11aae35a42b18406805b043c0c8842d0002010c5a2816518fa00d405e806b0b5218c40ac81bb001e3214220843508b231645cd8c811a4a0de461c802d00e6034c0d4827882b305a4000819100862d1405e816518fa00d40dd810f039a04340968c0f02f20d6c63f8ea9060e01ac1cf85a90b56100c2ee86310c3232141dc8383066612c409484850882063c21a8c39182a31640ac8c81061f0e445d24169832210045a280bd061e05a406a430f82ca31f40c88401168a00d40aa81bb00022e9414b80850b6e16b45ef8ea9037213741dc834916ed0a5e0008383070a2e5c19e87c5190106ee0c8810f085506e600083bc83330dcc1c183b882cb05940c8c10f19061a2c0008ee882cb05941cc80d482cb043c215834109c60eda043cc7f0612021a087c10f02a700041dc410f88c60356555857e808b03540874011800200445e980011872055c0228d3d18d62e940fd8c770d3637d463d411b97ca30e205acd13190d027e61c843502a6303a043cdb1190101860bb817918720c3c607402f825e303a000c0c701922e945a28ddb0002321c0648b451896031c5d280cb18ee02d42d485ab0c6216d408d81391906027c5e98165190a00bc6de8c7d099a01841a4830519020e141d28374805f2d1402b802f00e23aa415083e9099631ec0c88c6b010e36941c1815502b2341c38c8c388323181c2084165968a04e4641802f092e147c30383b682730da41b38c7d19aa31fa08dc001190e031c625813902fa05ec0bb8179190a31ec61c8c0f023637f209cc0c7174a03245a28001190e31342d785ed18960e0c28f83b709120594218409f8b56014e2da8376800303245a280c7174a00bc05a800102723aa4035813918fe0eac04f8c85019631dc10f80c9168a015c0638ba500e2312c05a85a900a616f40bb8c388273027c642800118fa032c63b821f01922d1402b80c7174a00bc6258db119020e9c1c28c2d1872014c6ed409f819631dc10f80c9168a031c5d2802f00e2312c05a83ad02fa356a029c5ab0b6a16a40008c7d019631dc10f80c9168a015c0638ba5005e01c462580b500a6132c2de8c7b02f2303c06e809f070a3204051c44902a5014e05380a901460eac1d38c7f19023b2c224831f1a0500060658c77043e03245a28057018e2e940178071189602d45558dbd18fe0eac2218c8306ce308c2d485ab0b62132c2de85b50b4231ec0be817702f2321461c8c0f000231ac0cc8da480030324000813f0245000606e80c9014e028c09c8191052e014c18a81bb037200042238720888736f463f83ab019631dc10f80c9168a031c5d2802f00e202d46ad8c4b014e05f40bb8179190a30e46078cc30246110c0968a0f1bf9083e2b289111bae164a079c1cf03ad023610a820f011a03ca156c2ad0f29113e251844e88a3146c1058db6889f) (q (ReplayFast.packedGroup 6 0x64c45d4071990a0014643805f18f605ec01b8c8100ee00b45e980010b7e17142da85a100a62e9403c807102ae30e40c780b30462027e6d18c7680e305ec01b8c8100ee16f42f38db5032e12244cc8c7680a700b41bb8bd2801b015c0384005801a2e940168bd30172001463e805f18f608ac0bd8037190201dc6de8c7f00ba014c2df40719a7e308a006c00518fa32140008aab073633ec1dc400580be31ec115817b0012320c01b8c8100ee00b45e9832307ae01845a2800d00b2001402e8c0f18fe02145d28071013e0e0c03183e30e15027e01b8c81061200b45e9803d0662185c30e86310b9e0dcc076843502aa055c3728c3880e30c8c0384085870a0fe2006c037190201dc0048c8300be31ec0bd822b00c22d14191802d17a600341b18c7f00e22e9405c838500eb31842df407198f600246418c85005a12540fd83f518ee0bec1af82f709c22612006c037190201dc0048c8300be31ec0bd822b00c22d1400680c1008d003601b8c8100ee05ec1158061168a0c240168bd307ae00f42e085bf1c22173430d8d750bce0cc41c18385174a018c0aa81971b2231dc0068209040231d2030c05706d202f469f810e80bf00246418c85006e32040168bd30002065428d8c7500c231f401e83d70612017c5a2805706d202f408785a90b5616b4318861906620e145d280790876321c03a835102ee05e404f405f805a2f4c0048c8300c231f41eb8c85006e32040008071190e017c21d8ba500f60e141fc80d1187101c60168bd300c231f401e8c85032a000428d8c75006e3204112807105ba01ec03c8c3902d625845d286b3070a30b2038c037190231d463e802d17a600045558c7703ee31ac0d68e6f080a180c5d286390f560e0c17f83b880c332140308b45032a000428d8c7503ee07ec6358c77018206b40168bd3000217fc20285151b522e92030c009190601841b382c080c302f40168bd30062321461185ab0b6a01847048ba480c316ac6a485a90bfa00b45e98031032a000428d8c7500f21aa421d852b02aa321c10b82010406003435040098012321401b8c8100e231fc1d1805d00ee00b45e980011556125c1dc83bd0706021475480610a46147c63b8c870182087c2df85b5069a021e6ee8ba4810b321424b8164801332140168bd30002021c0048b45006202f403585ab0b6a125c1dc8383073608b2004c001010e00240978c0f006e32040388c7f074600b45e9849707720e0c1cd8ba5017205840568085028205ac36a4087806e32040388c7f06160e8c63e80b706ae125c04380bd018231dc4cc83ea810f00dc640807118fe0e8c1858c7d092e021c2f485d30b5600b45e9803d00ba01dc000806b168a01842df821701a6303c067811501aa01e4059852b031e31ec61c82d51af50356000802d17a631f401e8037190201c463f83a30616125c04385ab00d62d1402e807700c216fc10b80d3181e0ee41c18ba50742058405684670daa0212069c193025e359a05bc037190201c463f830b0746188424b80878c3218cc0168bd3007a00dc640800107720e0c1b98333086a12c4094847e80e30004016807080e712ac23f4071892e0ee41de835b06be09cc22c83110083137421540379b6201cc5d28c4b005a2f4c0b0804118fa00f401b80d3070601c45a28ea9010d028e02c80570d7a303c0978b4480e7028c03940118022303a039cc4b006e000455581a901a501a65a2804783f631da020c0371b6205fa01bc02d006e2e940348041016e011c63e83950285011e06a8155016e0c640238c3900e632140c1802d17a6034401b8ba5190636442e485dd028a10d439440d5806e2e9403480410002035205bc037174a01a40208001016e03561c88094816f01cc6428c8318fe01a40168bd3008e30e4068815503220902034c073190a0dc45a28069017a312a039c073006e0c3a051c39701a901ce0168bd3014631f40238c39006e2e946418073003a01041c08b45086a0da45f28c4a80e7028c63e8037174a000404a8155189600b45e98c83008e30e40688d910b9a01cc0c981b881472aac1c9857e808f2aac2228037174a011c6428391190600b45e98ed71a0a0e0463e8c7f060a312c1eb836306a9011e1c88449031e0ff40148d3a806f320c0168bd3006e312c05c8161008e321405b8c39089233dc63e83d70146303c58384891a4902de6258047190a00b45e98161190606e40c980730b9a0732039c5eb00e5011e1b880b7005a2f4c01b8c8300022aac05c817d02c2122c6e381a50706011c2f58c7d0c462f6c0d48c7e816f2d1405b8068835334146e683b880d301a4640411b805a2f4c0c5811b189501a6641802d17a62d1401880690b52187c13c8c7d17b606a213cc2790002343a189cc7900d509e65a2827918d61454291851f18ee321c05f821f1b1a310a13cc001155612ec13c857e858336f463f427987320ee422e834082870c4c3668d04810b01640168bd3006e00040428c2d0286085c2958c7a84e70d7c69a8480845f09e4625417f871a034c625416d815e1b92056c02d17a6058401b8c0f019e05e40ae816d0b9a03b41e9817f07060d3404e85b3091210343188c8308562c5c62c8c7f015a36ca0bfcc0f02ba05e40168bd302fe31f41c2809d0912054a0bfcc0f005a170c6de813b18fe2f645e5416d805a2f4c0b080b90002) (ReplayFast.packedGroup 6 0xdc0798030806f1a641e48031914200c4061848280630224241402f8092035c0b38108805b0b8c06c8ed2804b113c3ab401f89c21d6200cc76d0e91004e15a82d308ce024c0b782b5049633c4755401187861432007cbc716d50036011826310e100260908c0901c21132002c4771bf608ec2ca400198960034007803118fa00140be8037190200b45e98013001200045d280b9070a0d3401285b70b6616d423685d519a200bc5e1805718fe303c5a2818b02b10006009800d001e00c4002817d006e32040168bd3000231fc00c837f0022175400f8ea88023003c0168bd3006231f401e800502fa00dc640801906fe188c2d68010801300240078037190200c463e8309005a2f4c01e8005074a05f40218ba5000231fc00c837f005e188c2d6863306e60c9c008c06b17ba00445a2400180022aac020404386120e141a68b4306e501061ad801d1bba0ee400a8094805f003c01b8c81000a0e940be807700ba00642df4013801200dc640803118fa0c24002802d17a630e421c89e50bca18e46b48383070a0c9c5d28be5168a018c6dd8152801300b45e9803118fa00f400280371902002461c80d102ae10e400980ec801300345558df3001100961c2809c8013000400483bc803f019409182a0803302f40608068801300c463e8037190200b45e98aab0012062c5cb8c0f019e0214043400980f60034007802d17a600c463e803d006e320400283a502fa01dc0128009003e00bc00c8b4500ae17042d6806b1d5201041af401980322e9428a800d001e00dc6408005074a05f403b806300ca182c607824500b2181463b402f8182066c0ce8c7704aa261a00fc02500620024408801f0182068463b82550fdd007e018800d0146003c01b8c8118fa0c240168bd3007a00141d2817d00ee00042e085bf0b9a18cc07680cd029a10d40cc4019801a003c0188c7d006e320400283a502fa01dc0168bd3017205841c280a300e9002663e8037190200b45e98001179e33a40a6801f0032033404a8008804b00c40168025174230ba012c00d00020ee459b842a801b003c01b8c81006231f400283a502fa01dc0168bd300022aac6418061168a009461c807b005e10d4006818b0166010c19e8ddd02d9010e641803118fa00dc640802d17a600140128c3900ee0e940be800f00c22d14006818b01ba2aac618857e805f320c0168bd3006e3204002803118fa009461c8077074a05f40078061168a0c240008aab001a010c23a86570c6600ba021c18b08d600dc55583f71cd631fc1ad835f063639c429689b2805f0dcc1c18385062a0ee2012c0d102ae10e46c8801387fe2792007c03118fa00142358037190200b45e98001042e004c0078b45002231fc1ad835f004a0c6c059802f190600341f884e107ae062c61c845308721edc506402f801e2d140098001002231fc1ad8217004a02cc555802f1872063463d821d045631dc6438df3133100be0078b45000a004c000801118fe0d6c00e806f025e303c04b8037190200c463e8309005a2f4c0ab8439022e279431b85dd1ad2179c1c18296802300140168123080600bc008400f80ce00c401b800f1d520d7c2668e06801f00c4033805f012e085c0168bd318fa00f4002800100d616bc2f6800f18fe0d6c012831b0166011c09b8043045e2e3c0aa80230559010e1dc87c30859003e0168bd3007a025c03585a9042e00dc64083a500021c3c00784bf181e014c63b80470086148428981070251010e64384fd00860762023c0371902062c25c811a8027025c0168bd3006231f401e80371902004c6078047168a01c463f8ea9062501c610b800106b60d7c0128d6d18f613341158c8680bf2d1463e8005005a2f4c641813f09160f5c1b487991b821e52023c013181e011c029c001043a086410f8c7b18ea321c03e8dca8027026c01b8c81006231f4184802d17a600f4002817d00ee033c5e1801300a62d140ae8ba500e231dc021805e80e307c463581ad041231d202fc0371902000410e8219043e31ec63a8c8702d212241de40539a0216bc0dd40438a46147c07e40318062303c0168bd3000a010c5e185d50bd6014c02f80971af21224000815d174a0e6c1dc405f800a00c46078043005a2f4c067803719020e940be80771aba171c05e80688087100c160403180be2d140388c39031601ec05e802d17a600c401b8c81000a0e940be80770002010c6ad4071968a00b45e9803719020bc4002405f80a600dc6408005074a00b45e985c3025e320c245805f00e20f3461c407180f60b0400285c3025e320c2458053006e32041d2817d00ee000402e81fb18ee03040d38db518f6087c6e58c8680bf0fdc1604053805a2f4c0aa81610d522e92002c037190200141d18c7f074e02d2006c02d17a6320c1eb80371902303c09d80cf1a7a00260428ba4800b001464380091906003409c8b4500f2017c63d817b190a00dc6408077005a00040298c7d0b8604ec0c98dbd041631fc111805d0b8a16840fd809e80a700146438009190600341b18d1318fd003602f8c7b02f600dc6408077005a2f4c0388b45006202f4611800d0b56087411185b518ee014c1048ba480e30014643805f18f601e40568071043a011a056c00900ba31fc641802d17a636f41ad8c7d07e20f5c3854079990a002401680b901822e9463b80790e62))) (q (ReplayFast.packedGroup 6 0x774371809785861b82046c6f5058a008c371408396a2008c37882c50dfd01c61588c47000f023401d82d90ade238c04b808312f223044b387ed0aae001c2ba89890d2e1a7431d8071070e10fc4c5408380760b6425a896501061b6204bc2d90ade238c01d88130db2003204ac90f058a008c420408d80460b0c164803b004220a416c84b50d9101fe01186c8809712bc22d808d009601fa049c54b0d161f7a048c88110e6206c435408f85b2057a045cc9719560bdc62e408994da15fa043cc090935010607080410a89021605483bc80fb0064012c2c500490136026802080ef0b24010402580ee00243bd802509d21df2012c07d00be00943c08085004a30a43c0408588e21dca03ec0850012151c4b8801504fd0096012805f001201f406d827e80fb009402f800912e2036c39a407b81f62caa012c289001213a43be80090aca151c6798ef1188e1dbc3ba8771004a0f0c3408327083211ac1ec8b390b2101de27080098012030c043877d00f61e0404484fb0ef612a427c80770ef201f434b86410ee61dfc3b5808f0ee2241c3b78f150eea11cc045408f8ee601ec3c080910eea11cc0474091810e1df403d8781011213ec3bd80090ada12a42cc825f01c9023e3bf807b0f020024043877d011213ec3bd84a909f21dcc1e2856d004a105c35d834b1069022e3b983c500120a0403b877900fa1a5c32986410efe1dc439b82cb03663a5c0a5843d05920cbc07140098efe01dc3bc807d0d2a33ac3b9807b0f021d8401d82d90ede1dac15982e90d6e2bf4186877100be11ac239845d0eea00243ce808b00460af2045cc19080636c46554089810e1df4121807c810f139404487790186021a044c7730efe01ec3c085510ed6022402f80a505e902263bc80e50ee61dfc715880f08ba1dbc35b8770810f01f434a8ceb0ee601ec3c0877f0ec20ac401d82d90ede1dac35b8afd0ee2167c02f40858046039203ec07b0f020bac3bf407b8efe008c03b877901ca01e676282d880ef1dfc011801901ca09ec130402591a60092020c0df008101d665281c880df00c4456406b835622e2034c0331ab5018e0e7844f03ad0186030896f12e22342030c02303c90136162805e8043013444d86cb00422264272889505b2137c031404d804213a444c40218042225c2708060804301a444a804d0d96226c01082d8809b1b2c02686ad056e0bf41678587113a33f4205867b0a8e01343228b37188e01ba034c06909ce226a034c04d0d3a2112026c6cb00d6226c01082d9112a01a40e7804c80d301ac365889b00420b64227889480c31b2c44d802105b2136c44a402191361454365805f00d2225c620889d09b6225403082c700421f32034c6cb097e154c034406b80d62cdc332406b80d621a442c80718b4618f43368eb7065212740f0406f9de20752035c4e7112901a62b9869d0b46226444b8ec515fe2272031cec5112e22ac34e85a300be19644cd81c10ade018404987ad12c62262010c2eb0d2a33ac34b86530c8215bc37584df095201a44458063011e21fc58184f9004212bc13240638ade1fdc006406191360184762889d05d61a5c329806280c321a426f805f112e0b1c03087cd065a311c006406391362264031889717de3b1444e4063913621fc2aa85730d2a33ac4348807001a310402f889d00c6222c39583c5057e1622034c89b05d61a742d186971132018c006806910d2180454040699772363a031c54b08ae15fa030c0071135017e031895700be008c41882cd0fca018413d891280bf008c418805f0046254c0318957018601a2031cb5100c501a641882d900bd018e489806180460b24418405f8592244a002c00508ee1692002c52708ee017c0028c0d04a6024202fc0611d3212dc02f8dcc80c337ec22a88bc80bf15242754005835e115423b805f00c601842258e990afe14c40028dfb08fa13bc12880c70421018e23b8e9900be051c02982df1006044c4b88149002a152c0e240618a760f3c045859480bf11545fd85350afd014e1238300809338ec0eb404785920062021c2c5004900be16480258046006600c8757089e00943ab80198032007a012c0f300bd007e017801f0ebe01843ad80250eaa1d4458a824e804b00bc3a5802500c21d6c3af842300861d5c2708759008e14ec72a875106460f92023c02f004a108c68e80e4808b19c428b4043804a00bc030875b008a1d7a017c74b004a1d74023875701e6136c021833b0eb200bc03140258ebe1d3c012874d00a61d5c19680610eb61c4c024875880a7139c3ae80f3004b014c3ae80470049014e3af805300cb151c67740638ea201843ad875f0ea62e0412c8b8880c313943ab804709d21d72029c7510ab61604602875500a61d5c3a5864900bf139c3ae40538b0230143a78755167e1d2a024c04709c21d72022c423008a13643ac40458ea2156c22e87071ccd0066023875d008a0062023c317067100be1f083c7179e00bc5fe40458e96007c2b280450e9a0ca46cb8d1d0cde102c3178cdd0ea1011602384bf0aca151c0228ded0eaa1f743a74045808a33bc3a6404789d21d6a022c75900920114023875e80930e0c3ae8b4101e61d5a023c5650a8e1d1c1618749049a347462380150859011607284e105fa2fc43ac40438e96105c3a84041851a049201ec12d008900de1e480f28063) (q (ReplayFast.packedGroup 6 0x4a4011838a8087008c3eb8007006e0182006c0230fad001e49780230c8500160218037000a003400380530023008c14e400d800a003421084e500a6008c037400d8022008c002804d08360034084869f0cc61a742d180530046378c241404b8046012a037c04d053a1b2425a804b82260b243f44005800a014c021804b08c20204037400580863a3c00282ab015a0e3c025804308c201be7128e46809700340028503075e16440a8847b076a1142021c053033d0036006853100630054158400996220022008c05300fd0036006805300fe15ac006800700a603c42b4854f0046160400880310aea1a7434f85a30cc6010c0378021113e220428b851d091a124c04884f9047a11ac2368227009601e2037c023001a014c2b58007008628e4006856b000e010c16680310a9e03c42ba801100de0b1440586950c22096c14582c904ad01be02982c912fd010e011854f01e2003402980310aea0044021802102261a742d1815b0a3a0c9c363883a8087004400680230a9e03c402980310aea1a5430886970c8215ac02183db01d20b24162826d121601bc1458257009901be16486f304ae2312021c1d703820f0413883d50592056c4bd40318ad60034003804300a6008c01884e50552211a021c0f1001a15ac0038011059215ac0298b0d00a61604320804312fe264c58e82ae8087014c27282c5123100462b5800d00a604ec00380f10046153c00885750d3e198c021806f0fce1b7a037c56b001a001c02980230e762232021c0230a9e03c400685750d2e190409d8043064606cc684887d059a0f2440a404380220034029813b01e2008c2a78539097a15c40e0804300de30cc2b485650a72160403c842b06be09ac0fa86c080df15c434b86410166039c32885710d2e194c1e1806f059205c43f8406f82e21f22021c69f0cc61a5c329864100460b34059804300f6071a021c0230cbe210a008c00d0ad6014c09d80f10a9e008c2ba86970c82285419180110a72366a008c0071471003600685650a62008c77881da801b01bc2b2856904d203c42b5854f0a722364008800d141227ec1cf832702460f6432284e50c7a168c0f08a20801b00442b2856904d203c42b5854f001a23a447d88f711c211b40a788dc801b00442b2856904d216040068043013601e410389fc813715942b482690086127c258800d00de096c07f404380de159402182c512b5010e0088d0c801b01bc008856511b215a413480f10a9e00344ff8043093e3434514404384b623345e440118aca15a413480f10022040c215835f09ca288451381d9145a0d4c29c846d01360dc40218cd6820700442b2806f0ad209a42b58103145a24145108a2f144e096c24f8d6503b1040e081856511b201bc2b4826901e215ac2a785390a062f54215812909e206f41b8834902460d4c0908c9119b223ec08a8a28824723c450f825b1b0104861a9809b1a3e324451288f7022b1304195825b1791040e03785650ad209a42b5800d141223a45068a1104b6127c07fcd65025100462b2856901e200440068a09141a11b428a842b01fe0d7c19a8cd68023159446c806f0ad209a4078856b0a9e00444788103143e0f24312410384b6127c4a88d770c7e09bc1ed40118aca15ac078856904d201bc46c8011020628a41e4833e820715942b580f10ad209a403788d9002216040818a2500f204846d741038aca15a413480f1004611b4773880c8023160424f86bf027201e4191801108da0b3408187db178a0dc45904103893e096c29781b50c8e09bc731401191f619dc29786550c8e0f6c0088c4e80df1594011802110f204540378123020504ee29c853b1e2a162c71a41038aca15a41348023110e228c2b588230a9e040a09cc6f71a11048e011856510f2221c2b482690a72073c25e886102430c8c40b41158aca008c43c80f10aca15a4134802309ca228c24f8887078215ac411854f107209746b78128820720e412e83c1093e1c8c0da82ed10da07040ed86830f5903c62b2868a80a7018c02940b3996e09c408140538242045402982df1d262eb407880b280a73a4c029412185c206da080c1010ad20ec418f847b0e4d046e16c829e822f164c1d98708822b008c762808e805b147c016410f8046043c44140a18bda0282089c2051051043e1628944821304242b985530aaa043c16282c9121e31044a2410f8ae6042401185530aaa220c6208023038d04262bb82eb0e3a0bac2bb82770395041e29985491915020e041842480d3020c03440fd8106353207dc08315f103ce041818081db020c26540e38106175a06fc0831ab503760418f0e81b7020c76f40d9810610da06bc0830b35028604180a081ab020c2df40d381061702068c0830b8903360418582816f020c34740b59b7e26c2052c0230f95028e4a780231121027e44682c512950276011874480f3027405180b501e6008c04f80790792029205ac129013902b60548524814b0b243f94079813e018c16280791295028e04e883313c5027e0118856813b008c3a14097860235c2046c54b0a8e10ba020c1311ae20102021c58b09e1002602180088107023401180970105023616480838106023404f82d90046027403186ec813b020c046809f05b202740318082813f030c046409d858a1bf204dc46d19c60f142af83530826192a041c0830046) (ReplayFast.packedGroup 6 0xd7a013c007001615f42a485470a962b4424d836906ce024c5658acd009a04fa005c57d0a8e152c0058a4f006628dc2a3854b0856009c5248403007a290a013c54b0006151c21583af0a920d0452380c5000a001c205834b007223cc013403982121c141b640338a8e152c0198039085e293201eca49075201740068a41000615242a583af068228ec523817d060e147c52880e30c460d640f680428073151c2a583f28067290c2be85470a9604c4005ca4d09361a2a001c067001a15242a38007000613ac25f800b1482293451e8039148e0d8c52484cd09a6294451f8c650c1217cc5198633018e31cc1dd8033149500e600685490a9603c2005c5490a8e019c00184eb097e001c00580b30a92151c033800309d612fc0058dbd000e000c2a4854700ce13ac25f800b099a134c01c836901d2025c5574039801a2b0c5798ab300d618242f98a5f0c66031c6398ba307762bac56f803387061eaa005c007001a15242a580d901fe02ea001c5490a8e13ac005807908d600f4033800d097e000c54c8a8d157622fc56a8033017a05f410f831d01bd000e00681ed015a000c54b8a8b158e2aa453d83ad18ce02da001c057017e00e45438aa7152a05f41d680e30006036a01cc039075a0e9455b8aef0c1231cc5314039817e00e45448a75030e037201cc0bf02fa037455b8a79043e02da005c00b0072019c0068da111660104006808d1c320ba2005c07908d6019c00685490a62151c2c8800b09d622cc020c2a30119002e03c846b0a62164401e800700ce00342a485470a9613ac00e84cf1166002c560836501e22afa005c5310a8e152c215804f097e001c2a48533017e02a45438a9f152a05f41b283a904362a740058341080604040208a768153001c04080c707760e6c62185a91aaa039c6328365155d0206006821480f300e401e8067010202a403c80af1b3e125c37c40af800e00342a485310a8e152c5528591158a13ac00e84cf097e2b9c55a83650c122b8462d8a60815300e42a48547015208d411c83bd092e13ac55a8ab9097e0882040c067001a151c2a58281191a07fc151828f0866125c5628a91156a19f45414079801a15242a3807901022a9456284eb03da12fc55a809798ca35542d48c428103151c2a58195092e03e41774079801a0c0c569819505dd00f651d84ff092e293c03c817d0a92151c27584bf00ce28f40068a41147e182407d8a33074a31cc5254039807200f40338a3d148a00345208081097e28ec0bd8079147e182407d8a33018e31cc1de8a4b092e0e94527407983da290a01ec03d0072020425f8067015e025c27f8489092e01e409b808c80f3003418085310a6e07b414d8d7100f203b405f8c430b5216bc6aa85ed18ca2ad45448aad0312189a076c00d157a2a2c55481e314f5039e0068ac118ca2ac204bc0e7001a14c429b80ed09a622fc14d8079012d03b60068007011a04d445980ed06ca2b32076c00d01da2b0407e8ada81db00340768abd15162b1c53d83ab045602da076c057188616a407e8ad7151e2b8c1d580ec81fb15242a5854d068233e41cd85e302aa310c2d585b50066369452c8d8914a502be2a380390a9610bc003803d006600e40408067001a04c409688bf116602bc566836515ae2afc5718a8f02f603f2057c5490a960d041cd80af056100f601c808100ce15242a5854d1536001c0818a9f06ca2a741a0838d07362a8452a83a3022229dc01e8a67069e2a1a088c00d152e08740c286748207003454b80bf09a622fc54a80ad064a29da056c5470a9604c42174039815a020425f8067001a15242a5800701b200e452680bb95862b941b28adf06820e6c52f8ad10c1207b45594039800e019c00685490a9603fc5208a451492087402e8363148e0d041c6839b0706292c51983a3007202ec349817b147503fe003800d0a92152c1b4836715b603c6124834081b328f454f8367154502b60338007015a28f4059caa306d236f454e40ad8102152400384d3099a12fc2a580ad01660eec1a080c701b203a60068a4106d22afa059c57d0166047a06cc0d906d228fc3048a3281b32abc3048a5a816731cc29984f0815b00340408531099a164c26984bf149a2b0c56c8af31566015c05f821d1db218242f985f514be18cc0638c7317460eec5758adf07060c241d3837301b2034c21a8af102ea121a027c00d009d02062a4854709d501e60068135026228d45358a6914de1b0c532406783ea019c5658a430a9602b42084067948600d40338ad5001a2aec2a3854b03d2000403c800706d22b446d8842b159e125c1d38ad3151a05f407940798a9214cc29885471625019e00e8a43159a01561b28006803b15242a381e6801b01e40fc80f1000e03a41b480b30afa0efc08f8ba31b622f142a6824b01020ae41ad80290a960074088835f00ce1524298854701220154250898d0b220032078cd13016503a6059857d077e047c5d181f9159502ce0fc8acd000e0d940fc80810a46324c3988c0d015b0e0c386809b95960e6c52b40918a8e2efa040c1f3042501ee569840314f901e60fc81fb148501861d38674809b01446a74043947e29242618a50801b10545644007809a2d44026800d008611840038e2500c201be06182d8809b008c2dd4043804601340218020809b0b1402f8043873e001c40080430962)))) (q (q (ReplayFast.packedGroup 6 0x241af80670061005e00483cb012e1ac400484e9012e0104004809700c6138404f8017084601d4165884b1092211c27d8067093e01142624063802e008405180110596025c0318471109608fc038848d109213e432e8e070ca60dc46708052802f0024040842308ba0294008808d002e139c13e40a58012020422e8423054e13a415d84e7175e14ec1f68323012e024405286e7012e02a442388a105ae2faa054c0970e261ad2052c81d10421c4c40f40a3812e010203fc09700fd02860068138813f15642ad810e813b11b42af80670b4e101a04dc4e70011025e5a8800881270b44004407b96160eda024c07b009101be16488a680d72d7c656806f00d632ac1ae8ca880f70d1402a807a811737bc6b54069811601a45bf409189c20022047c00908c611740e1408d801200fc606805e8113342431580068107014c11b408180220eda003c067000d01ee65e8c3d087232e203cc71b076d0016025804f0009017e02f849a80e72c9460f806f183900ee01d829880e3018c204400786d6001a037c367000d01ae1b4800680d30d8c003406786a6001a031c413000d018620c800680bf10d4243405d886a0f4202bc4351a750016226800480a70df4002404f88f20012025c455000900ee2588232806f001c09581bf0e3e0a0c5be403198ba15e4634402b804600ac1a3401189d2002601180090021004e16b8274802308340088012802f0f1c0024011806e004406180168027018c011801302bd004600880138026030c00381090d3a168c34b863b0cd2008c01883291d6e365c24e833703c2137c241403180de00c2009c4b1002500c60258023007600c42ed403b818600ea026c40f000d012665a8cb1087230ea01fccc5007d010e270835e80830b2c04a403f80462d44072400380063b8201ec003165100e60018dc2806b000c412402b800600aa018c00319e500b60018cfa804f000c2bf4017802e073c00940178026075c1e480070026008c00b84a30092336c19181d70c6a18541a1841d0aee19ec34b869d0d3e190431685a30cc6202428b851d06d60f7c013848d02fa03040d18c01043e01740504017802e074a013c2cd02c6124c010401d88b2001200bc4e50025005600180148027000c009803100e1004e0088971011e007401682d9002e004c3f08027058a017c2a88d1108e2250a00bc007005a055402982d905e6005c4808a2b0e5e280c2ab841f0aea1ef45a382571461005e01682d9006a2d1c3f080170f7500d61db802d8006005408d402780a60b64133401d92e22c4400c40178006327c7788005800a005c04e400596a2001200bc2c90149001601180170f9600143e0401780461d14002c023000a027c03780a2800b028c13d8004801b0cac0034005804600141628724800b1f8c166882e800700740038017000a000c00685490a962b5455d821f005a2b341b18acb004e07dc1a0851515320e0c6b0809a805b000c002853103de03bc1af40178006005c0fe802d025e024200bc017005900ce0648ca0804f00140194017804e000c0fe8091000607dc0fe8035002e2a6201ac00302662b4200bc0030072005c0f781fd000e0ac40aa8035000a15f456a8a7d15a62b2c0448001151a087c02c8187075a00fc06781ab0182038c06a80d70b9a365201cc00303ee020201ac00d157500ce00185310a8e07bc083402d800607f45684005800a00760fe8002802f15242a58c5a800b0014001800b81923a82002c0030192147c0068abb0a92151c00383bb03ee00742758a99159a07bc25f80010c12319452b809b0bf634f4639830706c618a45678ad10746125c097807b06b1000e0198005002e000c1d7800a800b31440024017800a001c0018531002e291c1b18a490a3e0d7c6c980ee802f001400185490a8e152c0828340800b001400b8a4c804f125c27f400580660014005c0070a92152c1a0800b006900160028007006a005e2a5800b8016151c24b842a800b0e0c002839b0e1a2972002c003075e152c2a4857d002e135c00580030afa14d41d7838d00e6000c28f8af3001614c42a3854b000a045c01685930e7e137c55984c304d1002e00185490a8e152c00580070072009c019803506820e341cd8383075e1a2c5728aeb14be0ea418582870b6618c41ba403598a603d2019c0330005009e2a58549004e151c00180ab0681009e01380390016000c006804109fe00d454580ad017e147c53a8a93030e087c1d681f500d22a1a01ac51f006a001c1b283af008605f405e83b50912015c01e8ae9011a087c1d6813500d2020c5398a9f02aa058441f8a5c807b00d402683ad074a00f4577404d82fa03cc026821f03da2ada026c17d017a037a021c17d017a003428f8ac7075a037c0068c6703da2aa2020c04100860eb41d28ae315ba14041a44043951e010c28f8ae2808705f40068abf017e087c03481f515390106547817d001a2afc02b8adb0a3e0ea457180e30baa02b453f808d080604d44f58a708073009c005800300722a0c02080ad15e10106003800b0a92152c1b48ae106820e6c1c1870d14c100e65488179001a2b1428f8af5043e02fc003803915c200d41b280df15ce0e9c576803d89be0d2201cc00d158a087c2a4854b06820e341cd8aed00c22982013c00b000615242a58007004e13fc1d7834115960d94566803389be) (q (ReplayFast.packedGroup 5 0xbe464b4019800e0b2400d80170816008c4528019011a21ec05088888037001c048801f00220b2400b840b00460084453889f0032023443a800d1c8a197400d8492800f02540488017005a02440118063003e005c2058023008e023406b801901b6001c191804d0095001e0038b3b1e0101364b5846d0cb5012e00f8040808f005c205807f006e037404e80890646010600883b7003a014c03d4037802e102c050402d881602ec05b80b3011a028403f40259c66342200fc017004603b40048025003d005e0778016803701840068e4505f23ac200bc011002e33b46d98036802f00b404a80170136004407c8023015a14ec29c854f008e02c40538cd3093606540c9804f078a006c02080a30152031424f825b18e20c8c00683ed00fd006e016809b0122004407c80bb111e08dc0de801b0cce0fb404b4047806e032405685390122004407c8cd30776017c0414041985211ac239804b093500de0168095002e026c04880f90da2030c06d80d500ce127c27d80f70a2d00b607c8071008e03240088037009a00b41de403781220d7c0208069013603e4047886f006e32a2026c0470192004424d83bc808f0044017813d0116029c3a08cec8083004406583bb03f607ac0208023002233b43688046808302441af801701f2117c24d846b027a021c035807300020a143b48c290ecd005e02080910022008c037801100460264008809106be005c026804101f232ec04b8a2305ae01c4655404d91de239c033804d1975026603380fa802f02b429d801101f2008c04c801f01ea005c3e94099859201060488011004602f4067804106be02540338cbb009a01fc06c8099059a038a020c0f9002202940578091017a214c67680ab016a010404a848500ce214205ac011015603e403f8061016a32b204bc04d00fd022e03a86d080a3043c33587b280570144015403f812e022a01bc097006d002601f80088087010c004406580ca002205ac0970169006e00d800881ff025c107800881fb06c400440fb812e11ba07cccfd001103d6599800881e7244400440f18d220022077c2a5001103b6214800881d3159c00440e78aca0022072c0971341025604b809481c7025c3fc40df812e26a206ec097133d036e04b878881b3025c3c640d7812e1e1a06ac0970f21033e04b884a818b025c42740c3812e1e2a05fc097134d02f604b89ac8177025c46440b7812e1d8a059c097118d02be04b88ca815b15ec00440ab812e268a054c097119d029604b89b08147025c4d5408d884e0022040c423001101d615d800880e3025c1744063812e0cda022c1ef00010106047835d0f9d005e00b80188063) (ReplayFast.packedGroup 4 0x2d7c060817d06420bdc068861305b5002e0088017000a0234592800b06be000c5b0818700b20eb41408b63076e0c1c20183830232174c2ea863309220dd45808c7316c9002e0c38059075a000c140835d06822d8c20181190baa12441cd8b00800f00140368011077900160018023062d000e0088017000e000c0968023000a38fc1484005802e000c07683b68007001c0928029024e005c0708c091cd6002c1ad8ced181a000c0408005068633e4024400b800e005c097868c800f026c0118091000e002c0088013021e03ec693800d0e25004e00f80070022002c048809f0046006403b8019002e102c2388013049e019c60d8407001a193447f86af15f9004e00b840b0036004c47e401b802e102c0104019802e102c00d8019017e00860068024803311c412780670032037a00dc0e5006e037200cc00d1835002e03f8011002e02340038091003e002c00c80950186036406b806702e5006600b808d005d002e0118017011a3302003c0170022001c005808d0f6a007c00b800b011a00640088007010a33b40738091007e03fc02584f906460142005c00b003e0064073801119da00fa005c01901ce007c00b842d001601040158136800f0064048835f0036019c0088007003e005c20580311d46024c010400b802200cc00580f28043))) (q (q (ReplayFast.packedGroup 3 0x3b400180fd013600ec00b80010006026c07e8341004603b4086809117c203ac39e400b802a000604880050002026c008835f076e003403c800b176601545da400d802e0234003c86f004d00060088d7d002200040e883bc8003001c0fb800703d207cc5aa80030002086c5b58b69075a0a0459a80c102fa03341af800e800f000c0088281000e07ec59e8b6916d607ac1d6800100b606ac11481df0bea2cd40be80d301722c24580400b873a009a003c003002e0014140800716d6326c6638c6d025e04cc6108be7071217646a1836f0089001e04d800301d20a040038b6903fe2d541d6821f00160a4c14a8b35007a) (ReplayFast.packedGroup 2 0x5c04680f30082015c024837b09da004c02e8034802b000c006810b0001004e0018017011a04dc01c805d003a009a007c00d000a0004001806d0215003600080f100120044676800b9bde0102000c01100020054001800101fa002c00b80ed00461b74086809106be0b9c5f1400b8002002c03280170002)) (q (ReplayFast.packedGroup 1 0x23418b4001800200240088ea3008600040048093002a031c10a80030002002400682e50016000c00780e9000a000400681e9023a002400883b705ca) (ReplayFast.packedGroup 0 0x4601f403a809b0002001c00180170046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21809 : (runProg 6 (evenMask 217) (s21809,get4 s21809 0) p21809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h80 h84 h86 h93 h100 h103 h104 h107 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21809 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4992 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5741,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2206,Z7180,Z2206,Z2206⟩,Z3524⟩,⟨⟨Z247,(R Z5384 u107 107),Z247,Z247⟩,⟨Z1341,Z6206,Z1341,Z1341⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z7591 u28 28),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z3826⟩,⟨⟨Z483,Z5498,Z483,Z483⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6721 u28 28),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u117 Z2852 117),(R Z4422 u100 100)⟩,⟨⟨(R u7 Z719 7),Z5605,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1919 u103 103),Z6880,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z3211,(R (R Z4825 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5324,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R Z5814 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2264 u12 12),(R Z7256 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3644⟩,⟨⟨(R u7 Z317 7),Z5405,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1425 84),Z6378,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2516 57),Z7709,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3866⟩,⟨⟨Z540,(R (R Z5522 u93 93) u100 100),Z540,Z540⟩,⟨Z1706,Z6747,Z1706,Z1706⟩,(R u104 Z2914 104),Z4582⟩,⟨⟨Z778,Z5633,Z778,Z778⟩,⟨(R Z1975 u118 118),(R Z6943 u80 80),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3326,(R Z4849 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5343 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5986,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2323,Z7379,Z2323,Z2323⟩,Z3708⟩,⟨⟨(R u7 Z342 7),Z5433,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z6506,Z1461,Z1461⟩,⟨Z2626,(R Z7755 u28 28),Z2626,Z2626⟩,(R Z3990 u12 12)⟩,⟨⟨Z599,(R Z5550 u93 93),Z599,Z599⟩,⟨(R Z1759 u100 100),Z6802,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2962 121),(R Z4748 u12 12)⟩,⟨⟨Z864,(R Z5660 u100 100),Z864,Z864⟩,⟨(R u57 Z2086 57),Z7049,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3385,(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5361 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1270 121),Z6090,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2390 126),(R (R Z7450 u28 28) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3761⟩,⟨⟨(R u65 Z428 65),Z5462,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1589,Z6618,Z1589,Z1589⟩,(R u116 (R u84 Z2701 84) 116),(R Z4259 u93 93)⟩,⟨⟨Z663,(R Z5580 u93 93),Z663,Z663⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6840 u28 28),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u57 Z3033 57),(R (R Z4799 u12 12) u93 93)⟩,⟨⟨(R Z940 u20 20),(R Z5682 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2164,(R Z7129 u28 28),Z2164,Z2164⟩,Z3445,(R Z4969 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4996 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1105 86),(R Z5759 u107 107),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2212,(R Z7195 u80 80),Z2212,Z2212⟩,Z3547⟩,⟨⟨(R u86 Z287 86),(R Z5389 u107 107),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1363 u28 28),(R Z6298 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,Z7601,Z2454,Z2454⟩,Z3830⟩,⟨⟨Z487,(R (R Z5509 u93 93) u100 100),Z487,Z487⟩,⟨(R u1 Z1666 1),Z6728,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2860,(R Z4472 u100 100)⟩,⟨⟨(R u7 Z725 7),Z5612,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6907 u28 28),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R (R Z3234 u61 61) u64 64),(R Z4832 u12 12)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5329 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),Z5841,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2287,Z7269,Z2287,Z2287⟩,Z3651⟩,⟨⟨(R u71 Z321 71),Z5410,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1431 84),Z6406,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7733 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3881⟩,⟨⟨(R Z545 u107 107),(R (R Z5526 u93 93) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1724,Z6757,Z1724,Z1724⟩,(R u57 Z2945 57),Z4650⟩,⟨⟨Z811,Z5640,Z811,Z811⟩,⟨(R u7 Z1995 7),Z6964,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351,(R Z4862 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5347,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1217,Z6002,Z1217,Z1217⟩,⟨Z2336,(R Z7404 u80 80),Z2336,Z2336⟩,Z3716⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5438,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6534 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 Z2642 116),Z7769,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4022 u12 12)⟩,⟨⟨Z632,(R (R Z5558 u93 93) u107 107),Z632,Z632⟩,⟨(R Z1764 u100 100),Z6811,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4786 u12 12)⟩,⟨⟨(R u84 Z894 84),(R Z5665 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z2117 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3412,(R Z4943 u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5366,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1282 u93 93),Z6118,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2396,(R Z7470 u80 80),Z2396,Z2396⟩,Z3776⟩,⟨⟨Z459,Z5471,Z459,Z459⟩,⟨(R Z1601 u93 93),Z6650,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u116 (R u84 Z2710 84) 116),Z4286⟩,⟨⟨Z696,(R (R Z5589 u100 100) u107 107),Z696,Z696⟩,⟨Z1833,(R Z6845 u28 28),Z1833,Z1833⟩,(R u121 Z3055 121),(R Z4812 u12 12)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5688 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2177,Z7141,Z2177,Z2177⟩,Z3470,(R Z4976 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5014,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),Z5777,(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨Z2245,Z7219,Z2245,Z2245⟩,Z3572⟩,⟨⟨(R u86 Z292 86),Z5395,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1379,(R Z6338 u80 80),Z1379,Z1379⟩,⟨(R (R Z2479 u40 40) u64 64),Z7614,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3840⟩,⟨⟨Z491,(R Z5513 u93 93),Z491,Z491⟩,⟨(R u65 Z1689 65),Z6735,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2869,(R Z4490 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5617 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1954 104),Z6925,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R Z3258 u125 125) u128 128),(R Z4837 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5333 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),Z5861,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2293 u100 100) u107 107),Z7289,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3661⟩,⟨⟨(R u71 Z330 71),(R Z5420 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1435 84),Z6422,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2560,(R Z7742 u28 28),Z2560,Z2560⟩,(R Z3895 u12 12)⟩,⟨⟨Z582,(R (R Z5531 u93 93) u100 100),Z582,Z582⟩,⟨Z1734,(R Z6769 u28 28),Z1734,Z1734⟩,(R u121 Z2949 121),Z4702⟩,⟨⟨(R u1 Z821 1),Z5651,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u104 Z2071 104),Z6989,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3357,(R Z4867 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5352 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1222 86),Z6026,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R Z2346 u125 125),(R Z7420 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3733⟩,⟨⟨(R u1 Z392 1),(R Z5443 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,(R Z6554 u28 28),Z1554,Z1554⟩,⟨(R u116 Z2647 116),Z7800,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4042 u12 12)⟩,⟨⟨(R Z650 u93 93),(R Z5565 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1770,Z6822,Z1770,Z1770⟩,(R u57 Z3019 57),(R (R Z4790 u12 12) u107 107)⟩,⟨⟨(R u84 Z904 84),(R (R Z5672 u100 100) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z2131 u107 107),Z7092,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3422,Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5375,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6138,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2407,Z7549,Z2407,Z2407⟩,Z3784⟩,⟨⟨Z472,(R Z5479 u107 107),Z472,Z472⟩,⟨(R Z1605 u93 93),Z6690,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4307⟩,⟨⟨(R Z703 u94 94),(R Z5593 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,Z6852,Z1871,Z1871⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4816 u12 12) u93 93)⟩,⟨⟨(R u84 Z1008 84),(R Z5696 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2186,Z7149,Z2186,Z2186⟩,Z3498,(R Z4982 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5040,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R Z5794 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,(R Z7248 u28 28),Z2253,Z2253⟩,Z3633⟩,⟨⟨(R u7 Z306 7),Z5400,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1391,(R Z6362 u28 28),Z1391,Z1391⟩,⟨(R u104 Z2491 104),(R Z7693 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3860⟩,⟨⟨(R Z518 u12 12),(R Z5518 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1698 65),Z6741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4530⟩,⟨⟨Z761,(R Z5624 u107 107),Z761,Z761⟩,⟨(R u104 Z1961 104),(R (R Z6936 u28 28) u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3317,(R (R Z4842 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5338 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),Z5966,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z7322 u28 28),Z2310,Z2310⟩,Z3670⟩,⟨⟨(R u7 Z336 7),(R Z5425 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1439,Z6482,Z1439,Z1439⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7748 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z594 u80 80),(R (R Z5542 u93 93) u107 107),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1746,(R Z6787 u80 80),Z1746,Z1746⟩,(R u121 Z2955 121),(R (R Z4739 u12 12) u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z5655 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z7009,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,Z3376,(R (R Z4875 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5356 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,Z6066,Z1235,Z1235⟩,⟨(R u126 Z2382 126),(R Z7441 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3756⟩,⟨⟨(R u65 Z421 65),(R Z5447 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1566,Z6586,Z1566,Z1566⟩,⟨(R u116 Z2694 116),Z7829,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4086 u107 107)⟩,⟨⟨Z654,(R Z5574 u93 93),Z654,Z654⟩,⟨Z1791,Z6832,Z1791,Z1791⟩,(R u57 Z3029 57),(R Z4794 u12 12)⟩,⟨⟨(R u86 Z908 86),(R (R Z5677 u100 100) u107 107),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7103,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3428,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5380,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1336 u94 94),Z6182,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2431,Z7580,Z2431,Z2431⟩,Z3821⟩,⟨⟨Z478,Z5491,Z478,Z478⟩,⟨(R u30 Z1620 30),Z6714,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2825,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u7 Z710 7),Z5598,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1902,Z6863,Z1902,Z1902⟩,(R u116 Z3117 116),(R (R Z4820 u12 12) u93 93)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5715,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2196,Z7155,Z2196,Z2196⟩,Z3505,Z4988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4993 u100 100) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5742,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2207,Z7181,Z2207,Z2207⟩,Z3525⟩,⟨⟨(R Z268 u22 22),(R Z5385 u107 107),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1355,Z6222,Z1355,Z1355⟩,⟨(R Z2451 u103 103),(R Z7593 u28 28),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3827⟩,⟨⟨Z484,Z5502,Z484,Z484⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6723,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u117 Z2853 117),(R Z4434 u107 107)⟩,⟨⟨(R u7 Z720 7),Z5607,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,(R Z6891 u28 28),Z1924,Z1924⟩,Z3231,(R (R Z4826 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5325,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),(R Z5815 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2280,Z7265,Z2280,Z2280⟩,Z3645⟩,⟨⟨(R u71 Z318 71),Z5406,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1428 84),Z6386,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7714,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3868⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5523 u93 93) u100 100) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1712,(R Z6749 u80 80),Z1712,Z1712⟩,(R u116 (R u104 Z2923 104) 116),(R Z4594 u107 107)⟩,⟨⟨(R Z779 u12 12),Z5635,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1990 7),Z6946,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3335,(R Z4853 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5344,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1207 u20 20),(R Z5990 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2325,(R Z7400 u80 80),Z2325,Z2325⟩,Z3710⟩,⟨⟨(R u71 Z361 71),(R Z5434 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6518,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2632,(R Z7763 u28 28),Z2632,Z2632⟩,(R (R Z4002 u12 12) u100 100)⟩,⟨⟨Z620,(R (R Z5553 u93 93) u107 107),Z620,Z620⟩,⟨(R Z1760 u100 100),Z6807,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2963 121),(R Z4749 u12 12)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5661 u100 100),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u57 Z2089 57),(R Z7058 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3386,Z4939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5362 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1271 121),Z6098,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2391 126),(R Z7461 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3762⟩,⟨⟨(R u65 Z430 65),Z5466,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1597,Z6626,Z1597,Z1597⟩,(R u116 Z2703 116),Z4263⟩,⟨⟨(R u30 Z664 30),(R Z5586 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1820,(R Z6841 u28 28),Z1820,Z1820⟩,(R u57 Z3034 57),(R Z4800 u12 12)⟩,⟨⟨(R Z942 u20 20),(R Z5685 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2171,(R Z7130 u28 28),Z2171,Z2171⟩,Z3446,(R Z4971 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4997 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1108 86),(R Z5760 u107 107),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2242,(R Z7198 u80 80),Z2242,Z2242⟩,Z3548⟩,⟨⟨(R u86 Z289 86),Z5390,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1365 u28 28),(R Z6306 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2461,Z7608,Z2461,Z2461⟩,Z3833⟩,⟨⟨Z488,(R Z5510 u93 93),Z488,Z488⟩,⟨(R u1 Z1672 1),Z6730,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2862 117),(R Z4473 u100 100)⟩,⟨⟨(R u71 Z742 71),Z5614,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6909,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3254,(R Z4833 u12 12)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5330 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z5842,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7271,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3653⟩,⟨⟨(R u71 Z324 71),Z5411,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1432,(R Z6410 u28 28),Z1432,Z1432⟩,⟨(R u121 Z2547 121),(R Z7734 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3883⟩,⟨⟨Z574,(R (R Z5527 u93 93) u100 100),Z574,Z574⟩,⟨Z1726,Z6758,Z1726,Z1726⟩,(R u57 Z2946 57),Z4654⟩,⟨⟨(R u1 Z814 1),Z5642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),Z6965,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352,(R Z4863 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5349,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 (R u84 Z1219 84) 86),Z6006,(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,⟨(R Z2342 u125 125),(R (R Z7413 u28 28) u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3719⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5440,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6538 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u116 Z2644 116),Z7772,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4026 u12 12)⟩,⟨⟨(R Z646 u93 93),(R Z5560 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1765,Z6812,Z1765,Z1765⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4787 u12 12) u100 100)⟩,⟨⟨(R u86 (R u84 Z901 84) 86),(R Z5667 u100 100),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨(R u121 Z2119 121),(R Z7075 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3413,Z4944⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5367,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1288,Z6126,Z1288,Z1288⟩,⟨Z2401,(R Z7491 u28 28),Z2401,Z2401⟩,Z3778⟩,⟨⟨(R Z461 u12 12),Z5472,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1602 u93 93),Z6658,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u116 (R Z2713 u100 100) 116),Z4288⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5590 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6847 u28 28),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u121 Z3057 121),(R (R Z4813 u12 12) u93 93)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5691 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2180,Z7145,Z2180,Z2180⟩,Z3471,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5016,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z5781,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z2247,Z7220,Z2247,Z2247⟩,Z3611⟩,⟨⟨(R u86 Z293 86),Z5396,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1381,(R Z6346 u80 80),Z1381,Z1381⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7627,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z492,(R Z5514 u93 93),Z492,Z492⟩,⟨(R u65 Z1692 65),Z6737,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2876 u103 103),(R Z4506 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5619 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1955,(R Z6932 u80 80),Z1955,Z1955⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4838 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5334 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),Z5954,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2294 u100 100),(R Z7293 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3663⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5421 u93 93),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1436,Z6434,Z1436,Z1436⟩,⟨Z2570,(R Z7744 u28 28),Z2570,Z2570⟩,Z3898⟩,⟨⟨Z587,(R Z5532 u93 93),Z587,Z587⟩,⟨Z1735,Z6775,Z1735,Z1735⟩,(R u121 Z2951 121),(R Z4735 u12 12)⟩,⟨⟨(R u1 Z823 1),Z5652,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z2072 104),(R Z6993 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3372,(R (R Z4870 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5353 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1223 86),(R Z6042 u80 80),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R Z2347 u125 125),(R (R Z7434 u28 28) u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3735⟩,⟨⟨(R u1 Z398 1),(R Z5444 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,(R Z6558 u28 28),Z1557,Z1557⟩,⟨(R u116 Z2649 116),Z7812,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4046 u12 12)⟩,⟨⟨(R Z651 u93 93),(R Z5566 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1773,Z6823,Z1773,Z1773⟩,(R u57 Z3020 57),(R Z4791 u12 12)⟩,⟨⟨(R u84 Z905 84),(R (R Z5673 u100 100) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2136,(R Z7097 u28 28),Z2136,Z2136⟩,Z3424,Z4949⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5376,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1317,Z6142,Z1317,Z1317⟩,⟨Z2413,Z7561,Z2413,Z2413⟩,Z3787⟩,⟨⟨Z473,(R Z5480 u107 107),Z473,Z473⟩,⟨Z1606,Z6698,Z1606,Z1606⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4317⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5595 u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1893,Z6856,Z1893,Z1893⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4817 u12 12) u93 93) u107 107)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5699 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2187,Z7151,Z2187,Z2187⟩,Z3500,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5315 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R Z5800 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,(R Z7249 u28 28),Z2254,Z2254⟩,Z3635⟩,⟨⟨(R u7 Z312 7),Z5401,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1393,Z6366,Z1393,Z1393⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7696 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3861⟩,⟨⟨Z519,(R Z5519 u93 93),Z519,Z519⟩,⟨(R u65 Z1700 65),Z6742,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z4554 u107 107)⟩,⟨⟨Z772,Z5626,Z772,Z772⟩,⟨(R u104 Z1963 104),(R Z6938 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3319,(R (R Z4843 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5340 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R Z5970 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7354 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3672⟩,⟨⟨(R u7 Z337 7),(R Z5426 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1440 84),(R Z6494 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 Z2602 116),(R Z7750 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3947⟩,⟨⟨(R Z595 u80 80),(R Z5544 u93 93),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1755,(R Z6789 u80 80),Z1755,Z1755⟩,(R u121 Z2956 121),(R Z4741 u12 12)⟩,⟨⟨(R u65 Z847 65),(R Z5656 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z7018,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,Z3378,(R Z4883 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5357 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1239 57),Z6070,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2384 126),(R (R Z7445 u28 28) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3758⟩,⟨⟨(R u65 Z422 65),(R Z5449 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1578,Z6602,Z1578,Z1578⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7837,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4094⟩,⟨⟨(R u30 Z655 30),(R Z5575 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6833,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R u57 Z3030 57),(R Z4796 u12 12)⟩,⟨⟨Z917,(R (R Z5678 u100 100) u107 107),Z917,Z917⟩,⟨(R (R Z2159 u46 46) u58 58),Z7106,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3430,Z4964⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5381,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1337 u94 94),Z6190,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2437,(R Z7588 u28 28),Z2437,Z2437⟩,Z3823⟩,⟨⟨Z479,Z5492,Z479,Z479⟩,⟨(R (R Z1653 u80 80) u94 94),Z6715,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2830,(R Z4383 u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5599 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u117 Z1903 117),Z6865,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z3120 u128 128),(R (R Z4821 u12 12) u93 93)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5723 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2198,Z7157,Z2198,Z2198⟩,Z3506,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4994 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5753 u107 107),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2209,(R (R Z7192 u28 28) u80 80),Z2209,Z2209⟩,Z3545⟩,⟨⟨Z269,(R Z5387 u107 107),Z269,Z269⟩,⟨Z1358,Z6266,Z1358,Z1358⟩,⟨(R (R Z2452 u103 103) u107 107),(R Z7594 u28 28),(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,Z3828⟩,⟨⟨Z485,Z5506,Z485,Z485⟩,⟨Z1659,Z6724,Z1659,Z1659⟩,(R u117 Z2855 117),Z4462⟩,⟨⟨(R u7 Z722 7),(R Z5608 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,Z6894,Z1931,Z1931⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4829 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5327 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),Z5826,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2281,Z7266,Z2281,Z2281⟩,Z3647⟩,⟨⟨(R u71 Z319 71),Z5407,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1429 84),Z6390,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),Z7727,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3875⟩,⟨⟨(R Z543 u107 107),(R (R Z5524 u93 93) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1714,(R Z6754 u28 28),Z1714,Z1714⟩,(R u57 Z2939 57),(R Z4610 u107 107)⟩,⟨⟨(R Z780 u12 12),Z5636,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1992 7),(R Z6961 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3337,(R (R Z4859 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5345,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 (R u84 Z1209 84) 86),Z5994,(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨Z2330,(R Z7402 u80 80),Z2330,Z2330⟩,Z3712⟩,⟨⟨(R u71 Z363 71),Z5436,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6522,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2634 u52 52),(R Z7765 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4010 u12 12)⟩,⟨⟨Z621,(R (R Z5554 u93 93) u107 107),Z621,Z621⟩,⟨(R Z1761 u100 100),(R Z6808 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R u121 Z2964 121) u125 125),(R Z4750 u12 12)⟩,⟨⟨(R u86 (R u84 Z891 84) 86),(R (R Z5663 u100 100) u107 107),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨(R u57 Z2095 57),Z7060,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5363,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),Z6102,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),(R Z7465 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3763⟩,⟨⟨(R u65 Z431 65),Z5468,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1598,Z6638,Z1598,Z1598⟩,(R u116 (R u84 Z2705 84) 116),(R Z4266 u100 100)⟩,⟨⟨(R u30 Z666 30),(R Z5587 u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1822,(R Z6842 u28 28),Z1822,Z1822⟩,(R u121 Z3045 121),(R (R Z4801 u12 12) u100 100)⟩,⟨⟨(R u84 Z952 84),(R Z5686 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2173,(R Z7133 u28 28),Z2173,Z2173⟩,Z3449,(R Z4972 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5000 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5766,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2243,Z7211,Z2243,Z2243⟩,Z3550⟩,⟨⟨(R u86 Z290 86),Z5391,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1370,(R (R Z6310 u28 28) u80 80),Z1370,Z1370⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7609,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3835⟩,⟨⟨Z489,(R Z5511 u93 93),Z489,Z489⟩,⟨(R u1 Z1674 1),Z6731,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u117 Z2864 117),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z745 71),Z5615,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1951 104),Z6913,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3255,(R Z4835 u12 12)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5331 u93 93) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1158 71),Z5850,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2290 u100 100) u107 107),Z7274,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3656⟩,⟨⟨(R u71 Z327 71),Z5415,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1433,Z6414,Z1433,Z1433⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7737 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3884⟩,⟨⟨Z576,(R (R Z5529 u93 93) u100 100),Z576,Z576⟩,⟨Z1729,Z6760,Z1729,Z1729⟩,(R u57 Z2947 57),Z4666⟩,⟨⟨(R u1 Z817 1),Z5644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),Z6968,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353,(R Z4865 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 (R u84 Z1220 84) 86),Z6014,(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨(R Z2344 u125 125),(R Z7415 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3722⟩,⟨⟨Z387,Z5441,Z387,Z387⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6542 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 Z2645 116),Z7778,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4030 u12 12)⟩,⟨⟨Z647,(R Z5563 u93 93),Z647,Z647⟩,⟨Z1767,Z6814,Z1767,Z1767⟩,(R u126 (R u121 Z2998 121) 126),(R Z4788 u12 12)⟩,⟨⟨(R u86 (R u84 Z902 84) 86),(R Z5670 u100 100),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u121 Z2126 121),(R Z7079 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3415,Z4945⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5371,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u30 Z1294 30),(R Z6130 u28 28),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2402,(R Z7530 u28 28),Z2402,Z2402⟩,Z3780⟩,⟨⟨(R Z462 u12 12),(R Z5476 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1603 u93 93),Z6662,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u117 Z2757 117),Z4291⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5591 u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6848,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,(R u121 Z3059 121),(R (R (R Z4814 u12 12) u93 93) u100 100)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5692 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2183,Z7146,Z2183,Z2183⟩,Z3472,(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5021 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R Z5789 u107 107),(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,⟨Z2248,Z7223,Z2248,Z2248⟩,Z3613⟩,⟨⟨Z295,Z5397,Z295,Z295⟩,⟨Z1384,Z6350,Z1384,Z1384⟩,⟨(R u104 Z2482 104),(R Z7689 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3858⟩,⟨⟨(R Z514 u12 12),(R Z5515 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1694 65),(R Z6738 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2878,(R Z4510 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5622 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1957,(R Z6933 u80 80),Z1957,Z1957⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4839 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5335 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z5958,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,(R (R Z7297 u28 28) u80 80),Z2295,Z2295⟩,Z3665⟩,⟨⟨Z334,(R (R Z5422 u93 93) u107 107),Z334,Z334⟩,⟨(R u84 Z1437 84),Z6438,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7745 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3931⟩,⟨⟨Z588,(R Z5534 u93 93),Z588,Z588⟩,⟨Z1743,(R (R Z6783 u28 28) u80 80),Z1743,Z1743⟩,(R u121 Z2952 121),(R (R Z4737 u12 12) u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z5653 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z2076 104),(R Z6994 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3373,(R (R Z4873 u12 12) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5354 u100 100) u107 107),Z88,Z88⟩,⟨(R u84 Z1226 84),Z6046,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u126 Z2377 126),(R Z7436 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3737⟩,⟨⟨(R u65 Z415 65),(R (R Z5445 u100 100) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1558,(R Z6566 u28 28),Z1558,Z1558⟩,⟨Z2665,Z7814,Z2665,Z2665⟩,(R Z4076 u100 100)⟩,⟨⟨Z652,(R Z5569 u93 93),Z652,Z652⟩,⟨Z1787,(R Z6829 u28 28),Z1787,Z1787⟩,(R u57 Z3021 57),(R Z4792 u12 12)⟩,⟨⟨(R u84 Z906 84),(R (R Z5674 u100 100) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2145,Z7099,Z2145,Z2145⟩,Z3425,Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5377,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1322,(R Z6174 u80 80),Z1322,Z1322⟩,⟨Z2423,(R Z7568 u28 28),Z2423,Z2423⟩,Z3789⟩,⟨⟨Z476,Z5485,Z476,Z476⟩,⟨(R u30 Z1609 30),Z6706,(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4371 u93 93)⟩,⟨⟨Z705,(R Z5596 u100 100),Z705,Z705⟩,⟨(R Z1894 u53 53),Z6857,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4818 u12 12) u93 93)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5700 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2188,Z7152,Z2188,Z2188⟩,Z3501,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z5801 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R Z7250 u28 28),Z2256,Z2256⟩,Z3637⟩,⟨⟨(R u7 Z314 7),Z5402,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1421,Z6370,Z1421,Z1421⟩,⟨Z2507,Z7701,Z2507,Z2507⟩,Z3862⟩,⟨⟨Z522,(R Z5520 u93 93),Z522,Z522⟩,⟨(R u65 Z1701 65),Z6744,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z4562⟩,⟨⟨Z773,Z5629,Z773,Z773⟩,⟨(R u104 Z1965 104),(R Z6939 u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3321,(R (R Z4847 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5341,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z5974,Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7355 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3675⟩,⟨⟨(R u7 Z339 7),(R Z5429 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1443,Z6498,Z1443,Z1443⟩,⟨(R Z2611 u118 118),(R Z7751 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z3973 u12 12)⟩,⟨⟨(R Z597 u80 80),(R Z5546 u93 93),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1757,(R Z6796 u28 28),Z1757,Z1757⟩,(R u121 Z2957 121),(R Z4745 u12 12)⟩,⟨⟨(R u65 Z849 65),(R Z5657 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z7031,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,Z3382,(R Z4893 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5358 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),Z6074,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R (R Z7446 u28 28) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3759⟩,⟨⟨(R u65 Z424 65),(R Z5452 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1586,Z6606,Z1586,Z1586⟩,(R u116 Z2697 116),Z4098⟩,⟨⟨Z657,(R Z5576 u93 93),Z657,Z657⟩,⟨(R (R Z1814 u100 100) u103 103),Z6835,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u57 Z3031 57),(R Z4797 u12 12)⟩,⟨⟨Z928,(R (R Z5679 u100 100) u107 107),Z928,Z928⟩,⟨(R (R Z2161 u46 46) u58 58),Z7120,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3441,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5382 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1339 u94 94),(R Z6194 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2443,(R Z7589 u28 28),Z2443,Z2443⟩,Z3824⟩,⟨⟨Z480,Z5494,Z480,Z480⟩,⟨(R (R Z1654 u94 94) u128 128),Z6718,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2832,(R Z4399 u93 93)⟩,⟨⟨(R u7 Z714 7),Z5601,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u117 Z1905 117),Z6866,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z3205 126),(R (R Z4823 u12 12) u93 93)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5730,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2200,Z7160,Z2200,Z2200⟩,Z3517,Z4990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4995 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5754 u107 107),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2210,(R Z7194 u80 80),Z2210,Z2210⟩,Z3546⟩,⟨⟨(R Z270 u22 22),(R Z5388 u107 107),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1361,(R Z6294 u80 80),Z1361,Z1361⟩,⟨(R (R Z2453 u103 103) u107 107),(R Z7596 u28 28),(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3829⟩,⟨⟨Z486,Z5508,Z486,Z486⟩,⟨(R u1 Z1663 1),Z6725,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2856,(R Z4470 u100 100)⟩,⟨⟨(R u7 Z723 7),Z5610,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6898,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R Z3233 u61 61) u64 64),(R Z4831 u12 12)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5328 u93 93) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z5835,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2284,Z7268,Z2284,Z2284⟩,Z3649⟩,⟨⟨(R u71 Z320 71),Z5409,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1430,Z6398,Z1430,Z1430⟩,⟨(R u121 Z2542 121),Z7729,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3880⟩,⟨⟨(R Z544 u107 107),(R (R Z5525 u93 93) u100 100),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1723,Z6756,Z1723,Z1723⟩,(R u57 Z2940 57),(R Z4614 u107 107)⟩,⟨⟨(R Z783 u12 12),Z5638,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1993 7),Z6963,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3341,(R Z4861 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5346,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1210 86),Z5998,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2334,(R Z7403 u80 80),Z2334,Z2334⟩,Z3713⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5437,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6530,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u116 Z2640 116),(R Z7767 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4014 u12 12) u107 107)⟩,⟨⟨Z629,(R (R Z5556 u93 93) u107 107),Z629,Z629⟩,⟨(R Z1762 u100 100),Z6810,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4785 u12 12) u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z5664 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z2115 121),Z7065,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3390,Z4942⟩⟩,⟨⟨⟨Z141,Z5365,Z141,Z141⟩,⟨(R u121 Z1277 121),Z6114,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2394 126),(R Z7468 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3775⟩,⟨⟨Z440,Z5470,Z440,Z440⟩,⟨(R Z1600 u93 93),Z6642,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4268 u100 100)⟩,⟨⟨Z683,(R Z5588 u100 100),Z683,Z683⟩,⟨Z1827,(R Z6844 u28 28),Z1827,Z1827⟩,(R u121 Z3048 121),(R Z4808 u12 12)⟩,⟨⟨Z969,(R Z5687 u100 100),Z969,Z969⟩,⟨Z2175,(R Z7136 u28 28),Z2175,Z2175⟩,Z3469,(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5001 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),Z5772,(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨Z2244,(R Z7217 u28 28),Z2244,Z2244⟩,Z3564⟩,⟨⟨Z291,Z5394,Z291,Z291⟩,⟨Z1373,(R Z6318 u80 80),Z1373,Z1373⟩,⟨(R (R Z2477 u46 46) u64 64),Z7611,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3837⟩,⟨⟨Z490,(R (R Z5512 u93 93) u107 107),Z490,Z490⟩,⟨(R u1 Z1675 1),(R Z6733 u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u117 Z2866 117),(R Z4486 u100 100)⟩,⟨⟨(R u71 Z746 71),Z5616,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1952 104),(R Z6922 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3257,(R Z4836 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5332 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),Z5860,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2292 u100 100) u107 107),Z7275,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3658⟩,⟨⟨(R u71 Z328 71),(R (R Z5419 u93 93) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1434 84),Z6418,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7741 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3885⟩,⟨⟨Z581,(R (R Z5530 u93 93) u100 100),Z581,Z581⟩,⟨Z1732,Z6761,Z1732,Z1732⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4689⟩,⟨⟨(R u1 Z819 1),Z5646,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 Z2070 104),Z6984,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3355,(R Z4866 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5351,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 (R u84 Z1221 84) 86),Z6018,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨(R Z2345 u125 125),(R Z7416 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3725⟩,⟨⟨(R u1 Z389 1),Z5442,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z6546 u28 28),Z1553,Z1553⟩,⟨(R u116 Z2646 116),Z7799,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4038 u12 12)⟩,⟨⟨(R Z649 u93 93),(R Z5564 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1768,Z6817,Z1768,Z1768⟩,Z3018,(R Z4789 u12 12)⟩,⟨⟨(R u86 (R u84 Z903 84) 86),(R Z5671 u100 100),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u121 Z2128 121),Z7088,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3417,Z4946⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5373 u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u30 Z1305 30),Z6134,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2404,Z7535,Z2404,Z2404⟩,Z3782⟩,⟨⟨Z469,(R Z5478 u107 107),Z469,Z469⟩,⟨Z1604,Z6670,Z1604,Z1604⟩,(R u117 Z2761 117),Z4306⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5592 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6849,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,Z3071,(R (R Z4815 u12 12) u93 93)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5695 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2185,Z7148,Z2185,Z2185⟩,Z3489,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5027 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5793 u107 107),Z1129,Z1129⟩,⟨Z2250,Z7240,Z2250,Z2250⟩,Z3632⟩,⟨⟨(R u7 Z305 7),Z5398,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1386,Z6358,Z1386,Z1386⟩,⟨(R u104 Z2485 104),(R Z7690 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3859⟩,⟨⟨(R Z515 u12 12),(R Z5516 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1695 65),Z6740,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z4514⟩,⟨⟨(R Z754 u80 80),(R Z5623 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1959,(R Z6935 u80 80),Z1959,Z1959⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z4840 u12 12) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5337 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),Z5962,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2306,(R Z7300 u80 80),Z2306,Z2306⟩,Z3666⟩,⟨⟨(R u7 Z335 7),(R Z5424 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1438 84),Z6446,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7747 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3935⟩,⟨⟨(R Z593 u80 80),(R Z5539 u93 93),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1744,(R Z6786 u80 80),Z1744,Z1744⟩,(R u121 Z2953 121),(R Z4738 u12 12)⟩,⟨⟨(R u1 Z827 1),(R (R Z5654 u100 100) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6997 u28 28),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,Z3375,(R (R Z4874 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5355 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1228,(R Z6062 u28 28),Z1228,Z1228⟩,⟨(R u126 Z2380 126),(R Z7437 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3752⟩,⟨⟨(R u65 Z418 65),(R Z5446 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,Z6570,Z1560,Z1560⟩,⟨(R u116 Z2693 116),Z7827,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4082⟩,⟨⟨Z653,(R Z5570 u93 93),Z653,Z653⟩,⟨Z1788,Z6831,Z1788,Z1788⟩,(R u57 Z3022 57),(R Z4793 u12 12)⟩,⟨⟨(R u86 Z907 86),(R (R Z5675 u100 100) u107 107),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2151,Z7100,Z2151,Z2151⟩,Z3427,Z4951⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5379,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1328,Z6178,Z1328,Z1328⟩,⟨Z2430,(R Z7578 u28 28),Z2430,Z2430⟩,Z3818⟩,⟨⟨Z477,Z5486,Z477,Z477⟩,⟨Z1614,Z6713,Z1614,Z1614⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u7 Z707 7),(R Z5597 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1897 u53 53),Z6860,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4819 u12 12) u93 93)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5705 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2194,Z7154,Z2194,Z2194⟩,Z3503,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1139 7),(R Z5805 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2259,(R Z7253 u28 28),Z2259,Z2259⟩,Z3642⟩,⟨⟨(R u7 Z316 7),Z5403,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1422 84),Z6374,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),Z7708,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3863⟩,⟨⟨Z525,(R (R Z5521 u93 93) u100 100),Z525,Z525⟩,⟨(R u65 Z1703 65),Z6745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R u104 Z2910 104) 116),Z4566⟩,⟨⟨Z774,Z5632,Z774,Z774⟩,⟨Z1968,(R Z6940 u80 80),Z1968,Z1968⟩,Z3323,(R (R Z4848 u12 12) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5342,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5978,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7370,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R u7 Z340 7),(R Z5431 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1450 30),Z6502,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2613,(R Z7753 u28 28),Z2613,Z2613⟩,(R Z3974 u12 12)⟩,⟨⟨(R Z598 u80 80),(R Z5548 u93 93),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1758,Z6800,Z1758,Z1758⟩,(R u121 Z2961 121),(R Z4746 u12 12)⟩,⟨⟨Z859,(R Z5658 u100 100),Z859,Z859⟩,⟨Z2083,Z7045,Z2083,Z2083⟩,Z3384,(R Z4897 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5360 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1265 121),Z6086,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2388 126),(R (R Z7449 u28 28) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3760⟩,⟨⟨(R u65 Z427 65),(R Z5453 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1588,Z6614,Z1588,Z1588⟩,(R u116 (R u84 Z2699 84) 116),Z4114⟩,⟨⟨(R u30 Z658 30),(R Z5579 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z6839 u28 28),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R u57 Z3032 57),(R Z4798 u12 12)⟩,⟨⟨(R Z938 u20 20),(R Z5680 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7121,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3443,(R (R Z4967 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5383 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1340 u94 94),Z6202,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z7590 u28 28),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3825⟩,⟨⟨Z482,Z5496,Z482,Z482⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6720,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z2850,(R Z4415 u93 93)⟩,⟨⟨(R u7 Z716 7),Z5602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u117 Z1914 117),Z6878,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R Z4824 u12 12) u93 93)⟩,⟨⟨(R u84 Z1017 84),Z5736,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2204,Z7167,Z2204,Z2204⟩,Z3519,(R Z4991 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21809 ok21809)
