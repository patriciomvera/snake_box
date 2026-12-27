import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s35704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 7453340371076686266388) (lf 57349)) (node (lf 15235080355) (lf 1026937272601968724) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 9150566939844758159404) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 1103486372243030036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13490069641) (lf 3359103) (lf 8191246163922941165590) (lf 13490069641)) (node (lf 103365905588364) (lf 1144000075715018776) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448843) (lf 8633941017687197483062) (lf 5436448843) (lf 5436448843)) (node (lf 15973613744) (lf 5682227753418909384712) (lf 15973613744) (lf 15973613744))) (node (node (lf 9731940489) (lf 1008892087498440732) (lf 101166210678822) (lf 9731940489)) (node (lf 1098981675319574676) (lf 1035947767908483096) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 186922681532436) (lf 9371954901322555981888) (lf 186922681532436) (lf 186922681532436)) (node (lf 140204310257855) (lf 6494019600652427411464) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10537361555) (lf 1053942377691824182) (lf 891817186803892286) (lf 10537361555)) (node (lf 69823216672799) (lf 9150539909450900865052) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913288357932668928030) (lf 8412697198885266473044) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211553) (lf 7305586270103599759372) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335429) (lf 3473755) (lf 1071938082557460500) (lf 1335429)) (node (lf 10847144912193109417990) (lf 1117012563415990362) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490512067) (lf 864790089602433076) (lf 13490512067) (lf 13490512067)) (node (lf 1925227) (lf 1103489671180615706) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 98965375057944) (lf 7453250302382673575962) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 954862082686615576) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 8412670160794827784246) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7010429355525432049672) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 900814492534374444) (lf 909828291207708714) (lf 14161191059)) (node (lf 105015642841239) (lf 1144042956669141016) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005335) (lf 8265096218100487585864) (lf 14967005335) (lf 14967005335)) (node (lf 3162371) (lf 909828288926007304) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 1035933476740448320) (lf 8781560015069509140550) (lf 103914386186381)) (node (lf 140200551833775) (lf 9150638988642703196188) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510338129) (lf 8634085152666482901082) (lf 6510338129) (lf 6510338129)) (node (lf 3309867) (lf 7305676342096147333132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 7453232285785140805654) (lf 2483101701)) (node (lf 12349390984) (lf 1035953267949748324) (lf 12349390984) (lf 12349390984)) (node (lf 57729259970569) (lf 1008905279020564532) (lf 57729259970569) (lf 57729259970569)) (node (lf 827469) (lf 1103489672657010736) (lf 827469) (lf 827469))) (node (node (lf 647179) (lf 123154362794008) (lf 101166210138148) (lf 647179)) (node (lf 1450159) (lf 105558217064472) (lf 1450159) (lf 1450159)) (node (lf 53331750412365) (lf 7822320312737077985344) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040055) (lf 7453160220494521352200) (lf 2040055) (lf 2040055))) (node (node (lf 117110136283283) (lf 864790088797028363) (lf 7305766433879904206896) (lf 117110136283283)) (node (lf 12953526453) (lf 9371756723147742019612) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 9150611991234194735176) (lf 16711950537) (lf 16711950537)) (node (lf 3227913) (lf 8781532959386884407304) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 1026930672914726919) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 7379562415175108132908) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 8634112179761805312100) (lf 15369789603) (lf 15369789603)) (node (lf 3473719) (lf 7674755338759085572108) (lf 3473719) (lf 3473719)))) (node (node (node (lf 73735) (lf 3482023) (lf 909828289865531414) (lf 73735)) (node (lf 8633859947400709554314) (lf 1117021359509012586) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 8412724202890844700724) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943791) (lf 1103490773510832196) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695879) (lf 774704907143184412) (lf 999907975236206628) (lf 1695879)) (node (lf 12148170899) (lf 116553870311448) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 8043735284817523802176) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 765686706262540296) (lf 2105589) (lf 2105589))) (node (node (lf 10256632915856673923078) (lf 1053941278180196404) (lf 104465953521726) (lf 10256632915856673923078)) (node (lf 103366039781530) (lf 900805692481929244) (lf 103366039781530) (lf 103366039781530)) (node (lf 990912328639266970) (lf 1117012562409111628) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 666609713080860684) (lf 3162391) (lf 3162391))) (node (node (lf 6509797393) (lf 123151745384455) (lf 6509797393) (lf 6509797393)) (node (lf 8338874188302428700867) (lf 1008900880974053420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16376438980) (lf 1103490769484300296) (lf 16376438980) (lf 16376438980)) (node (lf 3342661) (lf 765693303332306964) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 882786897804951572) (lf 548869)) (node (lf 29140078338083) (lf 1117009264881107028) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 8634103141776224976940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108012517094375590) (lf 134700107366420) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 221195) (lf 3473791) (lf 8191264178321450680342) (lf 221195)) (node (lf 4228259887) (lf 900814488306286616) (lf 4228259887) (lf 4228259887)) (node (lf 5436448837) (lf 8412616117599299239990) (lf 5436448837) (lf 5436448837)) (node (lf 974899) (lf 6493884492663606050824) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 1026906486276390940) (lf 7453376409769309945894) (lf 14026940553)) (node (lf 34638307581975) (lf 1026943867054456856) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295802005) (lf 9371972915721065496640) (lf 14295802005) (lf 14295802005)) (node (lf 1153061708849987774) (lf 7453250292487068925960) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14698143899) (lf 900825487919087680) (lf 909831585313407038) (lf 14698143899)) (node (lf 12953575607) (lf 8486484144393913319452) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 9150593983432754987092) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 8781325796003048243212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3244383) (lf 7453178242589612261398) (lf 1335431)) (node (lf 15503515811) (lf 1026943867054456843) (lf 15503515811) (lf 15503515811)) (node (lf 15503777987) (lf 8486367063997741006900) (lf 15503777987) (lf 15503777987)) (node (lf 13355938164155175485482) (lf 134703462531108) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 6346382602072256233604) (lf 105557411430411) (lf 882806692369694746) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 1035926877187244056) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929465414) (lf 8412697182392592056374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007269) (lf 7674512142180183867400) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 94567328743468) (lf 7453340383171314171946) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 774704902915325980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716375) (lf 9150539933640156676168) (lf 16577716375) (lf 16577716375)) (node (lf 3252619) (lf 1071957875511640072) (lf 3252619) (lf 3252619))) (node (node (lf 846763051944411276) (lf 1116998270033264704) (lf 8781650087062056714310) (lf 846763051944411276)) (node (lf 4362592305) (lf 810742496027377708) (lf 4362592305) (lf 4362592305)) (node (lf 15101321425) (lf 9371972930014716657754) (lf 15101321425) (lf 15101321425)) (node (lf 3244337) (lf 765688909446594572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 7305676347593705472022) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1117018060974129252) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101532530700077023240) (lf 1116991671688069172) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 69826438324327) (lf 134702926594110) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647215) (lf 125353386082328) (lf 93465468026916) (lf 647215)) (node (lf 1450157) (lf 1035933474257109016) (lf 1450157) (lf 1450157)) (node (lf 101553310987325458780586000) (lf 8486403099391829803072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783927) (lf 8781325793804024987656) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136283269) (lf 900818890849321012) (lf 7674728336952530599984) (lf 117110136283269)) (node (lf 1116998273120780468) (lf 8486322014807327686684) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154224275530) (lf 9371981927318366765128) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 891787499989942280) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 1035937874518523976) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 8265006130714777223212) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 9371999957110039068772) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 5682272796012252938260) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3506547) (lf 7305766419586253045782) (lf 1122439)) (node (lf 3288703019) (lf 1144042956669141003) (lf 3288703019) (lf 3288703019)) (node (lf 99739700883462732043010058) (lf 9371954894725486215220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718415) (lf 134703328591940) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 819740903416971292) (lf 111057654333476) (lf 7600842271574581133446)) (node (lf 1466531) (lf 128649974611992) (lf 1466531) (lf 1466531)) (node (lf 14295916739) (lf 8634031095177303195712) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 999873890375467016) (lf 2007229) (lf 2007229))) (node (node (lf 819742003734659206) (lf 1144013270459334708) (lf 909835988728627270) (lf 819742003734659206)) (node (lf 1548461) (lf 8633977032190565351452) (lf 1548461) (lf 1548461)) (node (lf 14832853149) (lf 1053965465221333068) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 828743704692031500) (lf 3293463) (lf 3293463))) (node (node (lf 6510092313) (lf 126450682920971) (lf 6510092313) (lf 6510092313)) (node (lf 55531042054213) (lf 1116987273641558060) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 134699302060040) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 81370840072212) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 891794097059708948) (lf 548875)) (node (lf 55528894275589) (lf 1144030862041055243) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 9150620983040286703660) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 134702523662358) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 100064618266635) (lf 8781587010278994346006) (lf 1269899)) (node (lf 7449468971) (lf 1008900880973791256) (lf 7449468971) (lf 7449468971)) (node (lf 12248998395249496195084) (lf 981884780365316150) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023669) (lf 8190984947447971807240) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1053928084040663068) (lf 7674755353052736733222) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1144037459110920216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728663) (lf 954873077803089992) (lf 1728663) (lf 1728663)) (node (lf 17249067233) (lf 7231916385199915925512) (lf 17249067233) (lf 17249067233))) (node (node (lf 1946378261) (lf 954868679756480523) (lf 8191246189211708604484) (lf 1946378261)) (node (lf 140200686117047) (lf 8634085118581622439964) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587355) (lf 9150611997831264501844) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 7453178237092054122508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3375457) (lf 792716001010810902) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1053965465221333003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 8043681235024925491252) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 1103490771497566246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 774704907278172292) (lf 9060319256) (lf 7453340374375221149722) (lf 774704907278172292)) (node (lf 35737416605713) (lf 900819985864507416) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 8486529194683838267446) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 675614713312362504) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122323) (lf 1026915282369413164) (lf 891806191687614506) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 8486276978811053899804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745097) (lf 8634058121173113978952) (lf 1745097) (lf 1745097)) (node (lf 3350935) (lf 7674701293364533772296) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 109960491532360) (lf 8781587038866296668234) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 8486313016404165951532) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821457) (lf 9372063002007264231514) (lf 17248821457) (lf 17248821457)) (node (lf 3391797) (lf 909828289194442764) (lf 3391797) (lf 3391797)))) (node (node (node (lf 78582687194285503361908741) (lf 3506539) (lf 7231916392896497319958) (lf 78582687194285503361908741)) (node (lf 10994736874783047434250) (lf 1144039658134208523) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 110514274869385) (lf 8412670159695316156468) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538450182190) (lf 134704134553680) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1302673) (lf 128651921014808) (lf 111063023042596) (lf 1302673)) (node (lf 1581233) (lf 109956263641112) (lf 1581233) (lf 1581233)) (node (lf 14027448521) (lf 954868679756578880) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 6493947543058389352456) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 981883683873701940) (lf 891809490222497840) (lf 954862087049461892)) (node (lf 12684976283) (lf 7822284264148849655836) (lf 12684976283) (lf 12684976283)) (node (lf 122610379350227) (lf 1008922871206674508) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326221) (lf 909801898499457032) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 1117002668079775816) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 900814488574951468) (lf 13624713411) (lf 13624713411)) (node (lf 6778806341) (lf 1103463281693196296) (lf 6778806341) (lf 6778806341)) (node (lf 3408193) (lf 7453160227091591118868) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3424633) (lf 7305793441184017317910) (lf 1122313)) (node (lf 3288703013) (lf 900805692213133336) (lf 3288703013) (lf 3288703013)) (node (lf 129207314800843) (lf 9371972909123995729972) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773452495) (lf 1103503967784779846) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473613) (lf 900805692213133323) (lf 828759099599880230) (lf 3288473613)) (node (lf 169328347856916) (lf 1008922871206674456) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728659) (lf 8412697187890150195264) (lf 1728659) (lf 1728659)) (node (lf 69826438225983) (lf 7010510420318724866056) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677893641) (lf 900819990360948790) (lf 936859785516154954) (lf 1677893641)) (node (lf 12953559197) (lf 1035913683047907356) (lf 12953559197) (lf 12953559197)) (node (lf 1008927827197329564) (lf 1053967664244621388) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315))) (node (node (lf 10625756967207314882576) (lf 136348770959436) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 97926090784102505085681668) (lf 8412670155297269645356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1103475376589717516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424585) (lf 6494019607249497178132) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 909808495569223700) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 1026940568519524363) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 8412535051706494795828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621353597059760200) (lf 1103503964563554326) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957921293) (lf 94567060045848) (lf 6494001596149522546714) (lf 24740957921293)) (node (lf 11879702699) (lf 1116987273641295896) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 1053942375476985910) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 6124985639985762959368) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 810742494416699403) (lf 7305703380186586021930) (lf 5570224147)) (node (lf 105015777091751) (lf 1144039658134208536) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 1035937872303718472) (lf 2023623) (lf 2023623)) (node (lf 17249018049) (lf 792708308187611144) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279038238836817932) (lf 1008911876090232843) (lf 999906876395864132) (lf 1279038238836817932)) (node (lf 12819292319) (lf 8634103132980131954716) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 9371981933915436531796) (lf 17114587343) (lf 17114587343)) (node (lf 3162411) (lf 828753600296828940) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 82470351699990) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 1117015862219309152) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 8633977045384704884788) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207784521898) (lf 1103512761730449446) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385041) (lf 116557561364504) (lf 8781541976481743814682) (lf 385041)) (node (lf 1369129474381430800) (lf 1026920777309929496) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14966972615) (lf 9150620988537844842550) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 828744803935240200) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 1116987274916986924) (lf 8781559999676346351658) (lf 46732801187861)) (node (lf 136901614297269) (lf 8043591149838238384156) (lf 136901614297269) (lf 136901614297269)) (node (lf 2040009) (lf 8634085142770878251080) (lf 2040009) (lf 2040009)) (node (lf 3547567) (lf 7453367386077380771848) (lf 3547567) (lf 3547567))) (node (node (lf 253975) (lf 954873081494143048) (lf 253975) (lf 253975)) (node (lf 9445602264933595545776) (lf 8264961094718503436332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181492323) (lf 9150621011627589025888) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 7453376395475658784780) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3260783) (lf 792716004769005590) (lf 10000375941)) (node (lf 15772000427) (lf 1117019160485757030) (lf 15772000427) (lf 15772000427)) (node (lf 14027399365) (lf 9371900851529957670964) (lf 14027399365) (lf 14027399365)) (node (lf 110621361574202983892762670) (lf 1103489673596534846) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 136347495104523) (lf 909831583300042788) (lf 1433739)) (node (lf 3691421747) (lf 1026930672914726936) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 1035933474257207360) (lf 15101206673) (lf 15101206673)) (node (lf 25233924200) (lf 7453178234893030866952) (lf 25233924200) (lf 25233924200))) (node (node (lf 30238247673875) (lf 1008905279020367883) (lf 909823888732012592) (lf 30238247673875)) (node (lf 12013887643) (lf 8486367050803601473564) (lf 12013887643) (lf 12013887643)) (node (lf 122610245001371) (lf 1117009263874179148) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 999873891047030792) (lf 3260687) (lf 3260687))) (node (node (lf 6510092319) (lf 119852807847943) (lf 6510092319) (lf 6510092319)) (node (lf 14161600707) (lf 8633977040986658373676) (lf 14161600707) (lf 14161600707)) (node (lf 6778560549) (lf 1103478674856214536) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 6125012668180596998164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 882787997316579350) (lf 9740205138888510980100)) (node (lf 103365905588394) (lf 1026906483658555416) (lf 103365905588394) (lf 103365905588394)) (node (lf 1053962173398212746) (lf 9150639001836842729524) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040730801) (lf 134705073422430) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957257) (lf 954848888546885643) (lf 891813892429758502) (lf 5435957257)) (node (lf 103916265447573) (lf 1117009263874179096) (lf 103916265447573) (lf 103916265447573)) (node (lf 186922681647172) (lf 8412724209487914467392) (lf 186922681647172) (lf 186922681647172)) (node (lf 141304358887615) (lf 7674593206973476683784) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10404368998033204142090) (lf 1008906381149601846) (lf 114361558171728) (lf 10404368998033204142090)) (node (lf 1564735) (lf 8043735265026314502172) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 1117019159478976588) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391773) (lf 8781316788803793485836) (lf 3391773) (lf 3391773))) (node (node (lf 2885984291) (lf 981901273039798283) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 8265123224305089069100) (lf 117111478853827) (lf 117111478853827)) (node (lf 127008828350631) (lf 1103473178103300116) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244363) (lf 7453277320681902964756) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 7305793440084505690132) (lf 90117)) (node (lf 12013887651) (lf 1053958870097805396) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 8412724198492798189612) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 1103489670777962516) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 900799099506311300) (lf 3383707) (lf 891795196571336726) (lf 900799099506311300)) (node (lf 1433647) (lf 810742494416699416) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 900819986133090358) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753461969072) (lf 630578717038575624) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 11879456909) (lf 1008892084880637963) (lf 1071957877524906022) (lf 11879456909)) (node (lf 1098981675520925844) (lf 1053962166686400536) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14295916741) (lf 8486529200181396406336) (lf 14295916741) (lf 14295916741)) (node (lf 140203773386943) (lf 828755799051681800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407060603027) (lf 1116992772206690358) (lf 8781541996272953114686) (lf 120407060603027)) (node (lf 11732417495893667069982) (lf 9371900838335818137628) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913288357382577569822) (lf 8634058127770183745620) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 7453160222693544607756) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597573) (lf 3490139) (lf 6125012669280108625942) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1117012562409111563) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520195) (lf 8043645206227906461748) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960523) (lf 1103492969715548186) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743109) (lf 100064618266648) (lf 7305703371390492999706) (lf 95117487743109)) (node (lf 12819226795) (lf 981883680853491736) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 8486457137089800208438) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7231790284410349322248) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 94563100622855) (lf 936849888971980842) (lf 10403111059)) (node (lf 105015642742935) (lf 6641602571436743295004) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161600663) (lf 8412670170690432434248) (lf 14161600663) (lf 14161600663)) (node (lf 3187075) (lf 936849886690279432) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 1053947874981527616) (lf 936857581124190278) (lf 121506572230797)) (node (lf 140200551833759) (lf 9371999917527620468764) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818512) (lf 9371954915616207143002) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326251) (lf 7453250294686092181516) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 7674593214670058078230) (lf 4630585349)) (node (lf 101166882275464) (lf 1053967664244621319) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729796874249) (lf 1026919677798481972) (lf 57729796874249) (lf 57729796874249)) (node (lf 827437) (lf 1103490772168654896) (lf 827437) (lf 827437))) (node (node (lf 385031) (lf 123151744958475) (lf 909818389160312868) (lf 385031)) (node (lf 12953460911) (lf 954868679756480536) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412361) (lf 8043681241621995257920) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 7674521149379438624776) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 864790093830291508) (lf 7453340386469849055280) (lf 99516339626117)) (node (lf 136902151184565) (lf 7379517370382741323804) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354475966664) (lf 9371972920119112007752) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260681) (lf 7453376393276635529224) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 1026930675263766600) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 864785691555921964) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 9150621013826612281444) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 8191264172823892541452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3359091) (lf 936849887629803542) (lf 188423)) (node (lf 1417261) (lf 1117021358502264843) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8486511179185817124916) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 1103492972534120516) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433759) (lf 810733703893778460) (lf 108858631045156) (lf 1433759)) (node (lf 1499315) (lf 119852807847960) (lf 1499315) (lf 1499315)) (node (lf 6107586627) (lf 8265096213702441074752) (lf 6107586627) (lf 6107586627)) (node (lf 2105565) (lf 792708304429416456) (lf 2105565) (lf 2105565))) (node (node (lf 10256632915856606773254) (lf 1116991672695062580) (lf 891820490707484740) (lf 10256632915856606773254)) (node (lf 104465551409306) (lf 8265042150715703230492) (lf 104465551409306) (lf 104465551409306)) (node (lf 999919527894007962) (lf 1144034160575987788) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 6124985642184786214924) (lf 3211543) (lf 3211543))) (node (node (lf 6510092317) (lf 123151745384459) (lf 6510092317) (lf 6510092317)) (node (lf 1613893) (lf 1026915279751970860) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1103492968507588616) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 792714901499183124) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3244369) (lf 7453376399873705295892) (lf 286727)) (node (lf 55528894275619) (lf 1117009263874179083) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 9150611975841031946284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 1103512760522489876) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 352267) (lf 3506559) (lf 909809595080851478) (lf 352267)) (node (lf 7449485359) (lf 94563100622872) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 8486403093894271664182) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 7010393326728413020168) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 1035913685531148316) (lf 7674737338654227218470) (lf 14027202705)) (node (lf 65424633159703) (lf 1035951066443415576) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 9150620994035402981440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061708313116862) (lf 7674611221371986198536) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14698111123) (lf 105562176585792) (lf 936853183077679166) (lf 14698111123)) (node (lf 12953575599) (lf 9150566931048665137180) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862863) (lf 9371954912317672259668) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227941) (lf 6272586616372495335436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3277151) (lf 8191048005539336503318) (lf 1597575)) (node (lf 12282355879) (lf 1026943869671735392) (lf 12282355879) (lf 12282355879)) (node (lf 15503843527) (lf 8633941016587685855284) (lf 15503843527) (lf 15503843527)) (node (lf 131407411962059) (lf 16442523684) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 702640716170477700) (lf 105562444922904) (lf 891813891624452122) (lf 702640716170477700)) (node (lf 16040583343) (lf 1053941275965161496) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 8412724203990356328502) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 8191020976244990836744) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 954857684640038923) (lf 7453367404769078444074) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 7822194192156302082076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577519767) (lf 9371900862525073948744) (lf 16577519767) (lf 16577519767)) (node (lf 3260675) (lf 7231979435594699227144) (lf 3260675) (lf 3260675))) (node (node (lf 990878240020267148) (lf 1144019867529101376) (lf 1071965570348154950) (lf 990878240020267148)) (node (lf 175926223028272) (lf 7822230229749414133804) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821471) (lf 8634112174264247173210) (lf 17248821471) (lf 17248821471)) (node (lf 3260721) (lf 7453277316283856453644) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 7453250300183650320406) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1117018059967332363) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532530700077006856) (lf 1144013269854945332) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438324271) (lf 134703329247300) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81605370723245044590002182) (lf 125353654517784) (lf 909823886718533668) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 1053947873035026456) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396576851988690042896) (lf 8633977051981774651456) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 693629111821877256) (lf 2023655) (lf 2023655))) (node (node (lf 810733704834072708) (lf 98961147199499) (lf 882802290967740464) (lf 810733704834072708)) (node (lf 12819341483) (lf 8633895967397272535068) (lf 12819341483) (lf 12819341483)) (node (lf 1558297154224275482) (lf 9150639012831959007304) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 8781541966586139164680) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 1035937874786959432) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 8412580083304722071596) (lf 5570617411) (lf 5570617411)) (node (lf 15772442787) (lf 9372063007504822370404) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 6272568606372032331796) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3252619) (lf 7453340372176197894166) (lf 1237127)) (node (lf 24741897609229) (lf 1144050653854679160) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 8486529193584326639668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718383) (lf 1103512763743715396) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 864776894657298443) (lf 114356189265956) (lf 1187857)) (node (lf 1466515) (lf 136347495530520) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 74773770305544) (lf 1810621) (lf 1810621))) (node (node (lf 1677910037) (lf 864791193073483830) (lf 936857586492899398) (lf 1677910037)) (node (lf 1548445) (lf 9150485866255372320796) (lf 1548445) (lf 1548445)) (node (lf 15101305045) (lf 1117015860944044108) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231))) (node (node (lf 6510092305) (lf 128649974611979) (lf 6510092305) (lf 6510092305)) (node (lf 55531042086981) (lf 1144008871808434220) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 1103512759717183496) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293511) (lf 828753600833699860) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 8781541973183208931348) (lf 286739)) (node (lf 10773348923200854310916) (lf 1008926169741606919) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 9150638997438796218412) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 1103489670912180246) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 85770966892568) (lf 999881587628425238) (lf 1400971)) (node (lf 4228243495) (lf 1026915279751708696) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 1008906378532192310) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 5534689829625983565832) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1116978478555529244) (lf 8191264187117543702566) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 1035953265466703896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827015) (lf 981894675969966152) (lf 1827015) (lf 1827015)) (node (lf 17249067201) (lf 7305703361494888349704) (lf 17249067201) (lf 17249067201))) (node (node (lf 1946378253) (lf 954868683447631936) (lf 891820485338775620) (lf 1946378253)) (node (lf 140200686117039) (lf 9150593952646429409308) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070879) (lf 9371972926716181774420) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 101164465291276) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3408225) (lf 891795194289356822) (lf 1335443)) (node (lf 12416589991) (lf 1053965467436007520) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 8265042163909842763828) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139978) (lf 1103492970520854566) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 139275) (lf 5100470283) (lf 8191210137324945391642) (lf 139275)) (node (lf 11215908654132681342992) (lf 100060658843672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 8634103147273783115830) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 6124994647185017716744) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004497941) (lf 1035922481624170540) (lf 7674755355251759988778) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 8633850931400998748188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040021) (lf 9150566955237920948296) (lf 2040021) (lf 2040021)) (node (lf 3449251) (lf 8191210127429340741640) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651824268) (lf 954873077803057159) (lf 8781650089261079969866) (lf 990895282651824268)) (node (lf 141300197744825) (lf 8633886968994110799916) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 8486529217773582450784) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 7305766414088694906892) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3539307) (lf 7305703369191469744150) (lf 9463472261)) (node (lf 11745468587) (lf 1144039659006836836) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 8486457135990288580660) (lf 14027399367) (lf 14027399367)) (node (lf 13503516619794991923246) (lf 134705074077790) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 128649974185995) (lf 114361557975076) (lf 1433745)) (node (lf 1450129) (lf 954873077803057176) (lf 1450129) (lf 1450129)) (node (lf 15101206735) (lf 981890277923455040) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161192) (lf 828747002958528520) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7822230220957683957892) (lf 981883680853491723) (lf 8781541988576371720240) (lf 7822230220957683957892)) (node (lf 12819259563) (lf 8043645193033766928412) (lf 12819259563) (lf 12819259563)) (node (lf 122610379350171) (lf 1026937269984591948) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 8781559980984648679432) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 1144024265575612488) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 7822320301741961707564) (lf 14161584323) (lf 14161584323)) (node (lf 7047258181) (lf 1103464381204840456) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 7674521155976508391444) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 7453367393773962166294) (lf 40133852274697)) (node (lf 3288702989) (lf 85767007469592) (lf 3288702989) (lf 3288702989)) (node (lf 129207314768067) (lf 8634112153373526245428) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372022478413690945710) (lf 134703462809670) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5435957261) (lf 85767007469579) (lf 7453277330577507614758) (lf 5435957261)) (node (lf 169328347742228) (lf 1026937269984591896) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569923) (lf 8634058116775067467840) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 7231871349203642138632) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 100060658843655) (lf 999910180299456586) (lf 1269787)) (node (lf 12685058221) (lf 1053928081825824796) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1117018059967332428) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7674512144379207122956) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207314849808) (lf 139647037456460) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 97926681079912863791333380) (lf 8486457131592242069548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 1103490769752735756) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457353) (lf 7453250299084138692628) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 8781559987581718446100) (lf 1106053)) (node (lf 56628540203047) (lf 1026940571136852058) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 8486322028001467220020) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196222757368004680) (lf 134700241584150) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217805837) (lf 94560952975371) (lf 828753601236353050) (lf 42334217805837)) (node (lf 11879702695) (lf 1144008871808172056) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 1144014369366573110) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 6272559592575707807752) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 819749693805658123) (lf 7453277332776530870314) (lf 10134659219)) (node (lf 105015777091735) (lf 1117019159478976536) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 1053952271081635912) (lf 1630359) (lf 1630359)) (node (lf 2105569) (lf 855785093397463048) (lf 2105569) (lf 2105569))) (node (node (lf 86322065875085) (lf 1026926277217255488) (lf 7674755370644922777670) (lf 86322065875085)) (node (lf 17114325175) (lf 9371972895929856196636) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 9150639019429028773972) (lf 17114587295) (lf 17114587295)) (node (lf 3195179) (lf 7305658327697637818380) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1071939182068531222) (lf 1089541)) (node (lf 101166882275464) (lf 1144037459715145824) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259986953) (lf 9150485879449511854132) (lf 57729259986953) (lf 57729259986953)) (node (lf 876645) (lf 1103490771766001706) (lf 876645) (lf 876645))) (node (node (lf 647185) (lf 119855827861528) (lf 7674755346455666966554) (lf 647185)) (node (lf 11879702701) (lf 1053942375476805656) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 9371981917422762115126) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 7010438362724686807048) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 1144008871808172043) (lf 891813893100847152) (lf 83418980732527781374738436)) (node (lf 12953526455) (lf 8412526031313100505116) (lf 12953526455) (lf 12953526455)) (node (lf 15101239497) (lf 9371954905720602493000) (lf 15101239497) (lf 15101239497)) (node (lf 3383707) (lf 7674728314962298044424) (lf 3383707) (lf 3383707))) (node (node (lf 516127) (lf 981894678989979720) (lf 516127) (lf 516127)) (node (lf 1153027620231151792) (lf 8412535047308448284716) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504023779) (lf 9371981940512506298464) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 7674737324360576057356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 8781442895090918227990) (lf 13221601413)) (node (lf 129204361715875) (lf 1117019160754192486) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912455598217) (lf 8412697181293080428596) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943847) (lf 1103490773108179006) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695883) (lf 136348770959384) (lf 909834881834975268) (lf 1695883)) (node (lf 12282405043) (lf 1035937872303685656) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322158224) (lf 1053947873035124800) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130745) (lf 7674539163777948139528) (lf 16712130745) (lf 16712130745))) (node (node (lf 30238650343447) (lf 1026919677798285323) (lf 8781560002974881234992) (lf 30238650343447)) (node (lf 104466222563498) (lf 8633941003393546321948) (lf 104466222563498) (lf 104466222563498)) (node (lf 999920078253867210) (lf 1144030862041055308) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 1071931485487693832) (lf 3293455) (lf 3293455))) (node (node (lf 1946361873) (lf 119855827861580) (lf 1946361873) (lf 1946361873)) (node (lf 15235342531) (lf 9371846803936382615596) (lf 15235342531) (lf 15235342531)) (node (lf 13134550210374361710628) (lf 134702523547656) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178821) (lf 6272586620770541846548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143287027277830) (lf 3187075) (lf 8781532967083465801750) (lf 9740205143287027277830)) (node (lf 96768634470540) (lf 1035913683047514136) (lf 96768634470540) (lf 96768634470540)) (node (lf 1053962173196812426) (lf 9371999930721760002100) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248690353) (lf 134706147213416) (lf 17248690353) (lf 17248690353))) (node (node (lf 401425) (lf 954848892238331932) (lf 909828290939273254) (lf 401425)) (node (lf 1098981675520925874) (lf 1144030862041055256) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 186922681647124) (lf 8486511185782886891584) (lf 186922681647124) (lf 186922681647124)) (node (lf 141304358756543) (lf 8191102041038283653128) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10404368998033136959498) (lf 1008906378532012043) (lf 7305793463174249873470) (lf 10404368998033136959498)) (node (lf 35738356211759) (lf 8265096193911231774748) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 1144040757645852748) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440925) (lf 675616912335618060) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 1008922873824018516) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 8412697176895033917484) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 1103475377126588436) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260747) (lf 891813891221798932) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 7453367392674450538516) (lf 155653)) (node (lf 15235113123) (lf 1053958868151468043) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276696404162) (lf 8634085127377715462188) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720846502) (lf 1103490770289606676) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1138699) (lf 3408255) (lf 8781541974282720559126) (lf 1138699)) (node (lf 3288719403) (lf 819749693805658136) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 7822320307239519846454) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181573296) (lf 6124949611188743929864) (lf 17181573296) (lf 17181573296))) (node (node (lf 14026940557) (lf 1008892087766876188) (lf 7453340380972290916390) (lf 14026940557)) (node (lf 1499191) (lf 1117012562409111576) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 8634103152771341254720) (lf 14832804037) (lf 14832804037)) (node (lf 1153061708850118878) (lf 7231889363602151653384) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14698127515) (lf 1116992772475125814) (lf 7674755366246876266558) (lf 14698127515)) (node (lf 11732696719620923834398) (lf 8265123215508996046876) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321435) (lf 8412724220483030745172) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 7674521151578461880332) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138823) (lf 3539291) (lf 7010456384819777716246) (lf 1138823)) (node (lf 11745419427) (lf 1117012563684425818) (lf 11745419427) (lf 11745419427)) (node (lf 127007486189767) (lf 8265006135112823734324) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 134701314785316) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293082253) (lf 100059182202891) (lf 7453277323980437848090) (lf 95118293082253)) (node (lf 16040452267) (lf 1008905279020367896) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 9371900852629469298742) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 7305577260705321746440) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013723795) (lf 94567060308012) (lf 999900283755282474) (lf 12013723795)) (node (lf 135802505322647) (lf 7084324429206577840156) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716423) (lf 8486457146985404858440) (lf 16577716423) (lf 16577716423)) (node (lf 3195139) (lf 999900281473581064) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 1053947873035026443) (lf 8781587036667273412678) (lf 103914386137229)) (node (lf 9371810785588483047582) (lf 7084360466799689891884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321437) (lf 8634103167064992415834) (lf 15101321437) (lf 15101321437)) (node (lf 3178801) (lf 7674611223571009454092) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 8781397859094644441110) (lf 1409392645)) (node (lf 12349472904) (lf 1053967666190827620) (lf 12349472904) (lf 12349472904)) (node (lf 12101532530700077023300) (lf 1035926877187440692) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 630829) (lf 1103503966308384816) (lf 630829) (lf 630829))) (node (node (lf 385055) (lf 123154631229464) (lf 101166478606372) (lf 385055)) (node (lf 12953460909) (lf 981890277923356696) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 8191029983444245594120) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 900818890580885556) (lf 7305793455477668479024) (lf 117108525670533)) (node (lf 16711622837) (lf 819740899189112860) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 8634112164368642523208) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 7674737322161552801800) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 1026930672914726923) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 7822284272944942678060) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 9371981942711529554020) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 909804097522712588) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 3391859) (lf 101165136936982) (lf 319495)) (node (lf 26941055131685) (lf 1117021359777448042) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 8634085131775761973300) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 1103496271069052996) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 810733698323546123) (lf 1071965570347876388) (lf 1695903)) (node (lf 12282388643) (lf 125351037075480) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 8412670166292385923136) (lf 1745107) (lf 1745107)) (node (lf 2105533) (lf 891787497707962376) (lf 2105533) (lf 2105533))) (node (node (lf 12282159251) (lf 1116991671687872523) (lf 936856486981271620) (lf 12282159251)) (node (lf 1581245) (lf 8412616103305648078876) (lf 1581245) (lf 1581245)) (node (lf 15101305051) (lf 1026943867054456908) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 6272559594774731063308) (lf 3227927) (lf 3227927))) (node (node (lf 4362280977) (lf 125351037075467) (lf 4362280977) (lf 4362280977)) (node (lf 46734412161093) (lf 1035922479140929580) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 1103496267042521096) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 909808493555646484) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 7674737328758622568468) (lf 155659)) (node (lf 29140078338053) (lf 1117009265149542484) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276495052932) (lf 9371972904725949218860) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 134700241027094) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 3539327) (lf 8781559988681230073878) (lf 614411)) (node (lf 3154468903) (lf 954857684640038936) (lf 3154468903) (lf 3154468903)) (node (lf 5436448781) (lf 8633977046484216512566) (lf 5436448781) (lf 5436448781)) (node (lf 679987) (lf 7305541231908302716936) (lf 679987) (lf 679987))) (node (node (lf 936845489248239752) (lf 1053928083772227612) (lf 891803992664358950) (lf 936845489248239752)) (node (lf 11437260579116744491030) (lf 1053965465221333016) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827027) (lf 9150639008433912496192) (lf 1827027) (lf 1827027)) (node (lf 17249067257) (lf 8191120055436793167880) (lf 17249067257) (lf 17249067257))) (node (node (lf 8043492070650799079562) (lf 105558217064459) (lf 7453376426261984362564) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 8412724189696705167388) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862815) (lf 8486529211176512684116) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162407) (lf 828747003226963980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3318163) (lf 8781343815899115896854) (lf 1204363)) (node (lf 15503581351) (lf 1035951068658057312) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 9371810779537410097204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962027) (lf 134706147213348) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 774698310208405636) (lf 109960223064088) (lf 909828290133966874) (lf 774698310208405636)) (node (lf 1450033) (lf 1116991671687872536) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 8634085132875273601078) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 666607518621007880) (lf 2007221) (lf 2007221))) (node (node (lf 7748434236364146507923) (lf 1008900880973791243) (lf 7453376411968333201450) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 8264916049926136627228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568218308758) (lf 8265123239698251857992) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3318163) (lf 7305766411889671651336) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651873428) (lf 1144019866924613643) (lf 8191291228506517274698) (lf 990895282651873428)) (node (lf 106115691421881) (lf 8264952087519248678956) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490641) (lf 9150621008329054142554) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 792710507210866700) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 7674611229068567592982) (lf 4630683653)) (node (lf 10994736874783114616842) (lf 1117018061242564708) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 114912455614661) (lf 8043735278220454035508) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291535) (lf 134703463465030) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 126452897726488) (lf 96764002959396) (lf 1187979)) (node (lf 12953460909) (lf 1116998268757737496) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502292496) (lf 9150485886046581620800) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781943) (lf 6125012661583527231496) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 954862086109429812) (lf 7453376415266868084784) (lf 954848892909928580)) (node (lf 12819341467) (lf 7379562406379015110684) (lf 12819341467) (lf 12819341467)) (node (lf 1558297154224209946) (lf 9372062992111659581512) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 7674755336560062316552) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 1053952273028038728) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 8486367059599694495788) (lf 6644359235) (lf 6644359235)) (node (lf 8634112179769926238370) (lf 9150639029324633423974) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3375481) (lf 8191210135125922136086) (lf 1368199)) (node (lf 3020251149) (lf 1144050654123114616) (lf 3020251149) (lf 3020251149)) (node (lf 99740291233317385788735498) (lf 8634103146174271488052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485287) (lf 1103492972668338246) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1140957193) (lf 864776899690758172) (lf 828755801064947750) (lf 1140957193)) (node (lf 1482805) (lf 139646433067032) (lf 1482805) (lf 1482805)) (node (lf 1794259) (lf 9371900858127027437632) (lf 1794259) (lf 1794259)) (node (lf 140753864720572) (lf 6272640657369000624136) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 13745439023113) (lf 864791188308672523) (lf 108864000032838) (lf 13745439023113)) (node (lf 12953559221) (lf 981870486714155036) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1144037459110920268) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395))) (node (node (lf 10625612833327407104016) (lf 128652189450316) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 46734412128261) (lf 8043735273822407524396) (lf 46734412128261) (lf 46734412128261)) (node (lf 56631493189671) (lf 1103463281961631756) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 7453232284685629177876) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 7674755343157132083220) (lf 548883)) (node (lf 10773348927598900822020) (lf 1008926169741606923) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630151012419) (lf 9371999926323713490988) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500738633) (lf 1103490770423824406) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1663115) (lf 85763786211339) (lf 1071939182069088278) (lf 1663115)) (node (lf 7449468967) (lf 1035922479140667416) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 1026920777310109750) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 5682263782215928414216) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 1116978477548142603) (lf 8781559997477323096102) (lf 5570207763)) (node (lf 11437512784544503480342) (lf 1053967664244621336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023647) (lf 1008916274136842312) (lf 2023647) (lf 2023647)) (node (lf 2105593) (lf 7453277314084833198088) (lf 2105593) (lf 2105593))) (node (node (lf 15944730714125) (lf 981890277923356683) (lf 8781541999571487998020) (lf 15944730714125)) (node (lf 140200686117023) (lf 9371954881531346681884) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 8634112170965712289876) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 909804095509135372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3440993) (lf 909809593067274262) (lf 1597587)) (node (lf 11879637129) (lf 1117015861950873696) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 8412616116499787612212) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857656139946) (lf 1103496269055787046) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 139271) (lf 9328754712) (lf 7453376403172240179226) (lf 139271)) (node (lf 1369121227842879504) (lf 954863182198259736) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966972619) (lf 9150611981338590085174) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 6272568599774962565128) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 1053936880133685292) (lf 8191264189316566958122) (lf 46731190542357)) (node (lf 106115288719541) (lf 7379508363183486566428) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843401) (lf 8412724213885960978504) (lf 1843401) (lf 1843401)) (node (lf 3457285) (lf 855758702970912776) (lf 3457285) (lf 3457285))) (node (node (lf 1302559) (lf 954873081225707592) (lf 999913473465630800) (lf 1302559)) (node (lf 141300197744817) (lf 9150395803058917769260) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 8634103170363527299168) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 7453340366678639755276) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 7453277321781414592534) (lf 10000343173)) (node (lf 11611234467) (lf 1053968763756265483) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614601) (lf 8634031088580233429044) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538449985582) (lf 16443179112) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695889) (lf 128652189450264) (lf 12348882980) (lf 1695889)) (node (lf 12953460881) (lf 981894675969933336) (lf 12953460881) (lf 12953460881)) (node (lf 15101206729) (lf 1008911876090331200) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161192) (lf 7010456377123196321800) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 954862087519248516) (lf 1008905279020367879) (lf 7674755358550294872112) (lf 954862087519248516)) (node (lf 12819259547) (lf 8265006121918684200988) (lf 12819259547) (lf 12819259547)) (node (lf 121510733373595) (lf 1035944469373550668) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 8191291192222633558024) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 116557292929100) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 8412616112101741101100) (lf 15235326147) (lf 15235326147)) (node (lf 7047258149) (lf 134699301502984) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 8191029990041315360788) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 7674728322658879438870) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 954848888546885656) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982089117834) (lf 9150620987438333214772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248936145) (lf 1103512763877933126) (lf 17248936145) (lf 17248936145))) (node (node (lf 139273) (lf 85771235721244) (lf 855785095410728998) (lf 139273)) (node (lf 103916265447603) (lf 1035944469373550616) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569875) (lf 9150566950839874437184) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 7305658325498614562824) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10404098780955983101962) (lf 100060658843659) (lf 111063023288394) (lf 10404098780955983101962)) (node (lf 12685058205) (lf 1116978477548535836) (lf 12685058205) (lf 12685058205)) (node (lf 53332690034767) (lf 1144039658134208588) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 8191020978444014092300) (lf 3293467) (lf 3293467))) (node (node (lf 1335331) (lf 139646433067019) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 8634031084182186917932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 134699570495500) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490121) (lf 7674611227969055965204) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 936830093333495828) (lf 1138821)) (node (lf 10846928735012479320070) (lf 1053962168632688730) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736546106405347334) (lf 9150404814656219037748) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1621361843598311496) (lf 1103512760656707606) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 80999653353768227677749252) (lf 94567328481304) (lf 7453232287984164061210) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 900818886352863256) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 8043735279319965663286) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 6493920521460625080328) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 819749699509993516) (lf 792726999885283370) (lf 10403094675)) (node (lf 101717107859607) (lf 1144040757645852696) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 1117002666804346952) (lf 2023575) (lf 2023575)) (node (lf 2105537) (lf 882806691161735176) (lf 2105537) (lf 2105537))) (node (node (lf 103914386186389) (lf 1026926274868150283) (lf 8191264204709729747014) (lf 103914386186389)) (node (lf 17114325167) (lf 8634112140179386712092) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 9371999948313946046548) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244331) (lf 7453232280287582666764) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3391845) (lf 6494001593950499291158) (lf 872488965)) (node (lf 12349472934) (lf 1035953265466703879) (lf 12349472934) (lf 12349472934)) (node (lf 57729796874309) (lf 9371846808334429126708) (lf 57729796874309) (lf 57729796874309)) (node (lf 876621) (lf 134701583761450) (lf 876621) (lf 876621))) (node (node (lf 253963) (lf 119852807421963) (lf 8191264180520473935898) (lf 253963)) (node (lf 106114751783085) (lf 1144014369366392856) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 9371999931821271629878) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 7231799291609604079624) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516339626131) (lf 1144008872681259052) (lf 909828291610361904) (lf 99516339626131)) (node (lf 136902151184567) (lf 8633886960198017777692) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950549) (lf 8486529204579442917448) (lf 16711950549) (lf 16711950549)) (node (lf 3178761) (lf 8191237149027105013768) (lf 3178761) (lf 3178761))) (node (node (lf 778271) (lf 981894675969933323) (lf 778271) (lf 778271)) (node (lf 1153027620231119024) (lf 8633895976193365557292) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772459235) (lf 9150639026026098540640) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 891789699013197836) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 882806692101259286) (lf 13221666949)) (node (lf 15772016811) (lf 1144040758250029158) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 8486484157588052852788) (lf 13490495625) (lf 13490495625)) (node (lf 17114718443) (lf 1103503967247908926) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302663) (lf 139647037456408) (lf 909835981346619428) (lf 1302663)) (node (lf 1482931) (lf 1053952271081603096) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 1116998268757835840) (lf 1728595) (lf 1728595)) (node (lf 17249018041) (lf 693629116385280008) (lf 17249018041) (lf 17249018041))) (node (node (lf 84022336846697872777953286) (lf 1026919680415924276) (lf 891817192172601406) (lf 84022336846697872777953286)) (node (lf 104466222563482) (lf 9150449837458353291292) (lf 104466222563482) (lf 104466222563482)) (node (lf 999920078253867162) (lf 1026940568519524428) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 5534689831825006821388) (lf 3326223) (lf 3326223))) (node (node (lf 4362313753) (lf 119852807847947) (lf 4362313753) (lf 4362313753)) (node (lf 14161633475) (lf 954857684640301100) (lf 14161633475) (lf 14161633475)) (node (lf 134155788370116) (lf 1103486371437723656) (lf 134155788370116) (lf 134155788370116)) (node (lf 3195205) (lf 7305604288900155785236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9731907717) (lf 3219847) (lf 7453376400973216923670) (lf 9731907717)) (node (lf 846773498580123788) (lf 1053928081825431576) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8634058124478159274122) (lf 864791189114060854) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181819088) (lf 5460866824533992112136) (lf 17181819088) (lf 17181819088))) (node (node (lf 663569) (lf 981870486713761803) (lf 936849888703545382) (lf 663569)) (node (lf 9002857885867424759956) (lf 1008926169741606936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 8634085138372831739968) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310388959) (lf 747672311913824264) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10671595675) (lf 1026920777309929483) (lf 7453376422963449479230) (lf 10671595675)) (node (lf 69823350956087) (lf 8412670146501176623132) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 1117021358502264908) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 6272568601973985820684) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 1026937269984591879) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 8486484153190006341676) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 1103478675661520916) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 909828289731313684) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 7674728321559367811092) (lf 286725)) (node (lf 1017911383730471075) (lf 1053958870366240852) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 954873085387358340) (lf 8486529189186280128556) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071983720075411622) (lf 1103503964429336596) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 106507) (lf 3441023) (lf 7674755344256643710998) (lf 106507)) (node (lf 3288719399) (lf 864785690750451736) (lf 3288719399) (lf 3288719399)) (node (lf 5167996941) (lf 8265042165009354391606) (lf 5167996941) (lf 5167996941)) (node (lf 974931) (lf 6272523563778688778248) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 1026906483658555403) (lf 882796793409601574) (lf 11879456905)) (node (lf 30239992635415) (lf 1144034160575987736) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803989) (lf 9150611986836148224064) (lf 14832803989) (lf 14832803989)) (node (lf 1153061708850118846) (lf 7305676339897124077576) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10671579283) (lf 900825487650652224) (lf 8191264200311683235902) (lf 10671579283)) (node (lf 96114251527134608588390430) (lf 8412697168098940895260) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114603743) (lf 8634085149367948017748) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 675616916899020812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3162463) (lf 7305604289999667413014) (lf 1204359)) (node (lf 12282290339) (lf 1026943869403299936) (lf 12282290339) (lf 12282290339)) (node (lf 15503794375) (lf 8412580087702768582708) (lf 15503794375) (lf 15503794375)) (node (lf 61030076604459) (lf 16443179044) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 105562176487448) (lf 8781442897289941483546) (lf 95118293049477)) (node (lf 12819226791) (lf 1026919677798285336) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 8265123229802647207990) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7453151213295266594824) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 94563100622859) (lf 7305766430581369323562) (lf 14161207443)) (node (lf 135801968320663) (lf 7379472334386467536924) (lf 135801968320663) (lf 135801968320663)) (node (lf 14966907031) (lf 8634031099575349706824) (lf 14966907031) (lf 14966907031)) (node (lf 3227907) (lf 101164197412872) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 1116998269764829248) (lf 999907975907491910) (lf 121506572181645)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 9150612001129799385178) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211569) (lf 8191120057635816423436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 6494019608349008805910) (lf 2483134469)) (node (lf 1400875) (lf 1053967664244621323) (lf 1400875) (lf 1400875)) (node (lf 12101532526851584983048) (lf 1053941275965358132) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1957999) (lf 134701986414640) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 125351036649479) (lf 909820588183601188) (lf 647199)) (node (lf 11879686289) (lf 1026926274868150296) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 8412616123096857378880) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089207) (lf 675614717875765256) (lf 2089207) (lf 2089207))) (node (node (lf 117110136348821) (lf 900818886352863243) (lf 7453367408067613327408) (lf 117110136348821)) (node (lf 16711688377) (lf 8412535038512355262492) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 9150620998433449492552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 8191246156226359771144) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 1026930675532202056) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 8043645201829859950636) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 9150639028225121796196) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8781559983183671934988) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3424627) (lf 1071957876451164182) (lf 581639)) (node (lf 26941055131661) (lf 1144042957273284714) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829174300739) (lf 9150593965840568942644) (lf 58829174300739) (lf 58829174300739)) (node (lf 16040911023) (lf 1103503967650562116) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 810733704162213916) (lf 999910174259494948) (lf 1695919)) (node (lf 12282388627) (lf 126450682920984) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 8486457142587358347328) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 909801896485879816) (lf 2007261) (lf 2007261))) (node (node (lf 12282224791) (lf 1116991672963498036) (lf 107764488405060) (lf 12282224791)) (node (lf 1548469) (lf 8486403079600620503068) (lf 1548469) (lf 1548469)) (node (lf 14832853205) (lf 1035951066443415628) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 6493920523659648335884) (lf 3277079) (lf 3277079))) (node (node (lf 6509764625) (lf 125353654517836) (lf 6509764625) (lf 6509764625)) (node (lf 55530505183301) (lf 1053936877918847020) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 1103503963624030216) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 936830091722522644) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 8191246162823429537812) (lf 286731)) (node (lf 55528894341157) (lf 1144030862645379156) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276696404100) (lf 8634112148975479734316) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500755045) (lf 1103473178237517846) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 9059893259) (lf 936831192845123606) (lf 1155211)) (node (lf 4228243499) (lf 981879282806915096) (lf 4228243499) (lf 4228243499)) (node (lf 5167947789) (lf 9371846809433940754486) (lf 5167947789) (lf 5167947789)) (node (lf 1666396739890462770) (lf 7453115184498247565320) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 1053928081825431563) (lf 8781541983078813581350) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1117015860944044056) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728711) (lf 9371999937318829768768) (lf 1728711) (lf 1728711)) (node (lf 2105599) (lf 765686710423339016) (lf 2105599) (lf 2105599))) (node (node (lf 1286173) (lf 954868683179196480) (lf 7674737355146901635140) (lf 1286173)) (node (lf 17114341567) (lf 8486511165991677591580) (lf 17114341567) (lf 17114341567)) (node (lf 14967070927) (lf 8634103163766457532500) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 7305604284502109274124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3342687) (lf 765694402843934742) (lf 1335435)) (node (lf 15503646887) (lf 1035951068926492768) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 900818886621462580) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 134702523793446) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 774704907479523466) (lf 109960491499544) (lf 936849887898239002) (lf 774704907479523466)) (node (lf 35737416622125) (lf 1144013269854748696) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 9371954895824997842998) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 5682272789415183171592) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1026915279751708683) (lf 7674737340853250474026) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8412490002516081475612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843413) (lf 8412697192288196706376) (lf 1843413) (lf 1843413)) (node (lf 3326211) (lf 7453340364479616499720) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873420) (lf 109960223096904) (lf 936859780147445834) (lf 990895282651873420)) (node (lf 106115691421873) (lf 8412526040109193527340) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305041) (lf 9150639022727563657306) (lf 15101305041) (lf 15101305041)) (node (lf 3375413) (lf 891813890684928012) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 828759098526138390) (lf 4630814725)) (node (lf 10994736873683535806474) (lf 1144039658738401380) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13490512069) (lf 8265096207105371308084) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 134703731900490) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187975) (lf 126453166161944) (lf 108863999754276) (lf 1187975)) (node (lf 11879686289) (lf 1144019866924613656) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 9371846814931498893376) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023607) (lf 6272586614173472079880) (lf 2023607) (lf 2023607))) (node (node (lf 954862087519248530) (lf 954862086377865268) (lf 7674737344151785357360) (lf 954862087519248530)) (node (lf 12685041835) (lf 864776895462899740) (lf 12685041835) (lf 12685041835)) (node (lf 1558295504352788506) (lf 981901273039798348) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 8191264170624869285896) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 1117002667811340360) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8633941012189639344172) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 9372063008604333998182) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 7305586274501646270484) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3408249) (lf 855766399552307222) (lf 1630343)) (node (lf 26941055082509) (lf 774704900767711256) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206509461699) (lf 9150611980239078457396) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994799) (lf 1103496271203270726) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 139277) (lf 900805696441352220) (lf 7453250308979743342630) (lf 139277)) (node (lf 169328347856932) (lf 981901273039798296) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728707) (lf 8265123235300205346880) (lf 1728707) (lf 1728707)) (node (lf 2089087) (lf 828753600028393480) (lf 2089087) (lf 2089087))) (node (node (lf 1677910025) (lf 900819990092513334) (lf 1071965575314260038) (lf 1677910025)) (node (lf 12953559213) (lf 1026906483658948636) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1035953265466703948) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163))) (node (node (lf 10625756948515482959888) (lf 136347495530507) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 97926681115943860034904130) (lf 8265096202707324796972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 61029808136231) (lf 1103466580496564236) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408201) (lf 8191102047635353419796) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 8191264177221939052564) (lf 548899)) (node (lf 1368103) (lf 1026940570868416602) (lf 1368103) (lf 1368103)) (node (lf 12027628456416746422278) (lf 8264961099116549947444) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1621361843598311524) (lf 1103496267982045206) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1155085) (lf 85771235328024) (lf 909811792090529818) (lf 1155085)) (node (lf 7449600047) (lf 1053936877918584856) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 1035927976699068470) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 666607514057605128) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 936839988938145830) (lf 1812127763)) (node (lf 101717107957911) (lf 1117018059967332376) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826967) (lf 1026930672914759752) (lf 1826967) (lf 1826967)) (node (lf 17249018081) (lf 7674638242969750470664) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946329101) (lf 1008911878707740736) (lf 936856481612562500) (lf 1946329101)) (node (lf 12819292335) (lf 8486529180390187106332) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612319) (lf 9150621005030519259220) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326247) (lf 76972793561100) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3490145) (lf 936831191234150422) (lf 1597603)) (node (lf 12416508041) (lf 1117015860944044043) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874311) (lf 8486403092794760036404) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857655943338) (lf 134701315325990) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 253969) (lf 116557292929048) (lf 7674737332057157451802) (lf 253969)) (node (lf 11215908654132681342992) (lf 981884780365135896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 9371972910223507357750) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 6493929528659879837704) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801155093) (lf 1116987273641295883) (lf 909820590197129258) (lf 46732801155093)) (node (lf 12416639157) (lf 810733699934355484) (lf 12416639157) (lf 12416639157)) (node (lf 2040033) (lf 8486511190180933402696) (lf 2040033) (lf 2040033)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795))) (node (node (lf 253979) (lf 954873077803057163) (lf 1071971067906293840) (lf 253979)) (node (lf 869299194305118384) (lf 819749695282135084) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040483) (lf 9371972933313251541088) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 882782499758440460) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3244399) (lf 7674638250666331865110) (lf 13221568645)) (node (lf 129204227498147) (lf 1053968765970890854) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490512009) (lf 9150539922645040398388) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538181550126) (lf 134706147819630) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302667) (lf 136348502523928) (lf 891817184522125348) (lf 1302667)) (node (lf 1466419) (lf 1008916274136809496) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 1026926274868248640) (lf 14027399313) (lf 14027399313)) (node (lf 25233924214) (lf 7305604282303086018568) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 1008905281637974068) (lf 8191264192615101841456) (lf 1237015)) (node (lf 12819194011) (lf 8412580074508629049372) (lf 12819194011) (lf 12819194011)) (node (lf 122610245066907) (lf 1053958868151468108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 936823496263729160) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459926) (lf 116553870311435) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13624729795) (lf 8486403088396713525292) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1103473177297993736) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 675621314945531924) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 8191237156723686408214) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 981870486713761816) (lf 103915728511117) (lf 103915728511117)) (node (lf 1053955576127045770) (lf 9371981916323250487348) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248936113) (lf 134704133898320) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288473609) (lf 954848891969896476) (lf 882806693175001126) (lf 3288473609)) (node (lf 101716973740181) (lf 1053958868151468056) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 9371927879724791709760) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 7453232278088559411208) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85232590831888008332066826) (lf 954863185621057590) (lf 1071967774337515594) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 1144000075715411996) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701915) (lf 1053968763756265548) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 666609717644263436) (lf 3326235) (lf 3326235))) (node (node (lf 2617548835) (lf 981901276059746388) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 9150539918246993887276) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 134700106809364) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 765693307493105684) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 999880488116797460) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1053962168901124186) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 7379562419573154644020) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598295112) (lf 1103475377529241626) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 81000833945388945089052676) (lf 98965106622488) (lf 8781397861293667696666) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 98961147199512) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 8265096208204882935862) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 828743704423596040) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 864785690750451723) (lf 891813892698193962) (lf 12013707411)) (node (lf 105015642841255) (lf 1117021358502264856) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005383) (lf 1144024264971223112) (lf 14967005383) (lf 14967005383)) (node (lf 17248821441) (lf 891813890416492552) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230805) (lf 1035933476472012864) (lf 909835983359918150) (lf 121506572230805)) (node (lf 17114325151) (lf 9150620974244193681436) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 8412724223781565628506) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 828755799320117260) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 828753600967917590) (lf 1409359877)) (node (lf 11812520072) (lf 1035953265466703883) (lf 11812520072) (lf 11812520072)) (node (lf 44535120437257) (lf 981883680853688372) (lf 44535120437257) (lf 44535120437257)) (node (lf 876589) (lf 134702523875376) (lf 876589) (lf 876589))) (node (node (lf 385035) (lf 119856096296984) (lf 936833391868379162) (lf 385035)) (node (lf 11879702701) (lf 900825483422728216) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 900825483691229248) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7305586267904576503816) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 864790093561856052) (lf 101166881767472) (lf 117108525670547)) (node (lf 16711622839) (lf 9150395794262824747036) (lf 16711622839) (lf 16711622839)) (node (lf 16711852233) (lf 8634103157169387765832) (lf 16711852233) (lf 16711852233)) (node (lf 3211529) (lf 882780300735184904) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 1008916276754251848) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620096901296) (lf 9150404810258172526636) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369789635) (lf 9371999954911015813216) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 8781541968785162420236) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3342703) (lf 891813891356016662) (lf 1105927)) (node (lf 15771984035) (lf 1144040758518464614) (lf 15771984035) (lf 15771984035)) (node (lf 14027399305) (lf 8634058110177997701172) (lf 14027399305) (lf 14027399305)) (node (lf 16040943823) (lf 134702925938750) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433735) (lf 774704900767711243) (lf 936857579513495588) (lf 1433735)) (node (lf 12148170915) (lf 1144024264971190296) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1144019866924712000) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 747672307484622856) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256524826167014998022) (lf 1053941277911760948) (lf 909831590682116158) (lf 10256524826167014998022)) (node (lf 104466222497946) (lf 9371810766343270563868) (lf 104466222497946) (lf 104466222497946)) (node (lf 999920078253801626) (lf 1053962166686400588) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 5682263784414951669772) (lf 3195157) (lf 3195157))) (node (node (lf 6509797401) (lf 119856096297036) (lf 6509797401) (lf 6509797401)) (node (lf 15235375299) (lf 981879282807177260) (lf 15235375299) (lf 15235375299)) (node (lf 16376439010) (lf 1103489669972656136) (lf 16376439010) (lf 16376439010)) (node (lf 3227973) (lf 7453178241490100633620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490004101) (lf 3416479) (lf 7674737329858134196246) (lf 13490004101)) (node (lf 103365704237196) (lf 1116978477548142616) (lf 103365704237196) (lf 103365704237196)) (node (lf 44535388921925) (lf 8412580088802280210486) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181819056) (lf 5534653800828964536328) (lf 17181819056) (lf 17181819056))) (node (node (lf 5436219409) (lf 981870490002604060) (lf 999900283486847014) (lf 5436219409)) (node (lf 1098979476296319124) (lf 1026940568519524376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1531270608053633044) (lf 9150593972437638709312) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310388927) (lf 8781397851398063046664) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407194837147) (lf 1026920779927552054) (lf 7674737351848366751806) (lf 120407194837147)) (node (lf 69823216672815) (lf 8634031075386093895708) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658228184424664121374) (lf 1144042956669141068) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 6493929530858903093260) (lf 3178785) (lf 3178785))) (node (node (lf 12013854883) (lf 1026937269984591883) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 8634058105779951190060) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 134702523645972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 101165002719252) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p35704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d36034934c8eb31d64065534d8a6a020a975c06525d54d2e032830924e14d2608584ad01d14d1e08584af01d14d160fb821ca6870ea40f653418612492299fc08b24e54cf6169932aa4531f8c39e4753819648a43a9533b858203a299cd2630fc94c361e4930ca4e349c40655337851a492299ac10b26614cce3f287f790fa1fda998c093053203a223cc09508f14cbe03080cb0ea621ec39e8079000e492a996c2cf01d11f9e22189b08eaf032c3a9875710f621ac39e87e700ee002420b532781961d4c3ab887b10d61cf43f39327082d11f604a847ca65701b414d80e8a65310fc2645323838202249915327801201e2992c30924a94c8e08b9321861249ca98fc251002605d298ed2ad0f394c2607b849d26114c6624a806107924c6298dc061263310e420c531781ee128c2f49308a62b0414140475d8eba032a989c0cb0ea621ec39e8078a62314242a1530f80c205bc0af530d8c4e11b28eac5a123a94c2e956880aa61310ec394c0610e514c1e13282b2a60b1d4c065472381960ea439153038872133a980c2630569492e925821e90cb21fc432868ea5ff0f3c97ec509080d4bde03092f6a5f74ab43d452f980c201ea97bc04100e94bd60b780f5050e4952979c06124894bc60308043088201da977c0f725db0ea415c52818b42133a92ac061250220b43ca821d0026001c92a528180c21d143b49280a4e349c411047c990b61f22975c117037e022c184817525ae4ba693a8770a4bf0064065925f0e494b9e41687a0a5cb0a7c33947df90d61f7a971c11b256d1fb63e687eca5c31d540655261819649840ba51d58196133c8ea8752a5bf0a7c33e52dda55e07b296dc06101da027403b92d9a55a1d3296bc11702b909260458248a5ab032c2ba81f0a5a7216c3cf52d1901a1f343a852cf8f4220b43a752cda59a2aac62a813516794b369668133026e2dfa966caf7027229f291ec4df24791cde39b8816a5971ac436a52c9910a207643f881c90e321cc438475b8eb6032a408c87f10214b1e0b582f0a58b0a9433f51eb8f3247ac159522fa45e0bba961c2d107754b0616883b8a57f1ee43ec88790dad2206441888124614af625880e8a57712f42ce52b982021e3295bc06b03a20c6c0b452b58196497c3cd52b390f61e62958c86b0f214abe3c192ad90d61d02951c065254549ce03180cb24e6058a391c7530e461e9415c52ab84d2092a952d22f0da91d2e952874aa553092c953c79b254b49ec15a52a3807e01d2950c0fb25054a7e43e874aa53b1e64128529b85164a0a94cc08b00ca07ec943824b252f1e3c94ac87d0f3549c69388790a5270194943526d81e209bc15a478d811e014c05447318fda032c398875c8e5b1e343ca87230e5a1cf43f5926ca5231d5c065472981961d4c3ab87230e521cf43f3926da4da01e2947c0cb08321d5c946c86b0fcd4a2e3ca882d0fd54a263d682b4a50f07ec10f52858792107a941c0cb0ea61c8c3d282b4a50301d4002815ca4ff0274159927d8e9649ee43e87a6a4f3025425580e8a4ef49cc065526fa4de032a93ac86b0ec949ce3b2927190d61d5a937c75923c605723d6c72d0f5949b600484188ec321ec3b0525b80c6496a935c063008203d40b7924580ea032c922873ca4d3216c3b95251a4a21e32933c1bf02b9499643d878ca4c721f43b747e390f61f8a930c76f24bf21f43aa525d8efe07ba92dc11724b3032c3ab87290eca057a92bc11b02d11d9e3b3885b0f2549560ae807524a71d84928c87b0e791d7e43e875ea49f0b441df524d8e5a1e52425c87f1095492e3ca80cb0e5a1d6a924c1fb0439491e15980cb0f4a491643d8752a48714240a85241a37e1b4a8e1c6b123851f0e38786630e0d1ce639c87c2a47f07fc10086a4a47b13ec91dc8170dae1cde39b8876a4731ac4918873b8e76220291bc2d1246b1c7434252338d66184c36952318d621bda917c86f0f6321fc3d8522d90de1b5a912c6ad24491cce43887330fa60eaa39dc73b10da1b5a915c2ad075548a639188070995489e1ba86eca44b0b6c17e5223825e0bc2910c6a70e2a1b7a90fc68d05e1487635886d6a437204c27d52198d721bda3ddc8830f75485e2d1881110fe20ca90ac88111061eba909c2d905e1219e433868e902721cc40952118d7a1c1a907c80f1037220c40d520d8e661efc188520b8d1e207c4398866a413481435252078ef61ece43987b285870b5416180e8a40b00cc01a85cca40708141528260a4030dc437651ff854209828fec5a310e221cc41a45dd8d5217728fdc70d0dbd47e635c837d061d47de00f8035080d47d61c7835ca3e7149c28f812ca3a70f5c8e951f1812a12cc1eb847ca3df0ad48f6c78d23d721ec3d247c586d20d8215bc289056e0e143d2887b0f8947a61b786eca3cf01bc365842ca3cb1fa48f1c85b0ecd47861b382dd05f5477e06d80e10071477622f8082a3b719f4342829f23b312f407451d7892a1332413c87b104d475643d8806a3a7025425984748b5b16b42d386eca3a31ab42f051cb812a0f448e5444d895a01bc22683cf0859473e03484ad08aa10b28e6c0690212116c04151cb895611d28e4c3770dd920f643f883ca38f11942a751c58bfe46e28e1c6d523831bd48dfc86d237b220c44051bb82560632275c6b50dad13a627484eb007146e60fe82a10461) (ReplayFast.packedGroup 6 0x1d028ddc093240546e604991fea2131a9c8fd4475812a11d2058c08f016102b604780ac8bbf1aa42ef42ff8d5a0bfa180c6ad0601439e03691c488ef025423b447b812a11ea118c06d046109860498260885b01bc216416980d605a2041c069010502a604780a8815f023c05745e18d521782285c6ab0a150bf635682fc86071ab418142fb8d5a0bea36fc6a70dbd1e8604891ba831b02440c6479b8d5a47823bac06d23711d9615592bc80f701ec3b247558946146c8be4723a5ba01d20d5cea7032a3a3a065c06b24ad01ee0d5807b0e46429478a90f3223602240e08061052607ec128879b0f4221f441687550eea03d406587411ff2046c035816903a6455c251851b22991d060448113032205d2391c1ab00f61c8c85087411e111e462e480388e83070404490ef0512146c28b912d226a4c5c89b4723835601ec035879100ca439c76c87411fbe046c0b481d3217a06ec07b808b05121c8c251851b21691d0607b828902e21d0495150e783f60194045828900d609443cd887d0eaa1e9c88490e7023605a494380f725ab0ea414482b8a50f074c0e082891e9e03ec06584a30a363d0a884c28903f6044c0c891eaa1cf0a2404581fb04a21e6c43e87a725de3a9a3c8c08b051201ac77b909d01ee07041d487911fda046c0b481d32226439c43e879b26d5439e030875501964366251851b22111e460b881910ede07b23c6c0f72545087e1b782788157023c05541ab80f606ac85290f322360a4c0fd821f1f5603bc0c9874f04d6432a10fd11b052602240fd82510f3621f43aa879d10d61e440e08053020201940358083250e45642f4914d08aa455407e80cb0932149c8ab41ab80f60a2486c878d214202240e080fb0752087c7d1819325aa439a0d4c1ab0dd606a296ac03b25a9439e7d190a10112019403592d7023605a406881d3010644d486390e726a54b5e7d18ff3008a42840c980fb01124b5693f826f218d087e1d490a103820a24029810101f64284044806500d6020c863913703ee087c08d816903a644d4873924b0bd2115c89650e78932128c899845522591c9e1b98278843f014c03590c703ee44dc0808083011e03ec85080891fe6044c025936d043d105622f8684843f019415992470f5221ac393878b0f220064109821f082a175c896845122551e363c690e6a557043c08d91eb253b064c0c88f70a1cf07ec7ca82890116439a3a7c08b04a21e84416874f23d6001404e478d8f1a07ec0458289212e0994873d29d04951e360fd808b0512070412887a1105a1dd43c691eb02f2043c3cd887d0f021d540458065051201ac94e816904ca074c87380fb07524b523c6c101031e1e34131929ca55306447fe529d8f3621f43d3927b81f60a2415a5249824a0d8a7cac26704ca3e528f5c08b03824d840ba50d9a1de1e561d480fb05121e523ccc5a122251dbe04587850f02216c43e879f0ede4c7a3cac08b218607e413291eb04a1093693d879a80f701ec1268765a20a450c89490b101121e5407d87648f2b099486c476583f60a1c954424d849a4294879911b20aa02240e0811700ca0a4c0fd830926d109361448765049a1e548258fa30612431c078806503ee09bc8f7821c8f2b0a2404581fb0f2a3e0c128879b10fa1e9c13380f105691e5618481fb011601941449366849b0a24877909d20823e7404581c1022e099c12687a1105a1dd40c981748ecb0a243b287992142412c0e08309022e01943e58795105a1da40b147cb80ca4d14863479983f6022c032828904a21e743cd886b10fa1e443d3879901fe4d040fd806500a604041448069210e020c8458455043e17a483e479980ca0a249248309206a0ea498347738382019418492d68ecb427407d9041022e0704877808b05121d940c781750ee6216c3cf93648ecb0404144878d26d6098c953407b8f961d948829143216244a4797906b02de4a74800805901ee07ec044828700ca1e6403d9371020a461422191888f33022439e887b0f324aaa9b8c0f725524dbe047936d84c602b294ec0f703f6022414392a30e7a21ec94e535b900e13323b2d35b21e643bc77b909d2082070408b816f26da1e744358765261d4db607b806101160a24128800700ea1d063a0886b0f524bb29b5c08b26cb09449b1c1f921854d6e149935b061240a482a8ec12096022407b81fb04a21e6c43e87a725d94d6e9b28ed9214a40a40e292f4a52f1a6431c47cb8f964a5c9ad90f321de3bdc84e8f9d0512022c07b803d04ce09343d0882d0e9e064c04e535b86124d6c81452978f964a5c3e5808903824d9487990ef1dee41047ce828900c2045c133936304994d960e0808900ca0a4c9b2911b20aa07ec08b936984a24d8e9b1879ca6cb0a4c032808926ca07ec9b3c2510f3a21ac3c89248a6cb070482592f51e114d8e435876502c51f2e8829143216244a47978fb5050e02243e55297a13a42947c890a100ca0a4c0439296a6c34b4c128535f8b3a4d762768560a52f4924133929704991c2e32e870f0e154b4e9698772a6b70224149830920aa3b048258f830f9703dc0fd826725510ef641687ca876f0ef437283b68fff1f343ff476d90f61db29acc0350819477603491dca51f10dc94752b5a56a09428e6c05723994d5e1329282a6ab0a94339535384de03c4923535180ca087a9a7c4af0d05)) (q (ReplayFast.packedGroup 6 0x9ac96741f180f611443a580fb214207ec1438f9104ce07c23a5c0fb0f2a3e8c0c9874b008e431a78ac48b013d1d2e14390c704de1d2a3cac1fb01f63e52228c79521dd01ee03d8451225643cc852911b1e2a3fe48ac914722a9499e17787b10fa20eaa8a3cff901ea06dc044828d03f6451c9b38074a28f041414681fb00ca00ec0219147015a098c125884f0f3a4a542f192ad25c2113497c841322993fe60b8816f1ff24b8c82a515981ea06dc8ac905525c63fe401f9300a2b3045c933873d25f2110c8ac536f82be478c3955365895a136a980c0f9051a47bc03a512b88a201ec13490ef1e12019414380f726ca3fcc971904b02de4dbc899913700b203dc143912b0e8a1eb498092eea257016497c92f1085e10ec89592ff22594dbe971904b214206fc044936f092e1264896851322694dbe0b788390e7a4be42219136a6cb42840b8878d0e7a1db43a05309820a069c05542698f2a09a4984536187661bb298dc3cf080d47be9b2873ca3bb05c40b78fd0a2b71b94342445188a2455e029810123b9425e14385e723de4d42228c07b08a243cc8aa808f00d2040485280892236014c8ac81b701fa4dbc14681fb00ca092c4279295212e4b840ea849922ad425e2f385e922b64cdc8a64451a12e43bc2289132a36320e492e445181fe014c0808083226e431c9b781f7050e0ad43d4878b25624d442f4912d08a244ac02785d70425425e8d8909d217607ec07f931b212d46c603891b0a61303ec984531fa6de4d828d8c795236204040828f4d01f606dc0fd8065050a022c95a8499092e4c1e7a785131e8546c603d8795260e46c407d931f1dcd4c362498499092e126c7a78f431ea60754037930ca36301640db808308be023c07d81fb00ca0a14045937523624dda9bac2850f1e4a549ba51b1a6f201a407d8285252646c424b931f08ae43729bcc4990946115c8cd53778eb64b9c9bad36f049546c68d881d523594dce0af92e902ed4dc608992d2a6db14e41a4530783f60a14983826904954c1e0fd879f24d203ec98382650e823f929b2c1fb26c94c3e926930ea5a705d49698250a6d712ec1e7842ca6d31ab43538348a6cf1cf49b2d2b304a14d864279175a2ea17a48b451b1a35e17a42f3919b266e46c29adc83926b54d4e24b9202a6931b1c382534583a2032a9a0c4d50d094cde1559329897603a27cacf95260d4c8e02c80aaa63f07ec98dc28504ca07c298bc70305560e92987c4a30eb54c3615580e8a61307ec983c28503e147163b091c4a60b4ab497c52f5a55a01d2391c1b7032200fc39152ef820a02b2944d2890e894b3e02381f9013a4b3c125479581f60a143ca90c2a5bb494c03a43d387aa0f4c35252db80ea494c8e246f985561be41d252a78e221b1c2c38704a4ff1cf4933c76102bd492e3dd87aea2870a143cac26503f207c6953824a80f701ec3ca81f12236450c0fd828f24cd07c60f8879524fe492c89452d7906e168a925cfa3075242840c990c7050e03c4023826f24954a2e26f83e509f11d2e3a5809ca50f49d40b151fb8f26478c0b141f18f2a01ec18281f125151f2e0b791c483e34a1c3ca807b24fe42848948f09011207041d491fb1fe60c1442d904b00b244a407b828700ca145c89a87cb07521e4c92692650f0a1f243ad87a5070e126493d85792266098c0f88105031e02a2951c51b2259499e1829266a533044c43d52878f2a01ec18292872517450c88d8331851e49aa194c3290d3a0cc2943c05302021e5403d8305050e49fc04192870f9649943d2936f05694a1e2178287017603fc89991cd08aa44ac89b912d078617a4942c22125034a2c20c527f8f2a0a1c03d9271860a49ae0fd9267a3c21e3c94a82508f2b4414877879521e5495e0e1925a8e9f0a3c3a7524b810e49fa901c065249547ae032927091070234984487f850e4c5a396c0670e5921f60dc926a90f70a3c8f5487381f24ca2435c499250121a6046930c90cf0a4c9914863893e4a12430c08725b5217e037934890bb06e4987485b83724bd242ac4972635213e146929880f3018403c407580c201d203bc06100ed05d60448174843b019410e40a1810e0282127c08b049d092e045824a82ef02240bb417b811205ea20dc067083510660338418813b021c04e446b811a11aa20bc067082d107e033841e883b019c20e4179811205e2111c06504450886032822082c7018c0b1415f80c6057a0b0c06302c10576031815c88d30234234409f810e027a128c08b04a111b6046846c909321cc43347f190e61fc23dfc8730f7d200643f88008ef321fc3bc484590d621123c5c86b0f1520e643d93048e4321ec39047d990f621523ebc7d90fad1ee63ec87b88efb1f643be4837907220da411c8391045205e41c88168feb20e43fa405190c20142423c861109d20fe430883e9007218440147f390c21fca397c8830e5d12a644184a88f9b1f3442f482f8f9a2122416c7cd105d20363e6880c8fc31f343f0482b905a2172402c82d108d1f7642d882a8f0b216c3c2472590fa1c923c4c87d0fb91cd643e87888d1f21a4347472f90c61a3a254c8050951014639a805080331cbc00c472b8e560062392c72500311c8639080188e4703d40308722a3ff07041478382a3f701840db80f702e200fc0c88722a3c3019499b51c5822e018c9334741836e) (q (ReplayFast.packedGroup 6 0xc2443d81dd23fd15d60db8ea726f605ac9b8927e83e301ec11c90ad00f609a4083857504720154041828d03e115d62ba8107051a08e4820929d1fd941061468053010607c60db81f09fdb43447d84269835642741348ef700c203d40b8816f21f63fb482092e30a2e441488990d923c10f661ed83d90d4947860db936304d945d6045828f24c1457e0a6884f86ea0bea136c08b051e4ad20d5c26d0356213c07a8f08a28f49449a8477386121dcc3b3821c909f01ec86d81ab84da03d40d5479d861204448f0876702b91d260d2911489830f4c203424f895a10b20d5c07b0e9e09b4127807b0f3a06ac8af9174864305442b781ae835706ac1908f2100b24b8c760811703f602dc05c80eb25a6063c055432180b203ac11c87490982074408d816901060c8417d853102a1130605c80b7228e13023a4c277034a4ae2260c239098106ae0fd80b9109e457c0d58748a2bf08e4899c0ef1f61213e4278ea726f602e405b811303f64b4a830c0fd22e1213e07580b90472023c14e81fb20c2074407e91710eca217c8af82630496213c3cf92690e8244ca8afc053015944ce80d85ef2015418605b80b92552130626090608b17162c38892a28f3b09b4127807b22661e748af917581de3a3a8afc05522bd1e76899824f04da02e403d917501fa3d340fd82510f3a4ac49498f512533179c9c1517580b2457e11c81fb017209443ce92b1017203ac94985e3010603f48ba8421239e45c2899c24f00f644cc8af824f03f601ec899823924ff3cbc94c8ea6a2674aa411c937a84db09b497f913324fe4482951c6690e0949fe85092a31fe64b8c8258117037e431c93f92f6a54700fc03a873d0eda1d04850513384da093c97f807b214244a48998fa3007a01d40e082930e7a4994992904b218e44dc0fb93510bd24a8a899d129226642829c2c1f725ee44e6928821ca267040c047829303824c94825806b01120194863913703ee4bdc39e926510724d4424985e722720a7c07481d3226a126433c9132a7030b6c17d537f88ae020a97fc26d00f63c2486dc239224109b612790db04d947be24c8838a1b70a348f790daa1d301ac0e880e8a1b74bdc03a92f90076010c01f842f21d2436c97f8fe4a1d3437421d90e8a6fb1b1c38885870e114dde01e843f091601dc96cd2d9013d4dd60e98168a2ef19dc376426d849e01ec136874f051a07ec8bb810702063a3c0c98749836e1d249b8cec11e424b8c9b88ea6898307ec2605177851a07ec8bb93751d823c849718ea704a21e7c9348740a6eb0a349ba84519d1e064c2288ee6a6eb045c0df828d03f64b4c0c7819126463a9a8bbd37522ed49763b0925ca6eb0a3411c819321a14bae2de85dca1a311448685177a2ee4bac9c0530f8cba18da975c1b700d2074414e808f26e945de9c08239011e06dc034829d051a07ec045806522ee4dd495a81d5261d45de11c808f036e01a414e828d01164dd40ea917324ae129c24c92eb22ed4dd607484930edd4c3e84484a709324234975c67922e13e761d2836b261d1dbe14681fb0116019495a4749851a07ec0df84c1822e4b4a136c24f051a07ec045806500f609b4083810302163b647978e8f036e3d340c9876f25a609449ba81ef000a4a543a492e10982027a136c07b04da1d3e76c8575847242b2136c24f03f601ec2ba81931f3a3cbc136874e9f3b0a34228823921a115d6127828d03f6022c032807b1f3a06dc9bb8f2f1d1e4bac047876f04a23b040f7879f252a01ac93492e102f2124c2ba8f4f03a6149c0748f43053e12947a9537780f64e04127807b036e4dfc029828d03f6022c03292eb04a21e7494a92b125c24df411c8083252645d422a852726ed4df611c9060a2bf457c0fd887b02263ff27cec07b049e0a340fd808b00ca3e740db937d1e5e3a3c04782510f3a4a5493a92e10ee6124c760806b01d2074c7a78499094e3d349c1c6791ea54df69be938184723ec29bfc23922bd4df60c7937980a602aa9bbc23922e612648b84f9d849e01ec7ce8e8f26ee4df27cec1b7053e0a340fd808b00ca3e749bc8fc7253a0154128929525c212947dc845501053e7614f828d03f601949bc8f9d1f814de60c79378a6fb063c95c80a900b24dee0c88ea6a6f30aec95c537784ee0d7a7cec08b1f6a3f1c0e0849b2569093e84e90ef04d23bdc1278f9d032603b401e80750e7e4a7c136809ca22b19ec37650c381ce136a3ccc54502f5093e03d8103011e09a477b909d21de03d41279377220a0a743cc804121851e6607a81b700c2022403a873d0e864ab43b6878503de1e648209111822e05d23ccc06b03a203a42499291052244543b28ff90f3244429bbd3750e7a01d4002800710f54dd6147876d25664d9c0098250849f03d4081818f03223fb4861805903f20104054807504c61cf4959824ea6cf07040ba5353874a4c3e1718360a603498c3c081eca59f0ddc13f426984d243ea8ecc38d01d1456614e81d5268d45560ea8ff8a28f063c16492b8a27b170c31c512b8786105a88dc65f01d109a611c807b80f609a489e476583a201ac3b2426980f609a489050f3a6a2005c20c50cb850e179c3294ff9855647627cac5bd0c711e568f0930f22d11d2e95781ee83e307ec045845708be45d48b4935322e101ee03d81f122363eac879828d214a064c07790cb08a3) (ReplayFast.packedGroup 6 0x4e8e2f7841ca743023424f8838a73f0a4c0e49290a73b040c13a80aca7371adc37a4881910221b2868c4ed21a14e669c380e901220d829cbc48308fe3db2859c56d0d4e1c5c85943318662105a9cac4bb0e094e4e24b8439062b1d2420e430d861a1a2418a53918c4e450a9c7c03d0906027a9c6c54708d11e8e3e687a2a7171c5c3765111837e44429c4c53302a14e1e04982a301d14e0e08881171ebd49660319258a63b4c74124537b83f609229b8c1f904d609229b1c6cd0d49093614282b3049a0922996c4a50bca1062207c4b3081d3f567ea85131f9d49de0dc927702c14c7e2978535080d4c361c4930785c60d6a981c8850b72219297fc47f0b454b8e4098886877f0b141df52d38e321bb295ac56b0dd90556276855c829f055400f814ea55717741f184f8a5530a8c1d250258d4e4092207c3d7085910162028023081d409638a86ec947f016c1e8840693d327a48128a3ea5330b741b0527f902213e252ac4e70a1527a64f4863d1fe62952935c6cf0a594986367832ca49f1c74168867ea4370b641be8310a3ff1a7c2ef51e186da1bb28eec2db05fd46ce2b99230a35b09643e2519b86d6462638d86eca30f16f4319518586f20d728bbc5bd07fe17728b9c5770a9945c6044808d0a9e137c89bd21b103d44d62b490d0a2671c7492751298e3a1bb2889c5c10b7e00e2882c4e70ab543be35486eca1b70afc99650d986d21bb2868c1850ab9431e335866901d213642d950bd8cd603a2859c36b0dd941ae0a38300a0c304e40cc50258c8227a280dc2590c693fce2de85de9fdb09641ad4f5390e221321dcc2c507711c06380835c9bc7207c5aac8710dad21ee25784d901d1153e26f854e8f9301943f5928d249a4a4400793508f3f016c05547958f3e06fc3ca479f8f3e40940e390b28f3f07140e081c920551e560e181c120d91dbe94f87e48eab0f2421d874f88321d2691480788aeb018c43191e502c50e0e14483a90705155e02180f7088201e21dec28907521d6c1de838288a315b40d94385808610d420c8331a45201da15ec565031a007c05542778b1e13b42ad42698aae1e820f8c5e50ca5079e288855a83cb0714184815c83af13b42b281ab8b0a156a03dc07b0356075c87790db1e1205c40b791211fe6412c28b913525c644a414980f5214206dc04480650a3644b425188390e7a079403c8041218d079621d913683af075c07a807b0e9e075c13481ab00f607c415e81e51e42075c89981d701d601540418455263e09a20f2c0b701d60a340fd823901de07940ed81e71d1e09dc76092e302363cbc128879f0f9247fc1c2830502d2074c7a786f1270509de02c93090472378c7f68f2f07621d245aa80a90b6209da15ec28d03f615d411c845f01d6020c029913283e3075c03d9061047203f47a641d784d20a340fd8065011606ac0f881d702e205bc8568fdf20524b8c28b90b1217a06ec28d90b509464ad20ebc1f104d20a34032808b035601ec15e833103ae11443aa811b25c607440b49173060a146c0de87948eab0a340fd808b036e05bc844908b21b2480c2f390d088a3145c0db816f08a21dba0ebc07b035609a40f88331057a0a34032808b036e21ec7a981d72036461c3aa875b249a4a4c28d917d0bd2462280dc331057a3d4c0eb81b703f60194136851b0cf2406c25384a32341406e8ce84a523653ff602080789ea73d4c08d8169060a3ff27a9c1b703f601947a9826d02de441243dc07b035609a40f8887b06611e462e5879090f7145c43d4ffd851a49aa43dc1b703f601947a9826d02de1146289907d094a4342198c331057a0a34032808b10f61144971917322e206f424c851b107245a4403843910d511460db816f08a21dba43dc517036e21ec3b74331857a0a340fd8065011606dc1988ffd03a6406c8c2918709324ad280dc1fb00ca09b428d9017a02e1264251919aa02f46b424b919c9ffb0af419881b703f601947a98ffd03ad40062fa85fb0d490cc60db828d00ca022c800811b02d20c1428b8331230a461c24c85a11072146c403930322f940060db81fb00ca3d4c136900102de1142800c1fb1ea606dc0328ffd84da21ee0b7887a9ea705bc835487ba10e125c289907c857b0a340fd806523ba01ac7fe82bd10f6042c7a9829d03a20c6c95b83a5005a049436391590eca0d8437287049ea707ec032817123ba145c28d901690f701940fd828d23ba022c12892950a2e06dc0b88f5325c10af67fe91dd076206dc43d9001057a074c0b8867920353ff60b88ffca00347740db887b04da0af40e981711ea73d4c80a487b82e2400215ec3a700d609b412884930f3e1f248ff830502d200b400f810f255621ec081818f01d20af40545105a112436625390d18cf2423284ec6ad0dd9405e800901720160704251826ca037400480d90170382129c1364f538932405a228d087093242220f8c269051a07ec0d5807b03e23b642ba8ed908a206dc7a8828d03f6022c7a9929924053d4e33c8f53094e1294983427784ee1bb2820c56f0dd911467a690411e5e0a3484e810308a14276146909d036e11446f1828d03f60194045808f261a4b843ad9295249a092c13180a9034e06948bb93511ea2179c7a9509d80b21142820c1b703f601941368499092e3d3c7a18fed0a4e3b027f6c1fb051a09443cf87c9022e)))) (q (q (ReplayFast.packedGroup 6 0x10c479f93111d5a51548d381b90a8a04449b9815f1dba1d8c2ac87f728be3d42a22c6c52889518e376946185f20dac0a5545f879211a292dc1bf24b549de351852c9123017c1848293112249daa2ec6ab27f9516e0cb81911d01234638e93fc8dbb223c92c4209a88e082436e85390a66104c013801b11a251540b5945902a20d1403780691e3e10dc793545980de01a475684371d49515e19f93888e9f005c003874ea8ab01bc03580691d8e10dc75f48d180de01ac22184390e4b05bc84146dd8e4a514c36e8209097e1a1433e865d11a20b2431f88988e4b1c94a29c715289d20ee1b5883aa8a301bca288439087e400aa28c06f00d23a942188ea2a87301ac034943882b3056c0ac925ea89710e421f9162a7bf1cf43f18416867b1b0c19e93dea34f01bc034944b234e110c7a3544f8d821b7aa25c439086e3d62a23c6c127e1510e09b8500a4cf0b64933438587860e12a1ccf551d3e01ac0348eb982d63ae27e6c027003605341ba81509eab05bc0b88fcc8413082429c94391ea947ee8fd8222a87f3b0c0b58ea8a87314cc28a922121260d1c015801b080e50e4037806b02de510c209543980de01a47ab8f451e7610cc209509381c2033c26d4f558d82488429c820900d20384067909309b63d52849c34702de01bc0359093210210ec20952d7868a05424c7c6bf244108264c7938904121b049ef42099146230410488dd114e0df490c92d711154e26036806b0d860b8c197498f84121c9646e86db0e4925ae1be9219127f0eac3eb888c8e4b01b403493f1067e229c451846786fa1ae437b888d0fae119c1d542098d7a44241a293f1067e082446088a71146078c4498533113e0b64013801b02a222dc2d188330f620bbc1b58725117620ee2b48831830a06b2392c81109be13e42ec83e3287108261049109067e1af49f8834500de01b4034802700361c9441d81e912ae24fc2998151131e25ac418813728963aac381860a927f01b40358069004e006c759816b27123a6241dc6bd22124fc4104834500da01a4013801b127e20ec4cf853302a2263ca1f896b80de01a4013801b02a2263c09b8ea50bd23ab241dc6bd288920c60358069004e006c0a8898f026e3a4c1848ea08e4b25e40f4896a89530b6409b944688cf0ab411f420984121af49f88539082726fc45681e9130d0826013801b22120d1429981510d7a4fc419f870d00da01ac034805f288a512c07a898f289e230444788a71146227c0ec82d90b4620cc418883b0f621f5c17882ef007e04c403a823f0e7e4ab415682c9075622641bc837b0412484494887250c8e197420984a908ce2342a27c16f02e23f5c21d8fd4a89b05bc0b88fd2a89728b4a24c8cd03d2267aa23c2f10f6620d2a22c06f00da198c3055443a0fe510621d908ea87f04dc74c543da86223229ffc365077523de47b93fea87715a437654398bc22322a1bc06d00d60e6ca1ac2e30665263e45b89fb03d2263aa19c06d00d60b6c197543180de01b4a17c5bb0c11442635e910884a3189c12847e98e861fa421c8417001201daa16c62f0c62180aa15c1fd059209821c1c1bb070550a614392028e5b1cb49a854278d3e1a8c103542584c2508e171942186d20d72a0fc1f7283b0a549a8541b80a604040415419a3be10b2a0bc4bb08594a8e38792a2a82b0f4423a54138d921c1aa08c54702f5503e0df811702c5503603181c70eb5502e27783df0d4950261468222a80f0a6c13a81fd04c150160e28162a6e706fc08b819102d64dcaa01c4b70c560f7c23b530d86ca4c32a00d401280629e409b8b7ca80704cc09c8af2a8032a9c59d813518a14ffe44988b70272227a47bd3ff11c604dc47b53ff826a04cc4a653fd86ca1bb29fdc6630d8a1c129fcc6b30da54fde27293cb8d9e1a928f4c71f23d11a26343868927954fd62b685b2a7e713b42ad840f0a594fc61a393dea7df16ec2ee53ed85c2050418053eb8aee15229f4c3fb080200e29acc01f26b144f604a809322794f9e77790f7086a43e28a3d14700f14a5e04a8093252d4f9631f89388f871b143e153e38c8629329f0c095012215a42af53df8e321b7a347c68f102e13e29ebc56f06e24f5a4f6c64513d94f7632d867ea7b74f5449453d9826e4afa9ebc6ab22514f5604a809327a94afe95f82f0a7ab190431e89311f2a24d29e9c2d902660bc29e8c371011e02449e84fdb9fb6064c7ed808f012606447b253d18ada06ba4f6c095012618fc32189eca79f137c27d494f812a02442b393c291734f3c4a788a1027222e24a7c1350266253a9e7c89711ce04dc47d4fc99f92064c7ae53cd89be04dc9e5c4fb27930bc49e3c7b910310c86047802d003a024419081a8a78b023c049827ca787139c2b053c1811e024c13f53b986e609fa4c0c36f13013f6e047809301223e2c0cb8fda8eab12743aa4981811e024c9dc491d930224724f6c9ed1f2a279a9dfc09501224ef627685910ac54eee04a8093261d4ee6162827ca76f1ad49db520da41a221a9d7d3af06214ede18893b58dae4ebe39c8878a3c31ab48f04981812a024c31f8643275e26029d9c5770a954ec604a809126b94ebe7ca897e877f0dbc1df53ad80b602b2101c203040a1a929d5c08b050a1d6a9d4d2ef06ee02aa999c49d0792107c999846ca74f01940fb8720a74b12841e485ef083d) (ReplayFast.packedGroup 6 0x404607a85b10b5e167c037806b004e006c739901121061bb417c814b254b063c8865193a3c2463e4478441087e407403791a2a2970c2442d510d82de1d2e3a58074a03f1cf403a40a184de0282447d01d1132223c80f51078e3616ca80fc06f2007463c2219192911f10bc07080cf09b601bc44c901d22c6400c0359071004e006c0b7888f1122235c29e92d69123184c30a88cd27de2322447c899203a01bc8c943078afa20b43b5405f80be03d40b7888f11ae224418388dca03b10ec21c84350616128c44c842f01c2033c036806b00be40248cb8e6920f2441c26d81c70b5e05bc447901f0a5e452c7e69114913310bc07080cf0056006c44c84070a124a9421c843b221a4072952c069085e00ac00d84070a12038406794591d52443698f84da89fb204427e4a279d2610ec7eb489980de01a444c910d144e4032949c1f704394436217910c8e6f1cdc36c519180de01ac34f86990a59226621791e1113244362848a2c913316bc0378069079616c437680cf00d6006c7528fcf02de4ea47b788b106d6224c04d83691131438640c87b905e541de351869d0a59407e07b82871eb320e492c873d000a01d2183c30723853cee0fd92029e4b0a349b84f23851a4a4a440d47522191c9644092ca8c17121423445a5a54a484a1e5c02b00361aac354840a86170f2c18580690c1616942d485af0b623c940348de720ed1696305830b00d21c9479d8f5906160f2c3058725085e16942d58f23086201a4015801b203e4bf478e5077a8c21bb2791c3cb0b561694185860b00d2009c00d8de528c63c8a7adc18505c60d7279dc42f00d200ac00d843708664bf479d47258c160c2c217806f00d200ac00d8f450e4a10f497e8f36933f1b24a1b47258c1601a40378f488c170f2c185899f0c1614bc21a843f00de1c942d485af0b6239c47ad472580de01ac013801b20fe05340c780f502de06e439290de8c170f2c4cf830b0c1616a4217806f0056006c83b92fd2896459283bc30b0796267c30585ab0b4a407e013801b203e1aaca31501f804e006c7e6909d02a1182e305806f00d6009c00d80f5203e46448408509037205340c7872521c1407e2178439087646d42d785b1203e14248cc501f945a399c7adcfcd0dd928b6015801b080d1c963a592f68c1710bc015801b25fa01bc035860b0872519a305c60b02de41d2305c5a902de41da1e5c30b133e082439283cb145a182c21a8a350c2610bc460806b02de51e2305c99f0e4a0f2c5168209146a184c185806d00d2407c77e8f3f0bde10c49888f5a87970c2c4cf87250c16082451a806f00da01a4303901f07963cfc2189311a9063d5a8a8cf2708663c72305c4390c151c964cf8209146a0c2c8a887250886184c3058a2c8e4b45444cf88c100de01ac3925151933e082451a806f00d20f2c7a4501f885e4c421e6c86f0f62484a185c30b00de0f34806806f00d2289e752844320210f364cf830b00de403c80885a9041228d41e5c61307950c2e21780e1019e0c2c21c843b203a407c2d484da861701a41858eaa87971854516945f144d0c2e03483cb00d2478418543cb8b520c2ea2c8ea8860f17bc14a9291251a107c00a83cd079649cc18583070da61cbc436499f80d2167c2619151133e3aa48f0c42f2125267e2cf820922a2130c217806f00da01a44cf8f451bc2150c28391e128f6520c3039448a8c3009c00d9460a8f701a40378f4500da01bc0348ef51e92520c2f38f4aa3c3009c00d871d0dda47841b8814a933f4544261947d133e52042f7947a933f191c037806d0bca181c46681e9249e267aa3ec42f041201a49889485290651f2a43c4331e7552167ad84331e81520e03680690cf208faa40c06d00d23bf2a3dc6470412130c037806d0c0e51eaa1ec8d70dae48cc36c86af119a1854a1e547f8b76177a3fac7f510ed51f679d84331ead51d61499324a2a351d4261947d0c17182c036806f0c0e191c217820900d64c448a8843528f2441c8cb8679288a51fc8a55151841201b403786070c8e01ac8d1910d210619e4a22915128ff03dc143816f03724c9446b91c311b9182e037842f041201ac220843b26224644838851502de50c4305547da8ea130ca3e947f088210bc104806f00d64c44838816f11ae184c466547f80de01ac841820902de233446b91fd27f151f6261842f01c2033c21a843b28fa136c8cb547da8ea10bc1049310a8f751c452c5479a62241e2a3ac4c3085e038406794750876136c80e54778f620bcaa3ac4c3085e0384067806f09b64032305c8d70c2a2322303c60b0d32181aa39c1b91eb941760b7905ca8e347f436c546f8022107aa36d11f04ce44eaa35c70f21b151a61b480a89f1f065c0c88f8ea8cb1c3c37653738e1e43ba7eac76102b9130e9b9843f098610bc104806f00d651947ea931128cf05bc8384fd589864dcca32806b02e205bc7ea5465898a22c2a2fc6cb286150a635886f2a6e710bc104806f098601a40358ebf098a3d2421e8f3726223a940b588b0a34f1c7490046dd83ee50a2261c4c3098a131c21b843900d2082421784311e7e4c4475691a728aa038406e86dd0e1e16740b593728dbb08248d38069086e10e42188f3f085e51549888ead022201b477e84bf01c2037433e81b902d61b749b982930b3a1c0c79a5373886e10e40348209085e)) (q (ReplayFast.packedGroup 6 0x4de6011805914aa11ea992c0d301aa098401b8476a63b12f415280e8a40f481c1785311830a400a97ec2e306554bd61a39108a5bb1afc9f852a586ce0d6a3abc75700060044198527f86ba0d8c1b491ba9ea73d4c36b527b8d421822920c16f28e9478607b872ca3731a8c1975199a4a601da8c9c2dd06ce0d723a7c26524f51cb63a7872ca31f12f40ea87030b3945460fd9408a28316440aa51199a9e19145f6510d88721e7283ccc351a4604e45b24ff980d204047fc506d83ee0a4c10e502b82024de2801c4e70ab93ede2e380389f0f1ac492086f29d931c743414eb7874a0d941b04eb18c5e11da6e9c1fd23710fce027843d0bae0fca44cc4b50ab21672448c123256d210e2b6837723111d2e0e883a48dbb096413c43cb892e17a42ea81f70c32210c42088450e6a1f8c932880b08324d4400480b9042619142654351a5d205ea185c5ef28390af60dd872480bf0c2c035806900be0af421780e1019e0d441e584db1d850f2e02f945486a301ac21c843b23c2423a185c05f057a0c2c217889106a210d436e85b100d60f2c70946dd8b5201ac36e81b7037606f4815834d20d91b7621d8435085e01ac36e907900d622647c346dd82e203d401f859f032e1d2a1a8c89100d601a402f8dd30b62400c1a88e7f00d601a402f88910b523b140de80ef1d8e01a402f806b00da3acc15e85e909463ac40fb86dd24063adc14a86791d91224602f889100d601a4a2a8ec291230af402f806b0872510202fc2bd112210d421c843b00be3edc8cb50118d561a9c2a14fb7885e038406784db061622440b682bd087610d401f805f022210bc2cf85a901ea40447db4891861605ac44850938d2a1a44296489180be0c2c2178891221a150c10490930ae64642886c12f01ba033c034802700361394285856f0ace224c0c680ab28b5424e03485331ff622dc46685dd11920fa43088f3e9123224429b88d69123017c448830b02220af429788b70db221bc40890930862125c261859f00d222ec2c28f3d038e0c1c70a509380be224436c88750fe6112c29788b707ca22c2261c4df09f1017e849830b02d64434a1e8877106e21d43f988d70b3e10bc2a185030372130c1f182bd01c2033c037806d00d6136c2d18573094646442968ffb0d9e1b1c46686130896017c88b510d885e00ac00d8533080d424e185816b21262302885c4df24fd424e015801b263d1cee39d86f289870c2c015801b02d6130c98f88c0a0d3196c303505f8ab2063280ec1b901f649621a8c089010e022c03490031d020d447435003819e006c9d44fb78372044480192750f0607bc0cb8fb6a02303d444c92dd200738548cc4899879622627d0c435232d226607080cf0036136c9d4871b11321bb27cdc1b91d5304440af4e15838e057a3ced003087e11048d145ab8882398215ec79d09860af422185ab061603d401f8e151d51130e2cf84c29d5301bc03590828f3b1e7415e830b00d601bc83f811102e203d401f878d80ea1cf43b0885c8b571e7415e830b02e203d4067806f00da01ac00d818f032e06442d5910b20fe3eec85b81b90152098c3c6827521be44bc97b81f7051a4c723c6c06b00de41fc036910b229e3aa43c693250e7a45fc959835726f644ba2d5c30b031e0af4221819700de16ac7de4ea980de0a1c149828d22820d5c88c4e1583724432447c1b901ea44323cec06f00d61e740dc81b70376409c834834d0f3a06e4035806f037a420470a85ad23c11e7621780e1019e136c15e830b02e203d401f888f0f3916c62d785b0911f4bd43c1479d8b3e0af4185817101ea01bc036806b03de065c4478f9b1f1e3e04754834d06a23ecc3ce8fa09d5303740c7802700de0c2c4478f8f031a15940cb806f1be616c2447c18f0b57033c00d80aa857b01bc034830b019e006c6f08ea9057a3d142d785ab01de3a349d485b08b5716bc2cf806900de01ac75f816b1bc2223c2d842bd8b3e01a4037806b1d7e06e4088816b02be49d43c1876b105a378406e80cf004e03f40f7888f031e065c0c88e8d1dae063415e85450dda16ac7a384990af93aa6034806f00d63afc18581b9022205ac0af92750f0610bc8498f4501fa130c0f7818f032e3aa474644c38b42130a754c06900de01ac75f81b9022205ac0af87690f5a033c00d80a904c640447548f06a02301a4037806b1d7e06e4088816b02be1d8c94a806d1dea0a349bd4ea9819e006c054826300da01bc0348ef504ea3c4c14380fb05693a8e0cb80ef013d37463678332913300ac00d856b080d223e034806f00d63afc0dc811100da3bd444781ef0f061e0493a926303ca3cb41a687411dad223e0378069032e3a34067801b031e51a2185c42f01c2033c18584db1132223c03780691ba23cdc7a2843d1e9137467568f3f08623d5a185c88f113201bc034830b22a23c7a185c88f11320c2c03780691ba23aa47518ea528c215cc88385b18b621bb2751c899111e3aa47514ffb80de01b436586089d53009c00d85af0ad615b40a68ea89f9b10c47614ead886e521a751c899111e374475191889d5301a4a288ea89ba301a4013801b0d5a1aac0a88dd09d473ab403484331d453ab60348ead0a5e3f32751d4611d45223e447804308824074185806f231e464c2cf81bd20223fec82f879b004e006c0a5505f80d601bc82f80f52549) (q (ReplayFast.packedGroup 6 0x290c33b82c923e919de521855511121aa4702825529d20da423186e30e3a2914a3f8d0f16b624345d18b7317222e7435886d710de21e440087d7248e2da47a98613098a0ab433d8677236e46d437883aaa48f025490fd3e90bc13d4e5c88b6907ca131496984909a1f1b8c38e86a91c0a545c2ef869f0aba05cc09c8f531a1e1ac490f4f539ea61ac409c921f8dae21bc3bc88110332123c2804f5383c636fa444c6a91c0a53a46328b3d111251fc0f18c2b1c0f0b34a8e48898d5238146328b3d0e3a5202429c245108f40ac140455594861aa470294e91c0e214c86c85550c7a0954129921f048e118ca3f88471ea62dd2423c84729223372423d4610272091c35992470c92522442688470f66222490986f506f2509463e81e31925214e31e86e328fe1c743548e05048e53a423194b10592214aa58ccdd16ea52460f18d6a90a7214c7a9cb771ea62dc2429c85328c3359c0f18cd890a70da435992470c92522442988470efa222437a837929e205cc83092d3812e0a02923cd6d03c6337a703c63d1486381c38e921f859a47d67008e0ba97a11da703ca430d52381462094e9166e078c6104e058e36159486c4e01895612dc3414a4589ea062c2ae4a43948a542c5214a4586d2487c8fa82cd0e3a291496e951c948b290c1b494e9243e0b348fa94f90c76190438e8d7f16e635f409c86b12a42548c64c4a4386d2487c8fa94f9059a1c74a7994e91c0a29146c78dc91ae22e645238a430272380465986b91c0e371c90987b7102e14041f285391a7d381e09c95229c0b546c1b4921f23ea0b3438e825504a6118c70292d30aaa52c496e863d1aea32546b786b9292138161b4921f23ea53e416694e90c7a5492700c3a704aa094c1318095071250942aa90d9029e50047038e051c0237f470584a303920a2492384b701d65182a92c71d1ae62dbc6ba86b10272548464a952385b24afaa90c3890775524612386492912211c44486f506f20eea8fac71d071e524438485550d3a47d2a8fc4ab08ed5476342867f09564d52a8dc63d1aa554561cd86c90e115436621863d18d9487ea8694f929d2546ca8a44ffa43e13faa8dc63b2a0614dc320951996e6545e66d81e31ad15456a7c94e92a1f543c29b9511aa2218f46828b992a27078c6da551196de335c0f18d64aa1f543c31e8dc729df53bc5cc550f9ae62dbca77c13929dd5436a84950b8c7619046ab55099aa618f46c755078c82336aa82c2c90d09540e31d94ff027253bca80c6411af953be34486d710de1ec490f94eea9ff19045b954fd8c7a335aa7dc6cb0c0553e6a7594f798da53d63208c46a9e70f5c2598476a9e315743519420a9df204427d84f9027253b45cc83eb16e553b631d863d16dd53ae31e863b188553a61b48569030a15749bd84f507ba095423b91df014e06ba9a9c18d26a5527625b949ca9cf017c4df522f85b248baa72c13922e1538e36386a48c1b1afc30654e183c6077458454df8d961832a43c36f290d51dea3b86d6a9bb04fc01c54db83c63432a24c0950072052ca24547ba8f62d5aa6cc0e5074929f60f18a7ca9af0f7c2ee54d580460f44285811d0295519e3869466a9a7017c4e7498780be261a4e6c05f139953469fc8c76a98300aca60538b8d4e4e2aa67c4ef0071533609b923ca99718ec6d354c985920a02a63c6b906fa1bd2a62c22f0c0d530e01a802302a15306070847ca97f1c6c33e54bd87be52ee1e885dca97308142ef54af8d62520e6f194a690a31adc324948910a2211c1bc948290a3137c2dc86b729122134428884910460b5ca57854ea96f072c091818ca41716e490554b58dae4e7e43787b110224e7aa59c3e30bb952c61c49424a95f05cca1054ad8d7e180aa55c139026e2a02a54c3dd006a1a9c360852d28160b8c0b45477a8ee21baa53c4df27d5529601c94a385d6528627886a4a93f1af4951549d85921a02907c4df0a9e483c27c549b8aee48c2a4cc4f102ca49aaa4bc6150e49525607f8752a9271ecc40f54918e1e1c2434886eca91f18ec630548da4761402a45c2cb05014b4e35392d2a91316e43248628a90f0b1414043cd879a13aaa42c8190f72484aa41c8890de952060f18c2a9c17381c70086f11c1551f61668ec89ea71ac432485b91ea618a24a2c05f128951ee0ef8ac6a8f30a9434048ef80be23ba870d0e10a0126d602f89b4a8d318ec67454678d7a1c22a31cd850c76361aa30c253031203a29cfd21f09f545d60e0917484db07041364eb1896e3ac23f4c0f90fd14e4e032939ea4ff03e49c94575838e15d20f8c4a503e11dce1498772a21b1a8493f4ff9897e4432050c08f1ff1011e02380a0a8570a84a154ead88763ab2a08c1c328214fde35593f6a74712949d14f1581e63c529a0c71b26814dde07993768e4705c43915459851e0922a2ac0fd10d54b5607d92d490d31274434486380ce218a430c03d10c14c462b393109133073c44c505f839e417a751c0451d450efe38e83bea8a30df490c531783aa4c5a9d4c105275143462b490d0a3eb0d948fa52a585ba4a92a25c37327814f5632293d4a7f71c3c9fd4269839e09a2984c059261146ee31691baa4231c3490853798156016c9bc5325a64a50f4056544987a2142aa20c2390d0150f60108023286f09840738476a83b17bc3965409830a4dee2ae86a306c1) (ReplayFast.packedGroup 6 0xb8c9fb53079ad653042aa8479260e11ea883c56b220d4c1e01a83dd004600dc25b84ab260e1b8c33e5307831e512233bc47b006e11e40738261006a03949a986e50cee541a903c6a106b535ae2aa86ab0ace23446b54e0585b204cc90381989ad715542738567148a4c4470294ff2a4a35ac0f1863d19b935ae31e8d6a9c0b3814abd85550ace4c4435584630c7a18fc5a78b2906d24364a3f870f16e2563c5bb86d7048f1924437886d109646f4a44939b298e091c1bc9307168955eeabd8e04ab23095413f557b8aaa159c35584630c7a18fcabd8bc306d24364a3f870f2b1e337c36b8cd90c92139c2b3855d03122914437886d109646f4a44939b048e0de41ad869d05c614c40b493f2aaf718fc31e855509ce159c9888a4529fe55ec0f18be0aaf718f42aa85670d56118c1b490d928fe1c3cac781e31ada359c36b86490c7a21bc436884b237a5224a63939b048e55ec649558f8d621acc6bd558d8b82177aac5c6cb0d4938167029506a9ff441c23b80370056008ca2451078956441a702c8890aaa1aac70291b52622078ca7651858aee207c443917310a348c40b991848aab155442894ff1aae11ec1e883df0c8217746c7557f8d4e0b8c36186a4a9ef53dc13047338e661b52a7fc5551ea653faabec3a506b555c68fe92caaaa70b8c1b1550f841e499e1be9266a9ff536c428c55510a21c3cab894ff0aaa2144387957d1811540e387867ca9ff53fc2aa88510e1e55c2a7fc55510a21c3c23c8e010592541aa5cc82b0fd521462aa957510a1520eac48da490a31554428871b2ae2520ca5c8c08a9f304dc27d54b9aafe2146a4188510aaa562c7a994b8a9ef17042ee54b988c653dca8194f92a1e53fc35894a70aee208c40e888b10661bcca5c85a2a9f32ffc3218da4a9ef554ca7b958d29f2190ca578c12ab1b190c5ff558b8aaa527623c84ab293956263208d5eaaa71b8c6d28dc92aa652bc6da558387d213e2a41d4830aaa55d2a41c55529061c6cab895832a0d561e2558478ab0b18f46245583a90655fe2aa957eab030b249a0557f8e3655f623c82c91c01520e2aa8f53290555ee1bc9306aaf3192435b86f29ae308bc6b855778c7e3002a41c5552ade118c52191b50d62520c31d95738c7a3572aa3c137290121462aa88511ea752f423d485190a215547a995472ae655d6a858478aae752c4a87cc130c86371aa81cdc929ef190c60a4f538aaa11ec1ef85df0aaa11ec23c80e510a247c4a7b94a91ea553de2aa8851031e11e425584b728fa53dc36895032a1d55c6a5e867b08f955ae130835aa95b18fc60648518aaa11ec42894bd2a0d21462aa847b07a20f7c01a8479096e12ac07280e72ad6063c8f8846306d251f49a982470c7652c42ee8a43295a55bc31e8d5d10a235baab7c63b0c7a35d2ab6c135155d55ae2aa956b2a6b1c74a9a8478a6a706349a9556b8aaa063c231847908f6039c0728035031a18f4a75952b189630fca3f8369188a21441239353a6a60d7aab4c6470d01559e9e48500a28320143f5434da2820d34384556585a61a12ab1cc6f0c2231d2ab0c63f1789557e1bc922aaabb5574aaf86431b1d557e31f955d97e218ec5fa52dfa5be1a12972d2e50d092c9e593863f16d1556ea978271075555662da85deaaaf48ac33f55558da2150aaa7c6a10bb9552eaa5863b2a9d552eaa58b98aaa7371c5cc836b204929c609b8a70aaa3083c917d22f09d5553e3218b32aa9b0b4c074554b8c7e2cbaa93c36b030a549aaa4c7152a855506aa095479766190c63655458d460d8a99dc2d326752a960f181dd1549550e361833f0dbd550631d863f175d54fe35e8704a97312fc323867c8aab52e42aa953f17ea19146ab553fa9721554a9ec63f0c7a2f72a9dc4bf0c8e1a0aa96c2ad0d0152e6a5c94090aaa54b4a8e855529725024a96863f2a7318f45945537841e54be16c82eea81315a41b59408aa5b1554a9694f12a5e52f423b84ab096e54c4a589516aa5f1554604952d8aaa54b4a9794bd08ee12ac25b9531296254ce31e9532aa6b0b4470055338c7e2fa2a98c7150cf954be2aa9506aa5b1554a95c63f0c7a2ea2a94c6df287b08cc33f5437a86e50f4992836b030a05440d855278aba1a5437655258c7a2dd2a5cc555286e52e497e5521896e03a297ed507181135c636692fc98133024321864117cd302660486451ae15476599951b8c8a2dcaa8bcc130c8a35f2a85c7150cf5541e31e863b0c7e2f8aa7fcdb529f3190c6025437806600d4a1b54b9a87a52f423b94b923bd53c65d98645188d53a61b492d2a9b718f431d8d52a96b18f45a753f98c1e4fe2a58c139290152461178608a9031a24a5a455586d215549695461859a09e2969c2c904f147d68da91b79b6a19046b451b58c7a18ec6b24f53aa02371a703d4ff173136f60f18d0faa0e3412521c63d0c7635ca486c1050155222631e863b19ad200631e8c4a8aab290c2aa82c90e1e47d22aaca430aaa19da33dc4ab096e19f22aac255148619ec2aa86a91c0a091ca7486e30e3a2914a3f880119d22dfc0f18d869003200431e8d58900318f42318d5b1aaa2754a449247109a344443892328cf71c5433bc5df07be500c23b84ab0cf9155652186a91c0a53a42aa8677174219eca3f88011c0e3432400cba103c636f233dc6a91c0a36f438e94da8cef))))) (q (q (q (ReplayFast.packedGroup 6 0x1a94277920aa42f2e9c31f8c389abf1484a78836b05ba302427394f72af6357c905c4070bb9357e2778d5e8f731ee42bb8c149abf1aa4360957b0d4930260a183008b6b1c641a1944e8a43139c1b582ed0a4206142b48c090b6a19dcaa78021006605422dac569030a0dac35182eb0ac212d423b802302a206b2290c2ed2b5a148497a85b48f730f942629217098516d62da84e705da56b460287b90a720dac6af817326c5357ea9594b50c8a30545ec93b307ca207c40984c28f7318f42dac4e705da56b42908c0525ea0cf41b587b926c605cc2da47b986d64d8c0b9947f067a3054a5a952b2b3a18fc9d984df0d720b649058be48b6b35fc6af8d5719324ecc26f82d90d72207c42488130b6a4aaa290d2a92b2e14820d8c05b03611486ad692a909ce1aa429087b9296a54acace863d0c7e0b649e68a8a903315cc29647b9a55256b427386a90a4214e4ace82d92a5652d49e4864517b20f9426188190f720bc409b8a96a7930b6457481372792355c26f84fb026e2ba2954d5ad06d64aa49cdc56920494c0e9f485dca55351fcad692a9180a139caa48c15296a54acace863d0c7e15dc26f82d90d722f0c5f2930328a14aa660295ad09ce552460a94b52a564e6cace84df0aee0b6435c9451110a5564432467b86c24aa41ae45218e1a0dac171839b0cf646dca8a921123761484a7142af85620abc3ac55ad890256ae0c2836b26c556a625a8476a9ef0d841ae82a329ed30260c285691812157aad3c875107e17c2ad2c137279d568e33484d10cf956861148608ab3f109ca7d54b38d9a109c3044481a9e21204a59481590062052a59d59f298252d4ace86b5296548ee35a923aab3f139ca95559dab3a191431e8bbca967137c16c86d710de204443284c30b6a52caacecc992b3718fc5db523ba476130a8fed1fd0dad54aea9586450c7a2fd2a95cd570c7e2f72a78d52b29e1120624094c0a38f137c8e354f7a9ee0984ac8c021006e101a240c36b0d52120433d91b70d920e6c171870f2a2a504c8dd85210d49378e66183e519a512066f18480a217442ca5a4de386d64d8c0b98de318294d8eac885dea2331aa49b1448189ce0b8c1b58c152b3244642bb86b10dae21b443b8871237a20dc8c286f30b46188c2408d56a6c716ec9b14de38d623014a5a8de3276552d6a5a863d0c7e2f7a9d9c4df276556666a8863d1b0d54ce2e085bf2a65565e2c890d0aaef55dc6d7559585b21ad4187557b830205f40c280910b8216fc8ef957b2a65564635085c10ced22b602f88acaadf0244012953ea93b1aa44685223aa4a0d6a554d56f2a6520d6048802f0ced200635886b50d6632ea273c36b0ade40941b584e705ba41aa273d49d06d615bc27393731001139e2b784e7262206142b084b529b92006911949d07fe15bc35488d128fe55d4ac995912b261314a6088010b4620d4438923315512006aca88010aee2a8c0f48c22ab2b31ec2bb8c5eab272a7c0f48c20ab2319145d3558f88f253ae25a84b70aa952761b5856f26e60daca4e84e726220614a75549d8ade1394285814706d60c842ee856f09ca142c0a2813f0b8216fca4e91df01ba55ee2ce9190aaeb310431e8c64aadf037c130554f86d606b2a68d2cb29a154fe1ae835f01265492a9ac09101260d7aa99c36b2a4a00e40c08676a4470dac2b793732445549617482eb00715476048808f0361545e2e08206aa170a64130467b85c60e6c364867b066553fe389838f0e11488e2b7836b2446139c98881850ac212d4a6e94eb8a2a5124aa78676a9bb0f4423b54d58d624afaa24c6a905d217043525223a446305660a863d0c7e2faa60acc150c8a35fa911cc050ade0dac91183ff29aa15bc35486b129ba18f431f8bdf0aee23445e186d710da46f4abc945117ca51245db54dd8d6215bc468939b0dae21dc41b94b50aee168c0f48ae90c8a13145ec5223a44615bc1b594d5a04a5306a999516a44730142b7836b298218f431f922317bd530691194b597fe19146af52238aee1ac436b886f10da1ec440e91bd0dee0de4911854b02e6553c1ae522389ba1a34911493f927e1bd2a4ec56f0d3e17042df94dd0a153016602863f0c7a2f82a24c5bb26a550dea63837d127d488e911850aa6f30b8c1cd835ca36f0b8c1cd835a9ad309c4a974c098ad250dca0445558e1a54fa123c2470aaa5272522c6411931091e2aa847b048e52f460445558aaa159c6b484e7148a4c44a7f4e07977a4f4c54b4dbd8c8e19fa6b4c5550ace1aac46882470aaa4c442b38a451ad24c447038dbd236d35a62b380950bc20f441ff840308ee273401c80d526f235a41b495909ad330146b4939b99b619145e74d6983c65472602cd690c8a3012983c6730d01441e3218bce848f441caba8246a20f15542b39311048e139c2ae94d52a1611da6b5c19b1f39091e6b5824708f652f452142479ad6091c7a994ea955330a463181e9155119ee6e9835a8cef0d841ae82a304c1091e6b595351ad611e4123870f0cf5091e6b584790aaa441c31d8d6b260e155433b8246a48f13142d1467788f60f441ee856f0a1604bc1ef84630c7a19dc92386b12b1e51fc6ba52478c7a1b5c43787b1103a1774178956f1aba1a349f546778bba46d2123d4b508f600d401b94c10cee0da4231863d29da2ddca3f924716e22d841239232a6a7) (ReplayFast.packedGroup 6 0x25e43679655118214c4a7348c193f6255c4df8a352a8e2302480c06d00d2240411f49978b2214b2480c8c1137e28d415682d10592265c275887903ba1f5c48095bb075628ec1bc86c70e1e1c1c32e8028acab0cdca19565380da01ac197c6a10d320cbab28c5670dd926fe02f8539137d593e3879412a30f19748c3564d8e3a0b3433f4fed86d23fb2ae7c5bb00de01b4ae75207a0360964903564b854a080ca1247e9892e1fa27cdc16b1f35405e2b99016ab5b1c3cad6434186da0d02604c375181102860ea80a0ac930da436e404781e2011a0aac56502a9060e2b48182ac8f0d9c181415980c60562937c06324dd0ef60dd83bca4af022492b56458e92105a940c5ef25020c2ab21c43f008601dab20c7930e8601d40039350866305bc3f4843923c6217400a80050661496e044925aac7f196c23b563dac2200a2225c16f089558ee02e91f7029956861bb95a0ac73015404142fb86e60beab1bc3730dd958d602e8406a17b04cc95f43958cd242f21c9c395072603a2972d2e50cf958ce2bb9218a9170294a4556318122023c0d7562f812202542b0562dabb657b2b0cc091011e06a2a7dc42b0cca53eaab7c2c10cce1a02983c36b0122024c06b80d91f3a55ba260d58d0d5258641bb82c925a651fc2f085df0502024c35086990b7e16f402d80a52baa130498380272a9d58ae2df83fd0bb957362b495ccac5317842ef85bf080d589e20185e0ac27582cb09562584660cca196c6a10d320cb2b11d2630e7d4ec62b493b0ac4317f4352561f86e21142885c86f221654aaae6d5cd0ac209dc0e780e8ac3b12ac26d561b8d9a1822b0cc6a92c223fcc014554f8ade553c01c561780ba05429d8d3b12be600e2b0ac039030254fa75cc4ef07c1351e3678d468b0b577c34141558b0a055274fcf551d723a7ab09cbcf0c7a2f0ab08c36b2ba9583e2618bc6ac1b196c31a560b8c8a18fc66d54a18d965282b04c09101260d82b03d5df0d0157e604a95f8ac0b167444c960383aa0d72a5dc6e50cfd060e0c194baac034d7c2af402b81a200aaaffd5df0cfd57f6aef95dc9e2b012478a55fb8396048c0b455f987a200e280bc49f202d570e35186a12b8557de0b3832ea7970aac339521b8d72486a8a4c2db27953c5e78b9149086a453a983d1df0072136c06f9306abeb093ca0b8680abe715a427a81832be656a42b055f38ad257342ae84770306477a925d52f2496486aaf8c69d28625492aa7c13f0302553aaeec6852bba19fa9d7c6b1275e4872af7cd4b0c7a3472af6c6cf294157ae2ef86a10b7e170418095e9827a00e2af3c2df05c200e2aedc2e52bb5579602d92eeabc70c5c35255e18a3a144435255df81a6035433955dd8962136aaedc2e70071576625784da89031ac4240473b8d621ceaaebc6cf09e20b9c35255d58ada46226e8d18f0b3a074c6e8475780ce1d5aae9c16724d557463df8886823f047c09086a4ab9f1afc30455cd8ad2156aacec1fb04d952ee27a855c8bdb17b4397537b86ee16f412c86352b3a52ec0c2856926f60d7c155870303aa3e72ae5c37d27d15676354959d297709642de86390c6a12dca5d8474a3b30e2c8ec55c98ada47a2165c377014a0b2c13e55b7805a56daae3c6cb0c0941c683a8ebd087241c2ae2c0d301a20e92ae1c3e12a49466e2b686ab2335570640086d286830d0489955bf853a0e92adec39b0f854276014871b06d615b484e55bb86fa0eaaad7c3eb2b5d56e62c393faab6f00740a8951cab6b0e3c9be55b38b0a4342ad8c36b073e05f41ae55af87d23472ad5c3eb2b5556b61ce866b0e0d56ae1f48d12a18f1c442b690c70e0956862b6938aab3b15a4468557b8c822f7aaacc641187d54ce3208bea983f185460f54f78d961a947dbc5c51f6d52d62e395a0a95f06141ae485189be21bc436881d237a21442a552c38e3a21b48de923106f24b0a960c33b0e3a4b02a56c3a505560a9c30353e98aee4ecc9649218a79b18fc68253c9981618fc6e353c3a5a213229b1c63b152d4ca6387866327f619fc8ac867ca557190c31d8c12a53703fc94d4bff8c8618ec5ff52a985a6135c34051c787d60fa468a51c18eb21f742be511985b204dc1784b55a95a3722014c02925f92aa6a2892152a5d28760379328940715bc0c293c293e72b642908c8893ab0d148844835835a206e0d787b980b20542290c2d92799139e09b9566805356ac0144481a3821b5a014c0290a4253c2015c0e509b500a61b5802926e60b749b1819f060100a660287b90da2120427380292232280c50e881b14cd00a6273836b0f721b4424082dd181220d488c9363005200ac0b98aa9254a0de4a5a89d513e6283c23291c7241e207c1f18b5527de1acc52e49d58aee206c91889d5110a119440e9172a4171ad4097923c8f73530429c87b8a2330dac16e8835181254cc2ef4d5f896a11e26a3c4ef0d49206e2bb86b116aa207c44393b3246205cc1bc91928f733014273952b06d6139c6af848105ba53dc0b987b9296a137c6a3880f10364ecc60a4d4786d60b74604883509f20f8c2ee89cd2a651ee6a5a836b09ce357c24082dd181253dc0b98c1509be15dc9d9881f104620744388813111620ccabc8d470f7213e42d183e3087a4fbc9658d789a8f47fc6a38d1d1a3213ac88c8c829a8f119490594af1a8d482e2dd86a90d96)) (q (ReplayFast.packedGroup 6 0x36406b8095005a00bc1a3833f02d208c44bf8ebf1dea0c242f38f2d1e960e949df93172cc6286a4f3c095011e3a347a18f37090a279c308853913615b4e526861113a25a24b6496d1a7765b3e532863b14995b36018801d13e21034232894f14495a26018801d09aa5a2423056c9949a036c06b8031003a5b242ce894f13e2103450696cb87d63cdab64c0911dae0254b318a2509da158ab63c55f2cc6289294bd1092442036c06c802f252e1b0c33982312d8b3d2c2f38ef482eb296c0488ed701263c1c06c80d7005a00bcaa482311dea3c8c3c79263119e05a475f8117037e14dc51781df02e95b0e3729504ad830da4b60825524455b0601c818b2a7d3e5604980951f295afe12c83692c9209fcb5ec10301554d262c89348ad6f37a4b5b8e76ad675acc62b56bb8dce4d7c04880e8a9231a4c348842729215ae63708684ad6f10e473956b582223852b59c3eb18915ac69148a169a23190468856af8c823102b21c0f92c855ab62cc92a291eb18f447a56ab8c8234725c0c0e50dc212bc8ed4b3f970204dc59f56a9825e1b9c37486ab0d5a547445c56a78c8235e2b52c64118915a8e335867ead431b84b4fc4d72ac95a7634b86e92c115a6e169810cad33135c34256978d9a0ccaa98c52d0a62505a8b0c65d0e1a54c4908867ea0cb4404832830922c15a560528280a0831aac1bb9040ad27080c130569184aa1f12b47c66d0c0558b6b168038ad1b1b1c2cd8708ad170d2411e5603839e580ab44c40d0a761022b43c06100c6019c75f42b385664bdab28c6ab2ca148462aa9159242150a62bb9428813b065c02280ef013a1914751560d8b865832b42c7a905695a0e02c92eead030474090855cacff15bc285567d866e4e02b3dd15d0bd243d2b3cc5e9172959de36594b5085200e2a0ec4a5283959d61358485124959ce0768078ace306ec07e875c9fbb3f747b74fd99fb23d8a7eec1931fb93f660c98fd8acdf293449c820f12cd59b6484893104d63f6ab35c033029519be08b815e84b719bc12d8634acd30dc40d75667896a1564a0a56658f02498c3a056639e8e151c7a15661896a5052159d2fb0565597e01e8076a9bb12aca6e409b81362a62b2dc01f2cb5517638f856b28b9597604580891f1509360fc82650499596e01a8408acb3041c3424b8f82d63da23a8c7e10ea129ee5c78a7b03d22d62680c05502a12e563e4841916bf0044567c01724052a065408d01159e077c5af4a8195022e540ee8b10950307a40f18a80acaf18fc32954b98bca107ca5c8652acab129c24d85a28cb3129c32c562380c60194189546186de51829d8d2751d512f9e07b928900f124964928be717d22f4430a8be30c2651fc5f2492597ce2fa44928ba90a622a2caa38bdc97cf514c1a38bc3151614dc0f48be0924b24945f48715124a2fa41a2944e924b4c4c5db8be717ca183c3098be317a23fcc8e8958d07c610041fd83ff17ba2494275886f1022130c5ef93b116521404aefc13515152f9ea3f8be30c2a2f441a08bc317c62f9c54581e917c252fe26a94be97cf196c31d8be6a9cf0d9c18054398cb64bf2989c3370f3510a62e284290c114b0e36387050b224abe25a84749c03170c302436d9c02197c319433586da0cd22adc4730ab54a06323947ca4970b4438e947f0d0a19fc2ef85e1096216f433995df055208fc02b845b01050cd619a9380a41b0dbc166871d0775478635c924aa2530a1c8f0500f8d72483490c500384ba094c0144fef81fe132a535c19b031929660309312947718bc8c98246946b00fc089819101ea05dcb118076944311fc1f94a17893a0f2420b4a0f822606dc0bb4a09838e058a4fdc45f021216a4aec49f7820a12ac055802308e9276e2de86349357197433f49a78cba18d24cbc5672005261e1b889838d5641024a8c0f700f1248638787089193177446448a78c8e493a3a9c74300ed1c062e1901a8d5f248419945ed8d3a1a6c0c2913506d61c02233c49b03d61d4a070c0e1114e25442f6820900da01a436786c71306119c53545ed914e15cc36086af0d9e1b2c36394d314b214c42f649518d82269a453c0e1004e006c3688951114e261c367853106920544a1c495192a223044d589bf117615dc4cb49bf83d223024d5c9510d3615cc46081e903c644d444949518d9e03844a8805f0da2009c00d834928720544298841292a3254407088a724720df436788a2932f1b1c46e49518d8e2304070895092f306144b4c36b06b9258e25281f7250125464d581e911b92536231863292430de491c49138272484a47bc5692401238e08c811109f5145616c90bc83db03d40f692af00ed038628a805f0a62038406784db135e1914490880f8e3a0b3434245158d8e1b2c36786c10d5e14544718a590bdb258c4c182d9118229ac504806f00da009c00d88d702a217b451090d103be244a2f6c1370aee569426f8fef201e17b440748e38a2a1b1c357869d118223dc4a689690dae238c1b890d112a225de2bb885091c7227c46081df11c523de36788f712ee551c45148f78d5e230436b886f0f621b1c47b837112f2265c4378811137e283cad288dc937f15dc96149978d5e1b5c43788110d3227dc45d81370a020f8c2ee8a1707d6276a4bcc3710d2215a489448f791ee484a4abc6c700de01ac276899692031b3cb2a48c19202) (q (ReplayFast.packedGroup 6 0x94526809501265b3c310960d0c72296c350861113a20bec18f832b012a023c0498091268213544f88235059208e403d966f1f26120c869432b9352236c0f48a38863f0b4438e841485f70cdc17d831e82eb024c048839b2aa500960ba80252da21c34aa1431f8c8624e20bac02501b2035c04980912aa6279c98682e31f3a58243e286e5004a023c0489543122e59bc76581931d0500960128175063e02642f48a4108d20cac04a80930c6d11a606c80db01ae024c04884688133036406d80d70126024404c84698ce603c43508eb706c5026606c802f0462025477b809301323bfc2f2863714ad0c7e06c802f04620254049831f08d23bdc04c8eff0bca4c3c52b44698bd2296c2f480950062007404985390a66272c20584331e0a3ce47a0828d093a0f2431394b8863f0c7c2f48a410bd24eec195c63b14ad0c7e06c802f04620c7c52d8031003a14e429989cb081610cc779431f81b200bc11880d7005a0c7c0b48eb2863f036401782310dde0cac77d870301263bb40488ecd1de20a3c0df8117012a3bdc24e808f1d0a019c042831f08d210bc50b928d01de4a42234c031003a11a43088433149a24c47794469812627444b892a50a6622bc4a4852113710c7e04a8ef7079212740488ecd006200740bd831f0ee10cae0488ecd037e025477b83c9093a00c400e85470b0620a418fd28d082e10bc21984091de503c604a80930c71026677686271dfd009606c80d7012602443018099004a1a743668eb6804b009419580f102ae0c7c34f852c863f009419580f102ae49dc04986090132180c06c80d7012211a2012c0990c06036406b809501260244012846d0ac5009630180990c16036c06c80d7004a033404a809126be5aec37585510d9644f418f86a12c110c7e06b86090d4a0c7ca56898125f9182e06c80d7012a024c04885650ac211b634d869f0d461824234c22f1d6d03c62f1817501e2145c195894f0a8a025476083c9093a023c73f8031003a107c3f2840d0fee182c75e432b8c0605d406d80d7006200742ce88630a5e14d42d4840b1d5a27420bcc19303dd03c604c8095012602440788ecf1e123ad47868547065503c6078809901ae00b40bc8169012a0c6c7904179813205d40bc832b81ae00b40b4809501221b3418d83232c361a7c2b19221144905e61e4849d0bc6035c0168091083e1fac9268169060a0c8c8a88ecd0a8e3bea078c1751d8a025476083c901223abc2518547011e39fc2f1817908da11a424280f12d9a3af20bcc4a30ff24a3420f40f1812a3b040478e7f006200742428ebd081214fc20640998c06178c0ba8067012a023c0428031003a024c048898506563a2c536897f0f2a03c47578e7f1d6a3b147608547051e128c1e48e811d86026423484851d7a11642044099851e151c3fe87fb0ffe4b9c934875d282205e404c801328b13a0603380f3251d25fe43180db0062035c0128095003a02444bf935f0dd654fa4bfc095012602442b295450ac1218e06d80d70a6e1672078c32b131e3a2c53685e3011e024c0788e911e1a0a3c43187e5252a4dc47744863812a3d3c1e4849d0062007420c842f0866102479e40f18bc60254018801d0126128c0788f09051e218c20f841d078610bc79c89318a66102a431c09501263c240478e8f0fca4a549b88ee681e3178c047809110c61f94931893101e23a0408b94109263024c0488ecf022e25fa078c5e310c64a3425181c500ce0214048828f12624a4407880f31da23b6c11986790c0d29b62f1809501223cbc76a8a6d1d7624c47994e8b81ae00b40b44a6d812a3cbc0478e8b0062007477085410a7a102c2d48a6c9dc30254797808f1d16036c01880d7019a00742ce894f0a72136c2068a6d9e623ab424189b09263045c498432b8d7e0cfc195498581260244aa98985141a29b41a44e87859209ea536c091232526163018a6d130a1b341954985930a3a1c50689a89d0f0df478d43b986de0ee2195c22f0c121a841954a0d81260244455c36506bd180e30188ab2212299404a80931e063c8433186271e51279e049809106ce4a624bfc09301223b3c786893190c6231699c94109157180c45586630c0d22ae0478093046609ec97e489d8c7629923b9ce871dc209bc78046038d8a170cb474175812a024c0488f431e0e3b5c0ba8773149a3c7c30186eb227a54d45328627113a3d2c3819663144a253c4558a0c8c07231436286630c05231646289310d96023c049897f0d420b7430482331dca09ecb37497f9bc21a942e1889d14c924c606c80d70126024434d869f0d46180c304897f0e0624c24bfc09101260d8a498c3191d6d23160488ed7012a5b1a301c0931e0e02547a18f4b0c06189c2e18a64915727c4b6696ca913b02547a18a4d2d925a244f896cd13a20f9c79b47738d7e48840498f07011e22ac11987731e2609ec7728265113922ae2f180931e0e3bd4791878f252a3b940498f07011e3c94746477381ae00b419f81691d7e0d140498f07011e08cc789827b1dca099449885d711563cda0bac0d901ae00b401781752da64a5c4f3897f0c220d1c1a2833f02d208c475f8ef50bce3d2c3b988ab805a00740b592431d491dce0498f0703f60a3406b802d02d23afc0488ed7012a3d0c457877311565a2479688c5262e3d1c0f5849f24ad25fe94b80911dae) (ReplayFast.packedGroup 6 0x227421c8f270ee61c5434285130f3a2204450889d087203f424b82d30466476c77e81cf10ce3b7244ec7730e2a19f444088a11eae03d48bc889d23b645540e981cf2316423c85f816f11b643ac02092da91b71a141848233222d227638a95649103144c3ce88811d5a225c8cb84351ead225e21c84311e7d220638a86850a261e7411c888122f210c48b34881886610dc8b2479d912e1dcc38a867d0cbe4b7c342889d1e921e7445088812a99228600e80311f2a24c2440c897234622747a480f90e2a1a140da81d303aa420c8c0816f22da08cc440489d912e1c54342823922d9225e38a8685112e041c041823900ae458c21e916a912f1c5433e865f25be009432d8625113a3d1421e8f3711b6228429e8896914303f4299840b1dea228424a94151e85236e38a86850cfa1dcc45f88d5039e0b4c8ed48d5a6ba500c29988cf8bbe101245fc505112d22862ce918f03a6073c7968ebf10ce3b5a44ec79d0a66225e7f9840488173fccaa18231004200dc20547738ee614f402f8a2d135e4bac3cac64113851dce31286c1041215cc460806f00d6017c4e985770a5a13b44dd46258e2a4eec32e91610aaa19f42b985a904111056272958a80f70b2403d432b89be04d427d402586561dcc01289e711ce10543ca8942882b0774450432b811e024c9dc8414804b0bb4016801d112e253c195818f0296227445f88970a5e0cac00e802d05da063c0a5862503be00940498a331f2a5834515860f145d18960998624917f009404988bf116a119446a8f95119d227604a808f01224a7444e81971f210cae047809106563e5446d81a911ea244246dc2ed005a00743b9814a86570bb419587738ee61052195c09312120cacb06863b1221233e465960d0c1e233a44bc89705da023c048801d005a05440d488b9004a025404988db261e583447486b1290251dc2ea8a0091d3009452f860f14a5236e04882ed011e00740168151035222e444b80252902536c5034897804a0bb40478091003a00b40a881a91172225c04882ed011e00740168151035222e47ca88db2902281a46dc2ed003a00b40a8808f012206a445c8625913a18947ed489d812a023c048929d1fbd225ea4088fa8fcf277c31e8a1e8f2b260420a461d811e024c967441593da4f54492432b804a242c3078908804b0094195891713ce2272195c02511b61e540ef8a388327036c06b809501225802012c025006200b400e802f032614e4a0c41938d7e064c17d86df032600740478091035200b429992d685f71b8c3729630832714cc30e801d11d20334041802503261c5433f85ff047d064e96e802501b2035c0c983a50a264fea0c9c79525ba0074016814d0d7e23a4066808311fe22e444b80d702d200c401282c90a26064ca3f840b082a4d9419587e705f5064e04a808f01223a9c74a8e7d1d263aac750849f01de064c031811722e9225e7ed889711da07a448248ff868a4882474c42700491fe613582671fc51e5629b89f101261e54b0687f8915f0b2433f4795804a00c400e802f005a506426a89f10f2a4f523fcc63d14c91e5616496c3278900964f388af08d200943fc89390f2a00943fc93e31271238601e861f2ce620bc3a34795804a1fe43ca48af804a1fe44b380d7005a007446d8169113a245c0a58133011e02440b78fc88ff31fe444ec36b0641218e21d879c8ff31fe429988b88ff30074016814b011e024443187f90876227429c88ae913b227421d81dd0a722622431c01d005a052c47388630c3b1874aa14863912e035c0168093012205a4474886305b20bc43d787b70f76205c470837906c60d7c35186eb2c5e14cc47f93cf11f52386038809511c203d40b7830d1fa23f3c513828d093a1cb2470c6bb02de0c4244ec0d7005a0cf41a381691ea9218e0498fdb1f9605bc44b48298b621a1230ec6e501330b8cb044025804a20a47ca861d0132036c04980912aa60b8c0ba93cb29760d82414c0250132552416488288f2b3e5431f8a648ee70ddc19044698126024417187c481330094a3f80250d520364431846901323e54b1e89e70ee600bc118802d003a052c3ca89a1121607744674795811e024c048879511c217a47838ee5113a3a92470c08f012602447768edf1d322276135945b11c120a67ca88288133009423487730126024450683af071e02641b04863859211a23b9c09301221dcc2ef86a10f891dce11c82d10bbe1a847ca80d901ae024c0488363074a44244144469804a11a43b94829a7ca29923fed46d1f5d1fe67c78fdc8f2b3a342f48e848ee70364017861d046208fa04cc0990d3a4fc452d461da8fe0092305c7730c163a0c1328e888c17099c1358ee28c071c5433f409981b200947ca80db0ce600bc11896c50bd202622c1c23f28fe08c2234c0cd003a11a2236c6a10bbd11a6041845d0bc101ee047809304f5009606c80cd003a00bc012807b08da020c2c182310c06279c4b3842f11b600b400e968b06ca0c8448b814b026611a2301c46d0b06296c06c802f04620b2411c89e72cde433c2f490c08b0711b452680932c1a22722a8c69d24f511b600e80cd0a72020a234c08f01223f6c7ec8fdd0bd23c8c30e882f0f2d10560478091035202547f290050bae59b47b8432b811e4e5c17d431f9ec2175c7b642fb811e024c7f38ff51ee659d4803407baa92)))) (q (q (ReplayFast.packedGroup 6 0x49fc7b7451f81d6018404585ff1ef20a4443e88391eba06f45d541ff820e39f4020810b1ee603ac06981b902de313c7b181ff0a3e322a0ffc0eb020e39f40858f73189e3d8c0b781b90082034c6438f6f03fe322e118830500ea1cf43b08160990f041c73e810b1ee603ac19841ff81d6041c73e810b1ee6313c7b181ff040237b4292451f9bda125c24c8f6f0a3e3dd2627c08b02de06e4146938510fa51d4182849909363da47b58f751ef230c61d89316985b05bc5e0c1691eb90926142826504912ee61538ded006604a45dc86a52bda1b2c1184bb980660a9c2fb8a3304612eae2938f7496a312648ea4b4188a63dca595c01326a12c8e034810701d12b0e21c85a91ee506ee0dd828910712af6045828f25212ad6143828d1ece4cd47b24ab1a5ee3d82557cf69063a3d72550c1b90a2e3d7254dc4371eed2a1620c8a838bd23dda539c04114db03e403c4a5f85123daa52dcf6714af08e47b44a5381fe133a526c8451eed290613282b48f470c747b446198bca3db418f8433265a450430c424b8522092c3d1865294670c647b4430b81163cea00bc017061528bea6e8f6c945b179c0fa8a2b811602247b28a1f86ae3d7a0fac28700ca480c3ad928303ea07ec41582631eca194c1a583570c420d4c33b48e98bce287c4744a27896601bc2f38287270e3d9479187970f9a194c31094f2943f000c007914690af023424a932e908b0a2c07f8a1f056a179424b884510ae595a422c28b01fe287c15a85e5086e21143218618943f179421b84970f524a3420e41f19ece3ddc21c828b092e03fc7b0804100f21cf43a387d9101a07c431e8fee941b048c7af81c3140f145c7ba4a01836e57ec7af49df8bde0f0c252841e9397503c9749110938f1c3c0748395269e4a8a4dcc641189526164c289b19526191457249a18c8654ca4c4d3cf17bd2616321897f8c822a2a4a4c949121525c62729530929f0b2439349498c865002292c5190a1e1a9228fc51f0a4a48fa4a1c4eb196d18361b4860c927324e413582651efd24e67bd8267206124c63208be89223143457d452b8a561a92485c90b12222cac09b8b22922304cc09a8baa92172a34537813915052426387968c920b417478e48ff91fe40542428f7291ff122c23f8f7091f705bc0b048f587864cb2476c05902a523a614a932e91b7236c2f385e91ce9236e71c85e51c6122fe96884ca91431afc3f7c65b1c0118363e281cd06b516b612c827c8a1b52acab68b4085f30d0c38a86c10c1a19fc28682f9021208fa17cc3430d4e0be42d695d88ee70414aec460d86860be435385ad02165762254c6a10c5a3ada225c2c92c910be629983430ae6189438a86c10dbe16a4aa493f1068a3fcc17c844b0c1a12a457981e919c918365788ce3189e327c1be945105b2403c44287b1258d12a62548ac303be0dac5a844a983d2078c55a8aa114ea2aa41bb820f1519112e6768afb03d2362a17ccff311b61c5436083430b521b7c289860d0a2e0d149f8954905f212fc2b986250ee612a422587ef0b4620cc3d888a1185a07a455748a1826e52ac55e83772a6e2a6a3f7cb11026e31a2225c8a10fde20cc2d18b111b7634ec30883e908963f5a450c7b1102213ec280868d07d20bc461e44a99b6e2c6465b8c710952168a3b9c34313f61dca2a4c4df226e1522306c65b0b8618323b9c7150d820d0c2d486df068a4fc4aa486eb095e12fc2b987730c4a23a4156810b05920b044738ff30b26228445f88ed0b4620cc40888f518fe33c46138521158d23d632183e92c1d23b65e4864319f122fe4b588bf03d22a143218ab891d3236c11f48e78b3a064c07448db8e2a1b0436f943d0a1b198432d850d0d4e48fcaa4823085f31c5436086df05f214cc1b5814e91ab0424b1c48bf9956190c5dc48a1914222fc0f48cc70c862f0245fcd3b198a25ac643479d94f2190453943438a6e0d0a205c6430c822f421a1c40b25d61e7438a867d0cb6191c34285730c4a1b0429985170dbe22fc8c782330e2a1b7c1a18d2111ea2b4a1a1c7150dbe235446d83431a3e0fac6a1434391ce0fac1a18ad091cf34bc68b8d3d0d6e1bcc442888b103a20dc97f94a6868756ac1f58d190d6e1bcc44288112b4a30bc0f48343197d236e8e38d3491ab235438a86df11ce23b447486f2917f102c975879d117e271c32089b0917f164c38a868511b619f2450cadf157e25ac558440b8e2a19f432f92df0d0a1dcc450840b039e5532205c5370e2a19f496f83e30f3a196c32385730c4a22fc36092bb231e1b7c0e985330816235447488ed0de6239c69088f583d20d1c66048ed9a7607a41a38cce91d323a469d8d490d76323c19e81e9199d23a635b86b9286a322a473c8851022130c696850103d204dc66183431861235656d8ad315be2b5435b86f325c6130a45fc7150cfa22fc46a4881997e1904663479d8e2a1a14440879d113b041c433c05701051e7638a867d25be196c289879d11022274433843b086e239c0ea81cf1e623b6c299840b1df217a41498309281e1da43b5924d0fda45441118f0b002e18bc20f849d1e99239e38a867d0d0a220445088db8cbe4b7c3b9954c913b145c289879d113a10ec21b8ec2913b145c289879d113a10e476348678ee61c5433e86850a261e7444088a1113a10e44338f3505a64552433c5130f3a) (ReplayFast.packedGroup 6 0xfcc7bb4793850e03ec0dc81f726a21e4c92687dd0a263dd424c940d0b420c2c0468f651ee218bc8f885450af91db614f92bc863f022c9ab4215a49a45420dac31f1cfa06d421782151ee6034404180571eda10f47bb431f836a08547b9822188863dda0dac2151ee606d424c8f75044207962898f6e836b079473e82211ede115c10a8f73119e3dac0ea8f750b4203f418f879915623d8c0da80d101063d8402b81f71eda480c14a8f791eee20bc3b648cf842a3dcc07e831f04423dbc75a8ab11ec608547b980fd0f3206d4149934a8f3308547b980fd15623d8c04480bf1ebe072c0e68f5d04463daa0f2c2151ee603f45588f630f320224001800d1ebe072c0e68f5d1ed605bc8cc81e48f3308547b980fd063e2ac47b181b50f324cbc7ba82931ed63abc97c87558e8e2034a2a431f8bc608847b7831f1cfa115c3aa482f84423dbc1eb8ab11ec60a343c7ceb11ec91db610a8f731ee223fc1e284c910161f7c5108f608eab08847b780e501a210b40118082863f178c1108f6f036a03943aa876d085a103c1e78f711eda023418f475595623d8c149821b1ed63abc6dd87548edb178c1108f6f15623d8c0da80e501c6113c7bb8f6d11d2010c7bc8a59011602340448f651ee23d7c31781cd121219ca18fc04314b1088610a8f7304423d7407e81cb1ebe02240da8ab11ec601940e88f6b0526074c7ba831f1cfa10e45a8431f95623d8c03282151ee608847ae80fd092e072c7af8089036a07447b5829325224a34068831f0106015c7b68735886244aa18fc2151ee608847ae81cb1ebe02240da8ab11ec6019407e81d11ed60a4c0e98f75085e2d42110c2151ee603f424b8ab11ec601940da831f1ed607347af80890e6a0884948928d15361072110cab11ec60a1c7b382151ee6125c07e833104411cd65588a831ec50c7e10a8f73092e03f45588f6305262a0c1114215842a3d9c3b6822194ae39f210ac76d1cfa117c3b68e7d01f62ac47b182871eee01940da80d11ec208540fb91cd01060c7c2f08023138a2b6439a87a90f4a4ac441c93510442178c8e78f6e8e6b03ec5588f63050e4b5415c8f6b03ba07340d48b64842b1db473e91cd1eee0c7c5588f631ec207dc156823d0eda39f407d82871eee03447b6804f08663dbc0418023239e178c9a8878f0f2e4ac439a882f0f52085430b92d505720bb43688f6b074e0e641a4476d9eee03d43b68ab11ec606d44678f6f0bd210ec5ca82931ed63abc7528dbba4a64be2467cab11ec61e647ba876d036a233c7b8808d1b763abc7b5939325623acc75ac51b1eb93ace1498309043a004c9394eaf83a23aae0b78f5c9b77233c7b8808d15623d8c3cc8f750eda06d406e80d71bda36ec7bc8eab25e201d47b6803b079e1134365850f0bea54943524eab95623d8c03281b50e7a3aac9d048cf88a6233a755c2870cf23d9a474c29511d1233e1eb8ab11ec6039420791e70bc6233c7b68043088201e439e92651e463d9423b85c30c5e1812467c40f005653cc29785c3119d1db607280bb190e3de43cc8f750946127c7b78f7107ae1db4217963f081d1db66438f7901761e647ba84a31ede1db439e849f1ee20f5c03c803b0086114c7b6931f00551e665588f63036a074c0ea8f5d24823daa110c0c915623d8c2f484a304423dd40e981d51eba0c247b5476da4ca1db43b080c915623d8c75585e31e464d447b280130f3221747ae4799836a03940e581d31ebe3dd424f8f7107ae18bc3cc847c9d571d8405d8ab11ec606d47578f6b1d563dd40e992411eb93abe0e881cd1eba4e0c42e4eab893e3dc4747c453081d2ac67488ab1036a05bc07a8f5d1ed207440e581d304663dac7af8f751eee3d847b382890112010428d8f6f0876128c52c4ab19ed208dc7478ab10ec23a960da81d1039a3d749c1815e95631cf45588e909d430a2c15c4ab18f9603dc558475583a207343aa8f5c9d3328cc7b54e95888603e424c8a589d27146c7b74e919c7239f23e5ce8b1ecd1d563e58f5e856739f47b583a9051203d47b080410566098c1328f6503fa439c3ba82611ede178c31787551ee13a3e73e80f51ed63a2c7b392d50f523a369568ab09d1708cc7b44e89a5da3d9a3c6c0410f1936ee03082950bce480c41c8007203d289e037802501d24e1c14182a7053a3d947b18f6703f636ec9a887970f9a432c3138a271ee1195e14a8493097212b425986571eea3dcc7b8844301f2215c2bd84ce8a3f03e452c41ff85223de41428f670a3e07fa742c43b019202e41e48f6100825912741c7551d0301047b04e7f85120a5c7b38f79021612c499546199eda0f0c30c4a4d846a29347b34e39846e3da2700c42f088210b41e78f6c9b7700942f485e71ede4cdc7bc4d2d9ef2126c07f85e30506146c7ae8063038a088c7b182a11eca4eac41586570de2313a111c1c500c60c24690929124e64ac400982229a43003400791fa948303fc14182a705463d8c7b28f611e4647b45204c8b9ef2321e25284a71ede313e2898f7483e730b40f94aa19eba0c8c7b5451f811617fc7b7806701d6035406880d3019a147c73e810916463dcc7b38497050a099494181bd15423dd228fc5ff1ede3ddc0758041087601e439e87450a3e1eb47b3887d850a290228fc10b1ee6147c24b849b1ede17fc7bc451f82163dcc02085e30a3e)) (q (ReplayFast.packedGroup 6 0x4a1c94880fd1ee6114c21685e3280a1d9c8a8452b802e3d74146810f004e00b40da80e910be2c8c0758f731cfa05bc0dc815d24de478c0018743044201da294c1c7189d12a67458f62883312e42598f750a8e3dc2192c5571eed005e00b83251ef20a94155812324910c9600b83251ece048c14e829924910c9600b83251ec60a9c1508f651ed60ea407d824d849a3d82192c0fb0a2e3dd42538a0d00ca048c7af8089051a2b3a147c8e91eed07860da81db944e3dda00bce9303b63de40168027036a005c07480eb051e3d8c0918f5f01120a342f784a5036e1f2455a41db836a07847b5828f1ec6048c0938125051a37b429584190c42076c352862d095249c47b241db8a56005c6f681b50246049409381e11ed610640ed8f71005a009c07480eb1ebe0a340878325074a0e9c1618f6705721e9c93194110a523dd20edc62b0c5e076c35244198a56005c0f08f6b024e049401a8ded279640047b7841908ee3dc220cc02d004e06d400b80e901d60a3c7b181231ebe0a34087849d140e019404481c3083114ae0168027036a005c07480eb03c23dac1478f6300ca048c7af8089024e0494146810f006a37b437f87030d4a3dd40e188ff1ee2127c20cc75924d250420edc6ff064a3ada00bc017051e048c09380fd0afe3dcc25784ab0ac6076a136c0f51cf9076e7af80fd1ee612ac7b884af1eea151c2568f790352181c7b180fd1ee612b47b785ef1712076c580401783c23dac00b8f690636280200bc493051e3d8c03281231ebe0224146801f0eb21d6c9489269249a4a341368f790cb212cc2558f6f1ee617bc00b849301aa106442a852a8cb3048c7af8089051a124c1478f6300ca1d64934826d1ef24a4494680d5021e007c7b894111eea12e42578f6f1ee617bc1e49319083214ae73e842f010509b6087852a83c3048c7af810f03c21964934826d0a5712f425b8a5e84db00d40f087dd0afe048c7af8089051a07041478f6300ca0494093852b0eb64b9c1bc80330f562a147b281fb28b218fc13647ab80ca37b431085290d4a18b43d547dd83c215fc0918f5f051e3d8c01a8125024e14ac32c9269021e3dd44168f5f08ee0194310862f0f5756747b2452b9bda1eac7ba84a3093e3dbc7b88a210a551eae6f685271ede1eac24e8f708f57500c29486a48cb307842bf81231ebe07041478f6300ca02240938125051a00d43ac86591eea1eac24b85271edd1eae01a8125024e07840918f5f03820224146828f1ec601942bf8759005a009c0da86591eea1eac7b993471d1119666f6849909463dbc8008b41282d15fe013802d036a03ac07e80e909623dca0f0c1231ebe07041bc828f1ec60494146810f004e00b401981b51ef22a6c07580fd01d23dcc25684af09563dbc7ba8f710bde1bc42a381e110b21fec32c88690c422a147b241e181fa3dcc2578f7509563dc42a380bb24d21f740bb81e10afd2a6e7bc81231ebe07041478f6300ca02241468a9b159f4a44946851b1ede17bc55acacf083d2ac62f38f769537049409184a7094a3dd48f98f6e950b5084130428f8f460a3a462c5e51eed0a3e0938125006637b4118828f1ede1ca62fc86010d490a3e6f68127024a00cc11887771ef2178c0918f5f051a1ca471c8e7d051e129408780fd1ee612ac2578f711eea3ddc1e4843b118a1062147ce39051e39f2394cded024e049401982310eee3de4013802d036a03a43948e7d149a04247b94729805a009c0da80e901d6049c09280330462048c7af828d051f37b43bb8f79094a178c0448f7708762804394428d85060a3c5428f7900660a3454d865b04612a6e1468e8b1ece0a2474c4a85950a0a32147c28d051e3de4542c28b0f95297e7ba882da8223dc2193c32702c50a3e1468283021e00cc41684b1097612f425b8f731ede3dd47b88a5f04620c1454d828f1eba2824193d1e5142d0a3e019828d0506297c1188ded0246049c19383231ed6592c1474a5f905a12ec7b784b71ee20f2425e8f7509623dcc14680c9021e00d400f8027005a37b42f18f77086e10643f292632a4a50443bb812b1ebd20b60168283004e06d4074828d006a007c0198ded2a4a13c43bb82310ce60b4c1cd8a5f1ecd1dde2fb96208afb50846e98362851b0a0c013802d006606d47b18287051a3d9c7b28a850afa436c130457d9ec60a347b282931ed60d5c01a802d004e007ca9282951ef200cc6f6862d0afa3dd427894a50a5204b22becf63051a3d9414a8f790c5e3dc41498f6b06ae3d7c0138a571ee60324062810f0b42151ca088777105a15f2542cf63052a3de425b8f7109763dbc1e484bd1eea009c52b8f73051a3d941498f6b0192043c1ab8f5f28221dc49468a9b1509295e14a8f79036a12c455a48918e0a1a64319478f9bda224495b8f5f021e0494278851b0a3a3dbc35284390f1e3dc44628a168f1f4adc01a878f1ece28847bc829504663d8a510c4b711ff18ac23b478f85160a143c78f78919f0724500831b1ed520be0de8b508caf179c14a93510f2e20343e68656870f1bbc0dc830501d603347b381b500e205bc0868f6906323dac73f83a9070e1f1e74687c6851f0a3c7b247db838a018c07e873d001a20e414982890f963d8a3ccd4551ee91e4e14380fb097606e403284570f26178c216840f0a260f041e78f711eea3db49d093970fb6) (q (ReplayFast.packedGroup 6 0x49520b1c0bb018e01b4a3a8f62802f04ac0da8017053e4d1a095c0251eed02de0b780bb018e001c0da806d00de3d8c7b7885b2296127402f83051ed63dc497c93170e061d0c1d380b70f0a4e0c7af81f30b3e058a00bce7d1ece005c24981b501d204ac7b181f103ea0e1c43d83051cfa031c24981b50b3a08542a293831ebe0d4447d41f59cfa005c0b782b31eed07c673e80170e0607c40fa821591323dc424e81e483eb4e0c0b18f5e83e306d443d412b802e06d442d914b1ed20c147b59317076604ac9c18f5f10f6058e063918f0a8a0d4442e412b836a37b443d918f0aa64ff205bc8992c3e417a00bc2a905563d8c8a58f6a800f37b401a80071ede0a3c7af81290256005c24984a50946127424b8f791eea3dc47b9855908fa18ac35286fd0b52226200bc0b703ea3dd419281f11ec6001c7b780171eba0a340dc85f8816f07c47b180071ede005c7ae828d083e02dc2ba8f790bde088c7b5829d05463d9c7b28a411e463dcc3cb87ed274a277c7b891cb1ed902de07381f11ec607d47ba80071ede005c7ae810f016e03f407d8f731ece196414f829902c63de47b287690bde08522bac1f11ec6005c7ae828d021e0aac1528f6b1eca0714184933e883f07c47b181f51eea0a3c7af80171eba0a3408785591ee2023420f85751ef20aac7b581c5264115d620f828f1ebe07d47ba85591ee215140f88f63000e3dbc00b8f5d051a17bc11193331ed6189c1518f64883f039c0fa8f75002e3d7408780b701fa03ec7b98f670cb20a7c14c81631ef23d943b187f7083d07c60f882a11eca022c146829b1ece03ec00b8f5d00c60a9c7b581c5252249d4087925910ba2e3c11b8e7c883f0a3c7af80071ede15142ac88691ee107c60fa8f75051e3d7c0958129002e3d74146810f006637b419281f11ef21ddc2ba8231060a49cc0e28bb91ed507c620f857f1cfa001c7b78e8b03e115fe0038a4d1edd14a625a855908e9107e0fa8f75064a005c7ae8027005a06d47b984af01d206e40848e7d02de07d47ba828f1ebe001c7b780171eba0a3408792590eae023421a8f711eda15648e54325804e00b40da80eb01fa03a42578f7283eb14a47b181f501f61f2a0fac28f1ebe0c940fa8305006614a47b182a704620d5c7b2808b0bc6005c7ae81c7000e3dbc031828d021e49643ae87ed083a18045c741f58a523d8c19282a7002e3d740e3828f1ebe0a3408781f524e6022c29541f5800e3dbc2bf81f4864b14a47b180071ede009c01681b5064a107c07580fd01f63dcc7b3876d053607d67bc88c503e9107e7b587ab000e3dbc08780171eba0c94504876b0fda49d42948f63038e0a3c7af812900c60a340199273157a00447b2841f0542178c93082308f570c940038f6f021e005c7ae8a090ed61fb42948f63038e0a3411986011ece105c07d801124e50c962948f63002e3d740e380071ede0a341828e8b1ece3da407d82370c0239f47b0804100f21d1c1928a590fda178ca374601846e3ddc21d8e7c8a5318047b380071ede1f247bc85ef002e3d741468f690a5203d43d54529838e14a23e4c7c90aeb0a3c7af80350ae91f263008f67053e15fc00b8f5d038e0a34087925902de2e3c3d5c2391cf91d4e2f785288c0303ec00b8f5d038e001c7b7828d0bf32a0c2944575811602347b28f71096e18bc0c5847c8a531f245af841e851f00b4013801702e600d400f95250fb907d60038f6f002e3d740878027005a06d407580fd01d23dcc25784ab1eea15d47b840079bda0a3c0038f630c0217e4a514007802e3d742948035005a009c00f80171eba001c1848f6b051a0a3c2f187530f5606d40fa8f672a4a217c7b980fd06163d941ab87dd89e204b20fac28f03ea17d42fd8035003e009c01680331bda52920fac28d01f61d4c14785e306163d9400b8f5d000e0c247b58f7903ea022450f47ab853a0a8c7b38f6501f60c2a3d3ce391ec51d4e1478035003e009c01680331bda321c7bc85fb0bea529237fcf6b270e3d9232cc0171eba009c01681b50dfd0a3e01a828f085a19645a046ffa2b2042c7b5932b06123d8a32ccc4f01fa00d4147842d002e3d740e384990cb2115c73e4659806a0a3c216842f002e3d74146810f0cb2057c92c91e300061d4a32cc0171d5514ae1ab8f64864b0a343ba8f6501162962147c007060a005c7ae828d021e007c01980e701aa124c25c84b3095a12ec1188f751ee23dcc7bc8f63038e023407e9259051e020c0b78e7c851f10bc22b828f1cf9001e00b8f5d051a043c0038493097212cc2568f751ee23dcc0e3808d01fa49ca003c01f000e0c947b9852b1cfa0424041452b8a563d9c01a800709e210b400b8f5d021e144c7ba81c702c6478c0b780fb0bc6005c7ae828d1bda59047b187290bfe04a47bc8f5f094e496a295c3251ee6009c01681b50a56042c3b68c8a864b313c07e8035000e10b42f184f1002e3d74146810f1bda071c24c9273011234847af8f6302521ca2003c65923c61d0c22b8e7d000e3d8c37f8f67089e0c947b646ff805a06d499e400788ae39f432c91e30e861da4926842f051a1bfc0038f67017614aa003c42f051a001c03c46ff92a2001e003821c8cb3005c7ae85290cb1076e0ed8f788cb3005c7ae810f02c514ae00b8f5d00c60a3408780350a560a6c14e82991ec63dac7b281c50116) (ReplayFast.packedGroup 6 0x4c948808d1ee212cc9c380e91ed60a947bc8d2d00763d8c55889e8802707ec7b2809303c23dcc0048f6f00de070c0da82a1002610b49c380e91ed60a946964013a562030473e8061038603ec0f2803b1ec60a1c0048f6f09663dc404692e124c612e47ba93a10f4a0ae41d380e703f63d940da82511ed60acc37783a5060a0d5c10e8f5f002610640bd42b3838600ec7b1828701f6030473e806103ca00247b784b31ee202343ae87cd09763de4941826301ce07ec7b28ded0caa188428785192d2509460e1803b1ec60a1c07d80c11cfa01840048f6f09663dc425c8f7527421e9496a41fb83c23dcc0f280091ede070c01d8f63050e030473e80fb00c2022c0fd830b27564a442f192e7255a088c7b683cf0542103ca0b8f7104a23de2150c0c11cfa07847b992ad04463db4004844f1edd088e021843f14d907860f280091ede01bc0e1803b1ec60a1c0608e7d01f601840da84ad03c23ddc01280e9054a3d94045822325220c2c95685e30aae11347b6422383c200247b7806f095a06d47bb802501d20aac11141e180123dbc0f082a1054706f47ba42a18a4e51ca0f0c1e11ee202340048f6f095a079403781c300763d8c14380fb036a0a8c18582a10dfd0a8e0e1803b1ec60a1c07d81e11ee202340608e7d00c207940048f6f0bc611347b680430a363aac92242a183ca070c01d8f63050e03ec00381b523d60c14136c3091781088e7b581c503922eac7ae41e180123dbc74785e3007600247b781c31ef207847b581e51ec60a1c07d82231d6907860048f6f095a07840f2c0091ede01bc0da8c871ef207947ba8499093e3dcc7b8845324f2199c20741e5801207920fece93001307f4063800883fb00ec7b18a83018239f40e1828701f60a8c7bb400984da01ac0fe849d09463dc40048f7483fb070c01d8f63050e03ec2fc400983fa3dcc25780c11cfa06d493c8009085e2b0c26d4009838600ec7b18287018239f407d941d1ef23ddc15285e91eca3c8c3cb92650fda1cf420d800912a109b60fe8f73038600ec7b18287018239f407d8f5d04da178c1508f791eee0a8c25180168543070c01d8f63050e03ec150426d838600ec7b1828701f609b47bc82a1894a1d4a136cf5d03fa3dcc0e1803b1ec6030473e8f770bd210ec4f4912910fe005e00b8f7483fb070c01d8f63050e030473e80fb0872125c541872c83eb0184993412b8aa6063201dc03b038604ac7b982a11eca03ec0608e7d1eee110c7b0804100f21d143d6887c825700ec1508f6505523de40e180fb018239f47bb8f61228621f431086270f523dc495694dd0aae3db201dc06d036a00ec7b992791ee204ac0fa8f6e825700ec7b9806d036a12b409541f580763dcc03681b503ea3dd4257812b825603a20fac03b1ee601b47bb81c3018239f40da802501d212c47bc85e50516220c1368f68807701b40e182ad018239f40da8f77004a110c07482b300763dbc4228f7903fa12f425b82311eea3dc418281f5155e0c9c50b80050fda1d1c12642b39eee0acc2158f6e8567178c0608e7d0886070c4228f79097a12dc7ba8f7126320a3e946880b28a9092e313824a84db233c0e38f5c8387070c7b3424d887229b20e1cf770952070c01281b50bce17a47bc8f6f053e28720e1c0c11cfa070c036806f01ea3d8c7b7843b1ec207dc02080790e7a1f8c9329351019210720e1c24d1ef2009406081b5051e0acc7b1860703864cc40748f6504da0a740458f231ed64ac42898c8727263dd2159c28f004a030473e81b5265610ac7b78f6101ea0aca147c28f09510ace0608e7d087601042498314851f09347bc80c11cfa06d414a81c326623d941368f2324ca1cf41478f6f094a0a8a147c0c11cfa38040608e7d00f2010c7b683cf089e10b20e1c295004a030473e81b501ce124c14782a31ede217c25c84b31ee63dd47b8844310ae195c0e181c903f63d7c2958f6a854710ec396428f818209b2126c025018239f40da80b7053e3dcc07480fd097612dc7b78e831ee1085614592908183296c7bb824d1ef2009403480c11ee604240da8215095a03a47b087a71eee0a0c07d85e703ee4d4484b92b104ca1ea47b292d505463daa126cf77004a01a40608f73021206d410a84ad01d203ec15282ab1eca3dac1d4824c842b03047b981091eee009403481b51ede08541478f79096203a415482a505563d8c7b28f6b1e464ac43d4874f1ec10a3e7b780c11ee63ddc8e68618842b04247bb802500d206d42f485e51ec63de415492bc81831e9c7bb80c11eba08547498287092e10dc2f48a5310164a3495890f281830a1c07d8f77037203047b78497086e59e2060c1b9050e01947bb80fb01820a343ad87ad25aa3dac5168f790f263d82146c499189d03060468f7101123d7c0458f6501820a1c07d8457081e178c11183571ed508562d08a0683fb3de425e8f7500ce03f424981fd1ec23d9414281bd063d00ee7b380fb097612cc7bc8f71007607f47b093911ec900ee2598f7109723dd425d8f7901f6001c11881f51d22110c01d41f5838e0724550403b80c202341458493292a29649cb803b079e477a0f9cf6714663dac0f9830501f61f1c1c141f382de2aba0f8c1690a221474af14163837a4e8205bc10b0ed9005e73e816f0176031c064801700da02dc7b18f671ed2058c7b58c31060a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc63d86b1188e190463684c10f532cf436b886f1022140409a8aaa8f4f16a438d867d0a6e31e42b986470f4e1c6c4af89610b1a55941ca47a78e7631ea3d1c74f0eea0d6a1a1c34325c91e6625285ef25091e4e31d91068f1f16e432485f0857b06f415e478dab9a11c400380e88edb0dac9cd476ba8fe3fcc9aa92d28bf317e449c8f7c8ed3097c103475380ba14248fb81508ea340fc0b78eee8e9f0a9c118472d854e07341d246ff8c762f6237ec4970995196602483f10ea2027a18ac06706290b0e38e80ce821b12f415581d50dfa1bfc048872d06e206cc08e874f0cb21da435686ab05861d4c43d8d0102191d4e38186fd03aa1d4c37f47698dfa469c396474f8dfa1bfc2b9874f0a6e08223a7c70303aa1d3c3a9c18525751d3e38183790ae614d402f94d32472274a396c6fd0dfe4c5c1b58185030206cc8c7872d003614bc48081508663125c1984731837207ba396c2ab03aa1bf437f8185231e0dac32c81b303020244aea887b0d5a1aac680969a8dff0dac0d746fd8ad215b48c746598e06075415584bd22aa4e1c0488f9d2cd24f442b492ba8caf05c451a46558882175c47046518d420b9c17293028c3307fc2e692050042052a300c715115d0e4e1c98909072917e604b8939205e09bc8234581804200cc0a6457f828604f47db4575acb2020a295ce9b1d3a099474b44b9895611d2254c435089911f624f938c849b093424b93de889b1d2450b441f8242533a20dd35527960d6a20cc6410c7a37221efc36f2ca10ef608e818c870f01644864339867248921c2c3850ad60e1c6df81df16410e1e1c2856b0c7a35b40ef8aec870b2ddc31e8ba2870719741a8c6c70e1e1c1a193c6450c822fea192cd610c8a300218fc4b728290c5647a84a50e610c2e0ea87c28613096474342e187be11ea163c71b25690ad60a1803a8567197438342a38e1e0b04b5142a1ab1a487a146d52f242a531a136c66122350946163823e84930ddc0d64223884e5312110c3732cf908761b48280842b161c388951483ff00d4011814a83fb07f45bc8133189907f609a8137167107ee04a806d05525482060c0c11f5a3e5c1328fa883e70dcc170813d06010796356963683c30dd483541dba43a0df443c84810fae191ca9683aa838b0964b0641c384b218e20dac149060102a608280a882f70dac4c14161823a29aa0aec0fb0429033e1b883ba818b01549bf40c18182447413590cc818309bc13390c8802f07340d4400fa5de008ca8f400d81fa47ba004c05b2bf1001e2c99134800b00347b18e8b002e0c140068f63001e3d740608e7d02de0014064800901d63d9c086828b050a001c7bc8f651ede3ddc3ba8e850bc617f47b88385285a28ba00bc00f1eba030473e816f000a002407580171ece0a1414480071eca3dac7b78f7708764be41ab873d238a3d7a00bc00d1ec600140078f5d0012005c7b281ff1ec1005e00b8f6b001e3d740608e7d02de002407583571ebe3a0496d40178012042c7b9800f1eba030473e816f000a032406280eb1d0201d439e87db1fa900367b4800505263dac14a8f790012033c52b8f73050e3d9c0078f5d018239f40b780eb1ec24bdc3a3880d1eee110c0068c310f310036002800f1eba030473e816f001203ac7b092f70e7a1d84062830502c1001e00282891ed60a147b2828b1ef20a1c7b18a3321cd001600380c1036a002408680171ee205ec7b7800f1eba39f40068f63000a1cf43b0926508a6103c2f18b2b10b9005e0078f5d0182128424f8016800b00347b1800f1eba030473e816f036a002408681c3000e05ec7b780eb00ea05740028f6d089a178cb2091e310b900367b0800f1eba030473e816f036a3d9c00480eb25ee1cf495981c5001a3d920e2c7450f5a1cf43ec81b51ece070c003817b1ede0024075877521ce178c7bc8ea1056a4b541d382631ed657146e986ef0c4219420dac0070012042c0da8f728387001c18281c31ec606d40078f5d0012030473e8f730216216c7b341c38012030473e81b51ee6042c0f941b582f60a347b7417b801e3d740608497094a128c7b98017802e3de201dc2dd29cd00360fc8248800f003c7ae80c11cfa05bc0038a2b001e3d7400481b901d6030473e80611eb1001e0608e7d1d0200ec0078f5d1ed607140608e7d00c20024075800d000e06d4616924482bb030473e804302b900360068f6082bb002407580c11cfa001c0da8c2d00e900360608e7d001a003c7ae800901d605bc3c6403b801e3d747b581c5001203ac0608e7d060a00ec0068f6102de057492992f680770c1401d800901d6030473e80611ee6042c1de8f668077003c7ae81c5018239f400480eb1ec201041108a58802716842c0400f801e12a4004800f02163dcc0608e7d0a36145c7b78f75092e06f400982931ed21e3c7b5400f9d263d9c0078f63140e0a1c25181bd0027002407585f8801f001c0da87a302d100260048f6f001e004c25c82a2802700247b7800f03fa3d740e28f6b03ca06d40df8f5f012201bc0e38f7522aa076a007c1e11ee607940048f6f00de070c01d8f63050e030473e80fb000e06d40fd8f6500263db4021843f0446296439e808d001e49947b8821d09660c149c3826d1ed5004e0fd8f65012607847b981e500123dbc03781c300763d8c14380c11cfa03ec03081b5079e) (ReplayFast.packedGroup 6 0x26fc297805f00de273c4a288ad2a8e26d2037c01b128a22b402f806f00d61b6ca2b853312de26d488c81370f6e205c9e789bb0a6e13b4104402780be01bc036802701be534cae786bf138618242e182fc86230b6435c837d298e221444387b10f7e4b1c18840df804e14e43658ffb2862170c06f40278bc601bc03686070c8e511426e8ffb232215cc39d863b004d1376a22806d00de181c323945f1ff6464452785730e750ca60d693a903510bf631d89cc81bf298431d8a48804f01bc0368a6720d2297200dc99b0036009c45b401b9336206446b801b05fa230200dc01b2ca601ac036869b0652266c406889e8037262c194899b03d6076444f88a309d621bc4368811237a1eec00d812f2c8d006e4cd88a3003610bc4c580df01ba01bc03484fb279e1a3445d895711ba0e94a2894c70af20df48fc8f1b052a1d5c8ae43299336006c40c898b0a6a0bb407088c100de01b403588d709ba15cc2e886b10d6a1acc46e88a3119a0ca4b29870329bd17468fe86d710de21b440891bd167a23744ab88bb0986122445844dd80de01ac4e4852d2322228c26e84ed0d6a0b6427588bb10de48ec43283e30ba2232259fc1bd03dd2cf6036806b247251441bc83291145274e16e94ae939301bc036806b0d3649aa4cdc98b0036241629a89be85fb14d400d40278a62006e40c898b120a0f8c4e4801b05fa23bc0ee88ac8037150c4da899b025e534c02f8027003605344e9886f10224f3cad989ba93a7017c275896f0d9e50ca4e4c99b025e2064a698945082652044da441380be14bc20942fd828e0dd4b3f86a305f924164e4899b2ca601ac036869b004e22b44828509101a585a482c06b00d224124e4c06b00d2266c4e489b50a123c7482e88ac9393266c097881929a6017c4b786b52919266e03580691d3e22b240cd3890a72037c06e9109074a262c884806f00da017c4b789d306fa1c544cd86df0d7e59ec4e44209903208224d1c5b72b4d266e036806b20c9262e4d1899b0c82262a4d1c5df131616f431e89a296731a8c27a825f06c106c602e81b0965709648d6835f0d2e1a8417181d50dda1be480d4b2386b21a9244bc8971eae3e848d14b0d9a7e18fc5ea48979ff2225c7a44b018d525124a524af987462422567c39b05652b0e370867c957b1c7433f4ab5810e02347c84ab1894a1072557c36906b52aae6a3962c954741bc1d490588fcb1f943c483f495432a8483e849f21012a86251849d21112a6e35284f589ea13cc01c4a85838612dc80d4a8389b21a0a53ec509029d29ce227840e94db06dc0dc902294d706e40db902c94bf0da42d64a5b831613d40964a5981264c7252bcd191aaa0fa46b74a4d81ee4a242ab4a41871e0d941ad4a3589d646fca6347f98ff20012519c5c30a4928be8f281be945b00fc07a817100e926ae38789aa93b709644ed46058d3a1a843024931926235cc3228c0a9263190c4984a2ba5564f22513c6430c822492103c5cb040d288635b85770ded287e3208d6092230b244884a1da78e4f3a488c3770dca2442480c6c7079e24042164a0f808e49f493647378c2a1cdcac147218e421e1c1094a0da8fe3392504c2c9122317843428883043914362868911170604cc62c4a078d421a7c500c1650259277e661861519e1260e31d839283fb07f45778139154525864b08b3f026a04cc62b496195f229fc09c8aac92bf339c3248ce892a32ddca588d5a927308dc199449b836e126a3d5c7ab19fa2e440ee8b0c921b19749a449018b324e5247fd4cb1b5d05e60db81788f1f1adc3c743858ade0e1232bc1b70cad225e21b8896882b1aac20a48558066215247dc3712915211642287c2879710dc1e54773888629ca1efc71d07bd1cd624b873485671c3c15945a78b4e1dca0dac3730369096e2e3825a91eb03b4b2f403d807a59ca214c6cb085123a60c88a0e905b00c441648e18ace4412467c45f11a9231636396ac915f021cb2e4883820a1e7a43fc3752bd521f625a960490d30dacb0a485b897a374224dc49b253521661eb94a890af1994b1f4855803e57ca422d445265120b600e9306901b1ab48a447fb8e1e568a183c3071d5119be207850f0e52571a0bcc0ef02f106fe0df866e876b016c1e884088257073c08e819f02550ebe1d783b50dd9055622991d302aa4d923ccc2950f311f7621988f48d371a6c8dc47db828a04fc7db47ab8f56077c0f48b5a8f5729f456547a78c1e35121c9c7a718ca0e4c3d58c2a8f93159c3e447d98f7e0c3a1c9c39329ea31b492794f106de203c258876a87270e4c92742d585aa5a621c9c66912c2257c1c9871d05aa1a14082948729e11f2e2b495268f8f0e3c90645958b2a4a8a3d4c37720491e9e3e387cb188e14d461c83e515561e9c3d493fb18e6257c4b086b30d8e1b5c43788110986140462f813502aa2cf40bf90c68f5314dc3d48c788f9714dc63c47a98f5253c23d5c1e915551ea61b487a918aa0b1e35582c68f531e9c12382c90f5231ec3e592cb10de204462387ab0986075c62f47ab8e361eac26986848f971c6c4af896126821a1433f8c3909b2134c30980e90cce31ca3e4c24722091ea63d487c798aa311c2b586ab0e36191486c8bb28f5303943d48c470f570f8c38d83e507d630e463684d527de4b923d4cc7b0d621e9c38d87ab187213549fa87a88f57)) (q (ReplayFast.packedGroup 6 0x148c111822f0d9a009432386650cce1abc24083790fb6273638d802505c65a5c0b380e909b21a123edcb2b02ce50d2357cbd70a5e551c5ed452384461b3411787ef004a148cae386050c0e1a7c4e6921d10f21f5c29395550a360ccc1bc83ab055a1abc0f481dd175618543ed8b6297570ab434f8025171a1f6e2b787db1756142a357c6af18022b5a357d23905da15dc61e45278ae6149c3574c018c2a2c225d5c681239a08fa291c223045e1b4401286470cca199c4e6848106f20b8cb4b816502ce03a459585230a861aac533807d047d148e34f85232c3527361118c0103d22f5a2a8c22f0d9a1fbc3e44223845e109c1118c390aa2198c33389cd0b260094074808110b72cac11f45938b12164c42d49cd97561a7c1178c39084e0094a4c95d3139a2cac03f823e983f307c6134c3d987a18543e48ad4987b1f2457f4c398cca10962128606986330cc30a8c60985b30f430a8c70985733e430a8cc4980336dc30a8d3a97b734ac30a8d9297af2c6430a8ade9783333c30a8d088f271e4c5d944fd826e1b5ca3b92bf10de175c34684fc8283050401c4bb989ee0bb4a00948097674f345e54251810209425d5c22f29652aae4cf8aaa974f36346358b95a9622e5a5c8c369240d2e3e20f958a971313bc5334b83823a05324e9c0a70811104e0c2836b05ba274c2098b8183aa19ea5bcc65b249d2d865b08c8895130b445444b618c7632325a6c56b23d12a2638f80ce911f010444741d385c6074c0e7857d066520c6a5b8332841320c41b282089103190c5eb4831910208241b48a8911022b62104c70f041259445a6840b118220c25a6c70f0412594468b86450c7a2f5469f88c18d8e2302544c643151122065a6888091831c3c4604b4d83ba2d325afc65d0cf92d4636385910e112d365a88b5f169a07a45b14b5f84121c3c0bd4b5196a22d943208b6096a3466c1044b4189ca299a06ec37301b92cf62cc80e896730a148764a7185ba078252cc229284d27ce0e8852c919b0904466823c93ab090444ec89d047923360838082912357ec0d6420984124bd444848b7826a29c2448c2092b6a150a2c0c5810601205e168838f0e26033a2b8c89118690d2e08180ae841308246888d228413220446689d50ae227cc40b88310d7a1a9c387865d121a0acc03785550696082240bcd17116e345c353836900de205a4f9d59713e620c452c840a93e7565c61a89f31a5d296632e8259041215524f9d54913e527564ea857080df1c3c486806e8037006c52c4a9b80362a6a27ac01b09e92aae00d8aaa9603006c58047db80361f6a3c6c01b0f192cae00d933a8ca3006c328441f8036107a586c01b1f6d299e00d94f68aff006c2bf426d803609b2530c01b24f1002600d8008816f006c05b49c78036271a52ec01b2d81295600d911291cf006c4734a4f80365292524c01b1701273e00d9210939b006cb3b49c98036488a1cac01b07290a8600d82a090d3006c43449c38036570a43fc01b10fd26fe00d954e9377006c8ec49b58036431a4d7c01b2bcd267e00d95da9337006ca92498b803654fa4b7c01b2661258e00d939892af006c86d487b803621ea4a2c01b22a9241600d91589177006c8ed40e9803603a201cc01b007113a600d84e88ae315c4b558d408ae315c445d48ef986a551c56c48bb91de241432088ba920b1b1c38795971062230420548ef8d8e1c3c68b8c3529622d94acb86450c7a2f5469f88c18cba09644774571919a2304482840b05ba1ab4363870f03ca15c42c884ed26921c24a7194030ac60d5c4a749059a6a078c5b248c19182102c46ec01b05ba56c446289e721b60d9c36395ad2d2a03a2460cd17116e565c69788c11a81233629b88cd11ba331a477c2090e09233646688dd9062235e32e92a6919b23345b281dd15b123366a08ad9119a551c61a48cd8ada1c3c4564135827204d454e48c987d62b42460c2210076482c64448b1906222c245dcc2f29622d8245bc64517a920c632088309163205c68b48ad8d5a489a451c643174d227ea588c3491272c3437fc6430dfd224683c948084134c3c10489a6906318ec68d47b793561edc33e481980361974387867d13564eec448863322b21a6415948178c7a34fa406c2c913551ede00d86c9282645643824795824a4ada3c8c36916551d5e647955117b51a8e2b4801b06ce0614351913502862ce2380cd292b5e35022adc01b09ea156c01c46a386ce20c234dc01b0f2119b6336870088270ad407042098b924aba070c01b281244d412a84f481bf006c0a195e880db0f0c1f840698786258a00dc01b05a201a4036823e81bb037c180406f8ae21bb2035c5652311017e2b38a54804f1aa4b08401b80be14d4460801b0412009c20988cd0d661b5c43691bd0da201bc036806b01ba04bc41d88bb0d360d2407082e3133e0ccc46e837914411a6e037836b05ba0c0206ec06f06d6017c2098531116e006c1048027119a1acc36b886f102203749e794811176227c4ab8185066e0b7433d45d186d63d6a27dc497082d137623a854502ed104e4c5890500bd0bf604680892051082602f853900be262c48288d680df017c4c585351182078c02f85351182262c0f4889280bf262c456805f03ba23ba02fc01b00de0d141ba841300be150c2b6871b21de1e544d740df8d46142a037c98b115a) (q (ReplayFast.packedGroup 6 0x275618d832313a92aae18d824494b717840eb43a1874219acb2746cda8fe075a328c56d0e3e48022b1c3ad26c10bfe2b1853505fe14bc2b1458d8b1a35dc3228c0e85ff075c26085630e36282417f458d8c7a18fc49242ff83ae13047f985e105fe0f8c60a921d0b1a21ba2b1c5630a62158c0eb80250542194448882c90bc21164340876b097612f4a4c465183ae158c01282a1006a1944ac6801f0d9e1b32503c6a90b7a575a366c6a9005216f452746518d9a075c32885e105923fcc4888281115b220c456458d8b1a281a328d3130ac6075c01282a109e2059401a801f2b1a1944354814f155604b42de817314b6305490e94f1180a54ac43794812962207409b93b314ed2d666688645178929f6503922c8d9b158c0eb93ef0d9a08bc227942e8533098414c9478940f2044280952a915b1e7c08196068ac7075c2608c1f05fe158c54042ffab1a009419b82db23a2177c17f85bf028258d22b1c1d70982158c60f958d004a281c53e95552c56589c274899f0072311c90e886d237a1b3c0b288ad06f2498419982331fe657d4a4c85732af22da40f18d3894fb32fc31e8ff31995281e36881d70982158c60f958d004a150cb15962709d2267c01c8b590da213042a1962b0d9e0594456837924c20ccc11985e10bbe57d453e9499140e15cc0e7873b0c8e1a04257818b0b3922b690e88790fae22b25acc61316b233ec0ef8ac8961729ec0ee81e316152a765b38d25296230da456d2390ae649ac91595f48f6f56a412343b18e3a0de41d88dbd09011636485863f2599158e36881d70b764d4c2a141d78ac6075c3db88ad2b024bf21d1c6c90746163438448ad83ae082430a8a9c8ba331ec6e044fd8c2630d20ebc5d10ac613f42b586ab0e36075c29d90d9115a184c5e645d18c2a183c27e856303ae14ec2e84c0d981a19146ba4c4d8c8a2eba625d54718852b6e5b78645165d23be5f886451aa5227e5e5864519ad13f62b1853509fa227c56d86131a46312c30988ee95b7227c0eb84fd1b1a2b6c625c33705b6213a56dcc4d18d5227e27e8adb0c26227c1108bcd97aa191468b489f8c26348c44f8b6495b7075c27e8b971b1a52c46358221115b312c60348819a06184c66344fd8c2a075c3078d490d6234942b1871b110215b427e88ad186d13f60eb86150c1e13f456d48818c2a075c3078d2516ce52c461b8221110117463208d188ac717442b1870f02f62f342b187b7190e363c58a95470726088497e4c87979a322ca6d863d2a8e2b9263dc63d1add31ce323964e8ba3158c5e68a9d041214c42e84a9d83ae184c54e47b78e1e00943db4a9d804a2be44628b2b1ade26ac31e8dc08ba317445e6856303ae36cc3098209153a46d46da45d1979a158c639861304122a742e894ed1731174663d856318e6184c1048a9d179a1744a588c87191718f4a8382211885321e0f48b1498f7158c639861304122a745e68c1f29fa3412639cbcd0ac6075c5d3822118e6301a63cc63f1b8131ce38780250c7e37043dbc65d0f6d31b6320863b1aed31963208c4498ab19045b84c4fa40a575a54ec6c90e1e009432e82b3153a19f22b1cbcd18aa313c3098d350a62158a62fc59d257612bc33e4c558ac6317c6278613179a14c462a4c5f8ac6313c3098bcd183e14c46634c598c7a2c5262ac1e915b12ee63228d648ac72f342b18b0917724c4c6304bb9aa8e36122b1cbcd0ac62c646c99547262631c22b1c563189e1acc5e68bb918a9315e0f48aa698ab07a49898aa697730b8c36b8bb90ba20dacaa39481025e20ec4bb8afe97732ee42e8c1e915e5158e62786b3179a307c6848ce50ac64c4c6134563958e5334a5886d719e22d5c43685630ba1313e5e681d71b66307c68181e916253136aa38b12989719146b74bcd8c1e075c5e686411acd2f3630781d7179a07a43208ae6979b312c3078c1f03ae2f342988ce6979b075c3078c1f1592183c60f81d72a8e2f322b1d0d1237a0de48d944f589ea158a5e6c643185208845e64c4b83ae183c30a8c1f1992311e69b81e915b530f62b286ec98730094618c9570d0909fe0cd827e98574c8c1404c1f86ca0e249604c0189ca14b25e0cd431037184c6e2400789da001a0bfd4c3029e15a442a817f10352eae107890a96c7034406a859c953b0e8c1d089df89a2135c07449cd8a461a02357c9511895154612a82788a4f0e5c1cc80e88a475ae43bb4429920a19f20a0c1490281088e38d85af0cf9075e11781d706760b4411e41d784464c4c0eb8523186210a40f48c1e8a47088c0eb9313045e0094adc8c2d0d62487443691bd0a46191c33286670dea0de417189cd2d2e059c59545238d9a08bc303842b0c0a146c19983990e3600945b14429953a185455341d7804a211411182ed045e10a436687ef0a462f0435886af0a4e1544303842b08ee075c4ef455185da148c29382230d5e2f04358822f08521b343f7855113bf277ca66852f1982185467245518cca11dc0eb452784462f04366822f0fde1b4461585510c0a181c29385430a360ccc1bc92390aee1f244ef4abf8d6215dc8fe47db8dc619fa357cac70c2a2afa2a8c2231856487443691bd0da2191c39d94290ae6277c2a885428a47088c29187db0d5e487443c87d70e362eac1bc9556975708bc302860708561c6c012969702ce2d8e595867e8fb7) (ReplayFast.packedGroup 6 0x1b4401280e9045a5a2a27ac12d06910b3e1bb80a72991028e42980d501a6075c0da84d701a230e438782cf0d0219cc8ad96b9004a020405184f5047e0b7c2fb82dd171e00ea27ac85303ae06d426b82cf101e456c27a40a381465322429c1d7036a262c268880f10a520ce16483731066253a440d47f1101262e0eb898b10a520ce3ba883290a7075c164836909ea0b74615830089eb075c36882c9025a0d244294189831213d24c5c025137648320c3c369006a007c4e4898b04a6061c074438bac0619ea0ebc38b036a4bf43fd870f004a0a84ac682a304c2075c175839f030e0d8a1a8c70f2d1a0e541a84909873e2422456d4ef1b1d0e2e97e86a92c7a0e2a43fcc0910fd168e58a863f15250e2e0da838b25fa16361ff85e08ae30bac4d7438b982a0e2c0968571100206d401286d710da4bf4a9585a30b1a46f4150958d05d622b4a7889af86ce19dc08e803a915b04b4a5888ad06fa531c2f38b40871730541b2871d025a15c440081b50dae21b48de82d107160eea456cb450c7a2d2a427c2a915790c0e1ba884f0606050c4d7464ba8fe4bf22c0c581177618ec5de45818c7e190c65942df85be16022b8c1b525fa009415093ef07f610042dd86cb09e22c021c5c02506f20e341c586f513be55a20dac1b50ae222b45d981b50ae222b432549b390fe177c3508c08915b04b43d3c373129e0b243ba8767979e0a02366c141007506b61bb8181035915c63668571036a1d9c61b860f186a22b448882c7136622023b3c6cd0ae21d9c2b788ad06ee2f644584767836a22b444086cd036a04b45b08767036a1e9c69f4767825a082440087670c1e2d9416c90bd15b122b65d986cd8ae206d430a86130d9a31ac456856f06d62f62456c6150c2631ac440861317a91b3630986150ae206d4366856f0c960ddc5ec8dc10c2618542b7837717b231ea366c64b036a1b34440c2c91222178450482810e1e22b2366c6130c2a04b46588b970d6a0b6485e8b128c9706d4309858c8ba30ddc5a445718ba21b342b888810c9526ce1bb8c370c1e2cc461a488186ee06d438d856d17b20824b0882c90d2e5ae433f84d30835192e1bb8b3104c606d4096820905922c9c4d9860f1a7e27144e08c891782192c44049b39a8a1d9e31d8d3c8ae31b342e88263036a04b42b88d25190a349c4d989b70c1e348c504870f0e3a34ac3258cc08ae31b342e881b5025a1b4454e860f059215c44888766912704e4ab345d18d9a06d44498b4306ee15b45ec85d096871c6c3098615172a2d0c5048d8c972b184c30a8a0918d52d0e38d8a090c2618545ca48938d9a2d0c4494b498502029cb144b4386ee1744598c4c10e1e0b24b4a95dc8ba3184c30a81b50ba12c9eb26871d102e57f2449c6cd036a04b43688ba712220b243b3c5e125a60a043ba8883047a48d41a446cd8d9a485c366876700520dac2b6871b21de224a3b3c6cd0ece1b34593812d16851b3630981b517aa184c30a81b5173a1c6c366856d06d643bc5eb46cd9662184c0da86cc9663184c0da812d16622d225edc9bb0775295e1f28a56973b184c0da812d0d9a00a45ed8b318d6a548c09c8b310c7e2e725edc02916911b36366863f1b292f669b984c0964f0f3459381390ecd2d0ea588b4297af31e46034bd5872618fc5d84bd3854608c25a4d4b116912e9e3098615174d1cb61ad872d06c12ece5d98bd10c7a2f625d9c63f0c8a346a5a0d3b52b29181e2b583858e3643620dacbb3070a0dcc303802527da0b740da86ab16812f3ea0d823e8eaf218c7568f37087a3d121c2cbb3070a0da4164812d0da20ec61408349283609121c2cbb3077e1c7430387570d56436490683b107092ece97e860727de100cb1585bb004a57c420a4b698f5e1eec8fc4607a8fe181a3b3cd270c7e2f4a325c37d146a192c91c46078c0e1d5e01288448c97192c5aa46078eae1ab430383690da200941648281283608fc11482dd0076016420f87770ecd2d5627588790fae28d425395bb14b706f495047578eae2f6c6168bd714b604b44ea8cb694b704b430a8c8f13ab1ad416c93d88eaf181c09682c906d21b44140941b048a1d5c1a448a7a42605ac90d47678cfe1c6c2a147578762483237fc63b0ca5181e3ab86ff068204b4303876717aa2f2c5f88a9309d621bc40888a703ba2cba453c0292b662fec9458be28ecf1ab431f963d1a0a2c540ee8b988eaf1d9c6168b55025a18543ab47678ece178c45386ff16d1229e1bc88a709011bfe30a86fe8ecf296c2f186ff186a27543b34a5b8bc6185452d8b69aa821d9e09686b10c0e0b6495f8bb30ece0df40b593b694b718544ead541025a181c16c871d05a21ac495f80cf28011d9e90e886d0f7646f443787b105b248bc1788bb3298e514490d91f9038e3aa43b3941e8c0f2eec31f8cb288571994215860692030ddc877484793be1a12419c847047d1b365e9861317e51a1e08f814c8b47582c492863d179d0bfe1228319047d04b609682ff004a1c3c57c88c50742075eb4f80e8825b275427281d714b6100c01282ff07fa267c9fb8a5502ca1b34284812d02e614143648b670a5e3fcc3878af9118a4dcc4808b2b06d2456c60084bf0ae630142d191fd10661a1c359881d0a9636ac31f8bfc96cf16442b393f293ab075c36682ff14b65554388937d0b0e24044ea91ff24d5)))) (q (q (ReplayFast.packedGroup 6 0x222687c85e522051e9e87c843921f91e4e31a8637012a1a6a15cc28701ee0ae497d80748ecf0b7401d867700ba2e0a3abcf1108623c4a366c757112d192e21f843520fd181e59586848b0315a4877457f94aa267c9fb45718d9224822a8c2c9045e1d9a211c2a90e0d104e30e89572d2a03a21d8c2cf2c510deea6d94b129d90c4e9d8815c856f0b241b4855084f71904668420b8c7a2aca0f2c63f0c7a2a2a0edc1df1791069e42a8185106905660a2813f14a904860ac81210da2069c4b1836928fe07cc4c541a782b204846598159148a04860908159135d04860d3812102b207cc32541a78da20da40d395810761069e0ac89af034e076c09081f30afd076e1b481a70da2262ca3f863b0a45069e0ed856d034e0dd40f2853517b107960ac81a703b61604356884283b705640d381db03ca177c350891d10fd07960ac858103b7076c0ac81a706ea048405181f305922374a2582812b8221b48de886f10220b74209803b025e066c4b4837903ca4f3c65486411921079664f8ca3194a288464e41db94e2069e0d38889034e05642c041a782b21b443c98a590c7626cc650415982b2069c0ed92fd0bbe16fcac691d10ae258d401d41db834e076c13d91d083b7056497e41a782b2028c35a81a70da621bc3d883930846299c0ed9537111227220edca9722322fd20acc1db03ca0da4368815928fe262a0edc2b706d20b249e280a30d6a069c369886f10221b443c981590d5a29c446e884303b600ec209812f279e520a0edcaf703d2361a0acc2b706d20b249e280a30d6a069c369886d0f7621bc3d886d106920e4c16c952f2426012c4c58845076244fc122823d084e117422f821722da459c8bc81db061e0c4c1e1849701fe37245348b2106f6082c0ac42b781461ad40d386d310de1ec456582b716b64f4c1c9812103e6343a15bc1a70da21e4c68741a78d6a297415b81a70bc20f8c09081f30c0e18fc31e952b14fa577c59446078bbe16fcac6863f0c7a24a436641f383e61e9a15bc1a728fe1b441a480a3034e297415b86b50da621d441f8a9d0c0e14c42978a812c4e233410b878f12212a76ac686d106920a8c1188a9d0c0f053c3038ffe953b589c29888cc856f069c368947f056d297636881a70f262226354963c8f2751fc45b82b786d2262a0d3d2fd0f26048431d8889034e18f46ba82b71add069e1b487930242069a4e2d5d50a85069e0d388328f2718ec3c9863d138907960908832834f0b240f28281034e00ea4c5c2c91315079638781e48f27536c3c99507024214c43d3479394ba557452e879314ce18ec297863f2a962a0e0f18c0294cf14bc0144a5da9b6296629883690da20ec2524c59b16790ec616483b0939b191457449c99b1e446458a49b39832551c55c48b7a89626ca341c70f0d0504d609a88b7166927166258ae48ae3279c2b882a083e72204a2581f30541270e1bb8bd8921b1c3c82044238726108c322890c9383320431e8c7c935f18f4acd4963993219145de4911961618f466c490d95d214545b945238a465384a3d8cf8830f00b40c341d38732074a351d3e10d45242e38d8a8280271264009433181ea0cc2482c70f12191be606a86f890ab00d442a47e18412350a1d1c71107451e360448ab48ed724443b5472989da1e32126c439049912a602184a88a2b1ad428a41bb81f606ea006c1bd0019004e0de80128df3036c52446c5aa6a2722325c63d0c763252303c63f121515fe3d5863b2a21148e5ab8a7903d22e32277c63d1841108e7038b3287f31aac30342bd86d21be213dc5090075088615e80fb0516129c0fb920283af053401a811d2d022e0452e41218c9600ec16e89e70d5a048415a813d0afe2e3c0eb8a6682430884325803b05ba0dcca3f86ad04f60b24140805920560e1c0a6823f02424d64277427b8c960b24110864b00760b741b98281283601641c3823f029a1a0409085228443192c164864b0d5a0b7401d814913ce0dcc9f68b0d04961a94362827b028e088412a814107f2108c140902b070e118213dc64b059209ea37cc60d2af909ee4f3864b00760524125814705ba0dcc140941b070e273411f422186820b74110837306b609ecae280aa89df1ca423044e987d20f9c57043f5873e0e744b143e18dca09e215bc6491469092e0eb84e8803300643f083f484932c6455c837d158d075e12a8a58836b2414382417f87520ada070c4a10495028e0da853103ae0f84407824902fe028c1bb812d004a0b24167894f0d0a1a04140870f26aa039437c80e12326058401d43e1836a09240bf81d7025a0b244a7877508be08fa124c1d7014605fc356802505ba0ad44a7803b04aa08b62bf8b8e8453464c952817d200603a20bfc1d701460ddc164969503ae028c1648377025a1b44116880f02fe262a070c37701c2061425e931726aa0d7a0bfc1d7059208b434086652d72203c05182cf0452028c0eb82c90d021994012956f01d205f434286e306ee05fc124422988f206d409686d12d1617f42ff85f70da204b4b458229004a0d241228a4f09de11741f0422d83ae08b49068025036a13444dd422d83ae1b4409680a306ee0b24116898bad16214e3ba8278845b06d426881d701460b3c012822d02fa1b2c2138007296a11e442981d103aa14b434a869f09de293a429c96908b2270a116c2c9025a) (ReplayFast.packedGroup 6 0x564b3f43b788060ff42bf439185a20b7c344924b07220eda344c33b05bd0fee20083fb10d106b62b780390a1206b2343c1390d071a249cf86d288b754e459942df85be1a0c2f085df2b1a492c16882a3246a16fc2c1805708b6101a341c2df0bc251fc925871d05a20a8c2c6958d046209fa33dc39316e632649e98ae88ce31bac1404661ad7e016c1844637839e03a2319c26f1f5d106e20d89570d0118b641894208bfb19043218bb68bef2eec3228c948be33fcc05145998cb652fa183c1c7060d15d605281ae884f1b342308208884b295454d441f805e00c42e643d98cc6567a1cecb0508ca2baa1b9c67108490d9e306818c868b3374686846519e90cde81c816f1dd501fe08584da80770d9cb3e807f13ce211401d42b59e2e23343ab427f8aea08fa01dc03b0f350946066808284530f9c38040df854e0d42037c63d1af100ee3568337068a01fc363806f06e6279c16e803b148a109c15a8a71108609fc3d180df083e0f642a1852d04a21664524839d045109fe12a827f06c111bea26943e884f01bc19b8832884708c43a78422869718f458f406f868a01bc498834500de3fcca6040b186964ae405780b1047e034c010823087174dd41c544218cba1a0a20ac6350c6e172423a438ba56e1c221c3c1cf0e110c9eb5f805906110b7e7f9812084bb1fe47f0424b84da18d2116c9a1181908963218b2880df01bc3cd414383d2089209ec5b70be101be1a08337024201fc46b807f06ce00ec356870f0dda141c03f806f13ce0e0c1cf865d027a050c34d87930c66097c06f846f165626aa037c07f06ce1ab4037422583ba2cb20a4c225029107ce32d86a283c319043218be082572a0411681e9172501fe095807f160207cc03f8341160204843cd834503c20896521950083c304840a4ca431b8d01fe16e89e700fe21fc03f909d00fe0b740f0879b068a24c401d834100fe0d9c0a482dd0496198457b862f0c5a04ac400812f044a1b5c437881111de108428083e31d71092e1a0807f07161ab41b395d502924aa409588010dae21e43eb886d237a21bc40889e700760ad4097813d044a02b434d87930c66097423780e9045205f41bc81af0fb60ab41258b0f075648c467c857719e105263cd83450d5a01fc1b389c480ff04ac1a0814905be3fcc03f42df85ba0d9c20d80e5159212dc25e803314b20b7a03fc07f02920d041b382dd0cc22bdc316862f04be279c356803b028214242928eb880ff00ec20a853500fd06261938d5c80ff1e6c1a28931068210540a4812b05ba0d9c4f38801025e198457b862f04be1dd43238387055a08fc03f8081170609b41ae960303120de424089a1161d10563cd834106ce0b7435687270292101438d866115ee18b4205882915aa08e4559414986ce052420a85e11fe6163416f8766882b1e6c0a4803b0a6210544679440882b0d043cd8149297e0d1409582dd06ce0b7c3d1823f055a24c41c3c8010a461b5c43c87d7057726843208643044656ec5db424b91de19043218988844719043218bc2829304ac16e836713ce1e6c1a0824b02923fccac6822282931e6c1a28341029228aa111c7a315922b6442d41498f36092c1b386ad0292088c8c4424ba882235401d414982560d9c4f3803b0e4e4fb40a487930d361dd412f8633047e05041eb846f05a6136c488840a845b2b345408b5c82570b744f386ad0256105416782bb045a00ea095c34106ce092c20a82c9129e560415d803b05020164095838683af40ac11f412b86ce0b7433d89e70d5a1b2c46e8427083e171429681412c06006c09581d716c50e1e954932284970b744f386ad070e1054164821d0076506c02c823f0bfa1ddc2fb824b0d0d0e1e1b38415059200ec14083870d0110563cd8345068210542b04ad981c6098456c47278f360d142a146a38b86567a20ac5c30cb6567c3cd834506ce1ab432d85c32b8e08cc3ed91890a860b7420a42bd9a9634742328d328577095416e8341057a0aec393422585ba0d9c4f38341028604f406f869b04490e2e16e8367030a0e2c3514b0f9b5248f46c94b0d8c822bb2580c2dd06820964b2482bb057908963b4825f044a2bda33dd5fb0cf607441ae412bac0604ac33d4a5991c2296257bc35b074a2b661ad81cd06c12b5635683670b612b4e1be8dca9593039c3ec956a957b17e40b6860a956714943664a7d94fa29fa52bca571e5610ec8bd4a57888210cc79648c995a6232456c461387ce2acc3098a568aeb015c8e68574956b57ec28b89968ac30484a6044f38c822c5a239c1850ad213cc23985608fb3039ca6c46f58d721bd43ec88868fc335246a6860f0fc12ace30986151b1923be47786410c862f72205c40b17990f9e1f38ab31b2127b64f693da95670f941f48d7287cf0f9c1f48d58945704845154a9da38626824d7c9af18212a060ef81dd19fd29f658781e31599299e083828094bb514c2a14a59831a19ea522d5fb268a0d724e4cb0b159126ce58f863d15d511c65f4863f1af909de2388276935f19146bc499f94c218ca4c5c63b162d258e6c283e51ac924a61f383e91aa1244648886cc924353ccb06840e923b2b5456f857715ad2446284963a91bb52845c48038919b10fc21c9144882b170c20a48979dd63c641328f0e8f4f1e9c777464ba0e2192c7e68ebe911322242f385e922dd)) (q (ReplayFast.packedGroup 6 0xee4193818903262a0a1dcc32715b50e8e297837b874606240c9837b2a190e8e0c9844b07450b1e058819303120ee40c980b103120b1c322832717950b1e01d82c6877318f468242c78162064c0c48b57184e52c46724225845e17320c4c1890c8202c431d82252a3106260c4856b0d56064c112838525f908960c486410162190c1128327044607745454225864e08920c4c03b0c82062420c89830c7652c46ab41898c8206240c982c70d5e0b8c1cd8fed0771106631d8b728773181c11643138412347a163c641031204b40c986b12596190c43787b110220b8c18982c687133fb4aaf964886270c4c22588ef05e704e417985d909fd0c4e225858c858f02c45a78b291fda59241bc82ad0e650aee3de87b10baa54ba0c4c1890c82190c15d80b10242190c22581e103c62ca215dc0b10242112c5e14189816204840c480250c1e185432082c7057616644228d1e857735ec15d8d18858f185430781210e3600ec16385992c1a4f7465f8c83185e0964156950f12490b1e01d8cd9188a325c68c9581297e2494323820f05190aee32e94be831302c4090844b0c820624058812111ae26820c4c03b259621e43eb886d0f7646f435886ef04460aec32185fd0b1a514459489271246531c90d85a5094e07740dc83128163064c05887c7071e0e0c97e40b1816204b405182c716f20622163c0b1025a0b1c0c983b90076145456d81df130902c61dc80b1032635d41168687083102c61c483b9058e064c33d8d650162064c1ef8d5d0aee55c47c384bf250102c60c98757016119ee33d863d05a2064c16383b900760efc19d85152c921c0228acb09171a318428a8caa8cf70b1c0c983b90c8a2b6c60181df152513a601d858c87730ee430780a30c8213a409680a316f22b9c5b88515192d13a601d8b7918890ee61dc84e90cf619045bb8aed0a2a326c19d83be8cf713a40c9822c89d34b2c43787b10c8618ec320867b05a200ec1df833b09d119ee16892cb10da46f41c482c70cf60782058cc1f016119ee320871d0d5623442b3868917bd0ee61c4803b058e26e401d92cb10da19042c691bd0e3a0b4462083df0d450e261dc8389067604b401d8193077e1b4a1dcc389067604b40c9867b0076053c1dc467b80760b1c3208c41153e077c59b43898076064c1c4867b0146493c32d8189144e50041e69481194119ee1c482d10076064c33d9401079a1a0c650467b83261b4c31d864112a24b2c43787b109d3592433d438980760b1c0c9838918c22a9c0ef8b3a871318ec2c6868707250cd627488c8858f5174163833b025a0cd40c9814f07120ee6a008ffe87130b1c19a8389067604b41dc814f21aa2eac7ff43b9858e0e2419a858c87130cec38f838907711b4e4a4868311dd1636321864117510b1e38f819305a21d9c16882c70b1a26041b7880f2c9a1364269866701d20e34369458d858e163432d819325f91b4e38f83ba8b1b0b4438f867e858f064c3c994610f8e1e6c323880106de1b4c163837924190b1e43787b10076470c2c687270c760b1c12c8cbd1746244c6ce479b86de2604168947d1216134c38f8bda8f2756d4058477798a2484c6504767814626ac9a0867f0c8e196c3b387698da21f8430a881a8ecf12041bc93fe8eaf50e4927459380765a2a18ac4330629162e07e882e8b031b1c5b3455b874e2c2a1fdc59b0b2507f61fd855a83af063c0fe4189a8c21dd416881d7290d02c692786470326162c058822d03123e1a058c8010da621bc3d8924f0c8e0b4401d819301621d5c2c68f8725fa26142af85732a8e160447780c10c5e23823abc19300761d5a2c5c2d103264d0401d88010da621bc40887b10a5e162a3abc9850c8217f43218ba90a2a2ca20c4c7570ece06242bb8c028ecf0784320857717bd1d5e32187570311162e20588ef1292140411688ef07d2162a3abc57717711c9e01d89b88b1b2c645cd8c7127a632da2c5c58d0b150d9e2b386ab11a1069e2b481a6864f0964b5f8661064e007c011805f0e221a841b391ac8e23070c54284748e032c540ef8b9886f70dec45646cb8d562d32351cc3f0d1350a4a9d8abe8d0f0b34b24458da59621bc3d888ef0c8a2dbc62189131929162e5f88baf165e244c5dd4581965e4f4c5dd455f975e191462144019252258a1fdc091012a157a1d8c1890c8655ea1d1c64111de19145d794b1165d0e461bb858085bf0dac8db41938722064c1d882df0746177c350837707421fecad8841287470e8c1c883b11fe6064c30e82a110aa563416f85e10c3a0a841bb83fb07320e5c20989df05921a0495d84bb2931064e1d8858d0bc20b7c0c986c9076210041f183910be23fcc2ef958d0d3e1a8434486a910aa15a4b17842483270e8c1d8840107c60e442f885df1fe6563435086990d121aa442a8569032610921d8c58b07221c3c343904107611a1e34383a300520e42344d10b0db11a1e2c582df0c0f1b24567458b89820e421d1c3910d0e0b7c1d0856d0e2224041d186c913da162c38889b510f6181a343c3910a6a130222dc64712990ede2c887c887230b7c22d83b70a5e0e44343868907220b7c22d852f076e546431f88811652078c60246899102584a343c63d0f550ede7ca92eb140e0eda2bfc2270ed1116e22d8ff31101116e7f9803b0be254aca78868708b618fca8d41598d3e) (q (ReplayFast.packedGroup 6 0x3bbc87b810702020f3c28990f11f3210b428d850f21fe16840de903f00c613a4144828b050a43d488190ed06a64002274c3f921fa126404380eb26b64704241854509bb474c87d44a5832e49747cd443787f243f487c843722010fe6084810b0485027639f929f01390eb60de81b9075a43fa1d9c5170ea10eb628b903e81973bbc3a8817101963faa1c6ce090dd9051e0c28259028d0d3601d8c50868f04b4392425786ee0a0413c80a704ad0cae372859106990b962ad89c880df0b941a38d0b173e01bc0f18db880df01bc4d741478f22502206ec56f028e0372172cd79075a5a9c6e18d7926f60b92037c3471a160cac1bc838d1b9e0df465c851500dd0e366bc838d0cba0eb2195c3b3173e0da41a383f91b2e1c6c68596a71b861aa461e8dad094a0ab41d587d110220cac58d44a59af218f4b248dcc87671c6c2b689012d4e370a1d6c63d1b990d1e4d78347071b35e4320863d1b86276c6e64347868e197c0374347935e0d1c1c782cd06de1b749e54349871e0b341b7880f2c9a12c44dd93cb020a16b21a3d20d135d0cde354865080df01bc6e642e58c8a3042161c9cd152d06560ca81130112019c252828b0eb249a426e42a781ca210c26d42018a12585a09ec13d0d0904365538641153d033e0678539021904f622c85e0821b00ec08682a72d4a31ba067c13d021a00ec0678c3b2ac63fcc260803b189222043228bb4819f14cc19f86a7027a00940678233046e00ec10082c305ca306c63b8c2918d6314c1f486030c8e0aa4a638231110a204426186db18ba13b491f42e5804a0b0c38a86110cfe00ec6388c19184e0df45538775004a085c32382a9298e08c44438021006600dcac887bf02a257d41868a5702ae571427880ad04ba2eba161c03b186a180c1548231004200cc01b84f1114508062f08715067e564411882a9287904f609e8201054f043401d8ff32b0a0e4a100c13d067e1af4386958d084504f601d8233135654344d58982821b08cc086813d1356028a09ec10d0da2033c1198237042e00ec1a48319063a064c1008c27027a2a9a100cc73040200ec63242018d66268c9fc410d807604340c989b918e1043601d86d1019e13d401d80cf0466085c0868319040200ec35886d510ea20fc3c78393054e145427442a79fe614542af4201807608040c98c6a840300ec4c185150c862ec209ec68703d2077419b8aa3111e3cd2086c6b10daa21b43dd82170eea043460d8c29016247e416b836b0e5904360908ff30eea1ac436a886d0f7646f410b810d184e3064a6391f90c8e0b5ca5d86350b961e8a086c2170d621b5443a883f0eea04f432394bb04f21632067c0cf064e064c27e40cf846e08cc19d83470076080408680ce84bb2af4172825c843f0084b3540cf976a2ab43ba821f054e05bc3058059019d0a9e0b7816b0a55087e5da821f054e213c11842a78042033e38e9235019e02a210fc7750bf257ec455420186761dd4119821e821b0d1c01d833b0eea08cc1d6810d04f22ed2086c26306761d3c01992b700420ecc3ba8233021a17e49778684821b0cec3a782010bbe00ec1a38aad06760ecc1d682a70eea08cc11b84fd00760b0c4b3838d071e09e45da85f1108e04322f8c16f112d13f61a3803b18de0cec3ba803b28c20c9c2af410d8076043419385f109fa31aa086c03b18ea30ec925861118dd0286050810c8cc34dec33092ea8f271ae418795d124311d5e3d888110ead0bce40887b105e51c4e1b2838f0e260eea3b3c38f0e260b449ff475785e21a34a7c43bf868e0efa399c3790a291c9e1b2913284a30074128432d8d321a84b12832c8e231c4438d867d2806177a388cff30e17547ca6e94d686871c541a1449d80ce023424e929085b70b6cb0b4701836606bc08e8d008ab729ec2ad81df19f51bf619381208da700ec1a44597aa164b121c1d417049e19f2159c02b03e106d632e870f277620644d583a3021612ac1c18597134e1a640da82b28b2f25bc2cb839f0e150e0e40c83a3095626ac085865d082a25bc1cf83828d5f083c01d8c1c85bb21bc436881d237a0b7224ac49508fe21ca351c4310df9053600e802d0299030630880c088eb502c23a468795460ea40b78f188cef2b640c686768d07034c86146818cf2273a173c2e7241119ee2b585b28c1b43e425190fe8bfb04b48e143ff804a023c04991311f7a09ac871425584aa545a0acc3ff02b217721dcc2e70771169662b8c268b330da49bc457f84da19f21ccc37727350b9600287f904de3fc2125c2e30592297c7f691ad04b202941cc824b044f060434d80a7061106c62b78145036259fa103c2e5044e080c103451585c63fb227fc2e307363fb2278c2b700710b6e16d915f23b9116e171857e883312f4340425784ae07f21dcc4f114010e8e3878b5e86f74c2c97c432780760b0a0fec569030607f2161c2c301460094058837b2c9a0c9c136838d24190dee51382c285970b2c4dd42c38586205c05842c381624f5c161432784b20b2a161c0b1064e593432382c306f2470c4dc8b0d0c82551c6ad43278162493c32382c306f22a72161c2d105850b76a14845b27d5062616e8259235a1c443068035031902c6058819303120b1c66b8b6f0326077457242c780760b1c193837b0312064c31e8b990a5e544a193c2c706f60e8c32281890326) (ReplayFast.packedGroup 6 0xa7c15590f1048643d2147c5452395090e07d9342834b167c04384a300ce004c7f58019001a06f40778197236207bc141878314c249d40e58ea9207d05e60098feb0b3e0064b328178833b120c203805b1f3104d6b21930b0929040601d814a808f073487a40138026011c297810081db144c87f409788864402023ce2f0026011c7cc800d00b2210c05640478026063c2cf804721ee04d477780972136024408e819d21fa03ac3d383cf06060802075c0ed003223d4075874321fe1e1459f419d812e426c0ce80131c5e16c204bc1351dde011c87b8097002615b42cf801902e605e40d7878306ea4ab447a842f0ea504d602380c585b643da04fd103051643c2023c04701e603b404f90fc808f063c009859f001a04d481f81a5119e0314b1c90fd21f210bc24b8046834b063c2cf80191dde069439841358026063c2cf8019001a145c87f81351dde06f40f781a58f064ab49789100826b58e429d8054813f233c777404991ea03b496c4013a202004c0d28f9906a6063c09a90f7051e10bc00c804921f20f0c4678eef11ea218439e87e3265a440c33c90f104de4302024cf9901de01240c7842f0032115477788f50e7e4a7c247809e834b0d4c009813521ee0a3c71793092d0606940cd82630dda445484d81b7220219d48788089220603ec1458a4d062a0c7a09ac01308b20a3a075c0fd003223d439f8743253e1e149c781790485017607e801906f5015608d805500b901b677780192609004e87e828f085e01b400c800d01fa03ac87b80131dde031402a90f900760f0c68081350236426c81f8a2f0e69004e1a9801901d643dcb2187430f0a03f40c793771f32066c84d81b703de168400990fe81d70cc4075903e86630a3c22790f908ba0cc4777435380da0402147c06d14b9057e16c8b69242501b6298828f21fa0d4c14790fd0a1243dc1f584f70032003456b96391dde010cb21873d0e7e1d843c4806d07e20fdc87c80150b9e08242898adf0a3643fc2bd815f207d0fae0068431087e43e40628eee86a7142424490f6851f00640068509051e14c49b284db2bb243fc47088cf27ce231448e431fa1f21154777428f801a12ac29884da832b10ec8804117a1f2285c20e90fb063e2222075c03b016f046c100404f81e622fc04f401981d63bbc05b903f02d63fac16d88cf21ee43f400c8f990916013a00cc0b7207e05ac7f580eb1dde015400682db21ee233c87e80c521f20f0c218803b01fa04d484d81170112018c00c804f816e40fc0b58feb01d63bbc00682db21ee233c87e80c521f20f0c21880fd2202125c86083f30fbe202c2654019a20200340568263047a4e7400c90c121da0fac1f681f90e4100669ce90c121da013c2eb81f9003104d608e814b02a2063c0cd84f71f32122c32c40b7a20204d4afd81cb012203ac777812d0a360b6c28b819521f243dc30690fd086644ac3f5823d100a430405b85d71112186a0cac51b05b6145c87c90f721fe10cc1478734826b03ac777819505b643dc28b90ff026a117c22b90fd06a643e21d9d39d21d90d4e07e842f0e6a4a34405886a826b3fac16d941b007606a488090c10a2e43dc2eb804d0a3643e430683c3086644ac09a87e485b7117444e4195823603ac7778055001a00ec6808531010503ae03887510a3603aa080c03b029d03ae03883b30c1a43e40b88feb0ea2046c07a803b040243dc9f380430e9244aa065c19b2645017601d8150808f122c9e18f148027144c02e90f8801b0fe487e80eb002643e40808f99001a43dc24586a310164a3439a400d85b6041c87881011f32021c1fc90fd002643e424b8067001a03ac06a805708ba011c24190fb07a2598429484070a8a426c28481b71fd623a40ca926922061d640658b38808f0b6c08390f102023e641fc90fd002643e424b835301d6430445f8046886f1c3c34242db801a004c87c8eef07f2017487e4243a136599c87d410187f243f4006801321f20404777805d8a2e0cc481f40138a260036009800c807b28cc539401387f243f42d090fe801b43fc00690f9007a3e64043806707f243f41a9858b00260fe487e849900ba3bbc08390f105120a1487a90ed087a20243fb929f048643ec1e4848308fa13a2121c3f921fa13d4065c48b1d620f4487b405d87f243f424c835301d60174405848d09910176038835307f243f4068928d255a23d43a8817101963fac08d873521ee017428482da8027440c033835307f243f412194551016201c21b88270c9e004a21bc353251a2ac2121c08707f243f41a9858a807b040c0808242801b43fc006843721f60f5c01e8f990206133a01ed0ff001a10dc87d83d7007a3bbc08384cfa1e20a2c14291031d6243b201ec3f921fa12641a9843d10164ab401e443787f243f424c8353086e202c40492ad253e13748788103020e3e6477784cf11e913761fc90fd09ba3e6424184f5808e4302274c357213513761fc90fd02023bbc8808773218110de1a983f921fa03ac26484831f32040c52990f0801b0fe487e90ff093210dc7cc8101087a3bbc1fc90fd06a603ac00684cf8a361d42006c0611016201c956800d000601da21ec35307f243f407584ce886f0fe487e90ff09320d4c07580870a3640fc03181c71072470440385450992120c26e4353885e0fe487e80d51c5e10dc8808443087a))))) (q (q (q (ReplayFast.packedGroup 6 0x645f7805d0c021dac024405f80320efc5f7405d80be00645f7866100ba3624036924b0241017602e8d8500da362400c8bef0cc201de3e3812080db56646c4801917de13fc28a8d8b06f217f432389db00bf361402ec6411aa1013e4ef8c30809b15a40a340498896518a022c37d127d00663228d50802b15b405840139056194a006c4bd0e064f2a004c019001a00540de804921fa011407e85a11f32013c87b879f031e07bc3c1805f009243f40228f99009e43dc00680130f3e016c056804d011e002487d83cf033a10244cd82550359004e009903f00ba146c02fc04d009201147cc90f900be506c3d3405f801243ec1e4928d009213ec87e405d8092005487e85a101fa002487d880b23ad004e0098feb002a012487e85a101fa002487d849f099a202c93a8f9a809f013402480451f32005487e85a1001243ec00c8135012d013600a804921fa168400490fb0032013c87c804d21ee04d422b8eee809f10bc027804d21ed013e00490fb0792005402490fd0b4203f424f847f0992202c94684fa809b10bc02480451f32005487e85a101fa06f400c800d08ba01b43c1804f03dd012602e90f7002a002487d80131fd601247cc84851d461d3494f9275013e03ac87c404980ba012487c805f22ae4f9a024c049001243ec02e90f7078a004c7f5804d002a127c0de808d0032146c075903f23c6018c08887590e56407407a90f100ee3bba02fc049002a06f400490fb00be12749468a16813f012400490fb002a127c0de808d00ce017c9704097a8363bba02fc0ef01ea3e648ab8eee809302e40098feb00ba43dc026800921f6006402f903f012e3bbc28d90f927ce012204bc05f207e025c878809f21da0a4433c9102813f017c81f809721e20a0c02e90f7001243ec0098feb012619e4881829721ea074442f90f922ae3e6424291011d461dbc3ee4097801a0a24142828b21ea43b488180930ec9017e061800921f6017487b83c500263fac0268015037a023400c81111f364dbc02f8eef02263e6411e807780a643040fc83b280bf478c3a1817680bb025c81f80131fd63e6c93a878300ba006402f80b90e62167c03b842f001243ec00681131f32579426d82c90962027a02fc015012e40fc0098feb0222002487d849f037a023400c9259203a03bc02f409780ee473477791010876146c87c4077818a426c04880ed0396025c00490fb002a004c7f58019001a018401f80f500ee1cf43f18163050603a42568a1721f103b60098feb003240fc8e68eef007e03d403b873d0ec23e6a062c015001243ec0098feb0a8e195c04bd1cd1ddd017e7cc90f10592579202ec0131fd6063c0cb88831f31013e0c7879e808f4b540dd87a4802b011c87f851321f2013c00a90f6809f43fc023851321f20b6c0ca8eee808f011c87f404580263fac0cb8044808f144c87c800921f6004c7f58517142e017481f40098012013c076400980123e640098feb032e011c022404f837a00247cc80131fd6065c02284ab01de006400684530a3640fc252859f09b5002602f90fd001243dc0098feb009e144c28b90f9207e125c218912b00bb47947cd404f80be43f407e800921ee006487f81bd0b42013c0f7818f20563bbc21f805d10d5013e027877e80bf002487b80131fd600640068e2f008e114c0aa91d3081e4d9402f93ef00d60cd401d81a12801013e00490f70fc61d8439a90f90a2603ac87f401588664402004c009002a3e62024d6b100ed011687e80131fd60114024809721f2031424b804e812f004c7f580450032115c289851b21fe40fc07581110ec64a7c3af8f15027643dc27b80572635013e2458431009d012687e80131fd6011400c8eef012e12340244097a1fa025c77740eb80263fac00c851b2d6a40fa004c095001a1e7c02d8009089e103c28991d329e607f412d8728801300349d683690f3e002451f83b50a0a2f62004d0f900b600343cf83d100263fac00c842f08ba11642988eef21fa4404206803f01f2125cac6807700121cf408787e3037e045c81f8517030500561e8801901d610bc227845d08b243e477790fd11ea125c00a40eb80263fac00c80eb02f2144c28d90ff207e071c75491e30e8623d416d8eee81d703ac02390fc81d703ac1218eee81d703cc0d290f9092e004c7f5804507a2006403b80158e7a1f8c20b8015037e40fc28b90ff00263fac0cb85a101d506fe00c87e923c606fc70a909b0a5243fa121c00d10cd069625f82db0f4d05e628990ff085e12cc207800d23a615140bc90fd09b651fc297840482f3004c7f580190932146c81f85a1060d044e0098feb1f361d8c94f84871d45011e87c84ab001a38bc08980471dde117c4fd84db21fe06947cc8053015a210c8154047822643e40098feb00e203d40bb873d0e861f8c3c28047031e065c7cc89f71106156487b93e70c1a44aa023c019001a05e487b91010fba440c33c83ad060643c45308243008d05e62558019001a0f4422c852909b643fc2cf8b3e82ef004c5168fea8227004c7f580192136044c0c881b702f23bbc01f80f5062a1e0c3c092ad24c601dc0bb828f27cd0c560bc8eef01ea004c7f5803f213606dc0c884ab003200340f7859f09b610bc03b92ad062905e684d84ab0026003422f84db0b5e05e47cc8053065202aa18ac0131fd61dc43a043038032) (ReplayFast.packedGroup 6 0x4840a440698072266cb48405d8e3a410200dc53100360da42a8403593a659fa00dc36905c6006c180834908961aac16482790502313c01a890d15f20edc0c68598806b1b3c27286ab27ee080c2e6802307a659fc28580ab0dc60414075401b868a0d24171844b0d9e139435593f7003600d491f8224806b006c17193f706d20d24225803500d2017436782e306664fdc00d836909ca1aac2e38203085a3a1c13c80e701aa039428380cb065a5af44628f9c80d3017436782e306664fdc197801b06d20d2422584e50d56300428381d50dda158c37d80350066080c74383e1053a35ac08040358aa2173200dc2e327ee01741b480830a121b3c3558035078217141ed940b0036040436782e306660e5c600844b001a0754b43830506d2098c0c781ef092612bc164827906ae01a44e580ed01ba023405f800303b62f9c76c40ed856a429c84c87992145037607d81b925060a1c145909e80d35a1c17e864b00d203745358a6d036e1e648134069a0b64144829903100d240f206ec0fb25060a1c145904480371aac1b482e300ba1b3c04193f707b65a1c600940b0a1214bc225830504c600ec0ff818f03a603b45018161014a03743e294232bb2006c04489cb280e0c64833904f0936418a076c36906a63a1a06ed423063242b476990ab215203d4254405d8a120b8c9fb805d02ca0da49e08349089603749c0821f0296186402c8e8704a60da414081672782112c28b80ed077a5094191842b12ad03b64cb83571ae10376171816508961b3c27286ab063a4adc07e8aaf0ace03b4101940b02821eda02ec36905c603740a2805d29910d4ea15828080bb0da4041805d06c225a413a8aaa86930da417193f70b8217849e084030b7e112c4df8880868b01641b494c88107506c5338082865b0ebc196412b825629f212ec175057a1c3c4628af916561a1408281090cfe26acac69543043a02e41cd951505be177c8868591077a52dc0c98471068a09741a543458c7a304a198d5e124c10ca60b1831f9bfe1bb218ac9bb06b90c0e1f2944285f70d941b0879506bd0bae3208d5a83b73b6485d84392169050e0a18a6f150e078c54841438286076c59242dd8e1a0afe15f96a285b71c54a8242478f52091c2b48d5e857b231457c83a101d10a5e09686d881370f9404d4291816218f431d86210146167c377802906d62b9445a84c102b20a841488ae125960bac4bb8ae285230e4442a82fb05410a3e4bf871705921a142d786a70709026e04d8add050b3fcc0df42838ada240212dca1d2425068632d81a084ab172c22d42438e3620a211ec6a9084907f6217861283df0ddc20941e786fa525a0dfc40b089622c20ddc7151fe628248208194835b51fc4c081ab869248320d2c1a5032f511c067c0cf18c606ac0e2819683570e4ca4780cf28fe318a067c1ab032e06ec0678c67101a028a067c1ab0376442438685e3032e033c0d685e1059204f413f41ad98c218440d641bb835606ec0df8c670bc6065c7f982c90c021c5409e95fc837f065c22580a28357178c61281ab18d206fc63394d110da46f40f38c17298e51443238573032e048412c8b9120361f6434f80b1226a10520f3d5750bc606fc0d58c6729a221e43eb886d237a31a4612819704c625544ac81e70bfa48c41d5864d0c9e296a0f3c733032d06fe0d581970e2a1804164868509621dac0ddd6af18c106ae0d281ab035b14e461941ab835631040d6864118c106b621781a50d7a1c3c0cb85e32b1a108c2f082c904fd06aeaa481a598ce3104320819318c1068635f87152a5222820acc159098106768bb84c0832f2eb43228c40832b1c5444082c9027a17420c1c565271505e673984351cd105de54c8bb5026e2fda0b1c0b112c103160628bbe828f190c9b14135807604360868ff3072618f454f4027804e15948ff8711035504768e685e0822f26ec2938120815f02bc24f84a7234102be8ce84a12351026e31e8ad080af0e7c1ca40278a6e015c29a8ff30e36064c013809b057a02bc9f785dd0d9a16fc1c140af9fe6064c38d8117004e4fd404d8147007616cc2b586eb0a6a0f8c8fb9591023a18f462480af1ab104761c98d9b015f224c16b8a090ced026e7f9803b0e36009c7a9811727ea064c2d9856b12c2053c29a80572bde406480a84431d4d009e354961103263fcc0138147026a07741a286a9015d009e7f9870b032600ec02b80270a5e053c4b08ea6804f3fcc29a803b0326009c38589b30d5205c40b7809b16d6077466680af8b5e234204dc43b0a5e053c805851b1fa1009e7f9870b02c6015c7a8802709b2064c01d8881015e3f1404d8171023a40620b1cff3032604d401385af028e0774a4e8344828f2e845c5846516e904d61ce8b1e823b14bc0a740578a6a045c38d85df0bc216fc02b91cd0cf6101a08bcff30e3616a433e84bd0b0e51fc97241138752460a07ec2e30c5903ce06c80db0ce5026e575809b14fd03be072847681db145c0f340eb82061612062c6af1969030e374869706c102e62cb8260815b00ec123409f830a15a4a3585ed0d2e16544bc857507e9025ea0d870080bf137c16e405d80b204740cd814a8093551c6c9401980ba006402f8ce2803300645bd81dd15e1006602e871500ba14e400c8bef05921a1402e801917de0ddc30084b100920a8c01584128093)) (q (ReplayFast.packedGroup 6 0x23404390ad1f6205f40b04059802e00a404f825f05c61b0c35380850112021ca058631023e00e402c833f1f1a0d5c198409f802e1db401d833f05c60dac1b0818105be1b0c01486a7011a021c04591211f3e502c43e9125218a03b402d84b925d6027c514892d041e065a076c08b0d4e0b8c361808d2242502c04282550071032e09b80188187005c05ec91f0c8a2632053c33f215902960d19024813f168489140178732027c35380bd002e1af4a75958f08ea09640528355115d005e05e80a70732027c35380870116030c065801701da22bc7d3835501fa11e423a8a5f0d8656fa07ec09f010e00141bb808b09561f647d281b3067216842b78019118604dc0cb40ed86ae06a2065c09f073202f406180a508f611e40728858814b021452f8259172222bc25b80a481870224043808b1abe226412c8f8a817b027c04380a7000a02340458fa30f1a0d5c12c8fb50186032c07680fd017a3f0a07ec08d010e1bc47e384b11f8216844f1863d1461032e04f8087011a1e340458fa306ae3ed40be8399010a16747e1895701da3eac1d489950aee2662061d467017b02f4459863d11a502f6046808702d6145c7c140a7813e029c05e878c81670cfc7d840a78732027c1bb80a729d602cc170847b07ba55fc3ec80bd035e464c2b794c2817b067c3d440b3810a09645428227115d029e042847914be096445780a582fa255a04fc0c3014e1af437780a506ee098c05980bd010a0224046808b013e0b74460958f214209d485289c7073e05fc85840a781860ddc044808d0e2a41049cd80ed014e032c4f289e3131a27748b985771046222c31d945113d625d417191ac819718f43208a47145226748d682e30195029e38a9041014e0224046808b26f622dc12390a104ea04f4b1440ed93ea18f43208a6926f62942075c1d511cd030e38a80c281cf19044c640cb811225f44ff95cb1431030e0d183770d4e1bb204dc09b0a6e026c06580c30c76298a061c0c3126e026c32180cb804e292a061c0cb122a026c38f808701160dbc3658a0b04b2039c61e86ad018637c44b2818b11da04e46fd40e793de2454044808d010e288c2a788250efa41844b281890b7a190452540cb81ce026c0758a632b921a4c065871f010a0b341b68259059503ae075863b149503ae013809a81cf24dc04d833701cd032e544809b819603ac04d88d901d6032c04d8a230076259406a8a0b03be4f5c48a40e78c86292a04dc03b01ce026c046808901da15348b985730a661b04a7f8a1081db02340438821100614e429989b713ae1314248864107c627fc31e92eb1409026e04d894b011a022490783e50a72251a04dc08d0112153c40f8813241e569404d40e792a622f4299853913f226f409b89dd011a021c07340eb819628dc50a85b50a66065c00c88c301ab04dc8b840cb80ee032c01d87190d4e035447b889481ab0d9438c9651021a03544eb86450c7a19044958a050cc227fa06ac089010e04e4830877b1026140404dc539013622ca065c03b067a1c6435380cb11ee035429c81df011a021c47288f111e604dc073c4c507ca140440a849081ab0224043819712f6381448140cb86ca1c6406596510031032e1b287190d4e59440ef88f711f102fe0c2856906e20214044808d010e022c38e88d10f961a5c70f8e231bde12d418a8eb102060414764407780ee24dc041c64513dd01de4f7863d0c82298c3308a4a80bf190432180b100be15bc355807717c20dac05f857326222f7c2bb8082817f02c4321832700ee2edc02f89250d6a1b54436836b237a2f0c2b786ab28a2020ea328bea80ef017c193805d8da2017202fc05f0dfa190c03b80bf0032471c3208c9317c2278c68a84eb0c2a21bc4368879107a20443dd87d7101a13e46b6868b0d1a020c0f38a352b76176c8fc85e3044102fe32080bf00ee017c37e86430b9e032c1898bd1038a0352065c0bf0e6e01dc26f86fd0162190c06580dd88961bf2065cbdf120a032a05fc6fd0c8619042258bdc80ef017c193864304f61bf405883270c822f0c65f873709be0134669405f8c820c9c03b86fd0162190c05f8cdf19aa2f0c2988cd1243a0ddc0268cd30aee017c3508850817f02fc03b86fd0162190c22580ca81ab1bf40588327243a21bc436881d237a035464b897312ea0134648942927662afc510864f0382119a06ac6fd146a487443691bd28a215ec2b98877106e59541be963310f21f5c05881eb2b760ab4145825713ba276494140cb97d62edc1be92390ae615dc8688bde817f01dc37e8d6d03e6020e649837d0c8627844f18d670c1e4fe439291c310f2129c32787d714b60eaa03bc1b50df901a609295e080bb00d429780ca806b017401a85330036048406e8148806b00d42b7836900ee14c427281b12cfe547406e965b0d3602fc0344077827e13941b48035036215bc00d805d278201a403b85c9038609648d6879107ae0d7c9a2907680ef0da402e85330ade14c45ec8082806b0b2401a819b043900d69eb84e50ade006c298836900ee035406e8035036503762b7853113850356299812109ca59fc1fe814880ef1394b3f8077033a03541e883d5038503562728531006a0c22065c0b1025501de03b866d0a62006c4608ab50b0102fe1e881c280ef14cc00d8077121a1f1c297812a815719046d340838036) (q (ReplayFast.packedGroup 6 0x3242378087081e10bc29c81ed002e014a043c5e30bfe410c5169251011901a628d82630946126425380bb018e45ac8d290171cde01a4afd90b72806144428e95e1024a05a4071808b225e02bc2998087201a06440b893010e81021e17b87b9010d02be8b595fb024a4adc45586d2811718bcb4940879f7609ac86f40699cde0c5ca0195e0807b128c24c84a700d200f4848851b234900f6034803d074e128c25380bb0192098c043842f08a611648b79195008601e439e926501164adc08991530466443c04f83052526439204fc5390da5022e25184a7003e046c977901301163efa04ec51b015d021e25184a704c6146c04e8fbf2bca021a04ec4a70946146c0459013013700ec05b8087a32a46ac2f080c2807b01a424f84a3094e098c833908d1c3a4214229840f2076021caf294dd007a3e24302826f0466416a043d09520f64fbc0614069893e128c2b98087013601a404f905308a6414c82a809d081d027e131809f1542114c05fc0bf1f06579481a8265209646ec83985dd2116030e22081be817f09bc81a409f84c6027c05ec0bd209218bc007903304de3e0205ec2652065027e22983d7013a093a034c09b010e01c424f84a300d202cc04f851b2275027e131809f0c5e374c11d40b38a3645a204fc09f0a361ff204fc095020a1d9428d809e80d3026c043849f094601a428d82632376500c8a680a7a25a029613290dc813f0ea404f917c80d3146c1d38069093e128c052914d075245f2052c3a700d2128c04f8e432bc2390c18b81250da607c429c85370055027e1d4809e80d30c6c95b936900d1027e131809f1f66003c31790d704ca449a04fc26f21ad026e043849f0946126404d851b22d6405c737914f0a221474a0186a5024a4adc1d4917e81370e9c831908720fe026c04ec5ff00e208fa046c08d26a1026e847905714e6103c83a842f0a72155c3698745025a201430f85d7206d021e1d3849f0946126405d80c9092619e40439063210e41fc04d8a73081e08cc83a842f0a72410c02186d3011a01e4182913881370f5c04a8b2b0cb603ba046c1f7206d021e28d829f04c619e42518499092615cc80b8e6f07fe468c86f808d01d2040c7dd826b225e18bc043408d84c619e486f807101a207440e58a3b280644bc2ef826b1f764eb44318461037d022e04e8a2c81130c74afd408781a6098417482052bc1021614d877515ed020e257863680b3127c251908d081e4212008c011163e009c4c5405395d60d2c008caeb1fe613ca001c00300a621bc14b805901060164013897b002207a4452408392fa19044ba405980a621bc275800280a7014c001819300b2190c320892680b324bc32289e480a7014c0088003074e0172029c05913ae0164041808d011220742a7877900a600441d3808713ba00ec4a59061009a23ca041c08313ca190c49340598006190402c81930c8a24ba02cc08d0112207402c854f00a600441d38003032602c40268a1880b3000c0c989fe80a70164029863b00b3000c02c8193148d016600180a300b2213443886d880b3016404289e928fe027a042c08d0116522431e89f480b301640018011074e01de12e812080b301644f4807710de212c0018011074e0484046808b148e16e41cd8c730c5101660018011074e56f409040118022307c02c801100060c9c04184eb12f90166008886f0106026c01d83670ef2016438e8003010a022404680870116256c4ff9061120e15a40c288d11bde1f2c05f86971c46387c25a847312f24c9447d8116813f18f44f2409b90de207400183270e3a000c044808d1432153c4ff89870161016619380028023004401380e71339004602c80108107064c00140778006028c36c405993320164475800300ee267402f8643123e0b8c303804d1fda26b44ca83790aee0d1a03bc05911d64dec05e40598006005e0c780b08007005c04d88a900762504001807700b21dec3d993d32a9225b202cc017013622a401d8941010e000c09980890331005e0418003002e078c461401783ba000e001801711be1914479401780ee14cc041803b0006026c00b8941154a239200bc083002e026c02c809f0032078c4c8409fa9ca2854052899480b3005c001805911f9020e29b807680b323e406a889480a719044f54039a6f2154ca8a40178072026c00b898d0cc219044ce403980a6078c00b80030cc200e2029c01700ee0da4330818313c619045144039920e19044794017802e0da403b80030072243c812856503c628c201cc0770c7a18ec0dd89e4802f026c008c9a50c7a2632001c003002e298c008893726f6292c32089ee802f000c31e89ee8023020c001c09b2166030c3b680a70076005c01c80030e1a005c0bd805301aa0042001c00300761db406180a700b225ec0cb88c3013e14cc00c409f811202342a794932231016600b80c30eda000c0538059013e24ec32289f4814f2854052c1e91179027e1be8089011a45cc964963280b3246c322897480a724ac32289d680732464322894a8023226c32288b280071a9c1718011002e00a404f863100060d5c19f83308023023404380b300060dac0524003811202340538059035203b435382e30d86502c3b680170052027c12f80850072014c8e984b9067e004400180891da642ac12690ae81db01640c083b880b31db402c833f0112) (ReplayFast.packedGroup 6 0x1fe05c834305f21c5401384db00fe57fa05cc0d903761c54ac682d105a60b04aa485390d82513c2ef947f1fe61a7c35085bf01720e0c29695fb023a1d2c1b1411d8e2a527ca33838b005a43a206cc7150d0a047406c413d89de0e4a06cc5e10e2a1a1422c95492b1a009c341858281af11b435481ad2b1a0da4027813d01ae580ca3f85e129d20b241298281027e106406c413f895e07bc44140d986d2106a06bc093003a00c406c809901ad04f609e84690bbe16ec2df83690bc20b24140805b09e2526422795f4827b06b4a3f81bb29d20b243ba859281af2bdc350869d149e1b1406b83a4809f0da438785df0d421a64b0496ad009e1c241cf83f512ae4c5421b404f86d25824354946b010e1c3cb01804f12ae10dc2d382808267020c0e788ba82571c3c33f870708521c12003c13d000e01640958cea800f2d6409f801919da04cc2bb8ce10ae605046758993000e51a40c98ce4800f02c412b8569000e09dc4ab4133828233ac0998ced24721cec1bc86471722257a0a5c5390e2a0b2416d8369262a57720a0c27b19ca050413d8ff319c9050667481952ac104fe013813d84f63392099c13319d2170c0e28bc50c86177c67241338c762832095c62519d204ac67281bb2a7904ae312946880fb1894a9586250d7a5ab4705812b058600ec1c9813704b601f404d412b807604ac0cb81e9021904ae16c85e107c6559c09b81e4824f166c4f9968c824b0b6409b85211bc6559a091d6ad0e1e03a41ca867f053a1c1a08fc1cf06c501f638786c709da4efc5a89349277a19ac0e683552892062c11e80e9165601f409141178e1e047c08b85670656594208bc1170ece009c12e81210a6623147058531024a033401289d1144a299451c89f109b6119426291ae824b1d9c08f884504ba1c3c151962b0a660494169868502121b4c1224125918a1c3c1a88a4901d207444b887048247177c2e082ff0b05047e35e81170ece1b242b0411b86ca0e3c3624117a30e52f432e870f2585011e3228d588007000c023411380064dba087c00316a9040e001815c8203000c0fa40fd80064bca077c003238103b6001851e81cf000c74a40e3800659c206ac00324bd034e00182ae8193000c80e40c780064d6a061c003281902fe00193a6817b000c92c40bb80061d7205bc0030eb102ce0018838815f000c94840ad80061d6a053c0032505006e00d8542807b189401e8bfe814b0c2c9fd409f813e077c0ee8cee813f2b140f18afc811b18ec6c1403d85b61bbc04f808d0079027e2d486a70aaa19e41b48242811b1bbc97a8016807b005c31d8625013500ae00b803d005602343128a1f1b4d023600b803d0056082404688fe813b1c3c15e8af905a6211a046c6bd27e2150404d863b19e2367c045c1e915fd00ae0158d330c4a34c431e8d1280571fec045802b1031022e046808b0a7255da04dcda119e607a4581408da7761f9a045c0870ff61c3c150804f01a20e7c0c340878e1e0afa01ec03d246e00f4927803d0cf21c4a03bc03b2ab100fe5f686431b0100f601e803f00b3097402c403f807e01660da8120807f181c97e403d807a00fc1b491b704a605d4171839b0e1e593c2b886692c06013a01fc8c1024100f610488c100ed00aea0a92ea802f00ac6d88193002e36a2015cb070d824fc429b8cf703d2368a00fc1370ead005e3208d62801f00f400b8059007e19e424f84a304c600ac28d8087001e38ec72182651c51003e251849f0056146c007801f062e022c31595e0803f128c24f802b0a36003c1318087011618ac28e801f256e05a4068851101121a9404686e505ea026c369936d0a6e577204dd5fb05f502360688675011216c41dd86d30a725872044c6e10dd20eec9b4401f84c6007c092812725de0224352408b894615cc24f80ad005502266f98e3b04ce390a043c2a50c5e098401b8eb0801f098c89d80870c5e003c31990ce810f44ec88f8265219d00ae059851b229a00ac016801f021e04940938123216a147473682630d4a46ec89682671f720414af280a90eca46340c7917d26ce467c3b892ad0aad00ae28d914d010e146c8a68263014e147428892b70a3639b48dd81f12bc22c8c8c98167069e16c401590b50a721b4c9ff87230dc6402c41a814e810f146c73682630a5e14c4052912d23760aca01fc059002e00f404384a3094e146c8b7851b22a6022c809803f02e20ae488780890e4642e2045c2632d063efc13790e4810f129c251801700b215cc04e8095007a124c131808722de46ac168808b20265a0c7df803b016e439404d91950caa04b404f408b8e4642e40e58b2a810f146c02cc49f0946129c043908d210a53cc25184a7010e421424f908d002e114c02c8e1d0b8619bcb06808b06b20552045c10b020a416c7c4826f2075021e00b849f04c615cc0438aa108a619e405f9054810f005c2518087011619e4829408b84c602f2043c0171d1e0f5c42b406987ae3ac44904017807a127c2518499094e02ec064806920c6421c848907f07ae005c7e9808b010e010c83a844f0a1258d2045ce1704c6103c28c85312806047c29282f7206e1ee40a88f85004209ac137904d20ae18bca854087a11e385c2f185fb0bea17fc08f9043011a499439e8079088241d429282f70401005e01f812f0932129c84884a320fe127c8438071018e)))) (q (q (ReplayFast.packedGroup 6 0xc25786e70456011447380030d2e1ba4b014045801e1a5c3749609013900ce38182ab01d5003e01980030d561a9c0218de102ba01146ef8431001e3792022c6ab0d521012019c0330087144c001403382ba000c2b986a90d4e1aac2028045006610fc21a83e71cde16a4a3884008067057435486ab080a000c3538071001f16a42a14003801e1aac354840500de003c019808500061aac35486a702ba0f9c06c8441086a010c00486e101ea015433f8e730c8e146c70d816f00ea1d143d692d509020cd458c40558012391a001c6a70d56150c02a8003094e127c73580691cc5000e02a851b1c2605bc26984d9001239040ae80610dce1aa4353869500f239ac73480250006396415580e9039a157471081551cc6151c029861515fd01e600486e11b79015602a815c8067003c0428e7902ba1aa435584410189003e042806f00121b8426b845308b219fc0078e451cce39e42ab87450f5a424c0048e4501ce4b5472e400f80121b8433f845908a6135c217909302ae039c0078e411c86010c1e184a3082e1fb43a380f500f1003e03080f7001e128c0788e691cbe44ac0e48289006503c625180f11cb244ac914855681e3128c07b81c905120402007c0f700c239847398e5b0aae072414492ad149a003c05740ed80121b8433f40e7ad3a1d92062c4051ccd0216042806f097e002435486a70d56424c20884ad08a6057406284d9080a377c6ed822901ce4da4b4e89bb0111039e09682970fea1122062c453202102166f380091bb201bc37086a70d56146c6f08067094602142a1842f09ae116433f8de91bbe009489587650fda377414481c901f602ea042c6a90d5613540ae8405008a37a2038ce611cca10e46ef406f80125ae202ac07102f2011602285ab1bc10116219843b1bbd010634b86e92c06394a019c7ed0175002616880090d521a4435380330592010411987ef1455010600480330d521a443558e55008204840f987ef02ba08d46ed8441080a392a020c00900660b24169816905821a4ca7d88451c4e39542f182ad0d521a9c35680c500aa31bc68386170082372c4208e490d721d8493290e9008a507c7088f9b02bd01562ea8e5480831aa43538ad31a0d00ce019816700121b9c34986970dc21a9c355822f29225a5c0ea95c70a8619e42d9403380121b9c37486e10d561ab4117842b1656007401680252d5256dc0a9838c80131a4c35582c90012024c047802501e202147158e3d1bea036413580f3126a24f449986491cf5002602a800905822cac37c81812125002602a8041020e00cc34986e10d4e0b0411c851b1caa393400485e900de028c136899f0afd0156020810700661b9c37486e10d4e1aac356823901ce389c00480ed00aa059419440ed9caa03b4808845708be39341e58e5081db1b842c49093269a115c011838281cf1a4434b95f6808300cc35382d102c20214037805302e209049b480e71c6e37a402080ed02ce05bc70d40ed9bd20b0434a8b2b09261be473c81811ce649ac2f7831b1cf6397c33c829303925adc0768e7681cf0b4401986a702c20214037805302e209049b482c101ce375c020817d02fe2cac0c0c85f09762b0a0bfc16702de383a0bec6970d2a38c446d843b0cf238d407c844d1c6612dc59583fb2ba5039e16880330d4e0584042806f00a605c412093690bd2179c0be816706362cac37c817f0082146c73a8e5b1ce219e414981c901ce39ba0bfcde1097637aa0bec6a702c201bc2f385e900660b44169808504824da43488697066606040bf817d1bd5060673a8945212505fe01986970d220b443538161010a01bc029817104824da419982d302fe387433c89451c2e386422187550ee505fe353816102de014a0bec4bb0a4d05c6715824126d2375471285e90bce38a471684bb1656059c0b78e0c82c300cc16881610d4e38ac09686d30481058616880330d4e09049b4812d1c6e01946f4830505921aac0b086791cf60a54949879725621fb40b885430b5239e425381bd01ea02ba0b8c42f08a64e8c73941619bd21aac06c86a9158639dc32380f902c210bc7fe873d24ca41b48e1822c82c339dc6f4816102b905a634980f1024202120b0c1612d6d011635486a71a0e32d40228dca82c34dac21f8e68810b0b2435486a70d5a0094b378e2a806708cc168823505361b9c34b86e90dc21a9c35586ad1bb6058411880210066054418f816302ca38440b6805301b202120b2c6e70dd222420b0c233046a1a9c6ed8e2700823954169812d00de05840b3851b1c9a179421d8e570cf207ec7288e4f01f211320b0c6a71caa04b4029816f1c2105760ae8285176505760df828501ad051ea0d963908a105061bb93c1049504fe02f813dac2202c2092c0d91b221894a84411d83c6001a06cc0b1017303640da80b8822f19749dd812a81b3181c01d80d904ba5504aae9547028e168a06cc03b01b20ddc19086d10742027400d40e58076157a06cc21511ae02e63b3812080ff15b48e4407d8076009c0dd807f022e4bd43129549017214e42c880d901ca047403e81250279047608e81e913810476649863d1959039603f81bb022e1894a9540d980fe009caa492f50376045c31280d900fa082c55d40d9958218f4565407f81ca0364a3f80b90a72163c03f40e58a720394a3f807e81b302e438a802718bd) (q (ReplayFast.packedGroup 6 0xce06c8046802b05741a08033002a010c1938767007e011e65b8b1913aa364a01fc32713621ac41938767008221bc3d8806110ee20dc43691bd103a014c00894cd194227f41e6803f008e0062030d40129021dda029c0030ece0c9c020886f0da2007c650871d079a23dc0b140478aee58cca148abf248e0e041bf9655098e038c05b87ff24d21d048b9854b0c46138c2354043a7ae02c2020d21d128500fe0018650802b02c40198767064e005465b86b50dae21bc4088d7502ba2c6418180351b2500560018033002a0c9c358871d11ee004436b886d237a00f458494cd006a006200ac0030e3e0dbc00a86ec80670d04193855f05a21c741a08767064e31c40ae804116f231ac919886f10da20448de8033007e0694344801107be314462183e528021402020c341064e543201fc00306de1c7461e8011064e1b2c621928b18a100f600183710e3a0b34344943b002100ce00183710e3a261ca1d8c5100224a2c6214011806601f401e801119e200f400880330a6e190c0a58bc6807b511c0194011807a0044019803b00fa316a01ec01100ed005e001884280230044321803d0b3e005c019803f0a66018201fc03f008500f601e8041006614f40298032807b00f401f801700c2329a021c047006501063218011802e00cc008803d008200d403080432a92329a021c1e900d10106021803d8a6e00ca00bc0030066005c386803d00d20044037804117f601fc0f48d9e80df098c02083b080d301a4547864515c501a6008803300d215bc3d4406980660044ad0806900c200fc55b4069874e00cc0088017007a1c3457f828300d23fcc04d40698c7a2b8a030c2d906fa01840f48aef00d21ef43e88885243647e41d59451050e15e406488e302225212034c37d00221ec4a979213026201a41d582ad04e22a3c1bb827915c618f412c8b0280d307ac0ec82d90fa61f3c3ea87bf237a20dc90d91f9298e595414a80bc80c30df4509801915fa446409b87af0f62057c8de87d1298e51441d58295037a129c02fc0fb01dd014e03e8d9e80872a3c0f48bf8808301f4019403faa9200ce00180110066005c02080b90ade0daca324033800600440208053006604847f9803f2c22367c0208053006604847f9803f011633c201fc003006601042e7801100be210c1d84033807e18fc01f863b006500fe0018043002258f4030804300823fcc01f80690c8600ec62d954715fd01a67f9957b17f50186008804306d60264377801102b20ec2021c04300c256240a0801080c300441bb93c104963692029c04300220dc4020805327a2286c04c805e80a7014c0d580430761014e020832700862de46d295730087064c020cd6101560c94008937b01ad0046029804100860044030807d15fd0186321804100a6010c147801080ab0fa40ae405380aa014c0308069296236043208d4e80d3000c0348643008615ac0208385151d01a6021802700822bfa023c07d1951010602a804703ba010c020802719e1011e001804300aa011c2b580410c8607741c28bc680c300ec029807718b5011e02a803b0082011c0ee8c22808f0154023804100c2077467a406180aa00ec0eb804101b2005ca6a921d05ae21bc43c87d700c20bcc321800717da0e2404640618086009caa38d8080ab014c5c3864116d9014e0138042808f14dc021c043008e2e140f48a76808f010404f404581f6029a021c041013e2d4a020c0b10082511c6d39447143d01060589447035a0c92019c6210c7a2f7c06b8d5c805700ec6134023807631c2007c7cd105602ec06180650619003601d8c18801303ec0de80a6800703b4015800f001a000c00486e70dd21b8435386ab0d5a506c04b8961004608dc13f80090dd20a0437386a90dc21a9c1c68df71bfa380c00285d704de302a007c6ab01b2191c356800f0ae601040218f870a1a145c01940438086003c0068003001200940968081128a0222021c00f0ae61aac06c86470d52010c39d80a30cb61da2021c041001e15cc35580d90c8e3e1c00186e70dd21aac35680970a190106006802b0006002437386e90d561ab4a0d8097058e008c6fe80051bee08dc6fc8287141d00ce006800300121a4434b80a112720222015c02b0005003e001800f0057117c03740238d561ab40a7400fa022000c37386e90dc216cc084845f028e02c2006c003001238fc006845f08ae11747288e4d1c9603fc39a928d10161224351400da0221aa435386ab00de13540ae8e55080a392c0fe83e70cb6028a001c00d001e000c00486e70dc25ae49a096a1095e00cc33f400d8d2e0034374835c801b00ac001800d0ab2003c02084d50972561c44c8023101a4bba020c00d0006156400780090a6a22642108d5e80570024374802b008209f2015c003001a1564231800f085e15cc35386ab0d5a14d444c86ef01b200ac0218bf702ee1522021c6ab001e14d40068463000615cc0b98559085e2264377802b0d4e036402986a90d5a011c9078549026e5acc637400d801a0106048800f0006002437086850cfe135c1528082801b000c374869700861a4c34880410c1218e4076800d06b501060208045001e01bc26b80430d261a443708695024e0f64211802f01be277a020c045001e01bc26a84d7000612bc2b980090dce1b8433f82a90066239c0448040808b003c03784d509ae) (ReplayFast.packedGroup 6 0x221410d81b901f61ec490992c727625a1200ec01d00fd00160d0800481070a3c002403f807e0922040c03f0a4501fe3d4800480fb1804002407b807e3412003c03f000d01e601f8cda80ef00fc6104075807e3362039c03f19ad01be01f8cf880db00fc563406b807e309a034c03f1a05018601f8c7e80bb00fc5d2405b807e2f2a02cc03f150d015e01f8d08806b175401a405380822df2027c04114e901369f4806c8093514c00240478a72001201bc02f000a01f46db801900aa00ec0d29549195e0b645888019034a00dcab34041800a010429b801880870cfc0024041823a00fea238004807b552400240118ae615dc00e801080730154ab340378196069201ac5d321c100ce16d8004806301f4002401180da0042017c533000900b621783ee8053111c0ae4025888a0572011c44902b90086039815c80231574008401d8ad2004200dc4ed0021005e0928d92802b018c089400d81a201a2002c0430079000e001870f002e5412001c6c70006005c35085df07464bf2001c023002e0e8c0108299000a1c3cb56868500360074018800d083e1b7c00a80030472109c281840c80370b4c595801b073e047a011c0170746008414c8a412b5a009c014870f0d0a0b4c019801b008204cc1b14021802e1c3c342802f2b5a0b4c524801b8e1e1c1402b8708802f0014013870f002e006c01086c904ba05d41cd82e300a654542be802903a62d4401a40218036005c00280270e1e1dd402380290d8e56b42118021006e0ba408d8023073e0e1c2be4023800a1c3c211802f025619e401080a9005a1dd401389df009e057200dc017000a0da400d869d0d920adc3d1401b804601ec1b48017000a045c095801b0cf2214a011c0870d8e5ab448481ee802f242415180270e1e00944ef8039004600fc00b95dd020a19c200bc681002d00e64d5881902162982011c049004500d60c687a102520132012c07b004a117c12840258126024403793bb004a0254013803b005208fc33c8033001a14cc45c814d1fee408480c86270f5500ce013807d006a00cc0f18038809f148c17280c1028501369028014809301f497e4047800a1dd438789a70d32172c211402d800a56345e940058e1e198c33f80050092263c02380a5165608cc1b940058cc6011c024853f0bc600ec049801d005a023c04a802502a2586445c8fe9203240847fb800504d607e40704049908a4eec01e4047908a036c01380cd09b6198ca8140278a6e009c0064017802e010e7f9800c80830e7c3638122807b003406b8022801b00340354039801a245a01ac00d147100ce00689a880470034a60401b8d920e6c2b881d30f861c3c17183692842013c01f8269007201840c64017801a035c0a4400d8162005c01980230c0e003200bc01709ca00cc00d882d002e008c006836b0ade1b3c9a9805d0b9226fc0a2850b00b606ca019c023003600cc02c84c08067005c01a92fc804714c400b401b8086005e00b803d0081005e058802300ea006c019801b008e036458c88cb0082092c58a8291002e2c22023c0232a8e011c02680750036001c0ee8b7c808f01d4011803b0036012402394012902006400381e316f9012601180d900360122023c04106ee00ec03a83210036008c023824b0065011e02082cf00ea048490e803b23ea0b8c023807e80eb0104162871d00ea203c16a84d106de1c744c08bda80eb307c006406d830a0042026c0170083064c4778041004604dc4c24041a902008a01ecff301ad008e058802b01b201340c9803b0e4e0cec0d2801b00460104621886d237a00f4626404d8076036400d81930046487443691bd00da543400d803b184e2574026824b002201d460c406d8076006c2af40538cba1b24095404790e20ddc00d8577230a214401a8d8f08ca354a00dc0b1003600d403b401b80ee037403b80b10c3a006c00880530c8201e200dc06d00ee02c41bb80470da2006a03cc63b00ee02c41bb829701b2173c171824b23ea35fc2bb88511aad01b603b83272b0201b403b82c9064e00ec14b886f102219040408011279e01e431d81372c922ba2040c077016200ec1bb82c904f20ddc12c81a680ff004442a8151107501e6ac981a480db1b44003806d0c8207a45704077864e014c2e781e1044607a44c24075874e31c4067837d293501c61f2815c80df0e3c455406b9262112c0a4400380061492034c003054d018600182e680bb000c1034047800601aa01fc00328d500ae0019610802b000c352400d8326000c09f8015001a00ac0588035113d00ae015800d0e1e05ec058402b807e08b4023801500760df4029805d05b201041e693b710da21e40b587bb005501762d280ce80a7000c09e40478bee00fe00a805d001900ae1e682d90d6a588c3eb8a3506fa48e49d795bb094e0a2c0de80fb276202ba006c0d9002a00cc0118015006604d400a8033001a005401980e5002a00cc0158003002a02c40ae803301b2010443c87d710da46f44378811024256eca2882ad03d215cc12b8011069a130c421840080670364020886d0f7621bc3d88033008e098c01f804110f21f5c43687bb237a2ae44638249158e5144aca95bb050e043a023c0d90066010443787b110f21f5c0238ab904922a4caad8ac6808f0364020886d0f7621bc3d8803f807e001c4538ca0807f0364020801f10dd))) (q (ReplayFast.packedGroup 5 0x2b94589800518b100560ee8006802318ec0104007800e005400880050c7601e200ac641000d0046000864100e9001e0008069000a01ec31e8072800300bc008802b0006002400d80070c86005457d802301062a340009437003a00642bb807e802b00bc0038003002a0baa00dc011008e00ac00480170022011c01580550b6e1aec018898500120b64449868f09be00743ce4017826e0b6401c4011808e0044017800900560b640018031007a2bcc58c806d007e0004a1b94c70dea0ab444282170f6208fc909941b025e50040d4802906d611445844011805e00ac01880090022001c00a80168023000c018801100ae009c0f480368023002400f8031001200ac00a802700de000435d88850de615dc00d8011010100ae01e80310086018455c802b03ba2d1a015c061005607a4655401580020c42004c009002900a60b9804c801f0df490987af0f6246f43dd87d1298e514490d83ab0002129c14581c701f6003c37f4025a4261ec43e887af0f7646f490d815f28a2531c1be815b094e0a5402f83aa804700bc027402180822dfa005c07109cd00060008647008600f403e80310bed000601d800b00020056018806b0c8201da005c00100760026086802703d20692000c015004217bc2f3806500160004326864f0d6e0df4004921b00ba01140e387d10fa61ec43f8952f2426084402385d9004a00a407c816d01f90086005800105b21934327801523f20aec02c40158016000416c8647008e00bc003805505da01f402495668017190c000c0310016000432280728017000416c864d0d6e00842f582190016486c01187b3109254bc909820d005a25ac0b581c702323aa400a876309c2138c3af813b03c60c1a016c0010042008c3d98d6880471adc327864d000201942f582190016486c2f785e706fa0b643e98887075651440de82b101a6040c8f187df0c8a09c413982ef0f6a1ebc3f9872f023202f47cd885d03d2031c077802309be138c016805101a9002e1be800a80430df416c91f900171ef43df87b10fa6556a000c647000200c403e805a80030b6432786b706fa00840318001001602d4b1191e10f7e084c3e9878b2d0a0eaa010c37d05b2193432786b7001247e490d85eb0432179c2f7805d038e01143e887d30f6221943f882f12a5e045402582130f0e011c3b080b3017e3aa401083c70051011602283aa80bb25ac022c1b90089002639c87bf111a1f4c37b8009075501662db82d906fa1adc1878793037a1f043df883f0fa617cc1d580670089012602e813700b1010e02480430c82190c5db8049008618ec320844b193101fe1be82d9155251443c9900f041e) (q (ReplayFast.packedGroup 3 0xc0008011002a001c004803d00360c44323807d0c860062005c003007a00240038001002e002c51e8b13196204dc0f4825b0049002e02180170012001c000800b1552499c146863b23c206f4253828b01f6018c00980ac8017002416c8001041e007c5f2800b1529007e225800118d9005e00480011b8a32ec00b8b1c803b00bc57a401b805e328a00cc02f17e500560178d8c802300bc6cc400f805e00542028009029e003c020813900aa00d4804400f802a000462a8015000e001401e80110f3a000c00481370c822d140078b76802300bc0084015805e0024029801516de29e400582d9007a2d1a00ac001002a) (ReplayFast.packedGroup 1 0x23803b0062000400292fd001e000403e80330cca199c00681ee80030004005801d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35704 : (runProg 6 (evenMask 217) (s35704,get4 s35704 0) p35704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h82 h84 h93 h102 h107 h108 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,Z7139,(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z4568,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,Z5290,Z1754,Z1754⟩,⟨Z2659,Z6134,Z2659,Z2659⟩⟩,⟨⟨(R u84 Z186 84),Z3880,Z7275,(R u84 Z186 84)⟩,⟨(R (R Z1128 u82 82) u118 118),(R Z4750 u76 76),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u54 Z1927 54),Z5439,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6715,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4094,(R (R Z7595 u28 28) u116 116),(R u71 Z361 71)⟩,⟨(R Z1339 u82 82),(R Z4878 u76 76),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5637,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3256,Z6818,Z3256,Z3256⟩⟩,⟨⟨(R u93 Z631 93),Z4356,(R Z7780 u116 116),(R u93 Z631 93)⟩,⟨Z1572,Z5019,Z1572,Z1572⟩,⟨(R Z2426 u43 43),Z5762,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3470,Z6910,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3738,(R Z7172 u116 116),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z4642,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1793 107),(R Z5341 u102 102),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2719,Z6262,Z2719,Z2719⟩⟩,⟨⟨Z270,(R Z3988 u76 76),Z7337,Z270⟩,⟨(R u71 Z1167 71),(R Z4789 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z5467,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6739,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4206,(R Z7646 u28 28),(R u65 Z422 65)⟩,⟨Z1379,(R Z4900 u76 76),Z1379,Z1379⟩,⟨(R u107 Z2228 107),Z5665,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3317,(R Z6842 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z686,Z4452,Z7822,Z686⟩,⟨Z1597,Z5052,Z1597,Z1597⟩,⟨(R u16 Z2463 16),Z5819,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3524,Z6975,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z7221,(R u1 Z38 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z4676,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1834,(R Z5366 u102 102),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6502,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4022 u76 76),(R (R Z7491 u28 28) u82 82),(R u7 Z310 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z4827 u76 76) u102 102),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2032,Z5588,Z2032,Z2032⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6758,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z476,Z4263,Z7698,Z476⟩,⟨(R u84 Z1431 84),Z4951,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2285 108),Z5696,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3353,Z6862,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),Z4489,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5235,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z5853,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3577,Z7022,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R Z7251 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z4714,Z1072,Z1072⟩,⟨(R Z1867 u116 116),Z5397,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2855 120),Z6602,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4056,(R Z7549 u82 82),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),(R (R Z4849 u76 76) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z5609,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R Z6794 u82 82),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4300,(R (R Z7739 u28 28) u116 116),(R Z518 u43 43)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z4991 u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2346 u125 125),(R Z5730 u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,(R Z6887 u82 82),Z3422,Z3422⟩⟩,⟨⟨(R u16 Z773 16),(R Z4525 u102 102),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1706,(R Z5261 u102 102),Z1706,Z1706⟩,⟨(R (R (R Z2612 u82 82) u116 116) u118 118),Z6002,(R (R (R Z2612 u82 82) u116 116) u118 118),(R (R (R Z2612 u82 82) u116 116) u118 118)⟩,⟨Z3641,(R Z7083 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7150 u116 116),(R u1 Z7 1)⟩,⟨Z869,Z4582,Z869,Z869⟩,⟨(R Z1761 u102 102),Z5299,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2663 u116 116),(R Z6162 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,Z7280,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4772 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z1936 54),Z5448,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z2941 57),Z6720,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4100,Z7612,(R u71 Z367 71)⟩,⟨Z1358,(R Z4883 u76 76),Z1358,Z1358⟩,⟨(R u108 Z2177 108),Z5642,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3260 u125 125),Z6823,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u93 Z641 93),Z4424,(R Z7785 u116 116),(R u93 Z641 93)⟩,⟨(R u93 Z1580 93),Z5031,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2434 107),Z5772,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3489,Z6916,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,Z7182,(R u65 Z26 65)⟩,⟨(R u84 Z947 84),Z4651,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1805 107),Z5347,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2745 u61 61),(R Z6374 u82 82),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z294,(R Z3999 u76 76),(R Z7354 u28 28),Z294⟩,⟨(R u71 Z1174 71),(R Z4794 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1998,Z5482,Z1998,Z1998⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6743,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4212 u102 102),Z7654,(R u65 Z430 65)⟩,⟨Z1388,(R Z4926 u102 102),Z1388,Z1388⟩,⟨(R u107 Z2234 107),Z5670,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3322,(R Z6847 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z699 u80 80),Z4464,Z7831,(R Z699 u80 80)⟩,⟨(R u16 Z1614 16),(R Z5197 u102 102),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u108 Z2485 108),Z5827,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3547,(R Z6980 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7231,(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),Z4686,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1843 u44 44),(R Z5371 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2836,(R Z6534 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z316 7),(R Z4026 u76 76),(R (R Z7510 u82 82) u116 116),(R u7 Z316 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4833 u76 76),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2052,Z5593,Z2052,Z2052⟩,⟨(R u121 Z3057 121),Z6763,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z486,Z4268,Z7707,Z486⟩,⟨(R Z1443 u76 76),Z4961,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5701,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R Z6867 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),Z4494,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5240,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z5859,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7037,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,Z7258,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1080 54),Z4719,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1893,Z5402,Z1893,Z1893⟩,⟨(R u120 Z2859 120),(R Z6622 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4064,(R (R Z7555 u82 82) u116 116),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4855 u76 76) u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2117 121),Z5613,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),(R Z6803 u82 82),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4310,(R Z7748 u28 28),(R Z540 u76 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4998,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2384 126),(R Z5734 u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,(R Z6891 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u16 Z777 16),(R Z4535 u102 102),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1726,(R Z5266 u102 102),Z1726,Z1726⟩,⟨Z2623,(R Z6022 u116 116),Z2623,Z2623⟩,⟨Z3647,(R (R Z7093 u82 82) u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R Z7156 u116 116),(R u1 Z14 1)⟩,⟨Z884,Z4587,Z884,Z884⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨Z2669,(R Z6194 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3915,Z7286,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4777 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1946 u46 46),(R Z5456 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2949 121),Z6728,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4108,Z7618,(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z4888 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5653 u102 102),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3293 126),Z6831,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 Z653 16),Z4431,Z7800,(R u16 Z653 16)⟩,⟨Z1586,Z5038,Z1586,Z1586⟩,⟨(R u107 Z2439 107),Z5777,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3501,Z6926,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7204 u82 82),(R u65 Z30 65)⟩,⟨Z969,Z4659,Z969,Z969⟩,⟨Z1819,Z5355,Z1819,Z1819⟩,⟨Z2764,Z6422,Z2764,Z2764⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4006 u76 76) u102 102),Z7364,(R Z298 u102 102)⟩,⟨Z1196,(R Z4801 u76 76),Z1196,Z1196⟩,⟨(R u71 Z2013 71),Z5494,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z6750 u82 82),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z450,Z4232,(R Z7671 u116 116),Z450⟩,⟨Z1392,Z4932,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5683,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3328,Z6851,Z3328,Z3328⟩⟩,⟨⟨Z703,(R Z4472 u102 102),Z7836,Z703⟩,⟨Z1637,Z5203,Z1637,Z1637⟩,⟨(R u108 Z2497 108),Z5837,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3564,(R Z6995 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z61,Z3808,Z7240,Z61⟩,⟨(R Z1049 u29 29),Z4691,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1848,Z5376,Z1848,Z1848⟩,⟨(R Z2847 u56 56),(R Z6550 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4034 u76 76),(R (R Z7525 u28 28) u82 82),(R u71 Z320 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z4838 u76 76) u102 102),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u120 Z2062 120),(R Z5598 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3071,Z6768,Z3071,Z3071⟩⟩,⟨⟨(R Z490 u76 76),Z4282,(R Z7716 u116 116),(R Z490 u76 76)⟩,⟨(R u93 Z1481 93),Z4981,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2322,(R Z5710 u102 102),Z2322,Z2322⟩,⟨Z3380,(R Z6872 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),Z4508,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5247 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2566 54),Z5958,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3615,Z7047,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7265,Z141⟩,⟨(R u54 Z1089 54),(R Z4739 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1911,Z5407,Z1911,Z1911⟩,⟨Z2868,Z6642,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z337 7),Z4075,(R Z7578 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4861 u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5626,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3231,Z6809,Z3231,Z3231⟩⟩,⟨⟨(R u16 Z557 16),Z4324,(R Z7754 u28 28),(R u16 Z557 16)⟩,⟨(R u126 Z1542 126),(R Z5007 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2396 u102 102),(R Z5739 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z782 16),(R Z4548 u102 102),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1734,Z5271,Z1734,Z1734⟩,⟨Z2635,Z6054,Z2635,Z2635⟩,⟨Z3654,Z7107,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z7161 u116 116),(R u1 Z18 1)⟩,⟨Z932,Z4627,Z932,Z932⟩,⟨Z1788,Z5321,Z1788,Z1788⟩,⟨(R (R Z2689 u20 20) u56 56),Z6222,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z261,(R Z3982 u76 76),Z7321,Z261⟩,⟨(R u71 Z1158 71),(R Z4782 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),(R Z5460 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6735,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4191,Z7636,(R u1 Z402 1)⟩,⟨Z1372,(R Z4893 u76 76),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5658 u102 102),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3303 126),(R Z6837 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4443,(R Z7815 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1591 93),Z5043,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2444 107),Z5782,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3517,(R Z6961 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R Z7213 u82 82) u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z1013 84),Z4668,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1825,Z5359,Z1825,Z1825⟩,⟨(R (R Z2770 u118 118) u125 125),Z6446,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4012 u76 76),Z7382,(R u7 Z305 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4807 u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2021 71),Z5501,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z6754 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,Z4248,Z7677,Z459⟩,⟨Z1424,Z4944,Z1424,Z1424⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5689,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3339,Z6857,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4476,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1654,Z5215,Z1654,Z1654⟩,⟨(R u57 Z2518 57),Z5845,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z7016,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3822,(R Z7246 u116 116),(R u65 Z66 65)⟩,⟨(R u93 Z1058 93),Z4702,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u108 Z1855 108),Z5381,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2851,Z6570,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),(R Z4043 u76 76),(R Z7533 u82 82),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z4843 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2076 120),(R Z5603 u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6773,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z496,Z4287,(R Z7721 u116 116),Z496⟩,⟨(R u93 Z1490 93),Z4986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2336,(R Z5715 u102 102),Z2336,Z2336⟩,⟨Z3386,(R Z6881 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u16 Z768 16),(R Z4521 u102 102),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u65 Z1700 65),Z5254,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2579 54),Z5986,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3620,Z7055,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R Z7270 u116 116),(R Z164 u20 20)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z4745 u76 76),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R Z1921 u102 102),Z5413,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2914 120),(R Z6702 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4083,(R Z7590 u28 28),(R u7 Z341 7)⟩,⟨Z1326,(R Z4866 u76 76),Z1326,Z1326⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5632,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3246,Z6813,Z3246,Z3246⟩⟩,⟨⟨(R Z623 u29 29),Z4342,(R (R Z7761 u28 28) u116 116),(R Z623 u29 29)⟩,⟨Z1553,Z5013,Z1553,Z1553⟩,⟨Z2409,(R Z5745 u102 102),Z2409,Z2409⟩,⟨Z3452,Z6900,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z817 1),Z4559,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,Z5285,Z1740,Z1740⟩,⟨Z2655,Z6118,Z2655,Z2655⟩,⟨Z3665,Z7122,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7145,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4574,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5292,Z1758,Z1758⟩,⟨(R Z2660 u116 116),Z6138,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3881,(R Z7276 u116 116),(R Z189 u76 76)⟩,⟨Z1129,(R Z4768 u76 76),Z1129,Z1129⟩,⟨Z1928,(R Z5443 u102 102),Z1928,Z1928⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6717 u82 82),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4095,(R Z7596 u28 28),(R u71 Z363 71)⟩,⟨(R Z1340 u82 82),(R Z4879 u76 76),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 Z2164 108),Z5638,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3257,(R Z6819 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z632,Z4362,Z7781,Z632⟩,⟨(R Z1574 u29 29),Z5020,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2427 u43 43),Z5764,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3471,Z6911,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,Z7175,(R u65 Z23 65)⟩,⟨Z943,Z4643,Z943,Z943⟩,⟨Z1794,Z5344,Z1794,Z1794⟩,⟨(R u54 Z2722 54),Z6270,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z285,(R Z3990 u76 76),Z7346,Z285⟩,⟨(R u71 Z1169 71),(R Z4791 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),Z5468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6740,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4209 u102 102),(R Z7647 u28 28),(R u65 Z424 65)⟩,⟨Z1384,Z4921,Z1384,Z1384⟩,⟨(R u107 Z2230 107),Z5666,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3318,(R Z6843 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z687,Z4454,(R Z7825 u116 116),Z687⟩,⟨Z1598,Z5053,Z1598,Z1598⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5822,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3525,Z6976,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,Z7222,(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4677,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1837,(R Z5367 u102 102),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6506,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4023 u76 76),(R Z7495 u82 82),(R u7 Z312 7)⟩,⟨(R u120 Z1217 120),(R Z4828 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2035,Z5590,Z2035,Z2035⟩,⟨(R u121 Z3048 121),Z6759,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z483,Z4264,Z7699,Z483⟩,⟨Z1433,Z4954,Z1433,Z1433⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5697,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3355,Z6863,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),Z4490,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5236 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z5855,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,Z7024,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z7252 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z4715,Z1076,Z1076⟩,⟨Z1871,Z5398,Z1871,Z1871⟩,⟨(R u120 Z2856 120),Z6606,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4058,(R (R Z7550 u82 82) u116 116),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z4851 u76 76) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2100 57),Z5610,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3202 126),(R Z6795 u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4306,(R Z7741 u28 28),(R Z519 u43 43)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4995,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2347 u125 125),(R Z5731 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z774 16),(R Z4527 u102 102),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1712,(R Z5262 u102 102),Z1712,Z1712⟩,⟨Z2613,Z6006,Z2613,Z2613⟩,⟨Z3642,(R Z7084 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,Z7152,(R u1 Z10 1)⟩,⟨Z873,Z4583,Z873,Z873⟩,⟨Z1762,Z5301,Z1762,Z1762⟩,⟨(R Z2664 u116 116),Z6166,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R Z7281 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4773 u76 76) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,Z5449,Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z6722,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4104,Z7613,(R u71 Z370 71)⟩,⟨Z1361,(R Z4884 u76 76),Z1361,Z1361⟩,⟨Z2187,Z5645,Z2187,Z2187⟩,⟨(R Z3261 u125 125),Z6824,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4426 u102 102),(R Z7789 u116 116),(R u93 Z644 93)⟩,⟨(R u93 Z1581 93),Z5034,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z5773,Z2435,Z2435⟩,⟨Z3491,Z6920,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,Z7185,(R u65 Z27 65)⟩,⟨(R u84 Z948 84),Z4652,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1808 107),Z5348,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2757,(R (R Z6394 u82 82) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R Z295 u102 102),(R Z4000 u76 76),(R Z7355 u28 28),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),(R Z4795 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z5488,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6745,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4215,Z7661,(R u65 Z431 65)⟩,⟨Z1389,Z4927,Z1389,Z1389⟩,⟨(R u107 Z2235 107),Z5671,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3323,Z6848,Z3323,Z3323⟩⟩,⟨⟨(R Z700 u80 80),Z4466,(R Z7832 u116 116),(R Z700 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5198,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2486 108),Z5828,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3548,Z6986,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,Z7232,(R u1 Z43 1)⟩,⟨Z1046,Z4687,Z1046,Z1046⟩,⟨(R Z1844 u44 44),(R Z5372 u102 102),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2840,(R Z6538 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z317 7),(R Z4028 u76 76),(R Z7516 u82 82),(R u7 Z317 7)⟩,⟨Z1222,(R Z4834 u76 76),Z1222,Z1222⟩,⟨(R Z2053 u56 56),Z5594,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6765 u82 82),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4271 u102 102),(R Z7710 u116 116),(R Z487 u76 76)⟩,⟨(R u93 Z1475 93),Z4962,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5703,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,Z6868,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),Z4496,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),Z5241,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2551 121),Z5862,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7041,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,Z7259,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z4730,Z1082,Z1082⟩,⟨Z1894,Z5403,Z1894,Z1894⟩,⟨(R u120 Z2860 120),Z6626,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z334,Z4071,(R (R Z7559 u82 82) u116 116),Z334⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4857 u76 76) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),(R (R Z6804 u82 82) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z547 16),Z4318,(R Z7749 u28 28),(R u16 Z547 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5000,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2386 126),(R Z5736 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z778 16),(R Z4539 u102 102),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1729,(R Z5267 u102 102),Z1729,Z1729⟩,⟨Z2626,Z6026,Z2626,Z2626⟩,⟨Z3649,(R Z7097 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7157,(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z4621,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1771,Z5308,Z1771,Z1771⟩,⟨Z2674,Z6202,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3974 u76 76),(R Z7290 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4778 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R Z5457 u102 102),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z6731,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4114,Z7620,(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z4889 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5655 u102 102),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3294 126),Z6832,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 Z654 16),Z4432,(R Z7801 u116 116),(R u16 Z654 16)⟩,⟨Z1588,Z5040,Z1588,Z1588⟩,⟨(R u107 Z2440 107),Z5778,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3503,(R (R Z6949 u28 28) u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7208 u82 82),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),Z4660,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1821,Z5356,Z1821,Z1821⟩,⟨(R (R Z2766 u118 118) u125 125),Z6426,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4007 u76 76) u102 102),Z7367,(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),(R (R Z4802 u76 76) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),Z5495,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6751,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z452,Z4236,Z7673,Z452⟩,⟨Z1393,Z4933,Z1393,Z1393⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5685,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3333,Z6853,Z3333,Z3333⟩⟩,⟨⟨(R Z704 u80 80),Z4473,Z7841,(R Z704 u80 80)⟩,⟨Z1639,Z5204,Z1639,Z1639⟩,⟨(R Z2504 u80 80),Z5838,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3566,Z7002,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,Z7241,(R u65 Z62 65)⟩,⟨(R u93 Z1051 93),Z4692,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u108 Z1849 108),Z5377,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2848 u56 56),(R Z6558 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4035 u76 76),(R (R Z7526 u28 28) u82 82),(R u71 Z321 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4839 u76 76),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u120 Z2064 120),(R Z5600 u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6769 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z491,Z4283,Z7717,Z491⟩,⟨(R u93 Z1484 93),Z4983,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2325,(R Z5711 u102 102),Z2325,Z2325⟩,⟨Z3382,Z6873,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),Z4510,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2572 54),Z5962,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3616,Z7048,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z7266,Z159⟩,⟨(R u54 Z1092 54),(R (R Z4740 u76 76) u102 102),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1914,Z5408,Z1914,Z1914⟩,⟨Z2877,(R Z6646 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z338 7),(R Z4079 u102 102),Z7582,(R u7 Z338 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4862 u76 76),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5628,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6810,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4325 u102 102),(R Z7756 u28 28),Z599⟩,⟨(R u126 Z1544 126),(R Z5008 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,(R Z5741 u102 102),Z2401,Z2401⟩,⟨Z3446,Z6896,Z3446,Z3446⟩⟩,⟨⟨(R u16 Z783 16),(R Z4550 u102 102),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1735,Z5272,Z1735,Z1735⟩,⟨Z2637,Z6074,Z2637,Z2637⟩,⟨Z3656,Z7112,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z7162,(R u65 Z19 65)⟩,⟨Z935,Z4628,Z935,Z935⟩,⟨(R Z1789 u43 43),Z5322,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2690 u20 20),(R Z6226 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z267,(R Z3983 u76 76),(R Z7322 u28 28),Z267⟩,⟨(R u71 Z1161 71),(R Z4783 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),(R Z5463 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z6736,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4195,Z7637,(R u65 Z415 65)⟩,⟨Z1373,(R Z4896 u76 76),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5659 u102 102),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6839 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z683,Z4446,Z7818,Z683⟩,⟨(R u93 Z1592 93),Z5046,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u107 Z2446 107),Z5784,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3519,Z6964,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z7214 u82 82),Z35⟩,⟨(R u84 (R Z1017 u82 82) 84),Z4670,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1828,Z5361,Z1828,Z1828⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6466,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4018 u76 76),Z7383,(R u7 Z306 7)⟩,⟨(R u84 Z1209 84),(R Z4809 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2022 71),Z5502,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z6755,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,Z4251,(R Z7690 u28 28),Z462⟩,⟨(R u84 Z1425 84),Z4946,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2279 108),Z5692,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3341,Z6858,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4482,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1656 u80 80),Z5216,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2535 121),Z5846,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7017,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z7247,(R u65 Z68 65)⟩,⟨Z1062,Z4704,Z1062,Z1062⟩,⟨Z1857,Z5391,Z1857,Z1857⟩,⟨(R u120 Z2852 120),Z6574,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4044 u76 76),(R Z7540 u82 82),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),(R Z4844 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2078 u102 102),(R Z5604 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u108 Z3107 108),Z6774,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z499,Z4291,Z7722,Z499⟩,⟨(R (R u93 Z1495 93) u125 125),Z4987,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2342 u125 125),(R Z5716 u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R Z6883 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z769 16),(R Z4522 u102 102),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨(R u65 Z1701 65),Z5257,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2584 u58 58),(R Z5990 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3632,Z7056,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3866,Z7271,(R Z166 u20 20)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z4746 u76 76),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R Z1922 u102 102),Z5414,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2924 120),(R Z6710 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4084,(R Z7591 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1336 u82 82),(R Z4867 u76 76),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5633,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3247,Z6815,Z3247,Z3247⟩⟩,⟨⟨(R Z625 u29 29),Z4343,Z7769,(R Z625 u29 29)⟩,⟨Z1558,Z5014,Z1558,Z1558⟩,⟨Z2411,(R Z5746 u102 102),Z2411,Z2411⟩,⟨Z3454,(R Z6903 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),Z4562,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5286,Z1741,Z1741⟩,⟨Z2656,Z6122,Z2656,Z2656⟩,⟨Z3666,(R Z7130 u28 28),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z7146,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4575,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u102 102),Z5294,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2661 u116 116),Z6142,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z194,Z3882,Z7277,Z194⟩,⟨(R u7 Z1132 7),(R Z4769 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,Z5444,Z1931,Z1931⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6718,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4096,Z7599,(R u71 Z364 71)⟩,⟨Z1341,(R Z4881 u76 76),Z1341,Z1341⟩,⟨(R u108 Z2173 108),Z5639,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3258 u125 125),Z6821,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u93 Z635 93),Z4364,Z7782,(R u93 Z635 93)⟩,⟨(R Z1577 u29 29),Z5029,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u107 Z2428 107),Z5768,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3472,Z6912,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3741,Z7179,(R u65 Z24 65)⟩,⟨(R u84 Z944 84),Z4644,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1797,Z5345,Z1797,Z1797⟩,⟨(R u54 Z2729 54),(R Z6350 u82 82),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z287,(R Z3991 u76 76),Z7347,Z287⟩,⟨(R u71 Z1171 71),(R Z4792 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z5472,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6741,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4210 u102 102),(R Z7649 u28 28),(R u65 Z427 65)⟩,⟨Z1386,Z4924,Z1386,Z1386⟩,⟨(R u107 Z2232 107),Z5667,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3319,(R Z6845 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z695,Z4455,Z7826,Z695⟩,⟨Z1604,Z5195,Z1604,Z1604⟩,⟨(R u108 Z2481 108),Z5824,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3545,Z6977,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,Z7226,(R u1 Z40 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z4678,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R Z1839 u44 44),(R Z5368 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6522,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4024 u76 76),(R (R Z7502 u28 28) u82 82),(R u7 Z314 7)⟩,⟨(R u84 Z1219 84),(R Z4830 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2041,Z5591,Z2041,Z2041⟩,⟨(R u121 Z3055 121),Z6761,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z484,Z4266,Z7705,Z484⟩,⟨(R u84 Z1435 84),(R Z4955 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2295,Z5698,Z2295,Z2295⟩,⟨Z3357,Z6864,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),Z4491,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5237,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z5856,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,(R Z7025 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z4716,Z1077,Z1077⟩,⟨Z1879,Z5399,Z1879,Z1879⟩,⟨(R u120 Z2857 120),Z6610,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4059,(R Z7551 u82 82),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R Z4853 u76 76) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5611,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3203 126),(R Z6799 u82 82),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4307,(R Z7743 u28 28),(R u107 Z535 107)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4996,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2377 126),(R Z5732 u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z775 16),(R Z4531 u102 102),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1723,(R Z5263 u102 102),Z1723,Z1723⟩,⟨Z2619,Z6010,Z2619,Z2619⟩,⟨Z3644,(R Z7089 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,Z7153,(R u1 Z12 1)⟩,⟨Z881,Z4584,Z881,Z881⟩,⟨(R Z1763 u102 102),Z5302,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2665,(R Z6178 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,Z7282,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4774 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1940 54),Z5450,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2947 57),Z6724,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4106,(R Z7616 u116 116),(R Z386 u80 80)⟩,⟨(R Z1362 u28 28),(R Z4885 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5648,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3291 126),Z6826,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z647,(R Z4427 u102 102),Z7797,Z647⟩,⟨(R u93 Z1582 93),Z5036,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2437,Z5774,Z2437,Z2437⟩,⟨Z3498,(R Z6922 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7187,(R u65 Z28 65)⟩,⟨(R u84 Z950 84),Z4654,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1814,Z5351,Z1814,Z1814⟩,⟨Z2758,(R Z6398 u82 82),Z2758,Z2758⟩⟩,⟨⟨(R Z296 u102 102),(R Z4002 u76 76),(R Z7356 u28 28),(R Z296 u102 102)⟩,⟨Z1182,(R Z4797 u76 76),Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z5490,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6746 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z436,Z4227,Z7667,Z436⟩,⟨Z1390,Z4930,Z1390,Z1390⟩,⟨(R u107 Z2241 107),Z5680,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3326,Z6849,Z3326,Z3326⟩⟩,⟨⟨(R Z701 u80 80),Z4467,Z7834,(R Z701 u80 80)⟩,⟨Z1633,Z5201,Z1633,Z1633⟩,⟨Z2488,Z5830,Z2488,Z2488⟩,⟨Z3550,(R Z6990 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,Z7233,(R u1 Z44 1)⟩,⟨(R Z1047 u29 29),Z4688,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1845,Z5374,Z1845,Z1845⟩,⟨Z2842,(R Z6542 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),(R Z4030 u76 76),(R (R Z7520 u82 82) u116 116),(R u71 Z318 71)⟩,⟨(R u120 Z1223 120),(R Z4836 u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2054 u56 56),Z5596,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3059 121),Z6766,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4274,Z7712,(R Z488 u76 76)⟩,⟨(R u93 Z1476 93),Z4979,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5707,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,Z6869,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),Z4498,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z5242,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2556,Z5864,Z2556,Z2556⟩,⟨Z3613,(R Z7043 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7262,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1086 54),Z4732,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1897,Z5404,Z1897,Z1897⟩,⟨Z2862,Z6630,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z335 7),Z4072,(R Z7568 u28 28),(R u7 Z335 7)⟩,⟨Z1288,(R (R Z4858 u76 76) u102 102),Z1288,Z1288⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5616,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6806,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z548,Z4319,(R (R Z7752 u28 28) u116 116),Z548⟩,⟨(R u126 Z1539 126),(R Z5004 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2390 126),(R Z5737 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩,⟨⟨(R u16 Z779 16),(R Z4540 u102 102),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1730,Z5269,Z1730,Z1730⟩,⟨Z2629,Z6030,Z2629,Z2629⟩,⟨Z3651,Z7101,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z7158,(R u1 Z16 1)⟩,⟨(R Z888 u20 20),Z4623,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1777,Z5309,Z1777,Z1777⟩,⟨Z2680,Z6206,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3975 u76 76),(R Z7292 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4779 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),(R Z5458 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6732,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4115,Z7622,(R u1 Z396 1)⟩,⟨(R Z1366 u28 28),(R Z4890 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5656 u102 102),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6833,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z657,Z4439,Z7802,Z657⟩,⟨Z1589,Z5041,Z1589,Z1589⟩,⟨Z2441,Z5779,Z2441,Z2441⟩,⟨Z3505,(R Z6953 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7209 u82 82),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z4666,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,Z5357,Z1822,Z1822⟩,⟨(R (R Z2767 u118 118) u125 125),Z6430,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4008 u76 76) u102 102),Z7377,(R u7 Z303 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4803 u76 76),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),Z5497,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6752,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z453,Z4240,Z7675,Z453⟩,⟨Z1421,Z4940,Z1421,Z1421⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5687,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3334,(R Z6854 u116 116),Z3334,Z3334⟩⟩,⟨⟨Z705,Z4474,(R Z7846 u116 116),Z705⟩,⟨Z1641,Z5206,Z1641,Z1641⟩,⟨Z2507,Z5839,Z2507,Z2507⟩,⟨Z3568,Z7003,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,Z7242,(R u65 Z63 65)⟩,⟨(R u93 Z1054 93),Z4695,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1851,Z5378,Z1851,Z1851⟩,⟨(R Z2849 u56 56),(R (R Z6562 u28 28) u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4036 u76 76),(R (R (R Z7529 u28 28) u82 82) u116 116),(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),(R Z4841 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2073 120),(R Z5601 u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6770,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4285,Z7718,(R Z492 u76 76)⟩,⟨(R u93 Z1485 93),Z4984,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2330,(R Z5712 u102 102),Z2330,Z2330⟩,⟨Z3384,Z6875,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R Z4514 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2573 54),(R Z5974 u82 82),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3618,Z7050,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,Z7267,(R Z162 u20 20)⟩,⟨Z1105,(R Z4741 u76 76),Z1105,Z1105⟩,⟨(R Z1919 u102 102),Z5410,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2912 120),Z6650,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4080 u102 102),(R Z7588 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1315,(R Z4863 u76 76),Z1315,Z1315⟩,⟨(R u121 Z2128 121),Z5630,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6811,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4327 u102 102),(R (R Z7757 u28 28) u116 116),(R Z620 u29 29)⟩,⟨(R u126 Z1545 126),(R Z5010 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2403,(R Z5742 u102 102),Z2403,Z2403⟩,⟨Z3447,Z6898,Z3447,Z3447⟩⟩,⟨⟨Z811,(R Z4551 u102 102),Z811,Z811⟩,⟨Z1736,Z5273,Z1736,Z1736⟩,⟨Z2651,(R Z6094 u116 116),Z2651,Z2651⟩,⟨Z3658,Z7113,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7165 u116 116),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),Z4634,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1790 u43 43),Z5325,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6230,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z268,(R Z3984 u76 76),Z7326,Z268⟩,⟨(R u71 Z1163 71),(R Z4787 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z5465,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6737,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4196,(R Z7641 u116 116),(R u65 Z418 65)⟩,⟨Z1375,(R Z4897 u76 76),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5661 u102 102),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6840 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z684,Z4447,Z7820,Z684⟩,⟨(R u93 Z1594 93),Z5047,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2451,Z5785,Z2451,Z2451⟩,⟨Z3521,Z6965,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,Z7216,(R u1 Z36 1)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z4673,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1830,Z5362,Z1830,Z1830⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6486 u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4019 u76 76),Z7385,(R u7 Z308 7)⟩,⟨Z1210,(R Z4812 u76 76),Z1210,Z1210⟩,⟨(R u71 Z2023 71),Z5505,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),Z6756,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z472,Z4252,(R Z7691 u28 28),Z472⟩,⟨Z1427,Z4948,Z1427,Z1427⟩,⟨(R u108 Z2280 108),Z5693,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3351,Z6860,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4483,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1657 u80 80),Z5218,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2538 121),Z5848,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z7020 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R Z7249 u28 28),(R u65 Z70 65)⟩,⟨(R u93 Z1064 93),Z4706,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u108 Z1859 108),Z5392,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2853 120),Z6590,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4046 u76 76),(R Z7546 u82 82),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4845 u76 76),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2083,(R Z5606 u102 102),Z2083,Z2083⟩,⟨(R u108 Z3116 108),(R Z6777 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z514,Z4292,(R Z7734 u28 28),Z514⟩,⟨(R (R u93 Z1496 93) u125 125),Z4989,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2344 u125 125),(R Z5726 u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,Z6884,Z3390,Z3390⟩⟩,⟨⟨(R u16 Z770 16),(R Z4523 u102 102),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u65 Z1703 65),(R Z5258 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5994,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3633,Z7061,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3868,Z7272,(R u84 Z179 84)⟩,⟨(R Z1126 u118 118),(R Z4747 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1923,(R Z5432 u102 102),Z1923,Z1923⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6713,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4091,(R Z7592 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1337,(R Z4876 u76 76),Z1337,Z1337⟩,⟨(R (R Z2160 u44 44) u58 58),Z5634,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3254,(R Z6816 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u93 Z628 93),Z4347,Z7776,(R u93 Z628 93)⟩,⟨Z1560,Z5015,Z1560,Z1560⟩,⟨(R Z2423 u43 43),(R Z5748 u102 102),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3458,Z6905,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),Z4565,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5287,Z1746,Z1746⟩,⟨Z2657,Z6126,Z2657,Z2657⟩,⟨Z3668,(R Z7131 u28 28),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7147,(R u1 Z6 1)⟩,⟨(R Z859 u82 82),Z4576,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1760 u102 102),Z5298,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2662 u116 116),Z6158,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,Z7278,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4771 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u54 Z1934 54),Z5447,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2940 57),Z6719,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4099,(R Z7610 u116 116),(R u71 Z366 71)⟩,⟨Z1355,(R Z4882 u76 76),Z1355,Z1355⟩,⟨(R u108 Z2175 108),Z5641,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3259 u125 125),Z6822,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u93 Z637 93),Z4422,Z7784,(R u93 Z637 93)⟩,⟨Z1578,Z5030,Z1578,Z1578⟩,⟨(R u107 Z2433 107),Z5770,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3488,(R Z6915 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,Z7181,(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z4650,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1799 107),Z5346,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2735,(R (R Z6362 u28 28) u82 82),Z2735,Z2735⟩⟩,⟨⟨Z290,(R Z3998 u76 76),Z7352,Z290⟩,⟨(R u71 Z1172 71),(R Z4793 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),Z5481,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6742,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4211 u102 102),Z7653,(R u65 Z428 65)⟩,⟨Z1387,Z4925,Z1387,Z1387⟩,⟨(R u107 Z2233 107),Z5668,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,(R (R Z6846 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z696,Z4462,(R Z7830 u116 116),Z696⟩,⟨Z1606,Z5196,Z1606,Z1606⟩,⟨Z2482,Z5826,Z2482,Z2482⟩,⟨Z3546,Z6979,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7227,(R u1 Z41 1)⟩,⟨Z1023,Z4679,Z1023,Z1023⟩,⟨(R Z1842 u44 44),(R Z5369 u102 102),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2825,(R Z6526 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R Z4025 u76 76),(R Z7506 u82 82),(R u7 Z315 7)⟩,⟨(R u84 Z1220 84),(R Z4832 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2048,Z5592,Z2048,Z2048⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6762 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z485,Z4267,Z7706,Z485⟩,⟨(R u84 Z1438 84),Z4960,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z5700,Z2310,Z2310⟩,⟨Z3359,Z6866,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),Z4492,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),Z5239,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),Z5858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7026,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R Z7256 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z4718,Z1079,Z1079⟩,⟨Z1883,Z5401,Z1883,Z1883⟩,⟨(R u120 Z2858 120),Z6618,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4060,(R Z7554 u82 82),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z4854 u76 76) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z5612,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),(R Z6800 u82 82),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4308,(R (R Z7746 u28 28) u116 116),(R u107 Z538 107)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4997,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 Z2380 126),(R Z5733 u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z6890,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z776 16),(R Z4532 u102 102),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1724,(R Z5264 u102 102),Z1724,Z1724⟩,⟨Z2620,Z6018,Z2620,Z2620⟩,⟨Z3645,(R Z7090 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,Z7155,(R u1 Z13 1)⟩,⟨Z882,Z4586,Z882,Z882⟩,⟨(R Z1764 u102 102),Z5303,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2668,Z6182,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3895 u76 76),(R Z7285 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4776 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u54 Z1943 54),Z5453,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6725,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,Z4107,Z7617,Z387⟩,⟨(R Z1363 u28 28),(R Z4887 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5649,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6827 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z652,Z4430,Z7798,Z652⟩,⟨(R u93 Z1583 93),Z5037,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u107 Z2438 107),Z5775,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,Z6925,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R Z7203 u82 82),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),Z4656,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,(R Z5352 u102 102),Z1818,Z1818⟩,⟨Z2761,(R Z6410 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z297 u102 102),(R Z4004 u76 76),(R Z7357 u28 28),(R Z297 u102 102)⟩,⟨Z1184,(R Z4798 u76 76),Z1184,Z1184⟩,⟨(R u71 Z2012 71),Z5493,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z6748,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4231,Z7668,Z440⟩,⟨Z1391,Z4931,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5681,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3327,Z6850,Z3327,Z3327⟩⟩,⟨⟨(R Z702 u80 80),(R Z4470 u102 102),(R Z7835 u116 116),(R Z702 u80 80)⟩,⟨Z1634,Z5202,Z1634,Z1634⟩,⟨(R u108 Z2491 108),Z5833,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3563,(R Z6994 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R Z7238 u28 28),(R u1 Z45 1)⟩,⟨(R Z1048 u29 29),Z4690,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u108 Z1846 108),Z5375,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2843,(R Z6546 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z319 71),(R Z4032 u76 76),(R (R Z7524 u28 28) u82 82),(R u71 Z319 71)⟩,⟨(R u120 Z1224 120),(R Z4837 u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2055 u56 56),Z5597,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6767,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4276,Z7713,(R Z489 u76 76)⟩,⟨(R u93 Z1478 93),(R Z4980 u102 102),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5709 u102 102),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,Z6871,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),Z4506,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5243,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z5868,Z2560,Z2560⟩,⟨Z3614,Z7046,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R Z7263 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z4734 u76 76),Z1088,Z1088⟩,⟨Z1909,Z5406,Z1909,Z1909⟩,⟨Z2864,Z6634,Z2864,Z2864⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4074,Z7572,(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4860 u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5625,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3211,(R Z6808 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z551 16),Z4322,(R Z7753 u28 28),(R u16 Z551 16)⟩,⟨(R u126 Z1541 126),(R Z5006 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),(R Z5738 u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩,⟨⟨(R u16 Z780 16),(R Z4547 u102 102),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1733,Z5270,Z1733,Z1733⟩,⟨Z2632,Z6038,Z2632,Z2632⟩,⟨Z3653,Z7104,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z7160,(R u1 Z17 1)⟩,⟨Z917,Z4626,Z917,Z917⟩,⟨(R Z1787 u43 43),Z5320,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6214,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨Z247,(R Z3976 u76 76),(R Z7314 u82 82),Z247⟩,⟨(R u7 Z1149 7),(R Z4780 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),(R Z5459 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R Z6734 u82 82),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R Z7625 u116 116),(R u1 Z398 1)⟩,⟨Z1370,(R Z4892 u76 76),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5657 u102 102),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3302 126),Z6834,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 Z663 16),Z4442,(R Z7810 u116 116),(R u16 Z663 16)⟩,⟨(R u93 Z1590 93),Z5042,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2443,Z5781,Z2443,Z2443⟩,⟨Z3506,(R (R Z6957 u82 82) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R Z7210 u82 82),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z4667,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1824,Z5358,Z1824,Z1824⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6442 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4010 u76 76),Z7378,(R u7 Z304 7)⟩,⟨(R Z1206 u56 56),(R Z4805 u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2019 71),Z5498,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z6753,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z456,Z4247,(R Z7676 u116 116),Z456⟩,⟨(R u84 Z1422 84),(R Z4941 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5688,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3337,Z6856,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4475,(R Z7848 u116 116),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1653 u80 80),(R Z5211 u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2509 57),Z5842,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z7014 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,Z7243,(R u65 Z65 65)⟩,⟨Z1056,Z4696,Z1056,Z1056⟩,⟨(R u108 Z1853 108),Z5380,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2850 u56 56),(R Z6566 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4042 u76 76),(R Z7532 u82 82),(R u71 Z324 71)⟩,⟨Z1235,(R Z4842 u76 76),Z1235,Z1235⟩,⟨(R u120 Z2075 120),(R Z5602 u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6772,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4286,Z7720,Z493⟩,⟨(R u93 Z1487 93),Z4985,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2334,(R Z5713 u102 102),Z2334,Z2334⟩,⟨Z3385,(R Z6876 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z754 u80 80),(R Z4515 u102 102),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1698 65),Z5253,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z5978,Z2576,Z2576⟩,⟨Z3619,(R Z7051 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z163,Z3863,Z7269,Z163⟩,⟨Z1116,(R Z4743 u76 76),Z1116,Z1116⟩,⟨(R Z1920 u102 102),Z5411,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2913 120),(R Z6682 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4082,(R Z7589 u28 28),(R u7 Z340 7)⟩,⟨Z1317,(R Z4864 u76 76),Z1317,Z1317⟩,⟨Z2136,Z5631,Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),Z6812,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z621,Z4330,(R Z7758 u28 28),Z621⟩,⟨(R u126 Z1546 126),(R Z5011 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2404,(R Z5743 u102 102),Z2404,Z2404⟩,⟨Z3449,(R Z6899 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z814 1),Z4558,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,Z5275,Z1738,Z1738⟩,⟨Z2652,(R Z6114 u82 82),Z2652,Z2652⟩,⟨Z3663,(R Z7116 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7170 u116 116),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z4636,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1791 u43 43),Z5340,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6246,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z269,(R Z3986 u76 76),Z7331,Z269⟩,⟨(R u71 Z1165 71),(R (R Z4788 u76 76) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),Z5466,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4203,(R Z7645 u28 28),(R u65 Z421 65)⟩,⟨Z1378,(R Z4899 u76 76),Z1378,Z1378⟩,⟨(R u107 Z2226 107),(R Z5662 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3306 126),(R Z6841 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z685,Z4450,(R Z7821 u116 116),Z685⟩,⟨(R u93 Z1595 93),Z5049,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,⟨Z3522,(R Z6972 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R Z7217 u28 28),(R u1 Z37 1)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z4675,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1831,(R Z5365 u102 102),Z1831,Z1831⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6494 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4020 u76 76),(R Z7390 u116 116),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),(R Z4826 u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2030,(R Z5587 u102 102),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6757,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,Z4262,(R (R Z7695 u28 28) u116 116),Z473⟩,⟨(R u84 Z1429 84),Z4950,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2282 108),Z5694,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3352,(R Z6861 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),Z4486,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u80 80),Z5220,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2541 121),Z5849,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z7021,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R Z7250 u28 28),Z88⟩,⟨(R u93 Z1067 93),Z4708,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u108 Z1862 108),Z5393,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2854 120),(R Z6594 u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4055,(R Z7547 u82 82),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),(R Z4848 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z5607 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u116 116),(R Z6793 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z515 u43 43),Z4298,(R Z7735 u28 28),(R Z515 u43 43)⟩,⟨(R (R u93 Z1497 93) u125 125),Z4990,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2345 u125 125),(R Z5728 u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,Z6885,Z3413,Z3413⟩⟩,⟨⟨(R u16 Z771 16),(R Z4524 u102 102),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u65 Z1704 65),(R Z5260 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2608 u82 82) u116 116) u118 118),Z5998,(R (R (R Z2608 u82 82) u116 116) u118 118),(R (R (R Z2608 u82 82) u116 116) u118 118)⟩,⟨Z3635,Z7062,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3875,Z7273,(R u84 Z183 84)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z4749 u76 76),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z1925,Z5437,Z1925,Z1925⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6714,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4092,(R Z7594 u28 28),(R u7 Z344 7)⟩,⟨(R Z1338 u82 82),(R Z4877 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5636,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3255,Z6817,Z3255,Z3255⟩⟩,⟨⟨Z629,Z4348,Z7777,Z629⟩,⟨Z1571,Z5017,Z1571,Z1571⟩,⟨Z2425,(R Z5749 u102 102),Z2425,Z2425⟩,⟨Z3469,Z6906,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z851 65),Z4567,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,Z5288,Z1752,Z1752⟩,⟨Z2658,(R Z6130 u28 28),Z2658,Z2658⟩,⟨Z3670,(R (R Z7135 u28 28) u116 116),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35704 ok35704)
