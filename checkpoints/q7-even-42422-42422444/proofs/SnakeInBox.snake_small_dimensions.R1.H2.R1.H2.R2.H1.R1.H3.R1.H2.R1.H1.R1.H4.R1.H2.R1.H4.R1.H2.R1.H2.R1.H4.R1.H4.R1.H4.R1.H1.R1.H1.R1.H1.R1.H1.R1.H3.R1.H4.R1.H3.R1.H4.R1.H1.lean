import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s31802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 1117021358502264872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852101) (lf 8634085152666482901082) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857656139946) (lf 1071965570347876360) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11611021453) (lf 1116987274916986924) (lf 11611021453) (lf 11611021453)) (node (lf 7449600047) (lf 9150638997438796218412) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1103469879702585366) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 747687708163620886) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 1026930675532202056) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 8043681238323460374586) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 118759604838488) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 972874287541846064) (lf 3195157) (lf 3195157))) (node (node (lf 10805829787) (lf 94563771711528) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118368) (lf 954873077937373256) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099005867797004484) (lf 90170691158024) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162439) (lf 1044942878038360132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 8043618180232095678508) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874296258756) (lf 9150639028225121796196) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1958119) (lf 891802895568650252) (lf 1958119) (lf 1958119))) (node (node (lf 1433745) (lf 1116992771199516683) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 8412580088802280210486) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200348022960848916) (lf 1103500666297057306) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1121531563521933528) (lf 891795194960723990) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563942551) (lf 1117009264881107028) (lf 14563942551) (lf 14563942551)) (node (lf 855787295844221098) (lf 1053944574500323386) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321435) (lf 1103503967784779846) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 1044943976207810630) (lf 3277089) (lf 3277089))) (node (node (lf 1319071) (lf 1116992771199516712) (lf 1319071) (lf 1319071)) (node (lf 14161633475) (lf 9150566955237920948296) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 122056797306888) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424597) (lf 7305793463174249873470) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 109960223064104) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 8043681230626878980140) (lf 59926403964941) (lf 59926403964941)) (node (lf 13624713357) (lf 134703328296968) (lf 13624713357) (lf 13624713357)) (node (lf 1900720) (lf 675621313334919188) (lf 1900720) (lf 1900720))) (node (node (lf 2214731785) (lf 1026922976333217803) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 8486457137089800208438) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 134703463301190) (lf 65427317907479) (lf 65427317907479)) (node (lf 16040845503) (lf 101166076919840) (lf 16040845503) (lf 16040845503))) (node (node (lf 14698143899) (lf 136348770959446) (lf 14698143899) (lf 14698143899)) (node (lf 11732417495893935505438) (lf 900825484362317888) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025179297) (lf 101164465094664) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 1044936279760633894) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 981894675969933352) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 1117009263874195540) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498665) (lf 891806189405683720) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375457) (lf 1044953867785797712) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605864921497911300) (lf 864785695515344940) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 1053936877918928940) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 134702523580428) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 7453376399873705295892) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1026926277217255488) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 8486529194683838267446) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 999890384996515878) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 1044923081460154400) (lf 3211529) (lf 3211529))) (node (node (lf 87971266199692) (lf 1053967666190827620) (lf 87971266199692) (lf 87971266199692)) (node (lf 7084410014100092207262) (lf 1053947873035206720) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772475619) (lf 972858889278226440) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 1044936280431722544) (lf 3359035) (lf 3359035))) (node (node (lf 94569074278532) (lf 128649974693928) (lf 94569074278532) (lf 94569074278532)) (node (lf 927851487757353094) (lf 1008926169741606998) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15638241481) (lf 130854232637448) (lf 15638241481) (lf 15638241481)) (lf 3359083)))) (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 7822239236948668891180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 9150612001129799385178) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 127550328799240) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155205) (lf 900819990092513334) (lf 1155205) (lf 1155205)) (node (lf 16040468655) (lf 837769592020877366) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 134702523662358) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 7305658333195195957270) (lf 2023655) (lf 2023655))) (node (node (lf 10256777031044682629126) (lf 116557292945492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 8633977048683239768122) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 1103490773108179006) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211543) (lf 111063023779914) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 1035922479140667432) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 8486457146985404858440) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 882793492458504200) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 972886383511928902) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597579) (lf 102263641554955) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 8633913990591875072044) (lf 129205167038635) (lf 129205167038635)) (node (lf 127557845983428) (lf 134699569741832) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040943847) (lf 7305658327697637818380) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695883) (lf 900822189115768890) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 7822320307239519846454) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109380) (lf 1103490771094913056) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1007723) (lf 6272613645666841002010) (lf 1007723) (lf 1007723))) (node (node (lf 14564139157) (lf 119852807929867) (lf 14564139157) (lf 14564139157)) (node (lf 855786745484361882) (lf 9150566947541339553850) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070879) (lf 1103500669518282826) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 1071984265669754984) (lf 3211559) (lf 3211559))) (node (node (lf 15100813471) (lf 1008908577555300392) (lf 15100813471) (lf 15100813471)) (node (lf 55530236715075) (lf 9150593976835685220424) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526599) (lf 101166210138120) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 891820483728162884) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 5771689995) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 8633977040986658373676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1654924) (lf 16442327048) (lf 1654924) (lf 1654924)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 1053944574500093963) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 1008906378532274230) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 134705745002600) (lf 1777753) (lf 1777753)) (node (lf 15973728446) (lf 828753601639006240) (lf 15973728446) (lf 15973728446))) (node (node (lf 120409073901723) (lf 1117012563415990362) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575611) (lf 8633977051981774651456) (lf 12953575611) (lf 12953575611)) (node (lf 15101264032) (lf 972854491231649800) (lf 15101264032) (lf 15101264032)) (node (lf 3309873) (lf 882796791798988838) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 1053952271081603112) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 8634058127770183745620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 882802288551657480) (lf 66527500738633) (lf 66527500738633)) (lf 3514795))) (node (node (node (lf 221195) (lf 94567060389932) (lf 221195) (lf 221195)) (node (lf 846771849111306380) (lf 8486484153190006341676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 1103492968776024076) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 8781541973183208931348) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1035933476740448320) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 9150620988537844842550) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 1103500667370799146) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 91270471614502) (lf 3326217) (lf 3326217))) (node (node (lf 103364831641740) (lf 1117018059967332363) (lf 103364831641740) (lf 103364831641740)) (node (lf 175926223028256) (lf 8486484164185122619456) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 90170019987464) (lf 15772442787) (lf 15772442787)) (node (lf 3506491) (lf 7969885249331675054128) (lf 3506491) (lf 3506491))) (node (node (lf 1026915284114751620) (lf 1035947767908483112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 1117012562409111638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 972881979022753800) (lf 1925227) (lf 1925227)) (lf 3506539)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 57727649128457) (lf 8412535047308448284716) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 8486529217773582450784) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493627318318) (lf 1044957166320730120) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 253963) (lf 1008906381149601846) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 8486340043499488362550) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 134700241387542) (lf 1744981) (lf 1744981)) (node (lf 1693419988264484952) (lf 7305676347593705472022) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282159251) (lf 981901273039798283) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957843482) (lf 8265096210403906191418) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321749) (lf 1103490773510832196) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 127555698196584) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 900819985864507432) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1026930672914841672) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 972865486348091400) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 1071967774337515594) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726475) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 8043645201829859950636) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698537163) (lf 134700509380616) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 972878683977744396) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433759) (lf 954865381221548043) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 8412616117599299239990) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070629994644) (lf 134701315817510) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007709) (lf 6494019610548032061466) (lf 1007709) (lf 1007709))) (node (node (lf 118759605059732) (lf 125353386082390) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953559213) (lf 9150593969139103825978) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 134705744511056) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 7305703377987562766374) (lf 3457321) (lf 3457321))) (node (node (lf 1843361) (lf 900825483422728232) (lf 1843361) (lf 1843361)) (node (lf 11953940559313576148996) (lf 8634112164368642523208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 909818389160312840) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 1044942872669454404) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 123151745089547) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 8412670155297269645356) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 134705744510984) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 8560036929110215540756) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 900825487650652224) (lf 11879587985) (lf 11879587985)) (node (lf 2523186) (lf 1116992771199778870) (lf 2523186) (lf 2523186)) (node (lf 53332287348809) (lf 101166210834470) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 8560036935707285307424) (lf 3285391) (lf 3285391))) (node (node (lf 10805797005) (lf 1035951068658057312) (lf 10805797005) (lf 10805797005)) (node (lf 12953575599) (lf 8412670166292385923136) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 747678904554258440) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 8191246172719034187814) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 1008922871206674472) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 8634085149367948017748) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196222757367775272) (lf 104465953177608) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424613))) (node (node (node (lf 1269899) (lf 1026915282369413164) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 8486511174787770613804) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 1103512759985618956) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 1071938082557263892) (lf 2007269) (lf 2007269))) (node (node (lf 5704425491) (lf 1116998268757737483) (lf 5704425491) (lf 5704425491)) (node (lf 105015642841239) (lf 864793388808405050) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454554312) (lf 134701986218032) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 792727003911815210) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 8634085138372831739968) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134568226422340206660) (lf 82468740972552) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375425) (lf 1044931877553176624) (lf 3375425) (lf 3375425))) (node (node (lf 56628003282983) (lf 1035951066443415592) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259987013) (lf 1117015860944044118) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261609002) (lf 972885277557686280) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7084387488397454164012) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 9150621011627589025888) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943847) (lf 6125012663782550487052) (lf 16040943847) (lf 16040943847))) (node (node (lf 81605370723245044590002182) (lf 1035927976698888203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941189365801) (lf 7822284278442500816950) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 134701181517850) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456473) (lf 972878684648833046) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805764245) (lf 1026937269984591883) (lf 10805764245) (lf 10805764245)) (node (lf 103916399583387) (lf 9150539925943575281722) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001999) (lf 1103492972668338246) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277083) (lf 891820489365307460) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293649) (lf 1008906378532012072) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235326147) (lf 8265123239698251857992) (lf 15235326147) (lf 15235326147)) (node (lf 108203214755541699262988326) (lf 12349374472) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293521) (lf 130854232637520) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409392645) (lf 100064618266664) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 8633941012189639344172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772377291) (lf 134701583253512) (lf 15772377291) (lf 15772377291)) (node (lf 1949928) (lf 8191246158425383026700) (lf 1949928) (lf 1949928))) (node (node (lf 1187857) (lf 1008908577555300359) (lf 1187857) (lf 1187857)) (node (lf 450611) (lf 954863182332723254) (lf 450611) (lf 450611)) (node (lf 48934106488855) (lf 16443179172) (lf 48934106488855) (lf 48934106488855)) (node (lf 1999036) (lf 8191120065332397817882) (lf 1999036) (lf 1999036))) (node (node (lf 10404224882845061103626) (lf 126450683002891) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 8634112156672061128762) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 720652908340805640) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260715) (lf 909828290939273254) (lf 3260715) (lf 3260715))) (node (node (lf 12953329809) (lf 1035933474257109032) (lf 12953329809) (lf 12953329809)) (node (lf 125908377182403) (lf 1008922871206690900) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 1044926379994693640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 8191327255104513048646) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 128651921014824) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 981879282807259180) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 1103469879031496716) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 101165002522644) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 105562176667712) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 1103492970520854566) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 882793493264105504) (lf 3514795) (lf 3514795))) (node (node (lf 10805747853) (lf 1117015860944044043) (lf 10805747853) (lf 10805747853)) (node (lf 12819325103) (lf 981890277923536960) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 882786895388639240) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 8560262118987189125158) (lf 3359031) (lf 3359031))) (node (node (lf 15235113123) (lf 1117009263874179112) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 9150611997831264501844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016103) (lf 12348686344) (lf 16712016103) (lf 16712016103)) (lf 3359079))) (node (node (node (lf 9887652990688889487364) (lf 1053936877918584843) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 8634103141776224976940) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 1103489670777962516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 7305604289999667413014) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 981894678989979720) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 8633941019886220738618) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357895706) (lf 134703329247300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 101166882258992) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1117021359777448042) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171361) (lf 9150611986836148224064) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603340847951945796) (lf 882790193923571720) (lf 1603340847951945796) (lf 1603340847951945796)) (node (lf 3522881) (lf 1071961177267748926) (lf 3522881) (lf 3522881))) (node (node (lf 88858040197222780681601030) (lf 1053967664244621352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 1117019159478976598) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 108857020432392) (lf 131407411962059) (lf 131407411962059)) (lf 3424627))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 6863008545114027376684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 9150593986731289870426) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857655943338) (lf 111056043720712) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187981) (lf 837769595309211702) (lf 1187981) (lf 1187981)) (node (lf 11879702699) (lf 7084387493895012302902) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 134701181485078) (lf 5839151171) (lf 5839151171)) (node (lf 2040055) (lf 90170020462614) (lf 2040055) (lf 2040055))) (node (node (lf 14295408773) (lf 1035937874518523976) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 8265042167208377647162) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 134705074077790) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 1044931881579905072) (lf 3227925) (lf 3227925))) (node (node (lf 10805829783) (lf 981879282806915112) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305052832) (lf 8043735289215570313288) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1099005867797004452) (lf 747685501624123400) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227975) (lf 1071964475802632260) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 8264979109117012951084) (lf 129204361732267) (lf 129204361732267)) (node (lf 118760746303684) (lf 9150639029324633423974) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911023) (lf 90169349373964) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695889) (lf 1116992772475125814) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 8486367065097252634678) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429617172) (lf 1103509462390210586) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1121531563521933496) (lf 8191246163922941165590) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14564139159) (lf 1117009263874179083) (lf 14564139159) (lf 14564139159)) (node (lf 855787295844221082) (lf 1116994970223034426) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321423) (lf 1103509465343000646) (lf 15101321423) (lf 15101321423)) (node (lf 3293473) (lf 118758262374480) (lf 3293473) (lf 3293473))) (node (node (lf 12953329823) (lf 900822184887795752) (lf 12953329823) (lf 12953329823)) (node (lf 15235375299) (lf 8412724213885960978504) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 127554355527688) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473749) (lf 891817185193279550) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221601413) (lf 116557292929064) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 8265042159511796252716) (lf 59926672416781) (lf 59926672416781)) (node (lf 1654980) (lf 134703462531080) (lf 1654980) (lf 1654980)) (node (lf 1007735) (lf 7305631310497920057364) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 1035930177937129530) (lf 3288473609) (lf 3288473609)) (node (lf 3691405347) (lf 8634031089679745056822) (lf 3691405347) (lf 3691405347)) (node (lf 65426780905495) (lf 16443015248) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510730462) (lf 891802896910827552) (lf 16510730462) (lf 16510730462))) (node (node (lf 12550627475) (lf 1026940568519524363) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 8043681241621995257920) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101313240) (lf 882782497342062600) (lf 15101313240) (lf 15101313240)) (node (lf 3522861) (lf 1071957877524906022) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 1008916274136809512) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 8265123246295321624660) (lf 15369674949) (lf 15369674949)) (node (lf 66527500755017) (lf 93463857414152) (lf 66527500755017) (lf 66527500755017)) (lf 3408225))) (node (node (node (lf 9740205152083120300038) (lf 864785690750451723) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 846773498580123812) (lf 1116987273641639980) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 1103486371706159116) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 891794095449096212) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 1026926274868150283) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 8634103147273783115830) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762026697) (lf 1103509463195516966) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 792724804888559654) (lf 3227913) (lf 3227913))) (node (node (lf 103364831690900) (lf 1053967664244621323) (lf 103364831690900) (lf 103364831690900)) (node (lf 1581121) (lf 1116998268757917760) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 999880487445102600) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 7305793455477668479024) (lf 3391803) (lf 3391803))) (node (node (lf 125355869642914) (lf 136347495612456) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 1026940568519524438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 882809985133166600) (lf 136904835899593) (lf 136904835899593)) (lf 3391851)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 819749695953223724) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 8634112174264247173210) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 999917870841004040) (lf 7315693613) (lf 7315693613))) (node (node (lf 1417357) (lf 954863185621057590) (lf 1417357) (lf 1417357)) (node (lf 11745452199) (lf 8043618185729653817398) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1103489670912180246) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 747680006884605974) (lf 2023607) (lf 2023607))) (node (node (lf 10256777044238822162438) (lf 116554004594699) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 9150485882748046737466) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 1103492972131467326) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 12349374544) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1116987273641295912) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8634031099575349706824) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 891800691847462920) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490121) (lf 999907981276201030) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335443) (lf 109960223064075) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 9150422824656682041388) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 134700106678280) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 828755799320117260) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302663) (lf 900822184887795723) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 900819986804178998) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109332) (lf 1103500666699710496) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1007707) (lf 7010483408616565243930) (lf 1007707) (lf 1007707))) (node (node (lf 14564139169) (lf 119856096297046) (lf 14564139169) (lf 14564139169)) (node (lf 12953559227) (lf 8412724206189379584058) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708908190) (lf 134704670638160) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 828755801064947750) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 1026922976333217832) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 8486529204579442917448) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 855775192826560520) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408215) (lf 7969885260326791331908) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 9328836648) (lf 1105927) (lf 1105927)) (node (lf 1351139264859291660) (lf 9150485875051465343020) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 13557596300) (lf 134704670638088) (lf 13557596300) (lf 13557596300)) (node (lf 1007715) (lf 7010510426915794632724) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 1116994971229945914) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 1026920777310191670) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 134706147655790) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 7010510433512864399392) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 1117012562409111563) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691372719) (lf 954868679890862144) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 1044912086343319560) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 7969876236634862157862) (lf 3326257) (lf 3326257))) (node (node (lf 11476967587) (lf 1117002666804314152) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9150566961834990714964) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 891809487940616200) (lf 66527500738601) (lf 66527500738601)) (lf 3539297))) (node (node (node (lf 352267) (lf 94563771711499) (lf 352267) (lf 352267)) (node (lf 846773498580074636) (lf 8634058105779951190060) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 134699570298892) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 909808493958610964) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1053947874981527616) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 9150639002936354357302) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 134702523875376) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 972868789983707174) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 1117018061242564708) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 9150566950839874437184) (lf 175926222913568) (lf 175926222913568)) (node (lf 8634112179769926238370) (lf 101165136265224) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522875) (lf 8191246178216592326704) (lf 3522875) (lf 3522875))) (node (node (lf 125355869642884) (lf 1053962166686400552) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 1026943867054456918) (lf 1646665) (lf 1646665)) (node (lf 59930565173323) (lf 1044939574134423560) (lf 59930565173323) (lf 59930565173323)) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 1333122667527872550) (lf 8486322023603420708908) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 57730333745161) (lf 8634103170363527299168) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503516619794991923246) (lf 7305577262904345001996) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647179) (lf 1026920777309929483) (lf 647179) (lf 647179)) (node (lf 16040452263) (lf 8633913996089433210934) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 1103500666028621846) (lf 51133264076869) (lf 51133264076869)) (node (lf 206716307161192) (lf 7305703369191469744150) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282224791) (lf 1008922873824018516) (lf 12282224791) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 8412670162993851039802) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 134703328395332) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 130854233079918) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 954863182198259752) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1035937872303800392) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1044923081459761160) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 118759604551760) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 136348502523915) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 8265006130714777223212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772278987) (lf 134700912082952) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 882782498147827724) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 102263641784378) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 8486403093894271664182) (lf 12953460881) (lf 12953460881)) (node (lf 48934106587207) (lf 91270471966758) (lf 48934106587207) (lf 48934106587207)) (node (lf 893021) (lf 828755800259641370) (lf 893021) (lf 893021))) (node (node (lf 118759605141654) (lf 125351037157387) (lf 118759605141654) (lf 118759605141654)) (node (lf 1581245) (lf 8486529196882861523002) (lf 1581245) (lf 1581245)) (node (lf 53332689952801) (lf 1103503968992739416) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522857) (lf 855785095410728998) (lf 3522857) (lf 3522857))) (node (node (lf 12953329809) (lf 954868679756480552) (lf 12953329809) (lf 12953329809)) (node (lf 125907571876035) (lf 9150620998433449492552) (lf 125907571876035) (lf 125907571876035)) (node (lf 8781695141208057757862) (lf 91264834125832) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391835) (lf 8560262135479863541828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 125353386082344) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8486457131592242069548) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 134706147213320) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 7305703368091958116372) (lf 811059) (lf 811059))) (node (node (lf 96767761850508) (lf 954868683179196480) (lf 96767761850508) (lf 96767761850508)) (node (lf 20669939732) (lf 8265123229802647207990) (lf 20669939732) (lf 20669939732)) (node (lf 66526963769431) (lf 1103486373450989606) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 7305703374689027883040) (lf 3318163) (lf 3318163))) (node (node (lf 12684894363) (lf 1035951066443415563) (lf 12684894363) (lf 12684894363)) (node (lf 12953575583) (lf 8486457142587358347328) (lf 12953575583) (lf 12953575583)) (node (lf 6913024035) (lf 792714901499052040) (lf 6913024035) (lf 6913024035)) (node (lf 3473717) (lf 8560181054193896308774) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 1026937269984591912) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 9150593983432754987092) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257893) (lf 107764488110088) (lf 15638257893) (lf 15638257893)) (lf 3457381))) (node (node (node (lf 1400971) (lf 1035922481355735084) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 8634085127377715462188) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1103464382010146836) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007253) (lf 5903651740395191353366) (lf 2007253) (lf 2007253))) (node (node (lf 5704425477) (lf 954873081225707592) (lf 5704425477) (lf 5704425477)) (node (lf 7010591510958326464662) (lf 8265006138411358617658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1103503966308384816) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 101166479605802) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 1117019159478976523) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 9150593972437638709312) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603340847951945826) (lf 972859988789870600) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3408193) (lf 891817192172601406) (lf 3408193) (lf 3408193))) (node (node (lf 56628540153895) (lf 1053965465221333032) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 1035953265466703958) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 999906875724562440) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 7379535393577343860780) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595147973) (lf 9150639026026098540640) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958123) (lf 6272586616372495335436) (lf 1958123) (lf 1958123))) (node (node (lf 1187979) (lf 1053942377423388726) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 864791189785149494) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200349672429731908) (lf 1103475377529241626) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775456441) (lf 1071957876451164182) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376981) (lf 1035944471588290644) (lf 12416376981) (lf 12416376981)) (node (lf 105015911276715) (lf 1008908577555529786) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938767) (lf 134703462613062) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 108862657658950) (lf 3178785) (lf 3178785))) (node (node (lf 1297071879269629968) (lf 1026920777309929512) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13624729795) (lf 8412697192288196706376) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118569510) (lf 108862657576968) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342673) (lf 1071975470918910040) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 100059182333963) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 9150449846254446313516) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 134701985955848) (lf 129207314800843) (lf 129207314800843)) (node (lf 15973810352) (lf 1044912086343876620) (lf 15973810352) (lf 15973810352))) (node (node (lf 1140957193) (lf 1008908577555300363) (lf 1140957193) (lf 1140957193)) (node (lf 483379) (lf 8043735279319965663286) (lf 483379) (lf 483379)) (node (lf 52232641470487) (lf 12349374587) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577847519) (lf 1071957876719599642) (lf 16577847519) (lf 16577847519))) (node (node (lf 10404368998033136959498) (lf 126453166162006) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211759) (lf 9150620990736868098106) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600517664) (lf 90169348816904) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375405) (lf 101166210482214) (lf 3375405) (lf 3375405))) (node (node (lf 15100813457) (lf 1116998268757737512) (lf 15100813457) (lf 15100813457)) (node (lf 14295834821) (lf 1026937269984608340) (lf 14295834821) (lf 14295834821)) (node (lf 1908841) (lf 1071947978161569800) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 8560262136579375169606) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40134926016521) (lf 136348502523944) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511141) (lf 1008900880974135340) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 134701181403148) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 972878684514615316) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 981890277923356683) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 8412724203990356328502) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 134701315129382) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 891800692518862880) (lf 3547567) (lf 3547567))) (node (node (lf 12684894357) (lf 1117015862219309152) (lf 12684894357) (lf 12684894357)) (node (lf 12819325087) (lf 1008911876090413120) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 891794094777597960) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 891806190077001770) (lf 3408183) (lf 3408183))) (node (node (lf 8338730055520019054755) (lf 119852807929896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 8634112170965712289876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 118759604551688) (lf 15638257865) (lf 15638257865)) (lf 3408231))) (node (node (node (lf 1206973497100812292) (lf 1053936880133685292) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468971) (lf 9150611975841031946284) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 134700107169812) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 6125039690877872898070) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 981894675969933323) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 9150449853951027707962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 134703463465030) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 855780697230000176) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 837764092583575592) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 8634112159970596012096) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425541) (lf 891797393312530440) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 1117018059967332392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 1117021358502264918) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962027) (lf 972886377069330440) (lf 131407411962027) (lf 131407411962027)) (lf 3473779))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 7084369473998944649260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 8486529214475047567450) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207784521898) (lf 118753162035208) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11611021453) (lf 837769590141796363) (lf 11611021453) (lf 11611021453)) (node (lf 11879702695) (lf 7379535399074901999670) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1103473178237517846) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 1044925283570614294) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832446984211) (lf 1053952273028038728) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711688377) (lf 8412616119798322495546) (lf 16711688377) (lf 16711688377)) (node (lf 122060489244874) (lf 134705745166440) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277077) (lf 107764488896580) (lf 3277077) (lf 3277077))) (node (node (lf 12819112095) (lf 1008900880973791272) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 8265096218100487585864) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099004218327990436) (lf 792721498568917000) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260743) (lf 909835988728627270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 9060024331) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 8412553061706957799468) (lf 102815948431523) (lf 102815948431523)) (node (lf 127556839325892) (lf 16443015291) (lf 127556839325892) (lf 127556839325892)) (node (lf 1958095) (lf 972867688861466636) (lf 1958095) (lf 1958095))) (node (node (lf 1302667) (lf 864793392096739386) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681310224) (lf 8633941017687197483062) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 134701181567008) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521802424) (lf 972859988790345750) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416458901) (lf 1117009265149542484) (lf 12416458901) (lf 12416458901)) (node (lf 855787295844155546) (lf 8265123232001670463546) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321375) (lf 1103512763877933126) (lf 15101321375) (lf 15101321375)) (node (lf 3326241) (lf 127554355527760) (lf 3326241) (lf 3326241))) (node (node (lf 15100813471) (lf 954865381221548072) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 8486511190180933402696) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 765703198936973320) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490133) (lf 8560181067388035842110) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 116553870016523) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 8412616112101741101100) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13557596300) (lf 108859906113544) (lf 13557596300) (lf 13557596300)) (node (lf 974947) (lf 891802896105521172) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 1035930175722176523) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 134704671260760) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510730430) (lf 90170691551264) (lf 16510730430) (lf 16510730430))) (node (node (lf 14698111123) (lf 1035947767908483083) (lf 14698111123) (lf 14698111123)) (node (lf 106115691405487) (lf 8412616123096857378880) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958062240) (lf 891789696731021320) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178801) (lf 8560145025396877279270) (lf 3178801) (lf 3178801))) (node (node (lf 3422871587) (lf 1026930672914726952) (lf 3422871587) (lf 3422871587)) (node (lf 14295801989) (lf 8412697198885266473044) (lf 14295801989) (lf 14295801989)) (node (lf 66527500754985) (lf 972870983906312200) (lf 66527500754985) (lf 66527500754985)) (lf 3440993))) (node (node (node (lf 1138699) (lf 900814492534374444) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 8265123224305089069100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1103489670241091596) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 7969885233938512265236) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1035933476472012864) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 9150611981338590085174) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 1103512761730449446) (lf 14564368585) (lf 14564368585)) (node (lf 3260681) (lf 101166211170342) (lf 3260681) (lf 3260681))) (node (node (lf 103364831690892) (lf 1117018059967332359) (lf 103364831690892) (lf 103364831690892)) (node (lf 35738356162593) (lf 8265123235300205346880) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1044916484389896200) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 882802289357127728) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 1008926169741606952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 1035947767908483158) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016073) (lf 891817184522125320) (lf 16712016073) (lf 16712016073)) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3506553) (lf 286731) (lf 286731)) (node (lf 57727649128487) (lf 8043600165833586163756) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333810761) (lf 9150621008329054142554) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 1044953867785797640) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 100064618528822) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 8264979114614571089974) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1103490770423824406) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 8191102048734865047574) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965446) (lf 116557561380948) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957909034) (lf 954865381355978810) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321755) (lf 1103503967247908926) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 118759605174360) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 837769590141796392) (lf 14966579355) (lf 14966579355)) (node (lf 5570601027) (lf 9150539933640156676168) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 909815090625380360) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 1044943977549987910) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 9060401163) (lf 1597587) (lf 1597587)) (node (lf 129204361715875) (lf 7822284272944942678060) (lf 129204361715875) (lf 129204361715875)) (node (lf 12175256455500754599946) (lf 81372115009544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411994799) (lf 7453250294686092181516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433735) (lf 900822189384204346) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 8043681236124437119030) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 1103503965234642976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007675) (lf 6272640667264605274138) (lf 1007675) (lf 1007675))) (node (node (lf 101165808402580) (lf 123154362794070) (lf 101165808402580) (lf 101165808402580)) (node (lf 12685107373) (lf 8486511182484352008250) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 118755510911056) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8560054953404329705510) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 1035930175722176552) (lf 1319057) (lf 1319057)) (node (lf 46734143692805) (lf 8634103157169387765832) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407143297191) (lf 882796790993436680) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73735) (lf 119852807553035) (lf 73735) (lf 73735)) (node (lf 1351139265060642828) (lf 8043735273822407524396) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1605772) (lf 118755510910984) (lf 1605772) (lf 1605772)) (node (lf 1007699) (lf 7305658332095684329492) (lf 1007699) (lf 1007699))) (node (node (lf 10805715085) (lf 1116994970222805003) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 1035927976699150390) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603593) (lf 1103478676869480486) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 7305658338692754096160) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539877081226) (lf 1117012563684425818) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372703) (lf 8043735284817523802176) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 675621309442588680) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 891803991053746214) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 116554004594728) (lf 12013838499) (lf 12013838499)) (node (lf 47833655337027) (lf 8412724220483030745172) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139051561) (lf 96762392346632) (lf 57731139051561) (lf 57731139051561)) (lf 3375461))) (node (node (node (lf 614411) (lf 981879282806915083) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 9150566939844758159404) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1103503963892465676) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 972858889278717972) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7748434236364146507923) (lf 1053947873035026443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 7379562422871689527354) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 1103486374122078256) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 999890387747979302) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 1053968765702455398) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421881) (lf 8412724209487914467392) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 882787994900283400) (lf 1876069) (lf 1876069)) (node (lf 3326271) (lf 8560181059691454447664) (lf 3326271) (lf 3326271))) (node (node (lf 30239321546787) (lf 1117012562409111592) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453701) (lf 1035951066443415638) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 891820483057057800) (lf 61030076604459) (lf 61030076604459)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667058085896) (lf 8633895976193365557292) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 99135754527527676485877828) (lf 9150612004428334268512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1648378493627121710) (lf 666609716033650700) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 647199) (lf 1026920779927552054) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 9150422830154240180278) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076821) (lf 1103503964563554326) (lf 51133264076821) (lf 51133264076821)) (node (lf 206716307161176) (lf 855785094336987158) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615985488019) (lf 1008922874092453972) (lf 100615985488019) (lf 100615985488019)) (node (lf 105016045559979) (lf 8486457139288823463994) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 1103500669115629636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 891817190830424126) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 100061329932328) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1053952271081717832) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 91270471270408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 122058139484240) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 94567060045864) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 8412580083304722071596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698504387) (lf 16443015176) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 891789697402585100) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 102260353220619) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 8633977046484216512566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 134701584252970) (lf 52232775721031) (lf 52232775721031)) (node (lf 208915397443676) (lf 7453250302382673575962) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 118759605141652) (lf 125353654517846) (lf 118759605141652) (lf 118759605141652)) (node (lf 1548461) (lf 8634103149472806371386) (lf 1548461) (lf 1548461)) (node (lf 53332555800657) (lf 1103509466550960216) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179))) (node (node (lf 15100813457) (lf 105558888153128) (lf 15100813457) (lf 15100813457)) (node (lf 14295802051) (lf 9150639012831959007304) (lf 14295802051) (lf 14295802051)) (node (lf 9076843046387410583718) (lf 972868784883023880) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 972886377069412422) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 125353654517800) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 8634031084182186917932) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 1103464381473275916) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 792714903646765076) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 954868679756480523) (lf 1543675923) (lf 1543675923)) (node (lf 20669939732) (lf 8412697182392592056374) (lf 20669939732) (lf 20669939732)) (node (lf 66526426882121) (lf 1103490771497566246) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 891813892027105312) (lf 3326211) (lf 3326211))) (node (node (lf 10403094669) (lf 1053965467167572064) (lf 10403094669) (lf 10403094669)) (node (lf 105015911309471) (lf 8634031095177303195712) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181459523) (lf 101165002031112) (lf 7181459523) (lf 7181459523)) (node (lf 3506485) (lf 972868784883367974) (lf 3506485) (lf 3506485))) (node (node (lf 15235080355) (lf 1035944469373550632) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 8486529211176512684116) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835916005) (lf 108863999754248) (lf 136904835916005) (lf 136904835916005)) (lf 3506533))) (node (node (node (lf 1663115) (lf 1035922479140667403) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 9150593961442522431532) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252492816) (lf 1103469879568367636) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023543) (lf 6272586621870053474326) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678052057092) (lf 954873081494143048) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 8412580091001303466042) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 1103509463866605616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 855777398695116842) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 8486529200181396406336) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603338648727339076) (lf 1044917583901540360) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440961) (lf 972881985465417790) (lf 3440961) (lf 3440961))) (node (node (lf 30239724199971) (lf 1117015860944044072) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852103) (lf 1117018059967332438) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288167125515646877738) (lf 1044942872669356040) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 7822257251347178405932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906183) (lf 8634112179761805312100) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943823) (lf 7453178237092054122508) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187975) (lf 1053942377691824182) (lf 1187975) (lf 1187975)) (node (lf 26941055115281) (lf 8043645207327418089526) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544200349672429731860) (lf 134702523695130) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775325369) (lf 7305766419586253045782) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563860629) (lf 1035944469373550603) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276699) (lf 1026922976333447226) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 1103500669249847366) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 972886382169751622) (lf 3211553) (lf 3211553))) (node (node (lf 1297089471455674384) (lf 1035927976698888232) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14161600707) (lf 8486484168583169130568) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 11006509064) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375445) (lf 1044957171689521246) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 102263641554984) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 7822320301741961707564) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 16443179016) (lf 129207314768067) (lf 129207314768067)) (node (lf 1949872) (lf 8560262104693537964044) (lf 1949872) (lf 1949872))) (node (node (lf 2214731789) (lf 1008908580441292858) (lf 2214731789) (lf 2214731789)) (node (lf 417827) (lf 8265096208204882935862) (lf 417827) (lf 417827)) (node (lf 47834326425623) (lf 134702926430270) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847487) (lf 7969885237237047148570) (lf 16577847487) (lf 16577847487))) (node (node (lf 85232590957989897410068490) (lf 136348502523990) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 9150639005135377612858) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738332016672) (lf 747674506507681800) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391789) (lf 972878685722574886) (lf 3391789) (lf 3391789))) (node (node (lf 15101075617) (lf 954873077803057192) (lf 15101075617) (lf 15101075617)) (node (lf 15369576645) (lf 1035944469373567060) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755045) (lf 101166478606344) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 8560289158177139441734) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 136347495235595) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 1026915279752052780) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1103473177566429196) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7305793440084505690132) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1008911878707740736) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 8634085132875273601078) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769417) (lf 972868787232243750) (lf 66526963769417) (lf 66526963769417)) (node (lf 3383707) (lf 8191246169420499304480) (lf 3383707) (lf 3383707))) (node (node (lf 12684894349) (lf 1035953267681312868) (lf 12684894349) (lf 12684894349)) (node (lf 12819292335) (lf 1026926274868330560) (lf 12819292335) (lf 12819292335)) (node (lf 15369789635) (lf 909808493555515400) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 8560262121186212380714) (lf 3424567) (lf 3424567))) (node (node (lf 125905692565667) (lf 123151745466408) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 9150621005030519259220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 122058139484168) (lf 136904835915977) (lf 136904835915977)) (lf 3457383))) (node (node (node (lf 9887652990688889487364) (lf 1116987274648551468) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 8634112148975479734316) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1103500665894404116) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7010483406417541988374) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220741) (lf 1008916276754251848) (lf 1220741) (lf 1220741)) (node (lf 9076653868811560468630) (lf 7822320309438543102010) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 16443179088) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 891809494249029680) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 900814488306286632) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 9150620994035402981440) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909316706469) (lf 84667764260872) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 107764488208452) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952352403462) (lf 1053968763756265512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 8412724223781565628506) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 999907975236206600) (lf 131407411765419) (lf 131407411765419)) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 7379517379178834346028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745221) (lf 8634103167064992415834) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742821) (lf 122052099571720) (lf 7315742821) (lf 7315742821))) (node (node (lf 11610988677) (lf 864791193073483830) (lf 11610988677) (lf 11610988677)) (node (lf 12819243183) (lf 7822257256844736544822) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1103478675795738646) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 828753600967917590) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632915856606773254) (lf 1117002667811340360) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 8486403096093294919738) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244826) (lf 1103489673596534846) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162391) (lf 108864000524358) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 1026915279751708712) (lf 14966595743) (lf 14966595743)) (node (lf 869298094524989600) (lf 8412670170690432434248) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099005867796758692) (lf 101165807435784) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408201) (lf 108863999836230) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335435) (lf 100064618266635) (lf 1335435) (lf 1335435)) (node (lf 129204227498147) (lf 8486340038001930223660) (lf 129204227498147) (lf 129204227498147)) (node (lf 127557845983430) (lf 134704670924888) (lf 127557845983430) (lf 127557845983430)) (node (lf 1958063) (lf 828753600296828940) (lf 1958063) (lf 1958063))) (node (node (lf 1433739) (lf 864793387331960843) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 9150449851752004452406) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 134702523744288) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121530463204868280) (lf 1044917583902015510) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563942549) (lf 119855827861590) (lf 14563942549) (lf 14563942549)) (node (lf 846779546229620890) (lf 8412697184591615311930) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070927) (lf 134703731048522) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 1044957170347343966) (lf 3162407) (lf 3162407))) (node (node (lf 12953329823) (lf 102260353220648) (lf 12953329823) (lf 12953329823)) (node (lf 46734143692867) (lf 8634085142770878251080) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608413863) (lf 792724797103849480) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539285) (lf 1044939574134571070) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 9060401192) (lf 13221666949) (lf 13221666949)) (node (lf 1351139265060642858) (lf 8486403088396713525292) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 13557596300) (lf 134703730999304) (lf 13557596300) (lf 13557596300)) (node (lf 974931) (lf 90169886244884) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1053944576446644282) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 981884780365398070) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 134705073913950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16510599358) (lf 1044925284241702944) (lf 16510599358) (lf 16510599358))) (node (node (lf 14698373275) (lf 1053962166686400523) (lf 14698373275) (lf 14698373275)) (node (lf 106115691405471) (lf 8486403099391829803072) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101313184) (lf 76971182751752) (lf 15101313184) (lf 15101313184)) (node (lf 3244337) (lf 7305793449980110340134) (lf 3244337) (lf 3244337))) (node (node (lf 6644097059) (lf 1035937872303685672) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 8486484175180238897236) (lf 15369543813) (lf 15369543813)) (node (lf 57731273269289) (lf 101166881308680) (lf 57731273269289) (lf 57731273269289)) (lf 3490145))) (node (node (node (lf 106507) (lf 954857684640038923) (lf 106507) (lf 106507)) (node (lf 846773498580123788) (lf 8412697176895033917484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 1103490769752735756) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 8560181044298291658772) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1035933474257109003) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8634112154473037873206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 1103478677137915946) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 891803996690890790) (lf 3293449) (lf 3293449))) (node (node (lf 103364428988556) (lf 1117018060974129252) (lf 103364428988556) (lf 103364428988556)) (node (lf 175926223028272) (lf 8412697187890150195264) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 1071938082556772360) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 891809488611885104) (lf 3473723) (lf 3473723))) (node (node (lf 125355399856260) (lf 1026940568519524392) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177416278150) (lf 1053962166686400598) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1117020816129425608) (lf 104458973855752) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 8264961094718503436332) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 9150639022727563657306) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833871) (lf 1071975465952673800) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 981884783385329718) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 8412553067204515938358) (lf 16040452267) (lf 16040452267)) (node (lf 981901281160872082) (lf 1103492969447112726) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 8560036930209727168534) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 981901276059746388) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909018) (lf 8043735281518988918842) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869909) (lf 1103509464806129726) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 122058140057694) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 864791188308672552) (lf 12819095703) (lf 12819095703)) (node (lf 6644342851) (lf 1008916274136924232) (lf 6644342851) (lf 6644342851)) (node (lf 57731273252903) (lf 87966299193352) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 1071965575314260038) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 123154362793995) (lf 1597603) (lf 1597603)) (node (lf 129205167055019) (lf 864785692227010604) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328513094792527882) (lf 134700240912392) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 7305703363693911605260) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695879) (lf 954865384644313146) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 8265042165009354391606) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 1103509462792863776) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007725) (lf 828753601236353050) (lf 1007725) (lf 1007725))) (node (node (lf 118757994446996) (lf 123154631229526) (lf 118757994446996) (lf 118757994446996)) (node (lf 1548475) (lf 8634085135074296856634) (lf 1548475) (lf 1548475)) (node (lf 53332690018385) (lf 134705073340496) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408169) (lf 828759099599880230) (lf 3408169) (lf 3408169))) (node (node (lf 1581217) (lf 1116994970222805032) (lf 1581217) (lf 1581217)) (node (lf 11953868501719538221060) (lf 9150611991234194735176) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266394310) (lf 891803990382395400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490135) (lf 972885277557784644) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 123154362794024) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 8265096202707324796972) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 134705073340424) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 747678907372978196) (lf 1007667) (lf 1007667))) (node (node (lf 11879456909) (lf 1116994971498381370) (lf 11879456909) (lf 11879456909)) (node (lf 837769598262853778) (lf 1053942375477067830) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882133) (lf 134702523793446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 747685504442744864) (lf 3227907) (lf 3227907))) (node (node (lf 10805797013) (lf 1026943869403299936) (lf 10805797013) (lf 10805797013)) (node (lf 12953575607) (lf 8265096213702441074752) (lf 12953575607) (lf 12953575607)) (node (lf 7181475939) (lf 720657306387382280) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 7969885243834116915238) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 981901273039798312) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 8486511196778003169364) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 972874282441244680) (lf 66527500509225) (lf 66527500509225)) (lf 3391845))) (node (node (node (lf 1155211) (lf 1008900883591462956) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 8412724198492798189612) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 1103509461450686476) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 1044916484390387732) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 1116998269764829248) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 7822284280641524072506) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1103490772168654896) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 1044926384021766182) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 1053968763756265483) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421873) (lf 8486511185782886891584) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930430971973) (lf 891795194289242120) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 972874282441506864) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 1026943867054456872) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 1053965465221333078) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 107757508788232) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 1333122667527872520) (lf 9150404810258172526636) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 99135754527523827993837576) (lf 8634112177562782056544) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1648378493358686254) (lf 7305586270103599759372) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 7379562420672666271798) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1103509462121775126) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307046488) (lf 891813891356016662) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 819742003734659206) (lf 1026937272333533268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559963) (lf 8634031091878768312378) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034767) (lf 1103509465208782916) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 1044939578161299518) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293663) (lf 981884780365135912) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161584323) (lf 1117002666804428872) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 96768029491208) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260753) (lf 127555697705040) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630585349) (lf 94567328481320) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 8486367059599694495788) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772246211) (lf 134701314785288) (lf 15772246211) (lf 15772246211)) (node (lf 16040927409) (lf 7969885229540465754124) (lf 16040927409) (lf 16040927409))) (node (node (lf 7600842271574581133446) (lf 981886979388424203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 9150485880549023481910) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 134701986906160) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007229) (lf 765696604417376282) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 126452897726550) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9150611983537613340730) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 666609712007053320) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331))) (node (node (lf 15101075617) (lf 1026926274868150312) (lf 15101075617) (lf 15101075617)) (node (lf 15369543875) (lf 981901273039814740) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266164902) (lf 999890383049900040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 1044943972181082182) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 126452897726504) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1103466580496564236) (lf 7449747535) (lf 7449747535)) (node (lf 13651140118577370775602) (lf 891813891221798932) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1812111379) (lf 954868683447631936) (lf 1812111379) (lf 1812111379)) (node (lf 2523156) (lf 8634058111277509328950) (lf 2523156) (lf 2523156)) (node (lf 53332287332425) (lf 891803993939427366) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 7305793446681575456800) (lf 3449251) (lf 3449251))) (node (node (lf 12684845197) (lf 1117015861950873696) (lf 12684845197) (lf 12684845197)) (node (lf 12819325111) (lf 9150539929242110165056) (lf 12819325111) (lf 12819325111)) (node (lf 7181459491) (lf 855765297221763080) (lf 7181459491) (lf 7181459491)) (node (lf 3522869) (lf 1044926379995037734) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 1053958868151468072) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 8634103163766457532500) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659657) (lf 111063023042568) (lf 128108608659657) (lf 128108608659657)) (lf 3539301))) (node (node (node (lf 1155085) (lf 1035922481624170540) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 8486529189186280128556) (lf 3154468903) (lf 3154468903)) (node (lf 1513262256791076880) (lf 134701181468692) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147495) (lf 7010456384819777716246) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220755) (lf 109960223178824) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925142) (lf 8486367067296275890234) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 134702926594110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 972870989006962730) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 1117021358502264843) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 8634103152771341254720) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603340847750594628) (lf 765696601867108360) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3506497) (lf 1044939579503476798) (lf 3506497) (lf 3506497))) (node (node (lf 56628540137507) (lf 1035953265466703912) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874311) (lf 1053968763756265558) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176132714901618730) (lf 909835981346619400) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 96218878664867) (lf 837764094462738476) (lf 96218878664867) (lf 96218878664867)) (node (lf 128107668906181) (lf 9150621013826612281444) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 7305631306099873546252) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 8265006136212335362102) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544182333624451366932) (lf 134700509823002) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136904835801273) (lf 882787995705966614) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458903) (lf 1053958868151468043) (lf 12416458903) (lf 12416458903)) (node (lf 105015911211163) (lf 1035930175722405946) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 972886379418288198) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 999907979934023750) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516225552) (lf 1053942375476805672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235342531) (lf 8634058121173113978952) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 118758262374408) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 1071984267011932264) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 105562176487464) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 900814489246040108) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 134702925594632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15973810352) (lf 7305586274501646270484) (lf 15973810352) (lf 15973810352))) (node (node (lf 5435957261) (lf 1026922978682372154) (lf 5435957261) (lf 5435957261)) (node (lf 417811) (lf 8412670160794827784246) (lf 417811) (lf 417811)) (node (lf 52232641372183) (lf 134703329083460) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577716415) (lf 747687708834709536) (lf 16577716415) (lf 16577716415))) (node (node (lf 12550660251) (lf 136347495612427) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148527) (lf 7822320312737077985344) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944727638820388896) (lf 792710503452475400) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440941) (lf 999900283486847014) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454609) (lf 109956934729768) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 1053958868151484500) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 882798990016725000) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342687) (lf 999917870841004112) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205138888510980100) (lf 837764092583575563) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 1035922479141011500) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 1103475376589717516) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 882786896194338836) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 9150593966940080570422) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493385) (lf 1103503965637296166) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 8560181050895361425440) (lf 3178761) (lf 3178761))) (node (node (lf 12684796045) (lf 1035953265466703883) (lf 12684796045) (lf 12684796045)) (node (lf 12819292319) (lf 1035933474257289280) (lf 12819292319) (lf 12819292319)) (node (lf 15369789603) (lf 81369229328392) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 972878686393663536) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565637) (lf 126450683002920) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 9150639019429028773972) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016101) (lf 127555697704968) (lf 16712016101) (lf 16712016101)) (lf 3309929))) (node (node (node (lf 9731940485) (lf 1116987273641295883) (lf 9731940485) (lf 9731940485)) (node (lf 7449468967) (lf 9150620983040286703660) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1103503964429336596) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7305631311597431685142) (lf 7986798647) (lf 7986798647))) (node (node (lf 1745045) (lf 1026930675263766600) (lf 1745045) (lf 1745045)) (node (lf 12953526455) (lf 900822185827434554) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 134704671424600) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 96768029753392) (lf 3178773) (lf 3178773))) (node (node (lf 6375858207) (lf 954857684640038952) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118384) (lf 9150639008433912496192) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474179749) (lf 972862187813158920) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 972885284000301124) (lf 3227973) (lf 3227973))) (node (node (lf 127005875298467) (lf 1117019159478976552) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 8486511200076538052698) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139978) (lf 1044943972181000200) (lf 130857656139978) (lf 130857656139978)) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p31802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80a103c057040d08ee039823a846701cc119423580e608d211bc073046d3f6e0398fda847301cc11c46a18cde1a82255c67309550f8e02c83e2822f015408b45878ce2161a2c2c6710b0912c633984b0895b19cc25644a98ce612a2257c673095d1a8e33786a28d4b19bc35243e580b20f921f3c05907cd40fe342903e9ffb0e6c7fe420980ae0822882c23d03c1430603480d7027142e62b38030a1231d4c3a0c7f30e811cd606190908e170cc413146f582ee1bd485c819a8deb05dc02882e12181146e3c8847681331cdc39a880110261c2c37a809902110fa602c83e88133146c04c51038c361b22389c8110e2541d683a81fca203035408350ff8a6e11ca0c1c183016d43f608880ec9fbb01cc7ee508f89d6152203ed08f00f91c163f68704a1f702dc06780d102d143e63c086dea1ef40442dc50f580de43ce03a8448a1e31e4423c478f90261e3a877c073050602da876c2b1016d43ae02690ea8df3026437c8108a1d7017c00483d8887f01d421f50e980ae0a1405b50e7880a11ca86ec04d21b9001e1708006a1cb0fe423a50e3806601f2870c2fd023e0bd286fc2850c791bce02683f907b51b2e04c86cb0de54376004805e8dfb1bf404c50db809a04227f7c5331fdd43663718794a1af1bcc04c47f790321fdc32b508b84e20a9283fc2af07051d1e37187468e5b03041058271000d1c3e02680370816017a0fcc365054900462998478800f013438787bd0e5a07e4008800720fd1c3e02686e70e1e422a86ac7490e2d421600a8099210a1b323bfc8010efd434e0f181e70396099a847d08f013143460208257219f072c0f050878dea0262185c30b0132421c09c4fef813211e47f786f2a19b0a2431c50cba1620daa864c0cf0569431e84d819aa18b013405d807900be430e37186eea183036408350bf8a1a120428a84f6a17b0a6c1b5476390321d8a85dc04d018205bc0cd810721731d2438f50b78992151285ac79b0ede1bc2859c0cf04ba0ad2858c8070ee942be34990ad8d6a201440c8816a1571d4c398c7f30e611b6636c87a4a153406c29d47b390321eca403c809100d1bee37d80988f3f20643cf476185760b4a36ec3670dba1d82853c2bb05a142962de8fd88e031c0440986e0a1470aec18787611046200c34950a188fe3f7a84cc2bb2131427e10e8099210a1cd284ec1c30b2607f2395c8010e55426e38f86e390021b8a848c05104164242087c04f01321be4087509985a24124187509790461d8284ac2d12127417c3495091806a0172376c8130dd91d163a282a09fbf195c35a8fdf0fe941de32b90770f99423e37988110dd51bde37b80988f0720043c1508d81b21b42845c05d000a041a839c6f901311b4636880988e93200438546f98e16200437b46d18da21be2369c6d30e911c1e40887068e33017404c90730dbd1c363f687188da31b443868106a11305d4083472790221c9a38ac8130e291e064088780a10f1c54842c8130de9420e38d819ca103027c15a507f820e017483ec70710221b7a83dc71d20f3204c380507790461fd20f5c07303d53fee03a8ffa8fc720643f150758e5a026436986fa83d70a3411b41e383c600740f5474581321d14839c8110de541c602c839307c941be00f802f03c1205640a86b4829b01c40a6506d88d2150a835c6210d891d7e33983bb09511b6e36d875ea09341243b041d383a6075433650278666409a834c68309ce419e33783050d491b6636c880ca0cb0ccc831c6730d714186041844ca08341043b0505f900a1d3e40c874e8daf201c36b877506cd417631e905b852e0d9a365c6cb0f2211d282cc67d07a6131282bc68720ab19bc18186a4a07f19bc81f47719ffe00c236ec6dd0ee1414e3b8875990461d62828c32f0d71413e277903aa09b0cbc825c66f0d711d463a883690dae1dd2824c8230e99411e16990018d6a40043a85045857207cc17247f98ff2195a3d0c8090f41410e34186c48f63208c3d850419046200a81fc5d90d4140f606882b4a07719bc2f286a0a07306dc2a45037898a40d63ce87a990461ea2819c323064a0b2c11a503190121d42817c383205b0acc15580b6a057020c0da8164a05307641478234a04f06cc0418164a04b196c7f25023851a08ca810c28b0469407e1e18442a03b10e4221501b900e20243e245818ce2160280cc4cd202f11f424d501583960954119501386920c8a808c07508c60e6c21f43fb87f638141fb8dfa87f7401c70483fb1bf1403e1968326a01b027c051852aa01711a40c8852aa0130cc435c5007881a0fd46ff43e180b20f82000c009000a000422983f509720f640848785200b1fb4386459f8b3e169433650038d6a1f44800c80910353ffe0e681cf0cd93ff602c846307c13fee232843e9ff318e432082891fef11b405b4ff5830e14aa7f9c45108ed1a9e33786a69fe319bc34186a49fdf20443c84fed8d6a0d9c40b88190ee53fae32e8fe9866a1ae27f3c65d1fcb0ccc35c4fe389ea3f8635a87b11fbf208c40a4fdd851e08da7edc1d104653f6634985731faf20143e7c8190f9d3f5628684f69fa7173c26e86969fa319ec34a4fcf890e12240184fcd8d2a19241684fcb8d5a0b0419c830c8413074414582089f9314343558515090213d27e3cfc7155613745644fc789a613545574fc583e6084a7e1c3d30829) (ReplayFast.packedGroup 6 0x3fc25546bd8d0625cc3b18773202a25bc354868b113201a419b86bd103a16ec35c863b06660a5c1b388e6a02b1a0c4b9868b0cea198427c89531942186c88186b90c020cdc199832f051a46341b08765034a201c85b8694994301a403685130a42251449c848109f9326e267917e98af1f9c3ff44f998ae13e4462832f0d72196c338895f0c0e182c4b788750c3631a6114860089f3315c359917700d201b4033806b1936257c303860b12de21d430d833501161b0c36286b918d2144c19b8439062225143b487b909f1326e64d891d18ae1acc034806d00d619c435c833510ea0aec304831312de1da42ad861b0f7217fc0fd84391289326e62b91770ce61ae419a832f10ea182c304895f12de0f0c2ad861b0b0a1b14300828d2029315e034806700d6315c288891d0ce61ae419a832f10ea231415d8313232e1d9a62bc83100d2019c0359119128a464c462832f0d721974339866f0cbe24744b984d9028e315c2838c9b0646327465085290a4e0a348b8919b8252058a8ccc6b50c861a528cbc741049546562ad8582a3271ab4034806b102a0aec84b8312a32342b434851198d5645dc034806d1fc207ec27c891d0a2619cc36386b9066e44648c6518f84520c828c6c06900d60cbc18888c4a3170d248c35189855e18f28c3c61b0d89461615d8312a307138c81d5181839608d28b9c06d00d645ca8bfd0ad0d2945f60ca8382a2f71afc191517792721a0c4b984d30d16226432c806b22ee239c7e888050ec63f2c82888c4a2ef24e4341897309a61a2c33a865922ed45d685f91750f6945de44c9177118a45e619586b8a2ef01a403582c106261d948bac8070d2917ce036806b0c1a186c2f951738a9e17d22f9c5f312dd07ee23f84fa801b1bdc00681faa2e301bc06680b6a2df006c0f0516da04e0ccc05b806f02c945ae1c9841907c11fd62cb87dd0fe945a621f83950899459e02281e6a2cb00e402780bd00f2202438386eaa2c719c40f35139806e030c108840b00c143e62b085fe87b700dc1f983db217343e402f482180f244e40ce472982f60b8408345ab90421ca22d4c56921710386279852a81bf00b406f80e107d216a42d5866ca28f00cc8a3439f8d161b0a1cec39f073a19b2185c06b04f20c2a1bdc37b0d71458631286c29f230a1c068837505693e1622b84531f223e142d0841b07c5457e22a878ca2bb0ddc35c515b806610148a45159881e017c8abc6e90f3611e28aac03300f5414e8298366a2a718bc36150838e0e420a8a8c55b0b01453e30d8602a29b14343fe514b85120ad20c1c05503054526411805ea28f1bac03d514583260d828a1c25f0d710d1e1a380b69fef064c7fb514187120f6289fc61d016d44f619a826881b7036c08b513b833a01ec89cc6ed0e3944de1cb83c8a26b11a41f44ff7852a3fda899c46907cd44c62ad8604a25f1c0c377512da0f203d2895d09b033944a6377807aa24f0aec1865125a14e4124186512385b20d82890c02f03cd447e168874f0ee60d9a88ec5370339446e2d083e884c3098435c5119a12e205288bc39307c1445616c8306a227042438386fea223125c07a510f8212435409d510d8f7a185286bd0d706c1442e1c983e8a213008c0f051019ffe07a2873c6e300c14396235839307c5438e061840f200d436e36a874ca1af0a5436141cf83c2073c30250c58726106c1e450a38afe0f2284ec4c521331ebc3fd439987260f221cbc399072e19b20bcc1790f19401e22b84749fab1d643a648238dc22086376807a903f057435c42f385e6199417d409982fa026203ec06700f9207633d90a29033032c8724817818a439a008c455002107e613981f89027014c84e481180ce43121fdc5bb07f520260b79100900305bc86d472d82de1cb2379c4530de51fe603390e28fe71ab484c47f1881e401a030c04d00c10176026805c80bf013402f4063809a018a2fbc6a90bed17ce35485f28beb1aa42fa45f18d5217c22f7c6a90bdd13f635584fc89f31aac27c44f58d5613d209cc06902710876035821c827701a409d413d80d204f21edc05307b501e60338078885f01b421743d980a60f621eec05307b907f602881fc83f701440fd4109809e0422085c04f02150436027810c820f013c083442d80da10b203dc06700f50c36356830c89f71aac27d44f78d5613da3f7c6ab1fa90c4e356831286231ab4188430f8d5a0c3a3f6c8090ff11eb640487ac8ebb20243ae47d190121f423e4c819102d1cf640c873c8d9f2004367470390021c0a3c6c81121ad1dee408878c8ef31dec3bc476b8ef61daa3abc77b0ead1d0e3bd87428e671dec39947c78f921f1a3dcc7c90f711ebe3e487ae8f4b1f243d2478b8f921e2a3f3c7f30fcd1f763f987dc8f131fcc3c447d38fe61f4a36ac8230da91f8641187e08fb3208c3ec476f8ede1fc23dfc76f0f7d1e6e3b7879a8f7b1ef43f747df8f7a1f7a390c7ed0e411b3640986cc8efb204c3be46b590421ad240dc81f0d69205e40b86b48fff207435a47fd90361ad232bc7ff0cad1fee3fe86568feb1fec32b46d58fea195a00ac6d500291b3e36780148d9b1b3400a5107851a186c1a4823aa11303640279088a18305b486050bf8d5642fa814c073205140860399020a04701cc811501580e640522c1c6710b05080602b8200840b015c102420380ae)) (q (ReplayFast.packedGroup 6 0x3d4c72885390332065c06a83d10f8a1be43ae833b05c94aee95e88fd11e6144495d8538a57b016402b85c707a63d4a95dc47d0f861f143a787ad20b24ae644492b385720b423e0cf05256e4acc0f98889112222343e0888aa56f016402b92b58c4216da959c9511236225c28882b90a721f0c958c74f05a14abe02c805712e53c1602c8057109e211c42088430a2211f429c87c30f8a1e7c3d6901920b20eac42b885312e715642da42fba55e1a0c35185d90bbe4ac49568025002e0f247c182fb1206246c4ae83ab1e090bee0128017079207cc4b982fa9f07016478349738b263e0a17dc05700aa25cc17d88889f07016402b80551f060f4c36082fb11194ac601280170792016442388411086215c42983d307563dea4b9c05700aa23dc47988fd120623fc33e847d0a2207cc2a6888906ae0be445482b70d5a1fdc4b952af80ae3cea956c0170046079a84cc67d213241623e0c51108fa416429c87a90f814aae2ef81e6a553015c02a834f05e543ae372878507f243aa953c6670cd6076a952c32d06454a8e1c483ef07b14a8623990e7a1ce1e5294fc46b07c54a7634586c4a53714040a6529983a6080294bc3a30cd94a5604e809b072a011c01841fd84ee07f2887c0e7022d1bee0ba80d9221d184e37d8612a5270cd40b2929182d203740a6528fa2d21122946c7e10e99472e19591caa51701540de812ea513015c1018027016d4a1e40287cf0ae14a1631092838d121b0a940c6770d2149fe1d5922f8a9e15c2323c6470c9248ba93ec68b069e1b1a93dc6490d2549e621c844a8baf15642eb5277866a0f06045826687670ecc1e08030a4eb182c14d824c9f073e0c6f083f31f1d49ce3eb8733042549c60f98f40a4df1ff481882d08baf175c2c0526d8cfe15447ef526b866e41ae344906aa4d30ccc82552678d0a1a8a8edd1db0a7549967f090bea4c713b435252618ff6497e3d2849aa4bb14ac881525b8a561b2292cc6190c75495e30683370d894956402874f0ec1494e16992518eae203c34a524f8c1a1b12926c06f003201cc01381e704d1492e2b992498fa61d4a923c2b905a548d6037807101fe059a3dec33300de01c491a46fb8f7a1bea922d031214d490e14b863ca483188431d5001a002429a91fc6710d7148f6402923b8e9e429a91cc54f0ae548de03a80710a42142291ac1b702c948ce23f849ca46301d4038922aa45f1274169922d8eae1e9a915c4850a1548a6199806f00e206bc0b252278032009c0f05225866201bc00c8073004e40248b18268a4471f9c3b3522184d2487e00c802703cd315e62b85f0a43b01d4039914ea4171ab490542e78cf60b9a90dc7630eb50b9e17386950db71b6c40750c38066017c86187f8a43306bc1c0521780de01c40d88164a35f46bc24d52158c3618f2909c28b03a2080a387c70f20fa041a908c285240d483e3228651098948363a782d6a417182410d8815212e0c32904c1d703b219b2903c1c904054816068837d0569480e06c86f888b701b422d878ca40308447a051ff8186031477f51fd81a247ee0c280b6a3f303448fbc187016d47d623583e6a3e70a0c12791f1839608ca8f7c18523c547b60c2828706ea0d82087c0d902ea013c84386f7021e1b3439583d503f93f363b987750e9e201c7e651eb8a9e15da8f4d1d9016e01c419351e7a15a3f4285cd0b907b147960ba80d90271478e1438360a3c30a1c15a51dfa1b211d28eec23f0e6a430c03c51db8f8e206a888c03d22214766039828d016d1c06204849700be1c0407a51d78d9a1b8237cc04f0df143560ba813921aa04228eac57f03cd474e15683310313021413340e38312038c08b51bb88c646ea839c16f20e604328e8c18b063e0a341b051cf863e408a8e6d0310ee9472e1a182c5064147260458168a38f1f4c8e2c54d0ae5470e23e84cb09391f663ec87cca383153436a51bf8d0e177c35151bd890a1d7a8ddc39b07c546e63e887e4a36f19bc7f451b58d4219842c151b38f4e46c615c875705a146be3d2881aa35b143429d51ab890a12aa8b9c60722e546a624284aea34f17842c051a58116051c0b351a3890a0f0c25751a181a2150c0c38ff8a33f1ffc3f385f4a33b1f8439d5197878616128c6c55b0bfd43b60db8380994310e428249738f8614e24b7c1470a0d257e1df858092a7157c0184939901a1a5248ec3bd08992316402869489f313e41694875820612ba2f9c55f0aba00c227cc6490d290c4626c849b074a1132124c5f309f2254c46289390a46149418887b70e8220c4032806700d618e431e8297123a25141248874928b0aa4876491d9062019418887b5100e24744b985df2086257c143860b016e0ac443a491d8b7619e434948c5918a17ce30d85f312dd231618887bb0ed61b0c3648659066e463435c45f386221edc3f387bb0ed601a4036806b0c1a17cc2fb86090c0e194c43a895f062619c446288e7865a1ae2188c4f912a6328418886630d86189431386c7106201942a386bd830a06ec05b431189f2254c650883100ca01a403688e7123a07ec4a2831123261b220fdc50f03f50c4619b84f912a63284418806500d201ac2838147118a464c36186590d7a0c428c9c6270c4a45de80a8546a233189c05b50b78cf21a54858d0b106d140560da81a5016d239e27c8953194222662708542903b) (ReplayFast.packedGroup 6 0x12142578dd70f83140c220816088df1014208840f07d602bc0558059004a005c3e08fbb1f5614ac8d5846f0791120e0fb84050822103c3fd83eb00b2009400b81291f763eac24180ff0791383e21c85fe8dfb097c15a461785c209f4839448380b211be2bf8f1c83ef04140fb82df89ba134449e41f78ff601646fe8e0f00ae36bc62280551ade11bc23883eb020a02bc055804b1bf604a40958d5b1b1603540b7920309e214ac2798485095e475c36886f7210e1bf416f82e10f1e1dbc6f286c11c02185430b855103ee426424186cf085a00e46fb84411a89475e02b805923ae36ba901c05900aa35bc0b780d500ae36bc37c91d784fe09f470091c78d823792707c059188601b40348df71af6140c707512f8116113281ac4850a5538461f58831820a13c23fdc3f907ee11bc23887fb1c22377c1fb805707f236e46ba83f51c1a04a40958d651b2603540b78897106237ac36086389063012c170827d0da20bec1e98830912f1a2495b47fb87da0fe41fa8105015e02ac3fd8df11ba637cc44b852b090a04a4257489787da0fe41fa8df107d613c23fdc3eb020a1fec27888969e0b05d49014e0f81560084828814c9baf142c0ab8448912f009400b83eb0ff60f242bf83f907ea367a434c0571b6a01546b9868b0d761a2435f8e0f112e37a23fdc6730d72419419a87fa90574ac440247fb87d60414056809d056a18f431083c30bcd1e7692a86968eef182c2bc469980f644bc07a43d180ce01b46a084411bad0bee41686f8820b0bec1e892df0d3e041427383eb00b2009400b869925c6375234cc3eb004a005c1fc83ed25a1128e7de8dd487ab11f47829058820b0f44251886925be179447b868109ce23cc23e84c911fa1a7c8e3882b05f6016402b80550096009400b88410bb2177c3ce88ff079207cc2a68f371b523a1c6688f3507aa031408287fb006e0b0c8eb805e89474b7c2f2805507a24b7c34f869900ae0be415b82f3066e128c26488d111fa139c47988f7238e1d543bb805505a640d41b452e980b237541fb8ddea5cf01646b283f71ab54b96288853a9aeb016402a8d7507ee35ba6c9c0591b260fdc6c552df89464b7a95ec84f12a24b3c95e52df8cde1ae4056809d066a0ad432052bf8572182493751c78a2201543d287c7238614ec81ac0ef032a04b278cc52b10e70cbc95f44a3860a0f4427384a3259921a627788888f3b13bc48144a38bbe128a3bec03700be0ec43be86e0894717641e892df01de13bc81a84c9094623fc4ae893125ca245a251d2df07a2049c07784ef206a16ec26484a311e623dc481851125ce11f424e88650f46182c8e344a3a5be0f4409380ef05f613bc81a8025002e0f242dd80590046128c48d890907a64b9c0f28f19080a366a251c3d1099214441d584a30f461e743e987a925ce21cc2a685710c1621a44b6c47d20b121ce49b88730c1625b2973c331055e0e1a4b6c3d1099211f482c83ab05f602bc055857124fe483c4b683f9203a14ac6f9503587a2132447e8913129e0eac2ec892d12a211f482c9035093d4b96288847d20b240d48e152e387f210142ef83c91ef54b7e02a81af02594b469638dd29ab301646ac83f9080a39726acc0591ab60fb46ac4fbd87f210147bd489785c2225a708c0591c223ef42088dfca59b1a0c3514e1187f20fdc70847c180b2382c1fc8fb887a30f4417d80591fe21a0c18186a10f82211c2ef92cd25be4b446fd52cd802e008c0f380591e3a0fe496647c180b2005c01187c125c60fe42ef81e71e394b8e00b80230bbe079c6cf47c18bbe015c00b802303ce1f0477552cd80b24b321e8c05907a2213c42384d1259b4b1442045dd8bba109a88fc3051fe10f4682b8059258a0f4273dc2b9223d0f4673d82fb00b2005c01192cd03ce0f4496cc3f5081e366a966c0590bbe1fc444481f312061a149574e7ba5c639ea963c5df07910f6e1c483da9cf7016473d92c58bca109a746c05900ae3b9a73dc2fb1d1602bc055805900ae23f447985371cf63cdc7a892c51d9939ee05780ab00ae015447b84b91d0e3a3473d92c58a5604948d54e8b80b2015c1fa840f1b5d0bee17d92c70d060c0c96c92cd25861a0c81d805900ae01546d98e8b258a3d32774c0571dd14b8697092e4a5c74b7c97192e591fa133449652e3a5be4b8626584d711ed4b7e341903aa5bb436c16852cd8d06213c96692d389a2211a961c7c1207e4b4c26892c28f8340fc81d87c0a5b30bec96c52dba4920b4296cc01700461a0c35085df03ce3c8a707c0591c1e164c6fd52d78e8e0a8296ac33705f94b4e44881f312a14b4681f884107a6215a1e8c889207e0f421d7c77d075d4b3e448895103e6213a966d03b10814b2e1818847111a082c17092c985be447a963c2fb1fe14b161fe84b911ed4b0e49b888d03e6211a960c335011609aa8e4c33523914afe0a38162a5770cdc82152b58a561b1a7cac05700aa0d5c16282fc9e0b40d424d4ed19dd2083c6ce4e8f80ae3b92728c20b1df11f0644483d183e6240a17dc4c909de139c1e882fb1f290f4627384ef0d06132402c80570d3e0c14181812902563c143e092b500ae0f444818951123624dc44b851108fa1a0429c87c30f8a1e7c3d6849b098a0fc41f98db887a3016402b8055257623dc496882d1212223446c85c70a2219fc15c8ed11d1e))) (q (q (ReplayFast.packedGroup 6 0x3e4a7b5cf89081e3e1a30bc059082a0fec30b83f51c1136f61f580590d720f446de8d9107f20fcc1fe8fae9b23346c2028d10882b0ff420a4d7380aa36447028d730a663d4625f892c8c2f01641fd8e0c882b0fe41ff8fc085bf3dac7be83fd07f2185c20a82df1ea23e4a7cad2490af134561e88d149efb185c20a82df1ed601647be840f1ea23e1a7bec0591ea23e22746c20b1d193dae16f84150c2e3b647a8c1250a913b6602c8dd51bb60fd46ec4dbd80b2312c62183ef188121a634186a087a3009400b86730ce20f2216fc8690c2e0b7c0948ddc85bf185c20a88691db20b7c056809d00ae15047a881291b5230f46c386b907a209dc13e82711b7a37446e3825106de0ad21e8c3ed1ba60f4406480551ad605bc229804b0a371e3428d4f518c2e21a47a84f4f828e0b141914ed990d23d3c30b4e8b8d163e526b1c50f246521a630b8d63080a0e944344d63882a185c1f58059025213846b18df31f0e38461ff8f971bae3c2a6f9c3eb00b20fe47454d639f7a3df23c4d2510ec11c1676b83f91db1105616f84150e0a41d44a847058f12041430b83eb0e0a185c20a87891ac637cc705cdd307da37626f9c7890252185a6b1c10507d601646b181290e0a3daa6b1c3eb004a005c6b184a70ba60f226b1c3f910d301640948f1e8f13105416f861710d20fe41fe8e1120ea25443c4889690d30b7c082895710d2225c4a885c31ac63832434d035082a0b7c082895700aa16ec6b18e0b1ae637cc83a8951125a130c4348691214716ec02c8057100a1f3c2db86210b7141d61e9892ca06b105416f810512ae244c26d903520ea37c41f68e04a0eb0b7c08289571226136c81a80551ae6105402c83a507f61a5c402879f093e12f4496503585be04144ab891309b610541f583f907fe38447e08fbb9bae3c8a708c3f31ac30fe47d7441585be04144ab8059082a358448984db1c223ee66fd8f839f5610147da4d619f06185c6b0841500b204a47de8f1e9f07185c6b08f4f80b204a46ea4d61882a02bc05580591ac63ee481a84a8882b0b7c08289570c2e016401184151ac2129c1e1894f0b92358c7dd8d531bf53586082895700b2008c48984db1ac20fac02c81291baa3a2e2088f8d1bae3e0a20ac2df020a255c30b83eb082a244c26d84f1020a255c02c878912363eea3c4c0232405105616f810512ae0e941e1894f0b92358c20a87870f121d3c40586911c8b19241694d6385be04146b189569acf0b847d14d6389aa24b26b0cdfb1aa2354e8518d529aaf016402b8f4f1d163d326a9cf1d081e3c6a6a8cd51081e10447dd4d519f6a104c7db461785be185c02c8d5b1cc610447338e57081e399434f8d5712ae10146ac8d53078624b46a8894e9aa701646ad84111cce35641f58d529aaf185c02c8d5b1cc61044733840f1cca35641f584e11aa7375c7224d518cf21a4440288030f9e1ea490785749237170c44b89508c2f185c1fc83ff1cde246c30b4c2d8416213a48dc3f307f2397c2378e46838f015c6a8827f04e2359c31b8d52838b071c0e286d4905b1b5440146179aaa185c6a7812b0f0b35841fa8d5e8c2f015c6a88d6300aa35341f58059004a005c0ca812f09921e1427684e11abe356497383f707da0f242bd86171ace164c48d86890b71185e02a8195025e357c6ac84e107d64b9c0128017079203241f683f708a613b42648d4d0c2e0f4c2e9891a8c2f015c6a880551a9a012c41686170d82355a48dc971123624dc25e84c3093e1b643484785899201546a6816f185a015c6a88d6318560b7c1f580af015601640258105105e24b4295895709e20f4c25e84c3079e12144a884af0d12357c97383f701921a4440287cf0b6e19b42dc82b70d821fdc6ab81c704fa0b8483a45b7874a152c2bd8561129e2554303857085bf14b40fb85b705be357a005c7850f06401437b800b02110b7e29682dea5bf07cc42d43f187e237ba968c54f0c0e15ca16fc5b705bd3e062ac85828f171e2c4064df3815e02ac25484850a56382c1f78df285bf07dc0828f8105be38127c0c1f71ea304a46ec45b78b6e3e040948f50a56f483440250738a9a15c2003c27d000d3e0683983fd07e63e042db81f700463ebc901cf23214715fc8b35073820a0b7c0fb90a29f0316dc7a881f71f0241cc0948413214701647da5073820a0b7c02c81291f753e061fe8f510b6e04a41ff81f71f8116de0fb8f810b6e0ffc73745b79f02041402c80571c9a399c10785b7112e215a2dbc5c310b516ce2db86610b653e060fb80591cc607dc1f98e5f1f020f0c9568e469f030fac1f98e5f1bae391a38cc0330e313d460fb8e591ea2049c0fb8f93020a0b7a7a8c05502660fac08284f1094e3d427b5cf6b08160fcc7c64f6b9ef60ffc7c04f5180b207dc78fcf871d470fcc7be4dd7804a005c8514705894e13c20fbc1f700b21fec6ea8fbd082201647c684839e0e11be2bf92ac83ef1fec02c805503ee375c75141f78ff607dc241846f0256104402c87051ab2399c02c8017004639142bf91c903c93b762bf825d03c938e628184488e0b0fac08284710ff607dc241846f09e212440958059006a03546eb8edd02de1a6471c805700b23d4401a80ad01ea1c0c382871f0dca066c39a83631e3e42cc7b54dd783ee0fac08287fb090611bc2788673025602bc055852b0d72) (ReplayFast.packedGroup 6 0x41e4390880101ea0674248852d0a3220c2260c01500fa13042a3852d018200d402c8055127230b402e86e50e4206740b7816d1cf130b61998335015a02746bd49399ae6055c71c48219c7205323d7c679098a1ebc49c44c19b12208403e80ef02c21adc00a84c1185a1e14427891b22ba3112616c0591e35208600a805900ae055c4108e351c521e146c58c2d1c5d362e02c86b7015a02748ae82b504b638826c4c07d01de351602a812c904301f40ab8d45002a00d4410878500ae01647a680ad013a008c1978335066608cc7ad8d89056a3d9a6c4c0c1006a4772410c16f018202b404e88211a9e08f41998d7b856a0c5c48d4d4580b2015474b8ea11c2e1e14056805900aa008c1978335046621bc748823f1a8935be88a91649acb48b480c4d458d6e016418b808f1df93116056809d0df9246e74680591df91e2e02c80170046458c6604317802e4422047c0ad013a457415a401580b201f46ea8015011e362c3c58df90a5a016462180c9062e1ae23c5c05900aa35bc03e8dd5002a023c6c5816f01aa04243a4871f1bf203240ce87858a6607da37fc06b03861b3234ec0390d3302f403d408f80b2023c0958dfa811f0fac0478059092e37b426b80551ade035434c869d00b235140778d8b02d202f418b469d83624b8234cc05700b236bc02a8d6f188611046fb8df900da114469b8dcb04e2032c37c816f02ea362c0a88d7a811f03bc34c805900aa023c6a284c901de04bc02c8c43103d023e02c80551ade03540478d7b02ea444c48d408f8072016402a8d6f01aa015c6d780ad015600840a680f50dfe1c0c38386ef0e5204246f2808f02de0c7c03c8d8b1b8208f411f92051b951a6626491ab1211005603e805900aa35bc06a80571b5e375400a8df90d3237ec25b84cd1bfa152434e87851bca1ca438490790f15246e01c80f48f17016402a8d6f01aa057407a80391a891e163c2837900b201546b780d5015a02ac02581531af601a43c5836105b2475c3608e0108ae057436880bf1a891e2e02c8c4320a11e1602c80551ade05d40a98d7a8d3b016462186b88d3301f402c8dd5002a13840958698862f016402a8d6f02de035402b8daf015a02ac025819d0e3e1c743a4871510121ca416c8de506da0d841848317218235ea34cc0591bf2362c06480551ade05bc29685470d3218e4841805900aa35bc06a80571b5e1ca48e3469980b2310c1f5869d0d324ab46cd469d80b2375c6cd4699815e00942268443098216142ad8521087d130600b802304c2078225dc039082f02f434c43a98b02071633384ae802b01646ea80551ade0b7c6fd812b1b160fac01280171bf21e1429980150d3e1a7427383031aba0f2495792bc802b01646fc807d1baa01546b782df1bf604ac6c587850a66115425d84c1019205bc06a80571b5e31144ab8417074a00f42018d5d0d22200c0e2882f009600544a785d312a24b3c42782d903e21b4200ac3a908ee1e6c00a478580b201546b782df1bf601f407783eb015e02ac6fe810503ee14ac2788957090a19e425783a5082f105c2dd891a882f1a443c5841685bf12dc26884d5020a255a03ec2df00fa01643c28e0b1ba91e1603e82df0f09357e02c8d891b1e0fb46c54d5d80b235746f68df9080637fa6aec3f11bea0fb470447859b7a1e126adc3ed1b65350e6a383ed1a8535666e483ed1b99353602a8d6d07da35c21f8c3f707e11e166ac8d5e85bf353420282df0f0a01647c381291cc53556170872c9a9f44ac02e4d4d80b201f416f8f7b0f0a04a472e445d90161a5a16fc3f900fa016478f878500fa0fcc1fc81291cbd01f66aa8785025201f20e3c0571b6603246c1407d838e356c16f805500fa12fc720407d838e0b7c6ad845d1aaa0fac1e8805700aa357c1ff8e6f1c82393c0be807d1c2a11047358d371caa01b402590349a6f02b404e915d22860ad203ec3eb07a200cc05d8d371caa457402b8e4f015a027402582b50c6e08f4738827f00f934de05d803300ae393c0258017004609c403e8e47047a15fc0f241c79ab60fe46aa83f70f0a0b7c22e8df31aca071c02a8d4d02fa012c0958d4f019211dc3c8845b0f1a357403384411a6d37ce3c28d551ab60fe416f85330256353a6adcd550f0a0b7c02c8df31cc6356c299812b1c85356e02c8d5b0822399c70980551c7e05f422a80c50096384428d4e4d8f3611da709c05700b23934138827f1ca618dc7344e1180b2019c0368e13088239826f9cd551b7b04a43c24d8784363f2a6b9c0ab00420cbc0a64d558f0a01646b984a71aaa395c1fc8e589ae70fac6b98d871c2237626c3c2df1ae61e1428983f91aaa049c6c385330a8e01547a88d6a9ae701647c380591be637526a9c6790d291e1616f85131b7a3b643c28d531cda3a942a181251ae53a96736851307ea12d42a1892d024a3e4a736c0590a2601546fc8dfb1ade14bc25b85431259354e02c80551d4a355c6a9840f1d423d9c25b8e6c9aa701646a880231f6a10146a98faa9d4b015c02a83fd07f23d547528f7d1edd41d6349905f05a540d6061820b04e21e3437c86df000a01727bec4bf1cdb082c4234e6598961ae23c2c0590f0a39b4732840f1cc539b61fe83f91cd91e1602c87851ab536f66de8f7d1db13e4e2988d8e9efb0ddc056809d1ed70cd415a4ed980b23b647b583fd07f2)) (q (ReplayFast.packedGroup 6 0x7b60b780c70df1023e0f08584807b003400a81ef007a019c0348d4302ae35f41f68d78807b07bc00a800d03da023c6ac827101ea07d40958d5f018e05bc03e80d500960bec1518def04aa0e2401e86fe84ab370c6ce8255062d0bee38482fb210d0a8e00a800d03da023c6ac827101ea07d40958d5f018e05bc03e80d507da1e14151836306ca378c1bb819c854709c4063816f0096008c0cf871f0e460c2c3a486d300d601a439482a31b7e35e46f1823d239d0dde0b780d500961c7c185874900d601a44048dbf1af20b648e8430b8e3e1c6c3a4878d05f70f3c084408f801a03d40fa812b002a01f46af8d5d0d3e07bc35b8377188a023c29e8d4283df00340f78c410d7107be00a800d07da312435c41ed80ae356c6d6400d802a0ffc1fc83f300fa03d40fa812b00ae0c2c0f6800d1eae3d242378ee8801b0fac1f983f905f6012c00681ef1a6e3bfa0f7c04b001a0fac1f983f905f60ffc0f78f7104ba023a006c16f0182035439a820b04e21b7c37187070e4e20041e983cf001907be0b780c107d60fcc1fc82fb01aa012c2378d371eca1cd410582710dbe1b8c41286f70e0e0f3c40041ed87e60fe41ff85b703da38cc2378e3a83db0ffc1fc83f300ae07b47ab846f1e9107b603380c1006a0fac025801700460de402e81ed0e121bb4882807883db05bc060803501aa202440081ef03da0f341e790848b6f0ffc1fc86170b6e3c9230bc3f91c4516de1fc8ee90d3e0fac1f983f905f60de439a8eff0d720ddc047853d847a35ba1bcc06702de030402586df0dca20c4383872104e209f440492c903350c2e1f983f907fe01643828ee108de3b1204ec0ad013a3dac35c42fb87a2344a087c48f0cd903d603e80ef00aa0bec03e810f002a0ffc1f9803507fa03540fa83eb00ae009400b830b06f212fc04a8709127a41e418288d901ea4b2c2488f59258e3d2a1bcc015061616dc1f5810f07fa0fcc68a807d07f207d40778055020a04bc0ca853d0f961de435c819506f223bc19a887d217a216a2dbc9571ea20412185c015021e0fe41fe83f31f5e185c03e80ef07d602bc055830b097e3efc29591ab1f750c2e03e810f002a0ffc1fc803507fa03540778055125a1a5c097880d032a1f1c29e853f012a14448968708821f005402b810f07ea12e430b8db3061624b426e81f5125a24f4181869b25864b4a185c07d01de015417dc1b1025d0b8e1b483370d8d043e03e80ef00aa04bc0fa80151c0a01f406a845305c6043c73242e380ae36d4025837d06e6373c6f4827101960b840bd86d105fe209a0a9c6630cd60bf2087c45300ae36d406a80ad0156012c011815d02a60cd41978d491afe08cc0338039017e05d46e2827703860c2c08791231bd107d600a807d00aa005c01187031ad603546ec83ed08a64ba46e982e302fa12fc17d8dc703ea00e46a08edd1b3107d638183eb00fa376400a83ed1ba607d4384907925d216dc6eb8d988b6f015449c8d6a85f701546b580571b5209c406582fa85c7362438180151bb20fb46e992e907ee3b6426480571b52016402a8ddd0a821fec171889105e61b0435f8de105f2164c33485b912a10b8e08289571bba01546b580571b52016417082e31ba21a4440286c10d7e1f3c6f0859312a216dc2dc41f59b121c0c00a8dd907da374c97483f71db2132403e80551ad6035402b8da900b21ca46e880951bba15043fd810512ae1b0435f8de10b2625442dc86690b6e0be43e9889110160b8c34841078072019c06a816f0d3202f437786eb0e921b3c3c681f5020d1c0e00a83ff07f2016478f8f9708de3c2a241c055026102560be84bf0211005602c8015012a120c7de8f868907005402c809509063e342088f868907016404a848285bf41441b04095812a005402c82df1a9e1c0c7b4840f1ecd1c0e6a783eb0e060f4404a807d002a207c061803500b2355c39a86e10dda01ec71a840f1c6d353e0958094923705f40834703812a005402c812b12350b7e1f5805905be1c0a616cc2d080a102c7db4c2d9f5210447d6491b9f06103c2048fa88e0702b435c8335240913060bd800685bf0f446c84095802a01f402c80951daa0b7c76984c100b232a469b44c180b200d470f80bb2252016470f80bb00aa39fc06a80571d9a00d41f586e30e06017407a820f1d86124476f8dd71dae101476d42df80fa025400a805900aa39fc06a80571d9a1cd43709079006a03d42488edb00b20fac20284110e0a3b7c6eb8ec2812b01f400a805900ae015406084c105be02540b78e891d423a4c3c287351c9a1ba216fc01500fa030401a83eb00b2015c02a891b1e9a3a847b380d50e6a082c13886df1a9e1c1c296880105be3ed441288309237005403e80c1006a0fac02c805700aa10142088785033a1c7c371870300ba246c6b387351d123d1c6168f529acf016402a8f631eda3a4c616cdd71273035424880f48983362403e80ef015a0274260837112711e16296878489830fac03e80151ace101420884c11b1635ec06a8d7306c630b26c5c05900ae335435c4d7b80b2015464686b89ae7030401a805902de42ec0cd82e10e3e3e847d287031e2a03d42488dd69acf005403e805900ae01547c38f4d1d420354616836306e2359c85d4c2d81de02b404e8939a3920ad2418c16f01aa030401a804b0dbe1b8437287070f1a) (ReplayFast.packedGroup 6 0xe8c1ca808e9cd313643234e678b7a4a026afc1f716b5191e3238d5e9ccb16ec31c4e63a0be1a42730c33706cd397e2ac85d30b0539763328c449cb316f43494e5786ae395634586c69c17382c60a47fb8ff61b1a729c47f08fa2f8a727c6a91c9b153c3038e47a00615ca722c2b9105506264a28189016d386603480670492484c2c98e189c8720143d98fc89c83173c2e189f69c7f094431e4e3b8a76406c3484875878a21d271cc7e50fa248ba71ac4dd09aa2fba719c3391af538be006890691a300344684e29801a2412711c4e50ebd38861e2844c9c3f0cb41108e0122c21b1c21f831b06b60e548f4808508990c4626c83110d2d385e015814c9c2b03bc1694e01804a3802709d0cb0d2938462698bba9c17132c5fa4e07834202da701c1ad02c93806057843e9bfb19c47f44dfb874610fa188c8050f3e0c426fbc9450c7937ce35485510cee1fdc6e24de9887e0e8c1ca85809bc70bfc17a4de18c1a1c6a6eec4cf09b62e526ebc4cf17dd373e1de85d69abf1a54402874f0f3e357a6e6c82b0d2d37263a892469b8b20143494dc38f921ff440290311c8a1a4a6e0c5d50ab21a142d74dbf8e9a0b425c0c4d309ba2e02238c68322c10fee1fd84709b7b36b48b04dbba48e47341b54db586b635626d9c01f03cd36c6183812c9b5b196435c4da788ce18f22dbc5b70265366e8c28d93a092429a6c8c1471fd6141a6c7c6dd224d36361e985948beb1fb43f285f49b170eac80c4d898bca19026c2c4e90a85360e33e91c09aff0ef42c24d7d809211326bdd0b11fa135e62f083bd084935d681882d28303060405b4d73878e11326b8c4d709b22eba6b7c4cb127935b600688f29ad70744145823a9ad31a0c3634d6789ae13642658b969ab3356435c4cab995614bc29b8cac9abb1aa43038d5c9abf127432a82d29abb153c8cf4d5ba15a1a5a6acc6590d8d32ae65585331a65355e1838cfe9aa3134c8bf4d4f818a4a826a6c191022d105e0628416820f16f4083403d817a00f26a5c0c521d535262e292709a8f03040ce40df88d6037a40cc457103114f633c853c87e30ffc1f84d438c0e49fa6a0c0bf00f534fe14391fc9a7b036486a4079807201e269dc32f234934e605f915a8023032400841f9818e07e2409c27b102520460198810873f11441cf4d378c0e47aa68ac5112385202602788088ff302ec3fc4c458656404a237c18d08dd17ee2fd902892730a2c7ed4831828e1422417c06900d64612413c46d051e02da412c46922d51fee33283208fe306dc2a3478583920802394c2c505e91c9e32586b48e470d3c94e471b866e4a72382c5c10c164712381c285040d1bfe015801b03cd1bf606786fc8d3b081c14990de8d37072410246998cd60be230bd07d00bd16de06d813483fb070c0fe453d899e11f4263441587f230b21fdc41507f511c620a8e090fe2383220ac4151aa111be075929a882f103c87f41e5839607921e6c56500610e7e1c5842c86f3168494f437783a2408217dc39f06c109562b384370bfd07de0fb8b4f099e2dca0fbc4cb09a62d5a0fac22904c507be0d783330701071e1428202820f19dc2a692870d2503d607a891309a6242207ac4d9099e24b204ec2b91fbd00562a685bd0d2620143e787f70d5e15c2006c00d002a02741d283f31a99027602a800d002a02746b68d71001a01546ba846f1ad1027602a83f907fe0274753846f1d05027602a8d4d07e60fe474f407d8a1e11fc24d403d807244ea006c09d001a01dc224400d802a01f40fa80f5001a00f404e810707d60f44095805703de071c6c18db11a7a1e1403681f71a6e369a0fbc0570256360c0b780d503ee420c08441f780ae04ac6c184bf1b6e07dc13982751b561b046dd41f782de0354025825483df01f400a81f501ea003401e809d020e04ac0f784e105f607da18bc1570d710bee00a807d01ea07d4006803d013a041c0f780c902de14b417d830b8e4a067217dc015019214b42298e4c85471b5c34b41f787d6364c6eb8d8083df005403e81f501ea003401e809d020e114c1f583d1025603540f78d8d1a7201b415181f708e205f425f86f904e234dc6c242a381ea00f40fa812b001a01f400a809d020e364c34f83f7099224b44ab83d309861a444a88689214507be03e801503ea03d4006803d013a041c3c280c902de114c0ce8e4d0e49041e1f583d10256009400b81ef07921384083830b1c06363c6a382fb018e0a8a17dc0d5054605bc1c8845900da02bc055804b04e207b417d84bf0f1e381c070842c8617015c6d94107802e0fac01283c90922035402b8039020e105c6c141078096041a0f7c12b00ae012c0f78db3020f363c01c806701aa05bc05e81070d3107be1f583d10256363c6a381ef054734dc6e641ef87d605bc701845900da015c6d980d50096031c13881ed061612fc0f7852d033907be08283c309e1027604e81ee820f1bbc376874905f6042404b83cd020d02761f5803d07a207d48ae809c83df00f422083eb01ea00340fa812b002a07bc0338d471a720fdc3c28d4b105e13846eb8d3a83df00f407a800d03ea04ac0f78d8f1b2611bc6c041ef807a1104006807d01aa005402b804b02de07bc6a38d3d1a7e03243c2827104ab0c2c0ce41ef82de003403e80d5002a015c0258039017a1a7489d86ed0f0a0bec6d982711b99)))) (q (q (q (ReplayFast.packedGroup 6 0x2efc55c933f8d5239ba701c1471c053a861978bc114ae2f7c30586a90a9e4c8c8be933f158a0a5c15c868126264acc2dd87530e9a1f9c36a847b09022f2c285842b1d414c8e09b814726462f2a99fd17d158a39ec95983370ea60c943a08219048d07de5ab8b4b145a2d540fb86790c1648e42de8b5320d60d5c76d8a98a4731a447ebcfd724714cf63d48802a6172bac50b8ad126162b6299dc6850bb21a8a99cc627205a43368e180b68e530b148668728a5bb0ae496e44998a9e1aa423e86d50f9a1d3469b849905a9497e197802b24bd4cde3409335a1b64aca999cd69261214aa998c7ed0ff94cbe34082b921b54cb60448168a6570a6c4e853298a1a39ba3f6c2b90d021fb2993c13702c54c9614d82469d8b1a1476244e389c61a82991c50d24c94c862888abaa63f14447be531d81fe139c255531b8a9e17c27ddc6a91f751dde3bb824b26331d0c3eb53178a2214345e253158a2214345c15313a566492491c5311a5b648e2987c6ab0d52301a986c1f30b2d4c2e85f87b91f414c26821846d1ad1471e1dd91c69c074c2419792c921820c9c1918023051a0d6c70180b6a613149c2188508a60f119429552f588ce3a3421f47efa5ea1fba982c5bf238915de9248576a60704dc85f522b828e48aa980d0c1064e00ac017848f24114bfe2c0804903c14bf627785e310d13e863548fa0a5f719e48ba52f9816a0a3c92d52bb8c1a4aea97bc42b074a110a97ac7b50f4201f2979c02b005e123a8cdc12b233540ce1a49032a5e3189431c4c9b8cf2326a976c32f25d94bbe2899284a39704dc0b047ef88fe1fba766d1cb06ee1a2c76652eda2fa04fc9764c018d561aa460052ed86ae395c94e92eb8c4a14aa974d1990eae0b44327864922fd4b4e96985c30b8a26f2973c21900ee092a93dd27b05a14b8e00688f8a5a72e242e789d497931aac3548bc89ae702246b952c795be135c55b4c038a22143c60152bd85360d9a774cc0308fe2f4a6b3cabd09b62aba5b2c5110a1e2d925c0cee91ace2e0495e4ee9a5a63ba496352e18a1a2f2a969cbb917a613545c252cb87c216ca964c071004e4302963cba9099a2fc2961c18908854af65e084d117194a8623284671d4d4a6e0c28162a52f0c8c192807305954a1e0388073064949fe2368ff4a4e30cbc165803124bf050c8604ed786ae1a2c8f58321023e3b5a165c2cb059a00c2928c07100de059a819c325064601cc33290329cbb39748eb520f86920e02902c6ab0d52303a8ccc80f233140ce1a49033064a480e14786c4a3fb19e433d8ac8a3d70b141ab868b219a0bf28f4c0b50a55477619085fb0cd9475e1a486c6a39f1aa4894508d809e42328e3c0ff09ca12c28e1c1b30705385623d86551c293b361a18ecca38316d42d8846b07c1469633890509aa319ec6a84e159c2a12ba7ffcfff03c1467e09b84faa227139c8895185832a058a8bec2c506ae0c8a8adc2c506ae0c827c9c6ab1f25450e3b9836aa27714442868bc8a25b472c1a18ed6a25713143d687b4a25319e48bf4d759aea190c3279252a2473f6440286532561445632492daa22703fc2585109a4924712882c4d309ba2e5282ac68709ce4152875d2b315b1437e34685650cd94356604850d182943361bb8320a107199c3319082a197022471050c1864e0c8c1468234a1772b6c2868ad4a15b19cc8bc50a58ce64142851c4dd1721421e07f84aea10707fc2dc507d8cd20c8283cd0a90d2941267eb8690a06b03bc9234d75a2fe1ff43248d74a05315642e98580a0433ff42d94f5b8aa23d6a80dc4d517d53d1e7a38d369edf181c7b75013890a012402284aea007134c5df4fdf85363fb27edcbcd149e1c144e84fbf8cde0b14343866c95772aec2868abc9efb29342868a4e9da718e414b85bb0daf1b5c3494e6b858a0ca270fc2971da538062408bc09b7b182c3e44d438756350c92f87d49b6b11f45f447fb8ce245e20c4ce7903123df47358e01087e00bc1ca8dbd0c4e08d419790510ff6197c6da906123d136f63618d598cb241420c4ce791c0201d419688e71b7a35646da865906b2387c0c44f7d86560d2436487fb08ce189c7be843e9c87390c3484fbba00648ba7dac1b10a8d3eb628785111801126e26b83ab09353eae02483c89f43182440d4f978cee45fa7c9c47f235d3e0e15c87f711893df601782349ef7136456d4f718992109a7b7c60914693dae32c865b0b5d3da696d91c49ecf11f436a4f5b87a6170c26a8f5a9ecb1a0c8274f63958a282455f8ac10b7a18242a786771fb13d6e34a880b0fba16527acc54d0cee42927aac2b90cfe1b527a8cd3f0c793a86750863a92a7161c2c183c712a53d3619b905a9e9716ec3204e119c222f327a4c60d1d3d3d1e92482d69e3f43343204f15860646fa774c4cf09b62e3a770c6871d853b767228fd09db70ae441586949db31a5440287cf0e9e34dc24c82d69c07020c7014e8395023a0c51c4ed786ee1ca276ad02d22f93b4e0ca836a9d9b0bfc3944ec58bb23b0e18186a29d4f1a0c3614ea5899e2b2a750c60d0bdd396633b8e589d3f0a5c31f4e938bb618e2748c4d922fd3a361d092969d13177c31c4e838656412a73fc4cf09b22faa047c02f003e023a735c0b5014639aa73cc32f028e141c738c65d0d7139be8d886b49cdb0cac1628343064539ae15a8da6811f) (ReplayFast.packedGroup 6 0x150c2a48523202917b67798f130bda3c22394c54f0bdd15560d885198a26151a1d1c3a31c061ca469b85191fc2143c5f78edd142914663948e030c0e15542878e8308fe143c30385188aab153c35489cf17de15542494d378e520e8c69b8edd158534de69b8729813a0cbc8f5868b06ae1ca40d890ea9a6f0e8c2a793430d1e3b7469b8f631daf16ec5f348318d1a16c21d1c0f30745205698c824c8bd711948b445dd8f1e1e4a28fc4ed20cd111619792c9013a051c860902b004602dc218851f10610e8e40a83a30d6211142878e011ab217aa222cd591c062f2c5f4847d181e153c76b84448747380c04e925f065e4b2433786832602445433683a30046009402c856b0bba4b8c2878d6c87470cbc337868322ea0d641d1866c86b70cbc1ad813f064544a61ac86270d8917ae5e08bdf1dae153c2f58ac49daf027419791eb06ae3b5c39490eb82461522222cad9265e43aa1d1c13f0cde380c19792c9013a0e8c22291cf0ad600741e49128a39f13a48ccc1b10a91464e29186c8a30b144c7d0d1930d8520566ac809d1f42413414f881514ae3e4c1d58a4b22ff06c484748158d560a7c40a87b10ffe1d04700809d22fe04dc27b84fb0a2610ac2a38151089145fe04e832f06464304193902b06b6008c10c91d90496148c03b86c308ce11227d0ce03013a0cbc826829f240a303c5e58a6d17d23e843ff86b508fa1e943a08757093a43ac0d880ef22b64b9c0b445199f421ee47c983a50a31111604e813f065e1594938808922fe148c80a8dfb02d2011c222517f8d86151c31990149c0311fc70043a3872e0e8c22245dd89d217728bad1dd0d8944a622292a1087d445609f832f0cc6123c012839707421114850c35924060c82222c44502a2020c2a38523016d411e5f584d5238e2e8a569c50f15a53f8676e8ad69faf40b41c34f8381de411a7a3d1150ae50f362b183cc9dd30eec2214ed9876a12ba766c79b0e493a0e355912923ce282a6a8c0c90d9534de22e8572939f29345068a5908fa3d1a4b2c511139d1fb61d286cfa5b634da2f5c2b9266d0276852809c8aaf134c97d45558cf219ec5634519a586110c289842b09e90a7e3058607150103ce32f9050813b02748d2829f14de03cc5e68c130c121aa47018bfd0a1e326c5f5433d8c4a4ce214fc0f3013a469414f851109b20cf453c8e0314ce11fc28c855525da28422aac6a91fa23d1c40285510bd61ecc53b92ef09e9146653c86a91936297219ec0f3234a027414f833d0a3207dc571451989b23b7219ec5110c12476a14fc29f1c064c5a14fca5117ae1824354832f1f421ee414f8bc5067a2afc8be8137217e2eea19ecbd70d524afc528429f865e051c8be8bbb1aa22afa079c09d209a46941978c1514f62f6461085110d5218240799033026e051c6048fe1217e2fd2079d1a5209a29ec61086090d523054288832f10361ee40798c09053e45f49818bf4853f29ec610851101e6302423f829f0d52182457282b924da41ac60f429f96f218243548e8281e71aa428886090f921dcc40d87c70f4a1ff45bc896912ca0cbc0a3917d17ea2b94265847d1a2a1fb407780f301e215542ab81630d9e06541b4853b06d60cec19e8519053e1bda741c3371fda0a6c4fd4e3989b2300628892e897df182c9744be78c4218e25f0d06b142511763e9845c979338e498d4bb79fae1a5a24cc5bd0b9627c204ecbb7065e02748198147093230047668363179247f45f38bef15922f84303854f0572143c8504be7813a3b3424c8363065e40cc0a38bb717923004267847d17ce2b7456986070a1e326a5f3cc011e8e153c5398fad0c16479a5e4cc01209a306c5f88ee918062b7c5e4854f26612ede197809d2066051c24c8c011d9a41345e88bd317722f0c55e854f23fa120496e4499813a3b341979033028e0d2424c8511176e13647418ed914c22b3c5f3860b0d56479a76cc6a90c0e153c76c847f1e8e393c2de906b15993d1e33d8f829db3479c5634e8389b214441979033028e04dc33c91751d06182c74fc60714d53a0e8e78ad705720b443ab9198976f1264288809d1d9a0cbc8198147026e0d8c826920517922edc7378ad0976f144423e8bb69793182c3038e82976f48145db854f24ca303a5dbc7fd10361fb43dc90bf15b1126604e8ecd065e40cc0a38349268612645e49343176e19e42698e9f227645fa5dbcab926522eda74fc67909a645fc91c850d0b7a41ac5e34499865e40cc0a38bc9209a4c8c5e041f7865e126204ec1f7209a0cbc74f809d09323d1c35486071db246127a3cbef15ba133c76e4ed9a3fa124e76c8493092a3d1a8c2c7fd193640c49598ac8813b41341978c1b17e2027456f8499a2fa051c976409d88fa153c30386a905721a0424c809c9d3f2f445e98b4f17724d0c2a786791fb216ec2de8bcf20d6188419b8357157a3a7c73d41f783ee41348c2860b0c0e380c5408a6125da136433c8edb14294c2e3a792b2a30b07dc288918523b71364974518583ee14448268e03240a1ff481887d1230a132c5fd8d37092e0b5a8c2d04d065e4bb428892050ffa40c440d87a521d611fc24e80ef25664814568930b0a2a04dc8c291da9d43188474941f7a09a07dc75093431c064bb49a0850d26422edc9a2c67b09a63b6a701d0510cbe380a9a1c60b0c0e29529a0d2e909a6)) (q (ReplayFast.packedGroup 6 0x20a6006894f0d16222229fcedb109e05fc28886750d2a203c3bc8369100a1ecc00685130cca198c19c853f121e253c4b788a88a7f25bc459417f8cea213c34a880f0ef20dac40687c70a7e032c025836904e605fc22a86630a2620143b18829001a1b2a9c3c05900aa3a5425f8f729db71a2c33a8695100a1d3c00692b9109e19d49c3866312ae1a5440687c71c464e74077868f00aa3b6c9cd888a9db719d476d490f866e0ce4457832f064604dc0a390bf121d4e7634a88050f3e345492982b911154e660779398a70f213c4ab868b0cea1a5440687c70d1e198c02a888d0572494c077938712124e6e9729399832a36c29cbc147065e0c8a9cac42b0bfd4e4e00688f6a7231d8c96750c7a18e018a3afc4d30ebd4e3e473809c905320bc4b78828a70f003471188f68ebf003447b86630ebd4b3e15d830e8ebf13243af80f4a0f30b041724fe1874a108a4abc6591fc9066e060819b2136017a4a8c3f31f61253e3318e22925b12e47754913877e469a47ec51109b241e246ec05700aa19a433082f891231ab415d86d490df1d3c35682bb1c2a1b52427c84f10de255c00688fd0bca473c437868312ad21be9c389510cee3f84489886f11ba1a4c4058731129e0a5c31b892d1f8a2242496c6770d26203c3bc892c929f253c31e495585820ce4172494f801a23f448985e1129e4e1c7f089510cee1a4c402938d0c362552437c91310de18349c38951001a23f42f0894f0a9a19dc7f0861b12aa4e343ed8597259e4aa617f92a8a71b181c3e791c490df46249c38951001a23f448985e1129e153433b8fe110de182c7ec4913a70e254433b8fe1122637129c5c2af0c81398630d918c925b398494e4913801a23f44899389129d244e496800d11fa4e1c4a8868f2716244c1dd9380a717003447e80590849244e3cf800d11fa0e9408386b3202e0eec489538980b235e29c3c00d11fa4e162ed8896a31f0cb48c741c5838a16129c1c3bf0bad4e0607a89210996255a9b6c5ad1ec1352e2298d4aa637022c22547298c0e1ca2936c607263548be303922e83eb0cb40fa4079817a01e28a1c6870606498a85cc6a924d91b4602786d09f0b11447c24099809e0262005c04f001540ce0b7932e9ea3101401b805e9003352c1fc90051002004c00290b89e0b01a478242439ea2090c90691429ea31ff481882d6854f0ab415380b69c270d241c182ad2065158e2b183e0933f1a0c36182951ad1231634486350d891af635e8acf1c26151c2a4852109c213b456b8ac315d6120433c899f1189384e35e84c90a91267e35e879f0f66151c289852115ae143c44ec07d25ee13d244dc5250a8d1af64cf889d1136384c36186c722c20a5435e4e138a46267c44e889b1c263d443624e138a42148c292889b0c4e45c42f5499f8d062bac0de8aa50cea06544cf936d1c260a5c31e889d113606a49bfc1bb2231267e0de8aa50cc6196433a868915ce1a0c5758fe9142a2b3c0ca937f101e1de485e899ea6ff1a5472c84c909aa2b8c25483bf15694df627084aaa233189488c537b886214129bcc52322c14dde1bf9375851247e29b9c35306a202da9b8c1bf07054dbe2908546a41f0cac907536d9586133c567536b8086011c0b053698c0224e42dc536780de01d4225536580e201d428546238c4618fa1dcc55d077216029a7c09f035a4d3a7c9c50f1f254d8e38a86e0a3d70ccc0db81688b6b1a342da4ab7956e47aa9b0c55f03ba160a9afcd6b0b621864311823aa5ab4b5436b535d9ada003426c88fca6b7187c141863ca6b3086c12353578b8a2d1a9aac5c517254a3610d90a7251a17c28e5c19523954d4e1e19028a6a318643004e179c2e08ca9a7c14d02c91dbe03a876e9def064c1914e259e02389411f8ef6946728b42888a32814f026c05382b4a68302d49a0428385060a2430051f38ab6397c30c91f30c014d361418232a697086c18652db8ab6160c96d93498092160292cc5d324b14d1e96984d909b62e942e289c2a10302c4840534181460ad26a0c08f087d00ee01d8d40a66f072c11c52ff8cd2073497f533183160532977c21b1b3545be015916e8edf0e54018476d8eda2c0c26d8b108edb1364977461593a207cc5e74341868218543b7876ca65f03540844d67855e09aa55bcd6709ba2ada3a8c75105a14ca617a812305f94c8e1488202a64305440aa8134a6330bf41834e01a57a47348534db58ab6463430281cb25cd2f2e7008db517954c0e0a08506956f2aa455784d9156d4c0634692c30cd94bee01a805e9ca336647288ee4a5df137457e52ed88fa18248d752e78c0a187c11952e39486136451e52db8ab618148678582a5870b1c96152c9949629d426b8a56a58f044409752c3859200c2938c00d10813d8614982029bbf377c7b0820b1e8149960b481670342053292fc113025d48e615d8dcca407022c22451eba58e2b128eec2cf072d473e27786a081cf039c17e4e07835a381a6e3cddd1e5e083c6e3517582ca049c0b351159c1a204471e50eb85760ae45464fe1909e17144a84f9591de3d8e41f85c511c93c264fa81f318313bce80a80b701024a4a73dc3391cf5377610682111b510d1e8558fc4868b0d141a343a3874613248cc809c8bd717ac2244b8b9bba2e2c26a8bbe9d070eac7dd4e039f2a0b4269bc1470a150e8e85283a2939f) (ReplayFast.packedGroup 6 0x354997888f0fe64284586410b8ce6273420d8c870416110c64285a7272102569f8803527ee017c374879b0dbe1c1c3c083af012a042c646845307ba162431e8479211614bc0d686c11929042e52d866f01aa042c16c81af060d02569f883af27d6296c68d8c91121e035404a888f1a4e34bc64f85031fe903c652d866f092e03c4645810b265e0b649f98d06843f30ec62480cb0a6a113452d86710d6e43cc61a8e0703c601240f3821f04cd14d662483af185e341452d917104da14d420d8c4308a63c140a88c308a6b31249f5884b099219c432d86730846310424b8bbb177230d429a804103ce00bc1f493a71c9e2efa0d6ca5b0cb2197c17e8293035a4a22845ca5b0cde0c1c891836306e6422c9fa53f7818a030c678508b8dbe1b9c38386d3265e32446428c87018a082c84553f599da334c061820b0e6a09c43a382a499eb296c9f883af109619bc6288c9719ea00d406a80c327e934169f58d04a7eb017c36f8707265e042c68782d927e70dcc18353198cb2197c3378d3f06fa43a498c53f1a7d619bc33983eb17013416337867317010ebe33993eb0cde2e041f58a5b023e30f401a884b19fa031402f86e90f36341424b83ae9a0b33f4339866f17020fac6828cfb0e03114c23a43af94b6047c61e80350e02017c00983af0dc14fae0d88a5aa243012489083c894b703bc3388a5b23924faa52dc0ef109613242a486710cde2fac5f88f470c16472452d53ef84ba078a9f6c65305a14fae0f18cc30a6e32929f4c67b27cf39143494e6d828e39b29f2d1890139433615390cca7c7182c7a353e18a9a19dc34988050f9e15d283bd0770ae14f7e02493da81c7197480580e32722142a997c17b265d3416682841b19f14f760628f509f77181c7dd53db8ce219cc1cc53d98c7211ac2134bf9a6ea18e2425c5bb099219bc9ec8bf9108e278c42584d9234227725fcc5bb0ce219bc49a8bf50b822f9c5fc49358b76132433884d90b962fac49a8931234319048d08548a7b319bc33993d9178143ee35b90faa7b319c43398bbb0b9627329ebc1bb0a914f56360863ca7a712e425b8d20a7a30aec10d8312a61b19fc98653cf8c3618e29e6d1230e0618ea855d0ab04254dde1a493091ad2410c1959377241d4f2e040826aa7931ab47f653c78ce63fa21d0c3a109fe10fa807c33706193c6e112900e9b3b36741fe8f1aa78b0a441759298a78717645f353c1878612a29dfc6210ba618e29bac46d26e94ef6236846521f13bde0c68ef6a7771a2431485b0a0f307cc83c53b9946e2dec10d8af6a2cf368c777820b1e053c5e0e491669d0b3b1c7778e851b46355478b517ba2f60d3c94e83850372446281bd01708fa40da9a8c56126a14ede30c90f8a76b02ec03053b3851e08ea9d8c67f03e6255236ecfcb06721b729d7d3730d8d4eb61088062a757036408453a981b204ea9d3c62d045a18029d2c33302c94e8e9048232a74305bc0cd539fa412408a9cec36f0d7139de0b88e76a73700cc02f510f8cf619e4555454589c204d42a2812f09560bfc0c8910e861f0b0418751dd89c2152270dc06b00d2386a88ec02f005a47727b9cf3705c23dca145c0c9223907460e8828b04014e666088bd509b2307a9c8c46307360fa287fc3f521fd14e623084570a714e1e21c850aa2470a4c1034f47a24619147a35123a2461a4a96bc0c325ae01828d6c51523591b6624f86d91aa54d8e31085aea66b114423a52df809207a2951c1ff03c148b62b085b08c3b369c30e85fea2f7069c1a68384a0ff1d5c8534edb866241fa734c0490edd36de2c9858d1f191d2e117822101390996039806f04ca20da150c0cb054211d43cd874a92af00d406b80c102764d8c02f494f88a612e4951490f88b20e441ec41d9846e08cc0ec85fe8a6314c40b98d468e0300d4380488f82ea04222cec55b0c0114ee2ce853b05d1220e30d863a90674e443b948098c3618023f7c4e71fe1166e0f9859a8f8b1d849168d148ebf030c03046178cf21e222c8c0c1101200d430b453b897a1b521ebc56118d106660a3866b064505fe2888e6880971a0c427804b0ebe05fa0cbc4c9103a03d20bfc04b0cc624f4264881d2701012e4ab817f1106223c29d81050cc619d442788290d1225c43458e2f113e0ae4711892108fa14441eb87c5032e0664985875b0f8614e44878591020a1a2c44f88330cea199442780af0156015c025895505ca232c19b833b065e22cc3c68323129214ac36f81371b6e3d443f745918572164499a48b38cca198c459490f8cca198c35586ad1292232c459c14712de0cbc8bd47c5a5ca4c2c3e1453b82fe220c0828e2f0cc6388c0bf8883020a1a2c44f82b912ae223c427867500aa2484288847d098a1eac3d6874f0f8a0b4c9cc853a911f05fc44181051279220e0bf88830d0624f2441c68302fe1a2c4ab868912e2198c183889f109e14544a48513015a02ac02c805700aa220c74b8f3705c24e1c4b783609107015c02a84bf25be3a1a414c68311dd05fe4ab817f0d163b74443417f9db6213c33a8695100a1d3c345817f0a2a4acc446417f82fe1a2c33a8695100a1d3c959888e8a7f0ce4967417f9db619d44ab817f0a7e0ae492980ef05b2065434780551b6114fe33185130cea1a54402874f0d1625bc853888282ff3b6c427817f0a2214fc414868b1115))) (q (q (ReplayFast.packedGroup 6 0x30fa03cc0791de209cc77a407984de09e477d4051818a439c99a4007800e0144619824f024a04ac08f8c2b189630bc04a84b9096e310c627805900f1093e0038c3c821b179c31c4079830e11a49104051800e0abc02882d921690146003823d08ea30bc0288c2b22ca0432028c2af000e11d46178c49216a01e402880570cb2197c35b82b1055204a417b824f04f60f441018253005e113c1f4427b83fe4c62127c6590cbe11d41578007216a01e409482f7185e312402880570d6e0ac4621845304a60f440ff824f008a458a129c16f019201bc1298155187230c403580d921121b443a4827b0e3e314c0ce8ff70a66313a23ac079000e044a03cc475032a01e4099447580a2065400386710cde0abc18382ef025e3c5c61a426988d64db42d6802f07d101460038c37000e014403c8113824630f203cc055055e001c85a81132442113c0ca866f0ce608f4625854917020fac62480c90a6e11e461e879302361bb46158079021b11d4614405180a209a400386590cbe0abc11e90b5185e310c61482f902de02f48b28c2b0252312c25c810d0e221e6c62481ad88a643fa028c26900a2065400386590cbe1adc33782b1055e08f402c81ad060e0bf46178c2902de019c05e9165185643340948c4b0a92312429b85a70c6e314c13f84570a35169e625863918a23fdc62784b7126911d612e8c3484d30974127c007186906b600386590cbe0abc17c90b483070354368410b821634aa003c08b035a1cac13480c5011606b4338921f049e0aa42d3800718ca3d44374879b08ea113c22a845318da1e2c8fc4007811606b413485a7018a19c4339804903ce072462e800718e218e422b90c508ea319c3ca85930f061b8c86e86f2800f022c0d686710092079c0e48c5d04d2112401180c5243e093c15882a90c6e119c6378183244234fc1078c5502d6001c63145a784d208f406290c284d309a40d6808b0e5509a60458c6b047a20420d6c08b047a316c05d90c30116316c05d80670d6e09a402686710cde0ac411e83eb035a179c31b8cc319960fe422b8cc10f16169c2248cb10ff2118c13f86eb21de05ac3c6481388ea1e4c3c7842e849f0aa4157824f018202ec65290b318b1093e9af824f07d6204c12e8cbf1986459c1be481387d61cac66183f908923ff4660472b87d63c44226424f85520abc11e824f198642cc8618c6a849f4d7c11e808b26c6093c4088c64849f08f412790c318b1093e338804903ce0724011824f0ce219cc35b866f055e08f40b2881118be31749d387950dc61cac031820f18de318431b90c5060e31c463382d910254e9e008847518da113c0c69220a6c7204462d535f874a44ba997c58f1961488633886b705622514877806f24414c669b685a70c714c4e8ef805ea45b0fcc68d4d578cde355a8acc0c522b124d633786731772277449a8bf09a4b11ac1f44ce599ca16342c78d2499cb33942c58cd4a423133c5c850b58cde0c1c61e4d17a16a11d21d7c11305f906b60d683af1a62346c1ff8c4887a3484c9088268875f345c87a83d1035a0fac35b82b1055218e46248d13075e459c134922d0891345e0d68d3087a306b41e8840b1a610f4662481ad835a100c2028c50835b0fac1e881ad1a2e459e02193da835b06b41fb841118850f4631c83eb0ce2197c35b867305620aa468b8f11089209a42fe83d1072a119c87783c9003a459c11d522d8bfa196c32c865f0d6e0164235839327b602dc94f801d26be459e77b81889a2f345c2088c409e2319c4339804908920e541e44ee38d0a3afe30c922c8df31be4005801307b1377e7888ee5041e36626e3c70303a24d426cbcdc71bbd360675f820f1b0136568b38ee31b2a459c7718d969b2b08346ca52df87f20fb46fa52dd879200bc96f492f8cf64b7243bc0730c0e182c43d935110ed243648684cf09b224ba486c90d09a6245294bc6670cc64d8a944c47d099e127293dc07500e601c4194866b0a1541067e890411f95491626f8548a27b0f0c9b3513180de01cc89e50f380ea01bc1de8446a19b01bc038812502c930b62dd83ff18593b8e10782111dc5422e3049359248a1cfa735c07300e20d5c735504980ea01cc3024e3f894e0f22693c07300e2348e19583249a0f13bc4344d058c3638fc4044cf5805e00b41674c9f866648fa5dfc3c303892d8e3039312961b41249174a5b8d66223e2e58f4690970cd486645358062052c94b4497876a10d4225449580e601d489841dd8abe07748cb43dd8ce24fba0d6cc51035a34c21d7c40b08220ffc68993df1a350df61fc8cc0843f10cc2ff41ad87f2348a085c3f91a39025608584c901de0ebc04a8130832f022c0f1410ba7d619bc32e81971279025652d809506fa0a5c0ca884b0cde19cc0858bc116960dac3b987750e9e201c93d410b94b602541be8297032a212c338866f092e042c26c8bf516c60dac3b981a18f9e4ac4329857482174fac52d809501a234141d784c90cde2fc449781ad03424f6498c409599ea0254425810b092a06b4338866f17ea196c727861d17f506b624b8d0527d6212c33884d91cfe4f842ed8bec821719c432d866f0ce62f045dd8f470c0e18745df409594b6196404a818701e30614363409599ea296c68293f1075e196432f86b70ce6087c01a93f700be1b7c3838095083603c422691710216) (ReplayFast.packedGroup 6 0x1234076482780e6209a0bcc06902f150ee25b8fb888b71144064845b21e1507e2a6941ea873159c2b493b4a86f17949e75435a47a1a42a19c5bd0cee2c32a18c34906560c82a17c4db09b2290a7cfc0f702c136de7cf8db71e8150b636293750d8d50ae035826f0ded43164cc89a109b2264a1d9c5e1218a4d841d954298452167240ac60b05362052a13c6650cd216c214fc29f14f618246105425a14e170488453bda77a14aa8d0c4eb2341508e21c90f8a843488c2dc541f8b8215d2130c2610899145e09b8516a4ab13442408515213143f616490fca43713947f750338c361b0a29fc53f24364ec27e9d2551fa5398e33d90749af7398c3b04833877a454237dc6770b8a1a4a28bc83306d107b619c82c11fa235ec1738805101e05cc06a90330ec61de43a48fcb061e0d9c38f806b04de1bec06381ed0a2e0672a0ec18521ad43162c085f303be161a758c68f060d3ab602c842711a139d6024857f218913e61b487730eea1d3c40384f89aef0aec7c2472d9d623aa47568e750e5a35da9ddcbcd0c0e2f4213cc27d04f23caa49ac6650cbe19ac49a533d81ca1e2a262c67909021454348933d09890f9627283e108d24a141f253b581f2040401840bd82da02f24abc16d12ad06b606481ac8937144424d52df87ee4b7a8e1c33323854d663049358a75b030c9d64545837a15121d1c56d07454be605892f8a403082c90051658cb64592614c45318513b8e2ec8ee2a75715849dd539b81764e6a385c2af0e154c4601993b49c37019c70d4f858c0e4c4200ac6770029113e2278f84a69b182498847778c161dda98fc60b04954be61a892f89acf0cc46b352cb8a5a4c7a5e4c607179139062e48e40a19b140c8664771808a1dc205ec0bd03393ee60ba93aa9f53069c1c24f87865e0cd49a643e3a5960f8a416c2bb10590f4618f809f01424cc470b80dd07a11a6614785fd23010fbe331869884a73e1c12983fd07ea0fbc6f74f879f723e1c20484011bf13e1e7d4840f1bd9128e2518f86a2cb19843349164a837040c07d83cca8330ef422154178522081aa0ac4f50856110a2cdc5c70b35504e1e191128a0319ac33191d70a023112709c32b1c2550462f08640a81f0c149bb540d8bb20c14933540b8c421c8a854d0a91aa550260e593b2a80f149c8b054058d0a37044b98f8105261e12a01c7410499500604080d2a64f10a488584269c471214711521986664862919c1ff03b5166e34083d30b3513de23f923309ee03bc99353ff8a9a4c3216fc547035206ec88c86c30d9218f432c868b050e0b7a9fec35d25394fee2a685bf0b294fe604285eaa203171c0f98f52a027404c88050b3866242ca9fac3c900861122083c107074a3964402886f10051c66033804d01761c6251cc6070c1628e262ac52918a94fce05b85270c5e31528a9c52722a5469e1de91a697f32fe4320509f80d6427a71fc0471c7d4fc667a839ca7df1a1c2ec906b0c424b3417585b086ff0dfc36353ed8cf642ba9f5c34906fe475a9f0c72f042924ae19b892aa7bf1ab416087f6a7b31ffc35a87d30eae4f629edc60b0f9e1d3c9ecd3ed0ae53c467888667270d3a462888e90a74f223c4d1536d89a6354a9b1d02d18e14c662d486049003114c40046578a9a19f432b4e038576380a741c6071d054c1e2d19122a5c30ef42c350958b7a19dc84a437f87020dfc9ba86c4a1ff119487f5223873a0f8289bc2912289407621c8e0f203a11243348043226d486617f9218a443160402490cea43f186c39151fb8bc24652888c6890d8d435e86b86c6a13714c484d8c30a0f70a2c83d9110a3ef01140208166a39b1ff43258570a32317c4911830ca2cb0e741f24233805e08cc11c828f04a945068a082d6a2bf1a2434185e6a27f10e48a750ed89b24642793c31f08dd205640a85729ddb064c8354ed1857642526d0cf271b0236842998ed09b433bb41078da09e4f3b1c79385331e490f5e30c83d6a1cf187c89f4ef3878a12ba749c6191d2524ae10c830c924f43b433c867b158e19d4362834f16b2439c1ab835d066e1b0c29285231256249c32482f71de629628a0d2490ae943fe1ca843ea1db19e433b862117c9439e33c89daa1bf01d423291f6a1bb0cac1c050cd831a4c1a861c33321d942ce157837ea1234de49eb80b6a107091484882d09fdf0eec25844ad877e12b433391a69ea308a43024f17806215a41188f118872181277dc0311f9e3b62601cc0325c22f4a225c089078a112a77ac29523f53bc67f282b49ac33f948594c5d818e3172638c333070531be064915e8edf010c3b74c6d886643e2635c3070d3e04ba633c4d309b22d2a631c3eb1ff9169e01b84050b4d014601b840500a1074e0e9820298bb09d437b4c598ab616121bcc39306f1116e0b9845a86534a941bb832898ab1b0c33085fe8e5705cc3954c539ffa1122628c2c72106437a61cc45705021bda3afc20b0ebd30c6060805e8017002c1ec4c2b8dd21e6c0084c2987da450249ad20904750e8630083a08f17063c08b442f88a20e2c217472b88aa3fba388c17104e61e32368c06b04f21bda070c0e1073d16b623586388b4f0314030451b819611e223ac46507410fce281901086f3106c1bc43d1866a02040b442f7a57a4734168427ba23218f2129c2531ac237c2129c3ed07e63812127cc3b06ca)) (q (ReplayFast.packedGroup 6 0xbe63548fec85e74e2416d42e3a70a0b6e0568105060638bc006884105c60b6c006805900ae1a342da92af0ac223fc71485cb14b6393a171c0ad020a0c0c717800d1082016402b85bb05c61a342e988ff14b6393c482861911a10b8e00688411c5e0b6e48186fb100a1d3c8538e8b115104c602b8055056e192496a4105801a04c44448105120e0b6c47b868105724acc3a6889710d24f3c48184e71c5235b435485511ecd0b6e0068017004623dc95580ad0d3e0034420805900ae01542ec890303e63b9c4968e8084870ae473142358a9a45020bfc609217104c60568059060e13bc96241059d6202b60988829020a08d4056884f12124db4402874f0cf203d402a817f025a03bc3c49247115e3a2c445417f832a03d402582f31dba222a056c17f015908d602a80ad09d60b6a082c131015a0414490817f89ca03fc2414131815a0414414805502fe03bc11a884f009604c409684c9032a090c28983ef05e6223434a880f0ef20b8a179c05700aa0bcc17c8337056e1d421f7c829020a02b40bf8235109e01540778131099204b40ca82430a26015c49e8515129213e417983ef1d160cdc2838517119513e64148105015a05fc11a805501de213c09681310992065412185130096227c15c86c7066e1d42121c05700aa4b943e187cb0e9e1de41b4833705e6090c959889e8487223447e423581de13ac241417f815a041411a824302fe213c259c05505b5090e4148105015a08d424883eb00aa24f40998131032a05640d8884f270214446ed8d011c62090c40842db836204ca11ac4c9046a191c28884eb109d08d649e84eb109e34543e287a711961d5c7459247113d02b616d8d4501de0414717800d015a015c02a8023096635b409984c90c8e143c47c88f70cf2185c92988a9056e0ae41978147111245d419383ef01164e1c11a44b385b603fc6a242db80aa015c25982f3066e0b6c0ca8829020a38bc00688f710ca42da259c2db020a38bc006888910ca3b7216dc19505b60e940828e2f001a13e444484b3090613242708fd1109e23dc843880d090a1f1c8d688f889f30b6c1d2805700aa0fbc84342db90520414717800d00ae015416d82f307de0cdc36c819509f223dc469884f21624db2469c19526fa03bc430c369241a1dca27cc4f9020a1b647178025002e0f244308f7f03624d7227cc829020a0b6c36c819500aa015c17983371c5e234c430813101de06c49ae84f891a720a408282db0db2065402a805705e60cdc1f78e2f001a23dc4698483099242da469c12727811b6671780551a8a04cc36c80ff1ad91b6626480ef001a23dc23e86d885b7015416d8133001a22240ca8055026212ce07781051c5e19ec4148057057241d46dd8ddd24e10b6e00682db11fe041471788890cf6132434a880d0f8e12cc0ca812711a6138442788f7235a468c47c48d389660414430c1b109e112ce0828e2f001a222433d84c90d2a20143a790351a890b6e0068889020a38bc16d84c91db90b6e00688891052015416d8337026204cc07781951b910b6e00688f7020a38bc02c805700aa21844698e971d0e3a6416d84b3002a41ac48148d390c2016402b8f7305c212e479e486180aa218474a84b91ee9219643284db09aa2422432c8f7099e23ca082cff109de20a4082805500ae0fbc46e8fbf001a0bcc19b866f115221047008fe910c923462b085b890c3016402b805510c104167f886830cde02ac27681050a26414486b48878bca4b32430cf731d3920fe02b8e509053234441488e50bb620fc02c8017004635e40f3483f90c2015c6ef883e9053218402c8057110e20a4452cf071dca164c7894829802e008c46894430b1220a43478f9510c2221c02c80571b6d221e414867711a2218402b805511c2221c17988ef1d16186c36088a511d60aec46c8b0d1af637cc077847d026213944694b0d905213242698543109d23be2c48f6310512386468882910c2015c41f8d4903e617849568e8e905320a44684861907e23844688861009640ec477938511ca1bec18388051d161d3c85388a491c32184468938511ca4b7c75688ef0bc223841838e8b212a0aec452486190c24e8c427486191a24e14472882911b24db440287cf11a220fc58685e1083e2384382912f10c12c364688059161a35e44704b0d91a2016421288d90cf24fac26483a5161a18e430d88eaa7d723449f5882991de20a482753eb8b76225c7b153a389d6234296fc8d10bca13a4756528786560d2494393ea911b19e433d888c9f6f4dcc1bf495192a23edc60f85cd17653ede2e385c1175d25464e589fb0b7e27fa20ac4151c1225447db5079975a482c522428f8bfe181414793a2926b0a3449a4415882a4b7c6ff4ef99df21a7c78043a987860ea2271c5e309c53f162e08fc492bf19844af4fd58d16511a256c4e509590ba67ea82e88393157c0e485828db70ce483c86db0df5511e04e8357230d1be68dc8728830301c40c0400fa85e4b22005c6f9001e002a70ec06700da3872846c0692119116e299845aa88b0cb419054438bc2079aa20cfcf095d50fe336848d891a122c01841c7838e3d8431f49dd899e13644ee4eab88ae11e273ec549030e150a73bcf5108ce31a210ec1c304ee0872113c569044e1802739ce7302ea05bc0bd8eaa9ce739cc0b681771cf939ce73b8e72a87b) (q (ReplayFast.packedGroup 6 0x2e7c02b8055025e199433086bb188a066e86685fe825f1aac05586a9173e462c02a40ab80aa0d24097861b0156461a097c00d025e015c29485270a2601541a48d2706561ac43548643174e066c5da91051daa38ea0cdc00d00aa0d24693940e825f003402a83491a4e503c00685bb00ae14a429380550692349c354812f176a40b4441412f801a16ec02b85290a4e144c02a83491a4e0cac8168383032a220c082c6b10d522e9c5ca91052151015e02a834900ae015472e8149001a01541a486c91a4e0cac19e40578d521aac8818b9e80ab1ab43558b0100aa2c0c02b819526dd0156356805515da1aa458486ab160222b40828b0b025e1a24583819b0b8a268a0cdc6ad115a1aac58086a916120154576810516162bfc269812f0d122c1c90f8a8500ae1ac432786430c961a444058803101a1f743ac87c7134607cc98682e5050214e40b88340825f003430d80f5a2a603d2082c6ad00aa2bb43548b09243e2a1430d8683279e4f0c821810513462c1c1a881f3040e337434f8cd0820b13248334057801a1aac3568b0100aa2bb43548b0900ae2c2c3419153115a186c07ad18726e602b6159863c80af1ab43548b090d562c0430d8057015719847074057801a1ab43548b0900aa2bb43558b0115fe186c4569187280e1b0c1a9902d00ae01662dd888280af1aac3568b010d62190c28985211606134c71d40558c9e4ac4356805516161aa458487730c36410c19b905c80ab015435686b10d5e124402b876d25d1015e35686a916121aac580852100ae198c81940578d5a1aa458486ab19422c0202ac6ab0d5a2c0435886af15fa121402a8d750992207202ac6ab0d5a2c0457e86b10d5e03bc8d584c925d1012e2768542804b1a2488886c3066e183418686530be1008e314928280431aac7f1401783fe20c2006c0ad001a0c14385400d802e00340568055004616ec02b8021109e211c33c84d30d2220143cf81af004a04b41b8804b0c6e1b12012c0ef01fe34544214021801a008c2dd8057004a008407784b30992185c27c80ad108e210c420867908fa1a44402879f093e40941d283ab0db216144294025815a0bfc938888d10721b5415c80ef20e9008e006885b001a008c02c842724e1008e012800d015a016421284eb09ca0e9442792a9111a02ac402879f1086211c28882e2802f015c012800d015a03d49c580250bc216ec006802500ae03d400b802310a6079c0828e59100a1d3c9c6885903ea429c41e40f5906a4e244298f4b27c502be2c98f9a8157016434986950b763dc202bc00d10b500960069270804302b402a81bd025900360108e2f00ae00940108865015a06f400688f71aa620143a780ab1a8a03bc861876111520d0c16982b9111102ae6a988050e9e003405682ff2571015e0128021015a01544278057270213c49b68d6d100a144423e879f093a03bc0d7812e80af00849c9402580424e4c0108679004a02b4339805709f2151417f80ef001a1b6444482b920ea16ec0cd4025804202b4006802525522222012d345109d008602b8055002e008c07a8021004a079c41f8ddf09ca120c099402581ea0efc2f086d90b0d00863a880f50ce60fbc05680250046012c27293850bc202ac010856b230e0db435c40ab815a02bc055805506e50086056804b05fe139433980590042008c8bc82cf0cda12942114373825e46ac1b992b48ea303d433980ad00ae1b640cd4483815a0dd431b837b0cb21b1216dcec11e1e14cc785419ba2ba365207ac0ad035e02b419983ef109e1b6407a89210a22066c46586ad247e259c800860b090621f20cdc0f5124202b41f7870b0096213c8eb819b1ade1d420cdc0af015604a478c40f587de1c2c07a87510252066c05683330db20b6c1b886b900ae30d4658820b196d0b6e36c8cbd0d71066e05683330db2012c1f58363066e1b141c186370d720b6c0b88c77186a00d40cd4751815a0ccc3a886b88db3005c01186d903c11d4600b802322c63312385c0ad0666005c01186b922c632e236cc0ad0662005c01191630d711b5605684eb2515185e27584b289f313842594483815a008c3859189220e3b6a1f7c0ad05e706f484742e3a702405a16dc0571b023b1a098c32f1e9d041642b85db24e102b624182f305c60b6c05681050606139474584f9026225744b883ef126d04c6056810506060bcc16d84e51d1604c44b3893d1242232c2a685b588fa141e33e86ad214e0aec86d4131815a041418182e305e60b6c27284eb1d1613e402585c50df619dc40288030ec604c44988917117e11f435682bb0daa37cc2a58961101224ac8c341318cee02b4082830305c60bcc16d84e5105213ac74584f90b8a012c4478ed10c0e425446381310c36490a27cc85b10a6215c4218847107a396433b854d08fa1ab4416448385e60b8c05681050606120c42d885310ae396433b85bd0a9a4f8c40188351d1620f435682bb0daa211c9e3847d1085120e24182f3126213e424182e3126d120e17982e3015a0414181848312ba25c41f7c5cb07dd120e17980ad020a0c0c24185c50b82259a241c67d020a02b42418e8b109e0bcc18184f912ce22fc269943489f3041416d80ad1d160c0c02c84f91fc2507a27cc7d70fa61d5c40590a70df6232a241d17f05b50fbe17180ad020a0c0c4b886790d263a2c402923b1185) (ReplayFast.packedGroup 6 0x2ebc5d18bad148a144430482bb23ce41e45588337243104be006861b243a10e4097884118aa37da2d4c00f03ea012c29c883d108216a427c8617106a2ea230bc04b1702210c2888b8f174e185c23e86790a9e20b2421c4f925d1185e6a98b8e8b532ebc5d18617148a2eb428886090b51210630d8439227e383c0ec8661107f0a348c3483d801a148491b82de8b733ff42dc40f5801a0ccc30d921d0d72196407a412f801a02d405180b3025d20e6006868b1f4120d628890009063086c8c8482986ce086414b927687df0c1496641f583ea2c149e18b0707de2c140fa800f27862c1c2a6866f0d062bf44148b030a2220c43038b090c364072418c04b1c8d20a60068683280e22b4290899f22ed0fbe2e089a283eb2bf4582800f00962c2c0fa820716061db42888edd150a487c1a78b0920d6181c58385bd0cee43b2103c5210fe107d65858afd07de07d4581876d0a2214e45f78a1a83eb003434594070a42081c0fa85470d8e0e94313835f22e211321f7cb0b15fa012c54283ef16061db42888fd1100a36f429c8a1a87df0034456852105bd081e29081f5040e4a1430d84c9160e50cc584400f801e49a41f7451f8d06147a40dc54d05723d546df43ef801e0fbc57e87cb970e4f0c5c4866f1fd228f43e189bc8f8b003487a8525128a18f430d93f92231192e3418d69283a151a1f7c00f0cde012c7f483bf0f8a1f2c3258a411732182c1f7480d8576012c5d2880d171d192e32582bb08fe012c9e18a47147e203685387570cad1f2e341804b17362d14522850f138a380480083370c12461c5d647c580962c145808a1b2786143c3058b070ffa1f4438289a28f87429c36cd2490e090efe2769198801f003c29c86d915fa2e1c51e86d5170a4c5430583be8db3003c36c8b810f13132481c475181064d3a36cc00f0db22e8476e870b15591b6600785390db21d445d78a4b0c97182c32547518ea21e2430584f9243e3b7450347898a1e11fc025881b0ffa3e4c3dc8807074a399c8f394150a264a1493e8ab28dab43d436a4751801a0ccc35c8659204a240452286d50ea218245d6861b1012461c36185ff25f20d4c23280b71c2e409a3a8c50f0096479c558870b869e486236ccb051616286c30593a68dab003419986b90cb24de40db87f10a4a40b49ea93628bf3188431e4059855e4852007c00f15fa00865c38b8d0a7228f415d93e3212a16ec5f38b88801f14e4010800f17362e845208b990c164c548ed400f80b214e4010804b0a1e17e400786170c16400230bcd71174517e630b864b0c16292c52185f9147d15be2b78dcc8c97143c1df4617975e2e8c5c885f98a1e11fc6a98515100a1e7c3d9889c8b53012c7cb8d5b1dae2eaa29ccfe90cb2001c96092770396124c11dc23b27660a3436244939fd2001c90a443b866a022c98d81670856467a010c059009610ec24f853909f200845d08927173e124c8004021804215162649198804313e4025850f08fe46bc1d2844308561554010453980962e6c5d78a45175a143c3048c9b172113e630586071491127e30d82550c7218f424f852307c2179c8af84b38ac24da224fc61b0a8e440c361868b23dd120e00690f50992150c73e85490a4625149bf863c887b3fa40459203000e369c0ccd21522d101665858b0500b2286c3058b010a1e066497440599602143c23f843b160638e43038b091fd2022c0038059062110ee04581b11f6a149494943efa62a40021dfc04b20010dce19c8e0086db00349bc8df6862b0ad4171c0cf02c908be2e585bd138d06662678afe829711f46c14105801a4e1c0a58ca108720c7c98c86031fee01fc2244057845241f47a84055865e066469b404b845e012c02a81050cde4e3a025c0570a42012c082422f80aa0414341866f00ae079e30d81e6820b08bc3548315176a2e2c1b980570a42144c3548315176a015417180ef06da04121b9c0571cf201521b6c19510e50d0630d8e0e867b15843148e0e862b0c541178b81062a08bc27880550c36309c02b833d0cc2079e0f39186867b186c7078056862b015c18a85210cce198428285f903e90c5602b80550a42186c364880903ea0c546d642d38af619b2117c057090a48c402a82d3067a08bc006938702963c5a117c057090a08bc76c433d80ae08bc2428ef2863b156c40442d3845e015c8d584e70d522ed402b822f2356132435886af25d108be02b848500aa03bc117868309ce1a8425483a5063a16ec35886a90c9e1abc169875320621f4c8e685df17590c760068683090a48c43399439087219b418e850a863300342d442e38d621aa43578d75176908be02b822f0a422262117d063001a015c91880ef045e50e4242805505c6142c18c860485c7003402a8057246203bc117943905c50c7618e918685c710f49da8231101108be35886a90d5e2ed45d38b9509a635d2103c5210a8507d629086c283cf10e430183150d7104be21d93f280af015c6ac805481570d6431886c480af1aac0558ba100ae2d0c3548b9f00aa193c321861b230e4f0c4e0833706ae2e7455681f30c7a0b9414b905281571aac02b8b430d522e7c321861b230e0cdc769863c80af015435486ab0692015c0558521173e461c00680570156148435586a9173e148c29280550692349c1958665286208bc05b81bf205d02ae35580ab0d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17144db4b8b8b8a274a399c6ad0e6527164e289ee97133b5c11749c58b8a30424a9c1a3070108be720822f1c82254c4e241d983b2180a5c3c82d0c812d168828ba6964b20b431d4b0d8ce612143364b0590a61902576c6730e8622ba558c6190c71273644680b710a65002255c9cd09a62742254c35d016d0f161e284ab09520ed447743c5890e1d0c47783c5096116ce33388e10955158e2d985b108d2158a554c9bf099e26f2522c50f0a222c92521c007210128f632080cf0bd5273e87a85bb139d286e81e8548939f150c46e854892e304842a348bf81fe22fa3f6c4850fd9259e0c980b692c349f4236872292bb1ab46de493d8376230a49bc4eb124339f449e484b86864372418c357026120ae0a2943c901b11b442546358c6a18cc05b437f869e0dfa3f6c67320251d767e683668e671aa459a4657869a02da316d211170d17d619a85b9811605922b7c1d1204113e60db8c70864718ac31680b6802b16e487c400f801e005483483228473482411c4329858a06440c6832905f90c8e00790a5002a003c82a800f002a0c8c242931c8647257419189670e66012c406865709f22d045a1856f168d13e64ae8323002a259c41884f9101a003c39986570672139c43485bb0bea1d7441587ed053614349e448318d06186c8c389371d4d1cce0258aed16062a144d18a1b1602182c14d850d0d6a3fb439983371f8a41ac583482b9aee29223aec92112f90c8e4ae800f002a2d145828a45138a0c8c14d833906ce1b743ba821904361d745d693b126a22eaa40ec33910612036942893720d51fb65c784811019195e5568aab0576429c24087570cad17d66bb8b9e8adf120440d4323a0aa2ac20cdc61b230e440c332866103360c8a24fc21b0be9041e15c9094802b0054832800e802b041c00a8baf001e259c24f860b278e292a24fcba9278e03fc58582bb009640042868ba1090a210425787ed1769005600a8107a14a003a00ac00f1056041c305849f278e13e450d8a4310820aec5208a3f103a134c2408a470ade005240ed2851dda4ef224fc82b020e003c24f84e1103a2582083c82b001e259c9d3810712e22f9c2dd8f4692e32e945c9923d26d9041e2a68677020d259e09f800e92c343d416f87c58a461f12415cb050576003c09f8ba3172220ac9b6495da78e003a4a9c5c51755252610d926c928b22649fe80b6893f127c27c437f8d160bfc1bf47e18f9a1f84936493da7ae02da40ec485103924de0c98931a3d20d82496c6c9030a0bea495c1b303463fd441381471a45249e8d584ab09124992490c9c51346272415d934c922f0dd44794909a1ea22720a6d331029a241e29286c6920b1b1c93f86c4920705349d248ff887248aa32bc04b1566195c55548bf90ea22fa47ad1c91c3e4b0230ecba509a62e4a30bc6670cd6508221ec18b253504fe2709198801f10f400783491a4e04fc18288e48b53149427b9371113104fe007813f087913de15984f6827f0d24835813f0b520abc04e85e7279d16a61a48d2718e2470c2d481a31166226436245a98692349c63891c303462264241925b0cc218749f2413f8692349c19581b721860e0c15982ab0b52466c09f84f7905a22648c944838692185c8eb443d91fe13dc5c3843d17022e3426488f50906150c2a48a3d11ba16ec9f149018cf242ba21ec8ff09ee2e34007843d20a2197c1ad864b1dba2aa221ec00f09ee2e1c47a843c89ef13dc47fc66f20a2003a006c00d2881209e0068826830300340c048fd801a3eda47cc00d287d1236006848c91ef00349434771801a1dc2479c00d285923be00693b4876700341d948eb801a4682472c00d26ed2386006941a86ff00341bf42df801a0b7a46ec00d17f1236600690de879b00341e648d3801a4d8a468c00d2121232e00690e68edf00343b748c7801a39a2461c00d1de922fe0068efa84f7003413d484b801a212a457c00d260114d600685348be700342f948ad801a43ea454c00d22f5227e00693ae854f0034153489d801a4dca44cc00d2231225e0069374911b00347034345801a0d12445c00d1f41222600692c29107003499c487d801a3f5a165c00d059521ce006895290cb0034877485b801a47e242cc00d23b1215e0068d3e90a700344a2484f801a45c2423c00d2029210e006916c906b00347fb482d801a40b23e5c00d1ff102de00680b6806300340184743801a3f3a27bc4f7001e13c45c090510cbe0d6c6ab864b8d160d5c72b81310c2f4bac36244f7801a003c27b8683225213b487a8e7d212113de27b800f065e485c21ec00d0c2e0cbc35c843d0cbe196432d83a306b644a49bc9187101202dc18f902a8c2f003429088b31f4113de0068baf1202003c197861703622e4426786471aa603bc40288730d721e7c3d98b9b0cb2461427b46178a1e20f45cd45a9801a273a0fac573004341fc3eb400f804207d43e5802124d2008400791b703ea16a430b864b0e8613e402588348e87003c01091b71081192e9e18b8f08fa203230bd1b700962d145d18a450a22185c5d686090d6a1d0c4e2829b26b1185e341866f0d72461c19a8337138a0aec17b8a448b53148491b88390c9500860fa8021001e16a419986b901ea14e410381f5170213c430b884710862ed44168a4a908714444214847974e290c416c21b19d24cdc66246178096) (ReplayFast.packedGroup 6 0x15444484311838a345435483a9062239344544311838a345435483a90d2e20143a787c90c0e284456d8abf0622195416841c59a921a3c5dd400d801a07126a4cd150d520ea46a48d4d15b6181c8fe90ae9a9b134c26e8d4d0c0e2b2a6a6c6a9001e486c0778dc29a93345435483a91ab64f1c5084571874a15c2454cf7b157d194634986791151128632884a083bf2efc1e181dd001b077c006443b836248fc8bf808b089a47242a49203072a38fa03ecd6300fa03bc21d4d45900a1f3c9684d3fa262214c9e580b68fa31f4498b850f17f90c6e33293b306361b12693c4dd09aa2fb2691c0c500bd07868d389ad0abe35cc6fe81e097770f0c07f923f210e198c244844d02ba36c43c58d4d0d8d18b68bf8bbb0c59148629082de9a2b0ea49f44d0189c21f142a14beb9a02428c5f54d0189aa003a674c7dd0b3116de840903d0b6d33763e282de947b28f43e5431181160c42637c67b1c8a1a42633c3a51f75315e303854f1fb126b62f092e092a3082c4d648a995964f8c505435585fe22a2194c35506511f1629087c4845f08bc4a8495f81963aaa36dc6770db5131626984c4874311941d048018182200200bc565002d015e19680568bc7178c4af4ba38aba2e8a49ac0691c390c6e18d893485e30bc499e4c55890e3b62188c511062131163548c5691070ccc4414c2d8b963b42613c5d528091c460638710971f05cc6374535a4f614d25c5c6ad20012c9659292c89713182c9924b339c32386a437c7cf27c6153c9178a0b14060e9433c886e964b4b8ca1784dd149d2c3e331861695a72afc2888ada94a329bc2888a508c8b3eb43224abb961e143458847fd9576144456947d1a62e2f32322d13b17a115c63fe90af0fa2191433c867b0ae22b2a564c1b723d603749d2443b874a10ea559c6ad0d522a4a4eec51113dd0fc64ee83f11579277626c84d3157127167528abe936f13944ee49ad84e24b5a4cec66b0cca4a64a1343a9875214e41d48f4b000e41420c7c191031e1b1a48ec67b0cee2b822d4d0a725662a3a267cb270a2a2c7224cc4d920050fc62678ac8829305241f885090cd63bda1f8c1490a150ea61f883a90b7612641dd86411e3e418415a4499a0ca0fc61d483f109325044067891c893316ec1f886710c823c7c77843f189320fc226dcc27157d126624c85bb1339126687a85bb06661fc42d485250a462c921f8ced709323b5c07383f1138a136a4cdcb6d0a222d4226dc09d0d2a203c3bc8ed7135a26dc073868f0b7619049e6829703c60c1c6ef836709b60ce42de899a938b3b5c1d4833321ea16ec32092f10d720acc416865911fa227c0c6919b264d26e673f8e108b531b042d443f18cee0fc24d6c9b9135616f44d649b98b96171459949b7936e16f42e589b889332e3c3478b8b09322712554cadd0a222b0a508caa91422181c50a4aa98c12182c5714a3994723dbc5bb43df87be14aa4fed34314a218245eb49dd87763ba48de89dc893f0b0424f499d8c72189c320903d056a151c9b78a3c93131ab43548b3887e319e433d8acc87530fc41d48b8889b727f44ce8989135a31144dc43f187e237f45c443f187e23b5c197923f045d0fc676b8aa91dae136c76e83f089b73b5c969822f01ce173c2e184db131227f44d6899d188a327c4dc43f181ce26442e28ab2829b30b41f88ded080637e20a0c14d0282148486b412d822e04b25ddc4d509b62eea622c21b2081309e2878ad48b630f342d84c1d816247a2600c4810f5d13ae1ae868b120e138446840e789d60ea40734bf98d5a1aa45144befa5963df42878a64975b148c05b4ba79a4a44d43614ba3876e16024f8c68b1bc525ce020804502d11d76446816885eb15644b983932381039e275875d077a2e8c27582f501cd1d7627589f11745039e87a84eb277e2aa434586710d1e16ec4f8857d009241c41db88890cda039c19b835f0c8218e414b88990d8203442a384f107f61d745d340e7939e1a2c2dd929d0d8e11d45d6848f0056071c0734bada1ea16ec29488990c82033c22449f186ba27c217ac35d277e1a2c1a790f50b7627c402483b711120bfc17a49f18ce227c25d1c4eb0b764b8487a85bb06ba273c3458ba3120e4de405b864101a2033c9b7928e974713ac2dd85831746044434784f121ea13ac9df85bb0abe071c334868b05fa0d7c3208639113203445d64af98d5a1aa457c49f18b7619046b0844c86bb0d74313929c93bb404421049d593e214444ea44ab93ba12aa5d7c55b234d2e961bd854695534b4c5d28aa9099e4d525d2c5cf0b8613544ef42f5974a072417a4bad81ee4b1a5adcc6716b6133c5a74bab9a4a18e25d4cd7900824e442234ba7a6ae26c25cdc66917352e9617a82031ec20aac31d4ba3a1ea16ec439c587076e21ca5cdd2ff0b050ea687a85bb07720f0c1d4858111df157c47749078d160d7c48349f98a1a14445e349f78c1a4a724e7c5bb279d261e26c8bbc89d73b5c11784eb03ee261c76b822f09d713ac4e749879cca3b5c117861b173627144c385c5183a3b5c2e289f70c1214e453b49f78d1e471c9cc8c0117a9261e73289ab0c3627e476b89f70cee08bc5d186090a72261a5d1c6ad238e3a444e94b9b9cca3b5c24c85bd0b96186c4fe8607045e471c5c78c0113a92e2e26c8b8b27312e3e2de85cb093213644ea49b796ea)) (q (ReplayFast.packedGroup 6 0x87a097c3a50ae9041690e861b025e383c3338661020a461a323d3410a92286c42b86610d890dd64e783a8868b489426d864723110aae87a90090cbe196c1a241ab855648540d5837509ed0aae2a3861b242a226c29180ad055602da6e1c60d2311088611080b680af10e47a880570cce04121a2c229231e39dc8e983448953241c34588cb0d864a7429184a886db1a2c483861b243a0db230bc3570c2d33762b088ae83a34d440e88cdc8c87152c9ca45e38372034a2b2cdc30c86193c83a431b8b824ffa164c1d70635045616481148473159411c43a18cce0e82271c5e309c524ae236892a85bf43d416f475da4a21d726e4c6ab24a91cae064872a93e30d3c4f84d6182ea42321eec3dd1ac136f60dc8384880f101c6ad498d85720aec4c64dbb99ba24e49a84db185fe0d0c859484b85fe212a6cfcffd0965362e8d887d69b0706bc63840119d9a00426c0ccf51d19142603880750a1135ee80688269af30a5c1514b459c6a2d12564c47d1121185e30d929c86ef006c081926484730b1c91942378d1a0ddc11b8fdd047202d430b4903836e2b244814d758bc22e026b8c3371db535be1958349033535b6959905f0df5358e2a890da9a5b226c27b46478356191a68fc63d0a9239f40df88ca989b012c6268d1f07f234b26abc1a90376232a50dc2831435354e20f84f09a9b0a0c8644d498b7646541d441158d1604526a2c14d084a003a4c2c9850a2225fa537ca730c0e29ba132c06f0e5e0992680cd0117810996712826487bf18842ed83de9a2b0d7c254411586be045417e4d019c9e21ba66ec61b0d123a8400ac5610029326e21980b68fc31f849684c57a04e02da622cb311632132c59145af8436482c92b8c4487bf1a2494186c50b5e064c1ef4bffa41208ea462c35111892f067058bd8977f375c5e8486f97f6306c2658bde840b081443781c89777132c56241d5840a07440ea8808976f12ac4fa89e3099627625c6c61b229e17fc330883e893f182424f4ae387a6440256bc5bb22a20ea2011c023275520fe545883f072d159e1e9856695732f045ee83d317190e5e30d8397230d18c630285ff0c6247c2515c33914552ade35686a916792a2e7ee81eb0d89283e2949302872f4514361410f872e043a4fcc8cb0c01271633c867717e5165e2a68596804718a43448023226e1b124aec2191e21256e160833905cd25062888b2a924b2bcc2888aee921b27e45ff850f179d0eee1dd844c915347d431c47d9a0da0f9a2b3c54d0b2a1f642b94407a7da22a2119c5670466101a468cdeb1f4e0fe47d24747a5ce17fa206c6ab0d5a2ca2204c90d124a256c2658940880f10dc30243fba1ca0fea201c4090806104c203840d1bdd102620187470812100470447479bea103c7d8440b805a0f22201c7470816100c2028e0c881738142058fc08adf18649db856f26a112ce30c84b28abf157c2c2486f83a24c1c2ce458d90de36a22c5c58b0b1a163c7c7458b9e6e162c7a1486f9e6e0fe479d46038c02180c03a83188e8f3ecc7d784111be11cbe7758d9f04163c0237ccd9f1e460fe478e4651808e0f22323c1bf11310176138805c8bdb3c1c1fc8f0a8b4b15fc96e405d8186082c152874700b915c62d29222882b1be4968419f8182067a0a6c14d0829128e25185711d4637622d4d13323ea3a9a2bcc5d524cd15c67de83ed1ba51486397821689b71f142a343f1920e1a2c87a835d11a10c463e787e3245e4bdc39441c58cee19e45af41418cf23d6a006cd15001a1af468a800d15ba0ea4567867909a61a4440287cf02821acc554850d01fe2b5c8d483a5078615e45714141801a3454567867907522b742698691100a1e7c0a08ab5038a2b0c6c58ae30ce24144a1a8a92838b003468a8acf0cf20ea456e84d30d22201434793c7142a0274549895d17762b8a0a0cd15001a05048e38ac2828319e468a800d07522b742698691100a1e7c80b83a5225e285404e8a9312ba0784571400d801a05046fe81b10d1e43d491f82df26de148c29285eb060e057c0418db11132045c31e802b005a45bc7c3843f0bd905060a08d15038a003418884db112a1482188c13f0019050668a83a9028235143284141838a003468a83a9062206c462b808b23920cd433a867902ca03dc55c81410a1e051c56343119a0200320e2c3a91a2a00340e286a903620c445658abf138a191c64d80ef23922842188c6a90c0e42bc8bf8679221e3a0c55c41c59a2a0ea400684e10d5207143038a111a2a225466e41c59b8603bc2b884b0801b0c4468a868f001a16a40f08ab6820328242888a0e801b0c440e28d1507521a5c402874f001a37f404e81010a220fc2080d0a7150d00361d48d150d2e20143a7800d10dd03e689e8bbf232e03e408085f290df0f0c07f809d2352077428683f1a14e2a320eed0a71515003689e83c3100a1d3c0ee800d01de0b5a188c1c50d6634541d483110b523d1c5694311862207143598d1507521a5c4028803013a0fc43a7886f214e2a3a188c1c50d6634541d4868f062216a4569888f218916a68e38fc686232edc34b88050e9e1acc07f831118ae42ec69d85a8976f1acc1f8cbb715a50c4633c8f47159507160e283111a2a1aa41d483f10d2e356c40288030f3e37f43048d15038a0fc41888a09141611f480b8679074a02748148a031426) (ReplayFast.packedGroup 6 0x29fc91f82d7183e1d4c305940287f70fec20145a39bea21a2149c5a30526481a076c6670cd203b241bc0c1218d207646981b3016d0d0e1a192188f0b078c66442e9857207cc17492b28e8715642ea868523821e1405a829307c237022cec1f3086f4acc14d90aa846308c45a0859d15561c8c306834f0d1610dc5c9921f172a15443a190b311ee28fc37c8afe8e8708c45a0859d05fe2aaa37cc609251916764df859d172e10dc6b68b928b3b11745c882311682177c1f743f189920fc2118c231147e11746fe8b90846308c45ca859d15fe26fc2d9c29b2115167622e91a51721137e304881c8463186c22e8b910b3a086421b8b931d122e5c1188aff057626fc37d86db100a2aac3b1900f253908c622e8b911d122e5c2ce8437172650a41188d7d155635b44df445d8ada003a21bd3bf001d0f3637c92d91b39056e26f86730a923fbc0ad86b8841b0f4c106423781aa246a107cdd11e66083c7bb420d846e08e46ff820d1b5d08e6108820b1ea508de7b68dcb041e3cc2113c0c100c507fe06484788223014c03684590ded021e3cd8dee802f40448b58442802b0dd400a80870d1a005a043c5e30019005e00a8673002e1214832923110ea00340ff801724620054832800d090a21d433483cd11c2044200bc589010e199c2a580170b66238425783a5099211742ba4017a46a0cd443b8016810f43d40438875015619cc0ffc8af076a3154226815f0d71021e00a86730ada19ac86590f501561d0c0ff82271dd2021a113d2f521ed021e86590f50e8619cc9019051046e078c11c4017a7c6223c41b4015a14a02ac2b090490c324edc9a88e0f086e005c0438939044e176c00a42278ce621d466e40878ac2089c0434017a76e10dc2b086191c1e41244f28017010f0cd40438aec802b198c00a4e07981a2b640f989ec9437286c86748a389a6390a1a2c1b70a8e228c0d583331b5a228c1a280830a46149444e86c5016e0a2427c4345840e0d140db833302ca0634481923f07462b92702cac50a222b7a318c8ad08724c6c31845dd87521a4a1cfcdf10bba0e7a6fcc0a1013e0d826fbc5a123e937d62ef800e9be3114440b4def87da1c026f2c03700be4f740608ece974f06140c38d68873b0e745d34a1f8672287a1fbc41107ee37926f6c703260e18f2205c01b081537ae14390429bc3505c89190429bab01340298dd48b5702ec2d54d73a26647d43614c59a1260b5a5d4c52b0d8526b69918f612085244e3d984f481d706c49b791a50d1619c4254855b0466020c6b990611112043c33680eb1f3d23be6e783bd135a469c8b78ba90be518c62ad8c59087218c2256c5e1122612b41dc88ee8be337842f84de38ce21a2c30d9187063a1b0c8c6835f06ae4e7c2328dd989fe14aa6ebc5d313c9367e34690290ba6397c17a8049254535f63459187063a0d5c8114d438cf219dc5f64d31a2ca41c42c04d2784064bcc0e943b7876e0f1c4444d1f919618e238dd2d104361f343f090970c1a1c6c8934d0f97be144460d4ce393ea14444ec49658ce625924f2c68d26a224e475f496589be49141bd8d1e89af135c4e8850f13c9135e28689648997132c26b89be96df2d4c2888b6e995f2584295927c869b0ccc1a689528f470eac3d145678b7e159a651cb570a222dca64dc50f08fa13346a1483f909e099a3d1c3d30cfa405c81b87a30a261f7441f86c2977f11f433e926090570b141ab918e822304444154b71886607625b2c0830bd50c665b28318907f18349fd464796aa14445b846019b3e4eda191c3230c011876693861c86ef197c7f44087810e0dda00cc01900520f249b340ab815615b418a808b066a4b0450d90d2862b001c7f441e981160cd486992c08287198c333883e8157178c006856d015603f42b6868f0bc6003405590f5242a186c9e78dbb21024d0432385e723c6107c8c390610cc221944fc40ab8bc6003490a90812682050c19790511b5a066c32d8f91101202ac8e88314828721048f1925c81fb3ed40d8813f22fe43d41979051028603f40f4865f0cb6374c0418ef71195286e0448d7c91ff0c8c63641e9889211340b484370ca1073e0f481cb039d0c665a6850d169d0516339848511fe10e443a93871942051418c8e0f0d760a3a456c32f1ce2326a24cc499177d1d1e45687468bc70dd42f148fd890a210a456c1a303660ccc8128dad043e23f20a1c14301ee058a3a3d0f50e8d210e293937a901b0ccc0b493a501ee4cc23a3c333241e1ae41c08387204a3f9c14383531086203401580f70e8e10cc4564843a04a409c10f88428bc70ccc2f19009244a36b432f86f50a71208691283331b5a402432f86f5204a3fac04591c9274a0374410880da662383c3608ca08deb0ccc1a4835b2142475c40686c48dab49dc50d92c08bc706bc2f146c988d211ac36445e38daa0d4c87a86f504f6020c2f146338a4e18cc94146f58ada078c36a833306e232e435c46d586660d8c1c186d500de020c37a4c97911e12aa37ac6b91b5a1b1c362846d051218dc05b8be7279a32bc6718d0f032206346988c971946032437a46d586661b540b493a501ee375c04e88219b5a1b1c0c688209baf36b48c34dd384aa1804118803081fb03f49964db38106112264dc4391a6d1d2e30085ff0e96326a017c02f1b65286e0e5823a907f20fc404421f9196))) (q (q (ReplayFast.packedGroup 6 0x8645c44313a7de343a126c02500aa08f44cd87d10e7e145c19e814b048f1b542d986f483d7015411e81eb09ae145c25592390b7107f62f8912683d7009402a823d03d60c6428b8925214e1d5c4078b5b0d2d07ae359829b02021a4c37d864905a21d4c39887410426085c123824d03fa00cc2d5410185361acc402880f0e7a1d3c1a6824c804b1b3c0808055047a145c0f586b3193e03d41d4870b21ea178c0a58ad30daa19ec160821b1b8a18cc46287630fc600941898529026e315a39fcc110a222f52367cc9f0202015411e851703d60ccc6d68fe726ca1cfc3a3834f0d9d1d1e080936503d601542f1814b15a62474160869301ea1b3c40286d5066e1d8c9a5473f81ea0ea2394c055047a145c21e41eb993e07aa37ac9dd13a51b56609851117ad07ae080833320961ae402a823d0a2e10f437a80f51a1e07ac10d86d48deb04041998fe726ca36b436746d583c632d2367d4070d8a283c44146b184364492332c9f30a22275a318cc170a222f6a2ebcb150a222cb22dcc9a90a2226921b5c055047a027458b8511165d0d665438511151904c607393e282030ccc080904b180504062dc8c9f0fa10156080870b00a90406098805502020d644109009244a06cc0d1865b1196383a080c055026237f40808c030bc61f421acc13100aa4024912865d0cbe19644218a0f0dea0a9c36a414b92822c4a098c1010d9e01544c28a5b193e2942080d26900ab04041ac80550262052c28886311806328c1b58ac505922c644568b6317bd0dae080863106b20dac65145b98d6616e20a5c10106b204c40a580ab194638142eb8e05180604c402a88ad16c6306a0a5c10106b204c402a86310296306c60188311aee10f20a5cbd3180604c404580550d6222b493c843d074a19943e6833d17e203cc15d814a8ccb300c21c86b320e64edc079463182020d64098805503d116e644784d683d31acc7a341319bfa015421d813103d218c42dc8b2a8c6337f441887d08b7337f44dc923883d304c46fe843b13361f440068ad3115a0b2459541319bfa10ec4cd87d10a2204c40068ad3115a0b2458941318a2237f421d899b0fa201540f492c1052e16e434b82a3101e0cdc3bc813111ea2c4c077879c8b7326e421d41e99bfa16e418a81e88b7337f43e8833523ee051c29c443b97b2144460a40558876328c02a836b8a72300c19a81471a7604c42dc80ef066e065443040558876300c65190f5066a381431881471a7616e40778195248e1d3c3b9836906d60cdc14b939700aa4b04335865f0cca0b3421a87708c6310ec7028ca30baf0b2421ecb190a222cc221dc0e7087637f405587d088770ea4456853886b304045f785170d9e1ca452883591a920ea421c8db486b304043948a510d9e2fbc28b835905761cfc1de85d720c218c49b3843d087600346f9847b141e210c4a2473f82022fbc28b86cf06b20aec5928dcc8e531b3c359888f13091b3e52b851114e9145e456809c89772a642888a9e8943264c2888998891b4b04a049276820319bc08086b88807291455d41018d660cd420181010bb2177c4c2843d284a2942080c3350202294420186b3130a50949e1843d94e214445294101866a28cc20183350c820a5c73d8f15020110ee539851114a9100e197833506b328742888a22869b0b4416b82bf007b1de495e90bd02e212ec288803c868b1a14350430d899a25b20d3d2a70919066e219844881fb00345bf8aeb06722cf2079c1a7167603cc8d28c1e81e7069c59d9051034e2cec07e832f01e6066c1ab8ae905720d6430d8c19214a2f7428889750cb2196c361880918d217fc2328a1b063e29fc4468c2502c6182c7c140f3834e2cec079835b01fa0cbc4ba809d061a196400390a104f6028c4e640f3834e03cc59d430d834e414459d423385720b9207ec1a716760cbc119923f01fa21da164c33902cf059c07787610e9a1d3c84b87731052449a0b3c08b066a47240b381950a2d069e0d383090a71069e4ff82c9183e429c3a987410fa629fc30581a716fa16cc5c48c23043220242a589cf0ae50b2653f82bb034e2df44ff85b305a2308c3a6861b063a425c10c91271f960cdc94e8ae884670cd421d41a785922cec1a482331db60abc4ba81a7037209ea164cc9f0466016460f8c23061a10ac11982c915d20b0436783a526350c3660f8c2304660c343f28dc30e510c36818830c85ab1e9425042ab84de1caa119c2d5066629fc4ba8c9f183e0c343a9874d0e82425c155823323d6409403b8083263e0d1410c843d13f10aae16a8a7f184621dc1558b3a861b0b249598ae885ab0b544ba83331b5a1d1c8c3837124290b5616a8a7f18460b245748609267d0b5660c851120ca2f72164c343167606bc17f833312ea48641a6838706960a5c157887d056629fc8458c2311962dc20e5cd6b06ba0b244b0927d04762a2c17e819103963b6c4278d6685570aec10d93d1061a04dc19b8402846706dc119808b05564e9459d81371ae21fca119c1b7211e0ccc91f8c1f01de0b54119906317ba1ae45d986510756078c65f42d58666418c5ee8343115a2ba460682b908fe143c16a87550f4a1e2424e434589f20a5c0db833302d2472403b8a7f247e307c305824d0e7e40c495990a7068a212c59d4877a34a0e8c60f440389f206dc199816301de059403b8297055e) (ReplayFast.packedGroup 6 0x79471380511e7a36a40668ec9019e3cbc02a824d03f230c400181eb004b0134388802483f33cec0438f3708a6079471380511e7a36a40668ec90dd21e6c20b4087847e3cd40288f3d1b52079471380cd1d923cec29b80cf1e5e015412680a307260f8420d8f411b2e4eb437386e90da61e6c0fc895f010d08fe0288f3d1b52079471380cd1d923cec29b80cf1e5e015412683a5069a3794374879b12be37c47a18f3907363ff489a85a1085107960f28f350136028c02a80a106d63b2442d8f2f1b52014479e824d1e764e6c40886df0dd208f411f877b0f363b9479590e323023d0c2f485fd085e3ce20f2c09b01460154050836b1d92216c7978da900a23cf41268f3b27362044374823d047e1e6c7728f2b21c601240f291811e8615fc2fe831908a23ce21b5cda90066093461886e10dda0daa028c3591c4e014479b8da91e76114c12680b923be4e6a15fc2bf1c4d0dae05c807a86b3014402a824d0172033c6d48f2f069a3cd402183591dca017c9d680351e82392420f84a7010a16921accf3b00a23cdc229824d0172477a1a6cda91e6e093405c803700be1b7c37486e30f363cec0668ec9019e3cbc2298053049a02e499a84791e7214b48668eaf00d205b4388831398ba021e79986c11e8501de04386e880a301541268f3b0146333c4128f3506263d0403b8e27019e36a46cb8f2f22721b9c02887df1e724e442c483750ba101de02a882500ed0cf699a8f3880ef01dc2264313883a15c489940559e76028c04f80a1199e3cfc22a80550a6614bc7648f3d109e03446d48e271e5e0c4c79b8319083a37dc1f38b0f0b3d0c661268f3b0172477c1d843139e7e0c4c79c809f0142028c79d85331d92213c7138da901a23cbc22a8319047a08fc7728f2b0d3246047a185e904ea206488687988633027c05080a31e7614cc764884f1c4e36a422a824d0172345c3fc43139e7614cc76480d11e5e027c05080a3109e389c6d48455049a0e4418987f90dde1bac3c1877b121e145421643139e76093405c80a1047a08fc7728f2b230217a440940559e7e01541a68e268583046474342ab849a1b8c9cd405580aa3cdc0298f3f049a3cec06780cd1e5e3b241608f3900da0aac7a182750e550aae79c8391019a3b240678f2f1b52014c79d8f3f049a183418982ab1e690c4e22a80371be2353c3ca879308b637743bf878f04de0d62155cf3900da033476480cf1e5e014c79d824d06260aac7954313808602847728257230207942bf92da85830b04374879b06250b0679d8455049a02e416084788627093479d845506790b060668ec91b523cec12680b90626033c797826f1e5609d47a18da908063cea02acf3b1e7e115418c80551e720dac71380cf1b523cbc13a826f05823d0c79587950dc6100e04284410d323cd472885a686d73cfc1a6cda91e76115412680b922ae09349cd40559e761154126834d0f2a1e4c371877f0f1e0dac79780cf00aa389a1b5c27504de0daa1d8d20126210dae1268da906d64eb47a0436b9e86093479d85bb06f23cd401b838b06b310bc3f083b0869b093479d833d817211ca18ccf3b1e7e115415f8e27019e033479782c11b523b2479d824d01720c4e02687950f221b8c5c7800300bd0b06126851b1e750afe6d48033049a02e48a4424d9e76028c1f5824d1e7a10041fa8f35222e3cda126c58d014609348b58f34849b3cec123c4051b5107ae3608f3280ab4e6c6d4403d8d063a9c8a286c4804b1e4420b4021807a008415f8055049a091c010803d0582009415f805503d6266c10d92b3269a1d4c2dd87410fce4d647a4926c849b0ce47008665007a008402a8d931b0d091e126803d00420b6401282bf001a01542ef82471945093601e82bf00aa0c4c0f58be72116093414b85510c76183437c4313807a015401083391c020c4a0a5c2c102950c4e010803d05820afc02a866517ce27540a5c21b0aa21b747a484de807b015411e82bf013a008416c8025001a2494201843d0626052c2ef8ba30d0621a4a0384ef07c2309c1a685b903e600f421b43138042015415f82b906d64d342dd8055047a0afc04e802125661d4c3e98be7069a1c142dc42bf80aa08f415f851710810afe010802500aa0c64189840306720afa189c32f00420b648268c03015648fc3e842bf9c02135a010c2bf0042015411e87fd0a2e0d644208aa90b66128215fc021004a12ea126c02516dd07ae0128646807b0d342e38b030a222bf2010c02500aa08f401089cf013a00f418c8645049a100a01ec9cf0b76039c770802500aa328c1238728804307ac0108f15007909362d984d6807b009402a8ca318061ca401e80f3067a091e68785b319c500f66018729214e1d3484b87530fce300c3948055047a145c35988411a1e154410d81fc80431acc126803d180610ec3948021238900f601280550d6619bc82882470a9a47143eb8757214e0b4416b89250b720afc01e8814848f009402a823d13361f440a58841048d093602a86b3049a0c4c48680f30cde0d3415d90a71c061d4c1d2874109564d3431844ab8d7249e403b815712ba4c7a1a6c055047a243428b85d6862701549ed8773047a0c4c1a6809d0a2e0d5c314904318050d360128055124a16e493592bc86271acc02a90a70ea61f4c2b9854b0e820aec9a6802506260cf49a8831909ae)) (q (ReplayFast.packedGroup 6 0x472480391b52001479d8da91a723cd405f83eb0b1a104463183931e82113c8aa86f10f3611dc29690710bb20e4c1f284f080133ff49c883f3083a4eaa000c0011c4e057c09a40018002015479a8da900123b2479d80250a92151c412858c8013015479a8001029e06940db8eaf058236a405d804d00ce3cec0048f410026004422984511e6e3ce420d8ffc802736a405d9146802305d438387130f1a42248f2826d067e0b6418483611e6500260198411000b4e6c05d882280033cec0048f3d000214dc764811921ea3a1c79d80091e7a001479b84b9008636a2002c0c11e7600ec79a800100123cf429b8ec900223cfc0c380470006106c234910b0d12004a000c0111e7e00ec79a80091e760304001800502323a1c000845708a611447a18f371e72106c03a88d91e8201446cb86a70c3e0ea44fa400180223cfc002818700763cd402380091e7a0304001800109723cdc1c9841b226a1a2487a80138c6a03dc2d84001800a004c79b800102ea06b2009c0111e7e061c79d800308d236a487a80c5016e09b478281ac8003002479e8f3b01820fac00080130dbe348c6d440138f021c1c1ec8013021100166d48f3b1d92002406083eb004a389c0028132804b03240e640059b52004479f80091e7a3cec06083eb02aa3abc0b6828b0e3e1c7439286e30e2a1e6c6188005027613cc80580248023002479e8f3b018236a404b80111d91025e04b82c080230fac0088530812f3cec0048f3d01820fac0be84b71b52025c38380bd02123b24002909a812f0fac04b40bd8e0e50ec0d64097818a115429790f08077002479e8f3b00763cfc29784551b524f74374879b102d00fe9ee8da8807700ec7648f3b02b236a201dc3a500123cf479d80c101fe333c29b803b1d0e06446d4842308524f7480586df0dca13cc3bd80db0e420e7c7f880df1e721024757839b272213fc05e859f1c4e00fc444403b82de3cec0048f3d0a6e03fc145871f0e3a1e0c3a487150dda253c01d8f371c4e11a40aa8eaf01b2422409c93a91fe213cc29581931e6607bc19c8d5e80133cec06083eb0992049c08e8ec91b523a1c0048f3708323cd49ee86df0ef6038479f80df012e3aba070d3dd0dd21e6c2998455102d037e23490cd031a038479c4097a7ba1b8436f870721ea00dc79b816f009a03240018ccf19a201a406c8fb921121a0404b8b8f0f1a3cfc22b84511e863ce441a80df07363ccc16e81110d9a070401880451dc904461c6838f2139025e9ee86df0e0e4224374879b006e000c136809702223ccc0ff85331e7e11a44b3411186764e82004c1271d920474743816f1b52013479d80c901820fac2298801097e3cfc0f5841f21ea0444757806900121bbc37b81e51e5e073c8aa8e2683cb000c62e82731e8620d479941cf9b5201340938ec9023a3a1c0b78f3b0192030440084bf1e7e07ac20f81111d5e01a422983eb00121bdc13687171e8213bc07f802103ca3b941f582270dbe1c1c8448297008e05bc12e8441077a20dc8f281cf06764f241d4829e80133d041e58da90f061b8c9cd805f00c6389c0048d971bbe1bcc2c5828907b904466d480c107d643340c68f3902221b8c9cd81551c4d044687a80030f2a044413680b708da401c7a141eb823a3a1c0938ec91e7636a440084bf1e7e114c1e580c90182334479a8425006e4f741c483db0b761b7c37086e30e0e07ac75790cd088507ae40084bd098605bc02680c900d2036484486cd0586154c3fb87f50eb630e417241e587ba377a0e6c033229105660ac81ea8183079406081271d9103066d481cd1e6a3cec1238f351e764f74374879b01821c0479b8ffd067907ae69c8e26839b07340f2c0ff1e7a3fc45c041cd81fe07342c6800f09e2075e2ef92cc839b03fc0238399039a37f47728f3d0726000c6678e751e8236a420981d71b2e26f426589c283af3bc405a828907c5073607f804707323b9473a907109e21a1417a40439a96010c8028ec91f7206b60a78eae82bb3b240ae8135999e1ae2074c8570c7d0396229807b817e345c03d408782423a1a028c45708aa3d0c44b8f3e8007000c79f808700a23b22066c7bf061501460b98f3b0a6602e40ce80031e7e3cec1268010800741840018da8804b06b479b4003810e3b2479d80a3004a3a1c0b780031e7a14dc0218f3707260f8420d80510dca1c846a3404389722002001c0871d920094743816f009a000c79d80b9104a3cdc22982bf019e010c79780e50dc650ac79581d7019a01b40348f391d5e03a43b740cd810e3b244128f37057e033c797804d004a3a1c0b78f3b08a6010c07286e3019a0c4a072c0031dca01440e691d4819b021c76488251e6e0afc0678f2f1e76114c026824d0e221b7c7728051083e15fc0074025809a021c7648003049a3cec05c809f05e2039408b8f33058e00947248135006a209402f8f370dbe114c15f80cf0ede3cbc79c806d0e210096001809f01ca045c16382f11e66021c7648f3b023a4a5479e8f3900da11440b88f3b0516009438f8f2f0556033c71340878146028404f884f057d01566d48d391e7501466d4824d2736089c71380cf1b2d000e0288f3d1b52079471380cd1d923cec29b80cf1e5e013412680b9010e3cdc22980551e8609d44af91590f22000c01a878d1c9205b40aa8eae80ab3cec0438f3708a6) (q (ReplayFast.packedGroup 6 0x32431e81bd0f8a4782064d0f5113103160de82de8013125400480c51aae18f2062c6710d72156c68280090ce20dec2ad935b2079002690a855b26b619c435c800904be033c77840098ab64d6c24a819b0012226c05b4009889210e42a38549089a20941e192150ab6469c9ad86710d7212542f4809f01720ac415993bf063a186c9e792131d1215fc8288f8701d6385c01591e3060e045c6ea80091ce63c1c062827f019103160628f7881932ccc22f85930c25031613e8f991d363e3c75d845305c23582060d1f324b102fe2c58db6817b0f242264085810a051c82886b70cbe0c9a042c32f017a10e405f8189010a1ae432f90c11dee08ac22240bf8a06062205ed0510cba34da042c32d1b2202f40a486b9000e02fc1358263010a209c31e40bf817a0cb435c923f1b2202fc12b8448817f001c32f832d249a099ca228085106a18f205ecd91065a140c21880bf0d720cb432f80071dee4a941938859010a02f205fcd91086a10c42818075065a00ac00d82cd0a6a3bdc193885910a60214135923f0dfd02f6196826704d6113411288c6810f263c2e38aa280fb23441fb8fa307fe379a03dc67907862b5c451842b203d017e0f9800080ab1a1c827403f88fe01f201dc49910dd0096012805f17990096012803f1dc200ea012c9d10ada00fc3378025149e01545a785d9179e01ec9dd942511ce2c4203dc03b007e1a1c0128a4f1056461c5888337214e1d3c3b9905b242901560128a4f06620abc02a403b957a021c30a8025149e01ec198803f00760c1400082090e06098a05dcba30e85025e20c8c26810f0094527803f00f617649c5407b80f64f0c01f407b969e2f3c4e8803f157a19fc30a82b925661d4c3a687dd0eb24ec41728b11066e410c306831b234a2f3202ac03f035e0c141c3403b957a185434d803b007f0094527803f1bfa2f3201fcbd3007e02aa028c899231100fe5e9802101ce01445e886a900aa2c4401f8025149e4eec03bc67111cd015618480250a72293a028c61b17a60154588805f179a014410c9351179e19dc61689d080a301445a7805516224a7490a8337052e363a02fc0251bfa293a02ac0251056293a028c051162200946d88a4e80a300945278309055e0cc41a7896124fa1a2c1ae921f1db6061c0e5883e807f42bc33c8bb880770c140004025804a2d3c11e8915007635bc30d8b1113a200fc9df8e89179e2f4c33b85c5286a23bc5c0403f804a2d3c01d921f157a08f45e685e317a64f0c5e78d8b1fb500ee5e8803b17a60ea401f82bb21163e1414b8bcd277e2f3c33b8551286a1be43068d750c7500fe01d8bd307522f443548025169e2454588832b069241ac5e78551007e0dfc55e403f97a600945a7834920d62f3c33b89d125661854174892f0ea62ee43ee84bd0b3100ee5e88025169e08f4341803b0b76177c5e68b63157a0c04896871b162100ee01283ef169d009601f8025157a00ec58883390d5a00847ef89d08087154426f403f8c122f443058bcd007600949958abd16221b7410c831c8077009455e836300762f4c006867b13a200fc3058bcd0ab6469c5c285cf27cd00fe4e8803b17a6009455e888f1ada2f349df8bce807700ec01f8609279e2f4201dc03b004a2af40108e6e807f274414d8025157a08f42dd85df0bb22f3c30a92731fb500ee33786ab0d522f0c5e8868303cd009601d8b11004a185c5e8403b804a2f4411e803b05760b443a987d3279e4f0c2ef8fdb179d00ee0128bd117a6039c184823d27c62f346eb8bcf0cee3b42012c025162217a4354860900761a1c01083031d8a46fc3518bcf179a16ec2a88e46807700845e983a9215e0d5c8358677179d00e61d48900804b16cc4e84013881e3bfa008c9f516e6306c53a85b31661000e4c58a0125de26ba000cda900120fac0008e49006a3cec062805f0dd21e6c001833c80133cec0018f3900123cd41c58da9018a101422e877c801300241c983e120e200242349284801336a42c680011c9200d40018f391e6e116479d80c52625001603b93dc800700140128ec900063cfc0b98f3b0026000e0018f37004a3b2400880011c923ff400483eb083a4e447578da912ae13cc9d590108027009476480c91e7e00e401d40038002009476480511d5e05b4034803f00863cec0098f3500ea000c8978163065e015413680b703263ccc14082791e8617f47ee405587da114c0298d5080a3333c18b403f9e76009476480c9007d010e79d80251d920324232803f9e7e00e40b9803b8a66067201cc0131e6a1c7c371803e804b004c79a801100ea000c79d8da9009a03149ee86df0e26009401c8f3708c60e6c7fe841d1e820484743803b016e23640c0816b030a3cfc757870f1e6611540bc828104f20cfc7a185fd027a13cc21f403b80ea004479d80391e6e118c9c88ffd083a048474380131e6a36a49ee86e301623cec6d480c5009a000c01d8f3302f6188c02888650da23caa01dc29501d100e60098f351b524f74374879b018a004c6f78f34804b000472480d5010d004e2208005800a389a008c0051c4e110479a815d0002392479e80111d5e035c0b6907b1e75004600293211c4d00160088f3d1e7600047248039000a3ce4228807b081e36a2002c01318c636a40008e4900720012009c0111e7a3cec0008e4900723cdc1fa80e48023) (ReplayFast.packedGroup 6 0x922136c06900da07ec7e4890a84d71dac4174181810a233207ad2690302233441787670fce327c4b4917301ea25da0c0c32b069214040a38d37116625bc50783250d8a209c0c085fd1c250996934895884c3236c06488de840f487c1034131826202aa12ec2391039095e1a58656806300c41658f1a849b080c903855e81b7036c07942478ab20f7a11fc4d9178d08e60d18c70846f19bc341839c84572264821422790ae23ca0ddc1bb23b908961038789042b00341f882078222081c4dc868f170213241de8dcf234e1784210855d1755081e08884990c0e325a088c111044a0852088c21501de081c1d48b450aca181c5f593bf02221872112d06302be0eea10ac4c9040e0ea4113822524362d1410a8fbb074a12c2113c4dd09a6486c118422589920f0c25842178d160cb48be835722b6395c0c68d7b0d89081e2a28206842b406c00742078992008407f84b1042a1acc1d48f47040d085626e84d3238e08c2103c3c3208d07fe87988ee83f312148d484410a1507c60509379019224845b281efa79e485420f80cf089903c629280f1113507ae44c80b70d8a0a1c31e41e7851237aa0f2d0a700a9077e305856683af19240e7c0e70d2507362a692b30b82492a0e5c56d03c63c820e0c2d722820b543aa41bd9ade02720d6c4cd0f4506a630591092565025e78a84e70042177c04b84ef029634c40a684c90bbe4f3c0d4899313ae1aa495987570d6a37f4304897e83530e9433790170f4e1d5c1689051131902ee8d99016812f40a404b80ba833b02a447f419b810a21020b6c88702d905d60ba93a8831344f40ef41858c5631b20c1c6a9093d01ce0398264830306dc4954179866a34fa0a5c00f00f6052c4d8830502d9052e03d8dfd12fa05e44d193bf1d123c542ef89c70c3626440a589c882f3413403d416d83ae003a03dc07b13860024007407b8a5a270c4e5816d02f2003c9a989c70cee1a4c402874f214e268c04289c100f608c20bcc9cb02da270c4de84d90d2e20143a7800f0ce2414485389a282db16ec07383a9132215bc0078ad707864d1c76e416b8eea416a0b1c551177d05767848ade82b34f346dc40c187ae030205dc5d90176397a0a7c661234d04561d981151609052631e929d06be214a09ed1871e9a485209dc6730786098407c41398bda366209ac67d0b8e3632093c55b232e046650d831c81ef12148d4927902aa4e1a074d0510cb61d2a06ac6712011016e4a492572695015606a89a900b62cc402a93bf1655015602a8a8d0b964fa206ac9a900aa2cb4093805b9eca016a02ac05b01aa015459840d580b63a8407380e90042016c59686770a72288c9f18b2b0bc2035485786a9279e2cba074c05b01d22cc407b811916564adc02d8e591d422cb208cc05b01d22cc40739383165a044633b8c5881ef016c07784e51fde016a074c6872305035602d8609175e2cba02dc9a901ee2cc4074876d1606044459685c30cee1a4440187a910161f7439888050f3e008401288b911762c6c94483d3061a406429e83a7075a03540be805b01aa22e445d82370e121b3415e8dcc80b70f4c0f9859b042a084c2cc827508c2016c2a9908482234efc08e40f7823a177c07b8b2d1e2a044207bcb0301ee162408e85df16063b8458d88a907a63e346ff89a9279a08e41818a8d068e4aca07bc5c7135103a69e380e916622c0c4d4811901ee04d45968a2302720a5c14d8af301ee22f41aa41398b9e19dc34888050e9e0b4432a865305ae200c3d4880b0fba1cc416c88bb0426085c0f8805b16360f4c82c8595098e11840be8182826b4d4c08e40f781d22cc458189a90b9e04646378a8c81d304742ef83b91e2a03dc0744119823a04d45988f15026a2cc408e811901d104d609c8b02823b2c0c08e8b31026a04e626a8b1a826b2cac08e8b31160617249f18697144620143e78dcd0ca64d7c2ba411d965604747628b03165604745968687060641543528b1b004a008426487a282670a6c9ed8520824f2cc42e293e9151903a60938b2b165a139c4d488690bca03a2093cb2d151a177c2718b031a622c6c1e989a9279a440208ec9a901562cc408e85bb0b8217345968b030d0a473a08ec9a9151a2d8c59780ab16620474596943701d104762ec86191dc6371c31d41198baa044681f9029184e10641c980f78e863e02075c4e710d103a658185c7151a19fc0f990eb212a2cc4985875b0fb60b9495d859681cb285c5158a3a8193081c41e40c58baa0d12047c3430bc5005e9a485828013002434580e48013031406485df0a9200242a384db26de023c221857f0a46005c44d93bf21ea37b4074860d0c7a20b4183800d000203cc2c98f0681d3032400480c50a8e136c9b785df011e110c2bf889b21ea039435f86bb0c7a13dc1838f1281cb03142a3800926de17ac44d852309b643d4072863d0d8a20b406791e081cb0024062854726de17ac44d90f501c3020c44c408f811e3fea06fd2b315810326062936f1136151c87a80091479031633880c5019215fc40f844c81b72c2c5da8a4b01af154437c40c981923c7c3208541018a19c406b8ba52079035e12d923e81930314338854311ba19041bd86b904b6029a062c0c50bbe13b48da40c5837a06a40dd8e5f0012031406486390bc244cc06b929d001a37b418388a501e5035e0dd81a9018a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf4049806700d620bc032806d10be4c7c0d2855b0312465a036c06500ae1d8c417803109221ecc3a787cf012601a403682d705a24acc07786530caa192444280cd01ce06942ba8fd9074a1acc07b84fb116d01968528057811e024c070805701f608a418a927680af024c032805708721d8c3a787cf00620b440d280ab0ca64c6c073812e81c337f4047c0f50e7a023c03380e10206219c93a88448207038439e806700d64c7c03680690f6607ec4368763012620bc456885e81eb024c0cd91a501f503863d9809300d201b448c81fb0336250a049c10300620ea404980e122e5024e049880501e9024e3d98763020600c41d4806900da024c9f1808510f2251c47381fb0ce6247a070c7e5100e0382081c031011e0d8c00680f5100a203c3b187e30ef2040c12481b5066e0d5c04981810c1a41720dac103049203d440287e30ec600c40478363001a06d404989f7030106d60da8031011e0d8c006868b00123954194864a830301b40358180836b040c12480f5100a1f8c3b18031011e0d8c006806d00d6258c0d2855106ae27dc2fb410381ea20143b18031011e0d8c006906b06ae4efc0d2408f83ee023a048c1d10491023e0818031012206d42f188930cf6023c2ee41f7820600c404881b50bc6224c33d808f139e1a4a081c08f0062040c00481f7006201a442688510aae21220fbc091006201a40358085193e06d42f18d9b118106d601880e7011e024490f940b044a4a041244103a77e1bec124408f81222014081808f0ec606d40fb80310bc61d8c3f19173243e024a0fbc0311cda178a0dac0850349023e40287e30f661d8c018808f034a45cc049921f0bc5069641788c081f71ecc3b1806900da069441780fa834b1d8c41788b0811f00c4047832b00d201b44a181fb20c62462081c7fb0205062642f87b30e9e1cf4034806d00ce01ac12582d10d66182432a88c909f636d421c88b6820720143b181030fc601b40358723243e502c3068093049206062a885f682071d8c3a7882f2566221207dc1fb116d03360c488b0812720bc46440918062024400488e301560334034806b01250336048800911c614b4034806d11da09b48b988630fd24f1c3dc88d503f60982048c031012223b41d480cd11c603d44028763036a37f404e40f580620ea4070c2250d2d033696891b922e50246018806900d6024447180ab0127366c30b88a6812301a40358d9b234a229a046c5151f92120433e83d309a244aa018c06900da0234018873b0f62425c048882f129623340fd832f20c6248a018c08d012621fc01880f511e2019c004896924ea2172049c0cd011a0cd4018806700d6022c6fe896901c2252c04987b70fce45cc4bb822918be3fa2070c08b00ca051c81585f5126a386c0d28431044103360468031119a20bc3b487b9012603244a54093811a01a403681fb278e248a018c08d12b202444a580930f761dac13a808d006207dc45040c586b6192a049c069217e24fa048c08d04ca0602018c08d12b20194048887f0126233406280210a1a252c0458d3b092e051c08180fb00610316046806d00d6124c4bb8d5d1bfa25a2049c08d01ea0b24478409181ea02344788091119a0ce4700885c81230cbc046806700d64acc3a98741263e48fc4b4408d81ea031482691b70cde0234049809100ca01a4035868304d64a8412280e11ad23a9c4cf82811d7209e46fc8d8111863aa430d843f1d6e13cc29980cd0a3909e61af8278850317f4545427980ca02dc16c806900d6386c759884f019e0bb4175872c81c3091413591b70d0619bc034806b04f20a04821918701c20c0c75940e19c360194146852901c10a3697a8cf51ff50a0612291b704d609e470d819325421a0c032827d810607aa13cd2a10d0619bc54585fd2086064c6ec939e848b09ac34191b70cde091454585fd1d4e410c793939e848b09ac13c90cd1ad2267c0c5824506c109ae8db866f04d60c5c13e91b70d0601a4036806b1d6a2a2c14681d900da01a40358eb5236e1a0c30d8a8a84fb46dc341806900da01ac13e8eb5230e2a2a13ed1b704d609e6337831684d71a0c337806d00ce01ac7168935151609ac6b4904308de17ec147426b8d06019c036806b1c5a2a2c49a866f273e0a340c58f270c360bea122c06700d60c0c71541b5905e229a062d1b70189055e2748156818b0314274806502af15246c28e7d036a17943e540c589da412c033806b065e04fc1228265116222ac45a84cd02ae1a1406286a1118216ec1d58776848b01a4036886710be20bc3b487b903f603244364157865e22ac45a806900ce09243ec83d31c6e055c75e40f581ea147c135824501ea06dc15793d50a8d09b6033806b22e6467498f426b993e0914199806900d61ae40f18cb51b36326418f88cc848b03d40db8edb04ca233407a84f9052e06dc034806d00ce01ac43f824521061cec32a82b70f624e5c4a5851909f909966c9882e81eb0194034806d01ea0994136894b20ca248c0fd87b5206209ac466832b06fe4acc450426b80da01a407a826504da252c832892303f609ac3dd4275905e2332136d11f00ca0c1427784e704da24a447d891108fa239445b882f0eca1e8424d8c9f128509b60328305223e13bc273826d0f761dac41788e504da1ed43d687a1116222d4455847f0a2a126c18688c10af2) (ReplayFast.packedGroup 6 0x17845c080568317186c744831d0ab600240c58b811afe1784910418b863a4efc0048de3041239849c8861b0ab617a434783071cb600047c48f9b0b2609fc30887eb0dc6062c14185b683173d7c39a8dda816b02c405a83510c4e496a0b5c88f13bd056e0ad80e70d2e062c90f822482b7056c07382070d2d056e0e786770cf2039c34b868f02b62e0475089871a85056e0738697042a185c0e786770cea056c30e93c70c01056e0e7867501ce1a5c10a9187066e3a840e2921502b605aa0c5c68b26f2132410a861b243a461c31e88570a9106064d789ab026225ea0add031100e075c168403180621c42099c031187103e601886ca813300c404c40eb80621d12070c0090bcd023e04780f28137182c9ec40138ada01641f591b70026078c04d86830cde41ac2ec933b050e040c9e282eb01d64bcc100409ba36e01640ad809b0272038434f83cc81c303e40e5409b80b20fac2d44013830246dc00980590b7e038430591c50fae1d5c2b681e30266026c1f585a925662a744cb81a5158d06060c58180834b0a6c1e98efc830301641f58133236e060400980e10b5215b40f1809b1df206a40d28f1c835346dc2b6818103c63be402c83eb0266004c07085a901361a7c78381a587a6276c14d8b5881c3060400991b700b21a0c07090570d3e498c3f78021149a06b452c418b8992415a070c181236e260c2b681e30026153402c85bf02663784506930b00be19fc07081f30fb61a7c2cc83fd1dd506069e78059002616fc099809b236e06043eb875703164acc7708a9c831746dc02c80130b7e04cc2b681e31e060fac2d48f2107a6276c14d8a588027004c099c5d92481004e0c5809b236e01642b68b6914d2078c4f4813305363c0c0098ef8831701642dd924102b5062633e81de82ff182c92592b282db3bb4942409ba36e01641f586830ada447c0f1940d02b6026c052809f01662e9c1a9889f20860644899816d070a1a7c18093cd1d0a3c0a0b6c637025f3c8407ccf2507f2368a04dc66f013605fc984939d013605fc98480f9025e0ccc1c3409b8a3e05b409780a301360ccc43e4181a5a2302c535870513d505fe48490f5045504be88f817f037e1504097417f80b21a0ca06815b236e15b40f18caf1bc205b487a89171ca2260c4f481a9132d05b607c933282b717342df89e8829f062c0c68d6882231a7c25141038d064a1431085d90ac503e688f869f06e2190207bc0010d3e3d4a032c5c70b39016603380f9001e0194a1b8c091d42016408181110c2e03da088d4371d4203cc594854d17d22f2c2834103820650dc75080f3243e35bc56c840d1796206a081d21d1d4250dc0d589ed01e603dc1b6861714da1f0c594405981f2003c90e8ea1286e302402c924512ca485406884a901ed0166a1b8ea100b22dac07b868b0c2e2ca4853874f0ee604f207bc1d502050166a1b89ed1d4203cc02c921f1ade29b436c80f680cb019c07c800f022216ec2f285db181e302407989ed0c0e01943eb8757214e2ca485289ed181e181c07980650fae1d5c8538b29240a053c5e5881b03022b620a7c60700424f62097c471121235a2088c06701f2003c7b28c09136e04444a688ea82233a840798c0f0c0e481401087ff0fa601944f640f9801203e40888ba1277e168c74485df279e2e743128de909ce4f3c5cf85510b4613240b6804b170600841818aad04620ae423e8bbf02fe0e9498d8a4082231784419814f001243cc088824725fa03cc5368c0f0aa212b40108115013a2ca208ac609057616ba088c5e10012091c07d93cd1a0e040e07989ed060e017c56c40fb8bc24d8497881c7022903e607c80fb03fd03e65d0830502d9019e0338c9f01f103ee2f0938a81f30dd438585e327d22b52033c0fb01f2003c1ba81031d42044459389c50576019c83a411181560d740ad90631dd20eec1ba812f0dfa48546d38111087e1e740778c54825f04c4097410386ea040c59393e3025f14e451041038576040c5b38ea1212a2da2081c6ad0a723a8408180ab15aa301436d89e682073a841ba868b02320084081812f031213646ad81a514ce182460341a582623a7a0c4ca4d02622f12097d187242a0cdc14b86d7054619dc11f411986ba1a2c87a890710724de40f880b682072ff40988a6481f303ec07c85e1234e506497893cf1bf503e66fe800916862c045cc93bf173a19dc07c8b8309b248f434a40f994821a3c07c8119173e16cc03d40fb820637f4081800f01f600348bf821682074694007837501f600341ab906b025e040a0c0c357253a18941ae8e6b126d04be0f493e31c9e29aa081ca6716ce3014603930f13ce19dc30486fb020242ba07dc68f1d26185c0ea80ab060e2b54602805f13cd03de95981dc81eb203c37d40e183e6171c98593e0819b149c294882c815f149c42d409381e62b944d09425152902460798e0702ba1454047cad100be278a036cf9d0b1e3e2a035c06b1f5209ea035c2b31b7901a60dc81ea80cf03bc90d40658b82471202bc0af1f1100c60188057100a01940e7867704924efc033803100ae201403281cf0cf2039c9f1893280cf00c402b880500ca073c33c886b0062015c4028065039e19e4049806900d620ac6cd88b480cb019441d803100ae201433d86930b764f3c0494065812600c402b88050df6024202bc0570ec6)) (q (ReplayFast.packedGroup 6 0x1f44d94097810e2d4c04b8b551366170405dc08f0042393a04bc08716a626cc05d8a2d0e0a1f5c3ab8096817702ec8db8b568177056c402874f012f185c8538aee811f025c5ab80bb1532056c40287cf00122d440438b530b7a023c968836d16a902ee04b8b5700122d44043810716a5025e46b809702ae2cfa04bc00916a226cc043914316a601f454c408f80122d44516808f16ae021c5a989b30e0a1f5c3ab92b322862a62047cb51145a182c0438f5916a5021e835808706ae2bbc9e18b57247a056a043d3bf16a202ac9e18b5680fb15342e3867f26161d6c3ed904525764c32036c04b0b122cfc3418303169635cc1e98f07005e3eac251404b9366162459f85df1d1202fc77091f515322b8c5a540438bbe01060238027193e00340c593bf01220024076804b00860cdc0238009193e01041d2802701220084047806d0e9e1e7c80b92b31532282403e8ac280db023c025806d0cfa010c19b8047004e327c0068041074a2e6c0c593bf01221d6c3b987870f56025c82280bb259a21a411b8d070256037c54b8a99010e0f4c1868fc30a663b7a06fc367257a0a5c1068a068177285c95e8aa6812f1f6c3ad804b00da19f40218337008e009c64f800d0012411456e855115be00246838aaf1d12183409a408f8096011c0138c9f001a01041d293bf00120244010815d01ca21a2036c04b00860cdc0238027193e00340048041074a4efc048802101e621a468384c900da1d6c3b98097011e2a8c95e8a12811f0084340808f035608ca047d2bd0176294a036c74f0f3e405c06f404b80860cdc0138c9f277e012c5af89df159a297c15c82f68097327c01393bf0316011c006804b1a0e2e6c11b800900860cdc048802100da26544f08981136a3a2415c85510c1a137c04e89a680db01b454d8a0b159e01f614d860905f101b611885c703e644040ac83f91ead012e183808e808701b404280090122009c9df818b193e011c00680ed00da01041d28b9b0042012c0ae88692086183403e80e513be27844c089a7136a263402140e58012025a03ec009012e2652025c00d01da13cc01080e50d064b3443482371a0e35a48218a8b0252144c306812b024e03dc0258ab300fa058c0878a8714064bb45444163959e2ad41ea8ac2821f0aec2d9810e80fb2a4450985b315cd012e010804b1312058c03e81a9034901f619c807c82c7291c5d885b3160d012e15c81ad15c6012c0da81a502c62bf20dac3390a7e36ac76589571c9506b611885c700ca287c7a240f781ee06b451b93b916f62bdc8458da504223cb20d6c2b915f206b45788a2f01ae2d820d6cae31692058c59f40f7952e021c5518a9b07a603da093d0430c1a008409381ab1546281454180d7154906ae0f982b9168e2d7c5a98d6505a1049e6b485130042049c0d281ab150e2a4454283d5151106ae35481f303534afc51341a596122a4c5908ae31671049e6b485130042049c0d2829b214e1d343d48e7b156a2b9c567830d158506965248a6114fa2b8c50a412785761ab42d9810f03e60ce403e8a46821f28245f0816314150396006830701e6083c00080fd01ca07cc55385b3152903b62648869060e2edc093800080db327c0c58091001201b42c1866125e21b143638627201a14ac15a818d1b2a03b426486a1176d01b60238027193e00340208b9b277e0244004867122de41bc2be810f00da1b241f440ed808e009c64f800d00820e940c593bf00120244010858321ea198497886c50d8e189c806852b056a06446ca815d259a1a8409480ed10e5057607989e31342276450082b90d52058a093c0f302ba07cc039cbbb15a101062c392270b0245bc02085f2808b4bc405b88990c760a1c362403983e619f415c92b30ea61d343ee87590a75009e78a8127012200240d4803900e607fc6cf835d0afe01145c08027029741840a94073808e1a2c0d28a8b007201140d4800906ba02440ff8b811b3e009c0398d7303560934129872f029506ae022800906ba02440ff8b811b3e06a4013815301060114004835d012207fc5c08d9f0352009c0a980a300720f1c2bd8047034a06ac023868b151619c4336844911f211d40ed86c705d63c32039c15301460d7434586710c6e20b486486c3089211341d082d2804f009c913820313e2029c03941ab9a8211220d4c68b007206a42bf86710cd601047ff41a98cd243d40d4415386ba02dc13d89612681011634581ff1b3e02441ae8671014a0d7c72a8529030e064469382fd02a606ac022925e835719a40d4c3b70b0900e6345818b173600e406dc35f075d00e61ae81ff034a06a431c860d008e00243458a8b1b3e35cc0488b810042190486483fb189a08c406d803907523d7471e824122290106020844c83534bc487a8b86834b002434580471cd6395c1ab8329253a2264042900c831707249df81c6824f002404881ff09e102fe0e489ac81230f0c22183c30122011c843848508ea45846a040918cc60f0c843406d8d121a0c079868b060e1a6c05f80010d76024403640578d8a241402b4045808a3ffa02bc6370705011e093831d0ab6011c50d8584808f327c30d8e89063a00246f1818b00ae011c867800923f60c1c5c08f0c80af062c64f80568317186c7448009175e13c202bc0091bc6186c7448307063a4efc10480011cc24e440c580f3017e) (ReplayFast.packedGroup 6 0x3163178b70817f1ccc3e440bb817602041bb80c50a7102ee02880810042056c402809d0e9e009c05f87c9147227f406d8a6f09b202ec30390a7145102ee0738a2514f202ec8358621066e35e431e40bb82b6200c53b85510176297206dc15b100a1d3c09880d58c12429c59a40bf97f204c439940818076035405f835d120e00ec9bc8009066a05e47f4924d000e211c05b89730102434a06ad3790d1e02d490e8066817f43d41ae890700764de4347888b016e01ee064811916ca185c9e78dbb01c1019e30d86390c7a03c40f582270a9207440f780e080771a0c344803b0072198430d85ff0c7210cc9ad80e1243a24da01dc6591fd21a0c344868b007200ec06480b51796019c079807b240a19d414f80bf001e03541d585bf20ee0ae435e8ad119362b6206acae517ea0ae42668555213102fe8bf8038816b01440064067801200e201dc039001200e406486830d161a2401d80f317962b145ec80b513b100ee3458039015618b434580ab1dba2afa01cc68b0cea00ec01c80ab00ce1a54402874f017e4acc55f40678d1600e40558051001a00ec01086750cc2019c23f80bf0d2a20143cf87b3093a186c2ff842b09f613d42899103066e035476e8ada81ab3f245658b5d03da0ae469e82e6817f00e4345805100e7033400640678d16014400680cd0d160144006807300ce1a2433086591ca62ff46028be316ce2b541e988090f5e414410c9041099d01ee2a68551184101ce33086631c1e1aec6504039807201cc06686830d1203cc3458ac513b207cc33a8dfd17be01042a892b30b7617843a98ab919d101ce01c86830d1203cc01d868b0cea198c03980cd1bfa2adc02085bb0bc202fc15c80d513ea278c4c58a0100f626bc23e85510306372484c842b13da144c28240d581aa2c8c5318bfb05d2422c97780d705320a743078f0481ab0ae455b847d01aa2cf46b192b281ab11f40f980d514962a041e9855127be1f6c2cc40d588fa07cc85384370ea61d3439887591122084c8228551052e0cdc6c18b7e817f2b4405f8a94819b37f402340bf95d615442da4073807237f4023809c8073196401c90510d0627ec3418b370d162b9432c85390d7229ec199837316f100e603982b90d061a24079854d0072278c4ec8d59135e02ec6df40398d061a2407980b5179619342e0854d0cc202fc23e8b6300722f7c3068e0e817f1a0c34480f30b8219845b1834117f502d640d86af039901ce34186890d1619647f49051142e182c049403b8d062e04345803b044a02ac5d789b880771a0c5db868b016a01cc34480f30cc2198c066803b1012075410c805f060e02fc6b78bc1188a1ab46cd881b026e4e1c5e540cd8d062e040f086a90d062edc34480f300422f042e08e4c816b1a0c5c080b5182a17843458689279a010406a80ec816b00943418bf108fa1a2c56f868901e615b406680b5096e12e440d81f30d3a32cc66b8ce1005e44d2066c6830d162b7c34480f30cea0ba405ac68313e90296088814c813f08b4301405788ce036a028cc9f066636b419986b900a20d4c8c3870b0bc601441a980df0ce626e40d18333013e0294059889f031a0e0406683a900ae466c69a4051866636b41999063019a037c02880dd013a039487a83330d1e02d435c88990c7209ec05b86c50d8608941b8846519fe354c22140e5866606cc81380832521037606f8333019a1ae4812865921ea03940d99027010605a406e84830ea10396465821f1751014607281b324520142072cedb01ca06cc48480e5036602a402840e581ee0394051805081ef0ccc92640e5913a02041a480cd1019037e3de80cd01be03941a8834912061fc40418bac81cb06dc3de8d2d09f1037e0db87bd06a634b411c40db9b0210fa056c0ad0d89033606d80df21ea033206fc0db035e149c63886c1245202b6056889c81b7036c81980db0cc6328206dc08501b64024284865d0cb2210c36386c3113a0ab424640dba4fa327c7f38843066643d41d480db142236b4121889f01de06cc041816881b749f404285e3193e1ccc1d480c920ca008420340bf81aa011a021cdfd008502ee33e8ac88137134482c408f8d16036a043c5291ca901f69e3809080ef01f45f98dfd00ed01f603e808701e6056c402874f00ee277c44790a70c0e2c7c4158bf6810f46dc03b407d80ee46dc05580f280ef01dc5f980871276277c047807d228613b45668b6317ee15243419379044e485203ec9df14be01dc5f9808f010e078c305809b159a4acc03e817f0eae0084393409b8606415465d80210135023e043807717e616ec2e68d070461021e03b8bf314be03cc305816a80ef297c021807701e501f615c823d17da01f45f9860b026203cc8528b1f25661d4c3a690310fce425c0368be503361a0c02d8bf680fb01dca0980f280ef01dc11e809080ef2ef40048bed09b208f476e8027159901b6355914c8097021c5a9807d16a201b497e804a80db01b454c89b300fa2d440438b5316ae0c1c006820500bd01b603e8b51010e2d4c46b802701f601b4345808f004a2d5c073807d16a22d2c59f808716a60f4c2628b4d280e13c40ad88050e9e235c03b8aef0ec203bc05d822724be214a05dcb57010e2d4c90a863d16aa025e306814080fb021c5a9807d0b8226ca03ec097153202ac5ab80bb16aa021c5a99437167e))) (q (q (ReplayFast.packedGroup 6 0xa54427844c806303440028187004a11a432c90b521ea01a2016c0070c8100a6005800708361902012c00b000e190420d841d0bb64fdc31e8025000a11a41f586710cde19cc03c8269272200a4017809301b60184374879b005a2edc00393f70126036c31e85490062002c1f5800727ee036c03086e90f364cd46614031991e3364260893d1a1500b600583eb1a564cd46944025800a11a400580070ce219bc33981910c8218f420e807904d200bc014802d01b6045c0128bb719890096847893d01a1002e057800b001e00941fe840f1a350096005800f000e190431e8c4907ea100462183791881002e00580af1886003c0128c4107da3122012c6710ce6002c8908c34801702bc007800b004a1014916402580ee003a005c00b1a3a19cc33784f10ce619c400780251a320e547d580ba804b00142a08ca90a5a346c003863d19de030c02684511fe61e4401886c11a11002e3388673001e0fe400593f5198619c4017400b8ce219cc1ca8fab19850016012800b000e190404a80cb27ee038c6488c93083a107c64680051915038e06580070c8202541f580e3083e048c0908cf91a0633f46538c2b27b9038e00380cb27ee02541f5800b1a5633fc6998455023e046c6558c7d08f2436497d40cb804a002c617811318950256012800b000e18f4320866f0ce637dc04a8c2f189625c42784095801e19bc339810b09e2151c0908c9107f2323203bcd111a260fe46204025800e18f430686410b7619c401281e300ee03a430d866f0ce22fd400386b717f61f8410c83c080ef001c320863d0ce20094017807903c608f414980771a5e313c6798d2119be09c41fc845304160a8203bc04f02fa12fc03b407988d6446a03bc0071a3633bc6218cd500c61154138820b01d50096003863d004a01dc06d8269198e12fc6604077800e18f430686410b7619bc03b807901d203cc33e854d242a280418887db0b2a12fc66340798ce219bc339808113f501de00385f8804b001c31e86210cde19cc012808113c5009600386410cde19c42f3804f001618f406d921304d2331420f8c351986331c65b8cb5198232fc9fb817d08aa50ac3c18c288017001c31e86410cde19cc2648543004a2e041f585db176e01dc65c8cc7196e036c0be84b70d3a484c175826900f2330c22a80cb0016330203bc4c9004a19cc2a1866f000e19045c085db0ce202e42dd863d005e349421193d3074a01dc04a823480c7001c0714025800e018c01280e3a7ee032c61d40638992150c003863d0c8219c43378673192234bc0318c7b012a12d45c08d1b0bb611ac1f4802f1985018e08d8cfc804b009462780e30f2e1c840724025804a103c031852f01c61e543cb86e30e424e6c97d80ed01ea03dc092811b190103de63a811f18e503d60b9819e81db19c465c819718c1018e64a80070c82103c00785db0992150c0318d03000e33cc08d82ff18fe1a7401a805d19bd018e264866f0ce6340c08f8cab1abd0096003866f06c600946798c951a060c1c08f82ed195a0d9468640258992150c00386410b7614bc07187950f2e1b8c39080e5081e003c2ed840f0ce6009401086710cde018c9ee92fb05ae07043ab8c1501ea4e62072cc2f187a047c61981730515038e297845508ed03866aa8c8881b7036c61a820b1961036e0038cb681770df46614093817630d2003c0070ce2078c61a809301b602be7fe80af18a5036e33880db000e078c66040db8126003c33883f9000e078c66140bb806e32fa057d1670885024e87a8671000e078c65c80af012618dc32c83710d8902e64dc8bc0815f024c057828501760fac33880070c6e078c07082b5219202e46528cb9186a330c62d8ccb05de0bac026939b190632f4371816f026502be05d809307d6036c07180070c6e03848648ccb05b2329461a8cc318b6115c0578033198a14dc8ac40e38ce2001c0f140db8176024c2dd86710cb6196432f866f0ce60a1c141800703c60384994908f004233141128d00817706bc05d8287050a0394068c6590cbe438205dc0072079024e1f580930176034421382b301ca0b6400380af8ce2078c06d8c35194a04a409180ae817702ec07680e9012619c400381e3198203dc05980e31d4219bc07993cd265d03de32c804481db03a4049866f148602ec0039341229643a47b58ce501e502ee00380ba81d319cc04040e38d6e0bfc06d82ad054e095c4a94093812603a455893912216110a049c673010219c432c865f0d6e19bc076800705660bcc0f1829f25e20dfc02289090c722f9c36380e3197a09a477b8c8319620b8404940ed81da033c2248ea1272103b62d68a430cb202dc14382890d8903a605980a31a3d039600380e18cde0c1c06dc67103c632e205dc6710f0902be641859118ed003e0578043001d02be05d800f004e036c05780b481bf05c407c40dd81fe1d7206dc00f0176292c004923f277e0334048832f01e62ed401d80211616154408a40bb9bfa003a057c0cd001d020605d80b500a200ec30d91870d86064c04091e32429020601d80bb016a186c361918703264874894832f0102051ca0380b7242a02bc1714081817602d4197803b0c361b0c8c38193243a0204828921501d2020c32d80d110120f440b240bb8176185c29c80810176185c01d918706be186c361835d0c360764232819b0a55) (ReplayFast.packedGroup 6 0x4cec081906b250a188414882eb0092017494b846900b100c6005896b007e03240d88035027e00ec01793790062151a01fc079005e2cdc86a8003182a01dc853874d0eaa1ec43d287c700e22f6405c803e80e3022c19a80ff124e47240ca807080ef01dc59b82bb0006305430d807b238e2fd46dd800f01e602343218dc880f729ec59b82bb00162de401d9187066e01ea03bcb3700162de4610853900ee29ea03dc2f713f501e601a802f166e002c5bc8a7b0336308403bc5b313f501d6011833503360a7a038c4c9235a2fd200fc1f902c1006e25286508027007400d801f00260b3c247802480d301f40404057a38e0202000c00100ad019600093f080c700040e9406180022ffa02ec00113390166000922280ab0004628404f80024472026c001273d012600093c4806700048ae402d80024022012c0010cd9008e00086b88027007400f856a801b02ac002c051000a2d740288005154219ec007801316da137434a88030f5220143d98081001a008c00193c70335008e26e851509023f2482c842b276e2dd2002c051010200340128895000a00940408023214a2a3a011c00f00a20094184802d001a16ec2e1802315c100b6007802515b60aec26e8dcc804b014400685e9001e19ec0098025005a0ce45f586952082256c71988051006203c027816f0ec61d643bc830f12aa0d9c06c82710386087406387370e72427c3a4870d02ea042404c83cf180100b6012808100574f1c8528a24804b004c33d80510102003411e80ff17d61a5440287630f6648748528b8d028610ac8438441004a2c7402a8fc9028a000a012c3391c66472c1874013827e0202005c0011fc9000e00192690016000c015802c8017000c00980030086279c02c800b05720094533806505ee49ac6024025a36e000a005c0250016000a012c025000600ac8db8a668057010c00140258006010c4f386870056185c8c38025066e3802015c0010006010c4f38c070b66414401240038002000c024808100fa00ac56a815b101e1de440287e30ec61a2c0198b67278e299c0269051027a2c9c603821b0c1215440fe402b80b2000c02685c3009202049e38033005628c454e93db100a056a029c9071072148c03d89448057013402c80030cee170c349880f0ef2012404093c700fa4f8c506802b0d1604f2026c00301024f1c02c804d0b9200549f18a68809b0124001808100fa2b54602815b20d620141ab874f214e2c9a024c003010201f4026805300923b5c6024053800601642e493e8809b000c02c85c300934fa4001403580023fa2015ca6b000600cc006815b100a1f3c1d48a67245e0e942a7874f1006020470a83a31442224433c802a80670144001c00120a200cc02c8b29057601f49e38035181229b483286b316d6429c3a9874d0e9e1f4c3f390970ee64c1407986890006016c60740338066008401ac00120a21ae429c840d16520ccc53682bb16d600d40138c09006f182c937403596520aec5368ad906720bdc4f64033800200ec4a681b11fd200bc9bc85471fca00c607881eb01422d9403d8396805f0004828402d80262d9a015cbe302622962014c00111cd00960218b268017010c56a40078d16185c1ab8e55065239ac94e8625010a13ac295400589c20f142b4802b003a39f40dd821f1196027c05b40038d1204f2000c005000e18f4360802d0cba000c012850b000a001c31e846d001600a432f86b70cde0e0c847852b0322023c85a830719d633dc00080e1194d00b60128005000e18f423681870c4e213c2244025800a001c31e846d00ea00b431386c10a5202dc017884f000e000c01480250cde03440dc90b5060e33f46758cf7193a000467d8c6104e605dc10584530e3100be003800b0c7a0014360807508da00b42948627016e00a401286590cbe1adc33780d3070611042119329216a0c1c67c8ceb19ee0d64653803706ca0172016c42b000a001c31e846d0c1a19042dd80290ce219bc3398081242a10fc01780db13f610545004003800a1964038818d00061194016844120c207aa016c0050006140c23280070331000e2218003005a00cc01480db074a000c10c80070ce616ec31e860d006a02040184035800e4852019d0d1089100c6338866f14022f244fd4003800a002c012802907d6001c33886b700621b040018c3b188630dc6238c3f00a609c422c8c3503c63124133806302a2037c61940038066196c002860500621b0401a86b70cbe0c8400386b704c600a406d81370cde19cc0408002806b1adc00386710092078c04590d28067013435b865f0016009432d8029000a181401886c1064204dc1f5800700664fdc211803500c2335466d8cd308a609cc07c800102f6048c64240618052002c1f586590cbe19bc105827112a21d7c11e86e70da60a941b180032652003201ac00b004a108c014800500621b041f5800719e233bc6768ce7199a114c13b80f919d605ec0918c86806700d401b803318f205546324031800e18f2014c02500160fac00386410c7a176c149869d242630d46618cb7198247fc65a8cb9009a114c13782ef05d6320c65e817b01f100960038025005a18f40148293186900a6012800b005a10746258c49000e1adc3378673005230cc2a4853700620e0c1278d5e8063001c31e86c1000900a6003863d0052001423481870062)) (q (ReplayFast.packedGroup 6 0x2c01b8683001200ea00dc0370d0600cc35080012306010c01f8489090e1e2c889801b18d500fe98e80368067139c01b4001806e447c27380370d06447c87a80430066179434f800f0002028c0599161261211a413d91ed0946013c328840b0259000601b868321ea00cc88f869f0bca002c02180ad0c36000431b806b113a1124221807f007b013c1e4403387de00da00ec5a91a89002e0058035006e010c0f180191bc243d400e8033174e053c50781a726d602242264033806e010c0198683008218f431390f5020a501c05b90d720c2020c027844908ea223498e86510f8100ce87a80370d06501c0f380330c6e02b401e4033806e010487a8683280e089c0f380350086006431c86a10d4600fc0198d452192420409484490f82435a020cf65006d00fe032929e80470294129401d820a00dc3418061090a2a2c11d801d0916010c011825104b2362405e403b872e30748194039a14e1d4c3a687e7212e0aec02d403780321a7401a801900de002401b80470c36078c01d8661007217fc8e391bb045e179c7908eef0b263ca201dd21d0c3640cc8c38193242a0a1c8f180c5015900de00c806f002e154401b91c7012208bc0028069249600fa01bc01900de154400480210076010401b81150055010601d801900de0104024805f00160c1a020c01900de1544304804100a2035c845860d2485010600c806f0cfe4acc0e687530e9a00143ee8759008241142dd8337249e4c3201fcb63214e014200cd06b0bf20a1c0338ea102da4a14004803f00aa3b5c158801920c600849df8005249a02dc232819d088e319c00b401984b6397c00c846508910066429852b2462006202acea1007e188483585f9050e008c1b786390ba6078c0338449014e4d04007816d250a00242958c53219a021427f8139079a0d8409484f121fa015445f40678c4218f48358023050e097c1b790c8801343d400480c9027e00ec9bc80f104fa4a3a004c61b001200b431e802909b61f14154892c801301dc30d8009238e18e4038915f243a0efc9bc806680e30efc0384077a43a0efc01d937900e2019a012cfed004901d60108031a7b22e2c2e08036800b00140184073800a01d2008c005002101be00280f280db001455b4069800a0a7a02ec00515f501660028a5680af001451d4053800a2202028c0051529013600288ce8093001450b4037800a26ba015c0051315009600289ba802f00140178ab7167a0aec00b802b003e0092015c00500162dfc0178b3d057603f401b8dfd005500de0028017005e2cf415d8ab7004b00c401b85391501005e002800b16fe00bc59e82bb002e009407e802b95020bdc5004025800a002c5bf802f167a005c1648aea803f37f40134017802e002403e8020802f001459e801f002e008419b8005238e003c01893c7253a2fec540860d031241ac079401f800a25e406480030a1e2f7c9e38052802f001460d868b12f20aec00b86b3004214340018485210e21d41d283c3076a00c44448b0d05a2152c2bb40179716059c003c005004e0a7a002c005000e1a3c04080cd009100568e385e6800b007c00b8015000e3a4c002401f800e06142b090490c3205240038619003e4d44162866b0d1a013494e401f80ae001c0c2868d00b2007c2b08025002e00ac2b0868d0c3212cca1182550c7a0d0c2478d4d08161132015c007030a1a3402c85612092007c01284890c3212cc31e90ad1ba63534710401f800e061400f8081066a022c06e401f8ac2412405080b104460c8a00bc0070ac2397c2e99351002e03048674007810202d40ad88050e9e001c9e3801f013a079200fc081278e01dc05a400781024f1c003400d9a2a021c05b40078a5a02d40ad88050e9e001c00a809d001a017406a8051001a001c02e8a390102471c00780b502b6200c3d4801514f221c40158fd301de3154034806d00de028c041843f003e1132037c01510e202048e3800f00a20d740a982b502da297431e809714ed01b643891c7001e1a2c2258db31112054c586802502da2974001847b14ee145404d4069816a0d7434586670cd201a46d9815302da018c04740698102199c25780b50d16007c6fd90ff22c1007e04091c702b6203c3bc88050ec61a3c00f833720d639542f388dd0f81007e9678369026e065400f405d810214b404e91c7001e02d41ae805102b620143f188070d16005403680bf000643d42428a0f11fa01e443a80b7076a22240418449161a10ac2a5805d14f200ac2f78fd30c1a03bc31e929d05f6089c3e0405d816a056c02888050e9e005408090a715e900360488080800f001c006805d004e02d202ec0cd000d00366fe800780ba02048e38007001901760408069002a26ac02e91c7001e003426e80e72471017602e806f00e6005442a868f00460cd40294073801201be02e815b100a1d3c00a89ef234a079202ec05100e60054002917f13dd0056055815b100a039c00a808b089a0e940d040498c36471c0864015802a02ac073805d0f9e0124037844d02620e94917887a809302ac040801502b6201c073805d0f9e01242b6868f238e014c098807b023a28a4303922f00da0e9403c800280f748ec02e4079804646a40af844c802b15b434780810c36471c00a810c80ef1a3c038d0f500a50176402815b01550126040813f1faa02aa01fc6830bb2) (q (ReplayFast.packedGroup 5 0x41c48dd84428007000400585e5001e00d402181e3079a1a7c09c4001801616ec00c800900de00bc00d8035004e00142a6801109220084000800d1c8d00060048011092200840058001005e006c01a802706ba1a2c00380730c3604f4819800303b21dcc289847f0856244a008c00b005e006c01a8027000a0064008860b002a0162008c00b0b760064037802f003600d4013800d001200142a68e47002a0082006c0050c9e3da2000c02f006a002c00d8001001a017400c806f0b76015c01380050a9a182c0fa400d8016002401681bd00361a2c1ae8027069e1c8c4b0921f002e18dc12e4001806a002400580430bca0004008870b0026007400f868320660d7c0cd800c803f0cdc2dd8a39003e47143eb875703ca16ec51c91c50fae1d5c3ea87a5001e0b4432a849b20aa012a00fcaf5146a2ddc15d86b0803b0004008870b00261a0c021929d230e183400e8af5146a035c5bb401d8016000400880430b761c2c0098683230e28e48e287d70eae4a7430685e5001e429c50c818915e1004e000801100161a0c02185bb003223a45ba8a3715ee004c3058e03230e0e941af814a80272dd457b8d7716f500460048fd4800300bc000400d801214ac80680a902a5002e320800b0002007c00580010d163b0c0098009002200849e7800d00061aac0058001003201bc00280070061004e00580010d160ac497890f510a634541138e55031a17d2008d3cf278e419400580010026001c002801900de003400186ab0012004428680308027002c7708000801b002c000835d0d160064009848524624f3c00680230c820a5c1588063003a0c0c34587ed1c46003c6b9822f025d008e000813b004d0036345940706ba003200bc017000a014c01c804c8027002c000868b279e0d7400c864121ea008c2948045019e004c03184750891004e005800100264f3c004802700320094037806d000e01d400240258016000434593cf0c820a5c009802706060072011c00b00021a2ca03864121ea089c0098027279e002493e8e55004a0bac011402583c61a8c16d80108047190400580010d16501c87a8013004e089c9e782970012008400e83030016000401381e31caa0cdc004927d00da001c0088da1004900760f186a31bbe060400b908b0055004e320800b000243d4158868b280e34540438852801700a400493cf0139000600d80370d060064021800b000200cc0098f65007a007200dc0370d06002c00c8043000200cc00985e5001e16a401e80228003000400580370d06002400d8905174e24c486b401b806e1fbc01b84e7006e1a0c005800900364ccc0c780010d4203fc63540338002) (ReplayFast.packedGroup 0 0x2002c2f280190006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31802 : (runProg 6 (evenMask 217) (s31802,get4 s31802 0) p31802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R Z5188 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1829,Z5819,Z1829,Z1829⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6868 u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z287 78),Z4248,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1149 7),Z5308,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6174,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z7202 u18 18),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4492,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1427,Z5524,Z1427,Z1427⟩,⟨Z2334,(R Z6555 u28 28),Z2334,Z2334⟩,⟨Z3413,(R Z7518 u18 18),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5064 u84 84) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u128 128),(R Z5663 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2607 u118 118),(R (R Z6779 u18 18) u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3642,(R Z7746 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,Z5227,Z1051,Z1051⟩,⟨(R Z1865 u104 104),Z5858,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6952 u18 18),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4363,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),Z5437,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2161 u58 58),Z6278,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3118 u128 128),(R Z7273 u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z4582,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1495 u125 125),(R Z5555 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2430 127),Z6642,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3472,(R Z7550 u18 18),Z3472,Z3472⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z5100 u84 84),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u65 Z1703 65),Z5685,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R (R Z6803 u18 18) u68 68),Z2645,Z2645⟩,⟨Z3710,Z7769,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4142 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1086,Z5250,Z1086,Z1086⟩,⟨(R u102 Z1957 102),(R Z5998 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7048 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4399,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5468,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,(R Z6374 u18 18),Z2208,Z2208⟩,⟨(R u127 Z3257 127),(R (R Z7401 u18 18) u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4616 u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1577 u63 63),(R Z5589 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2487,(R (R Z6721 u28 28) u68 68),Z2487,Z2487⟩,⟨Z3531,(R Z7595 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z811,(R Z5130 u84 84),Z811,Z811⟩,⟨Z1754,(R Z5759 u107 107),Z1754,Z1754⟩,⟨Z2670,(R Z6822 u68 68),Z2670,Z2670⟩,⟨Z3758,(R Z7844 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z164,Z4202,Z164,Z164⟩,⟨Z1119,(R Z5281 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R Z6062 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z7152,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4446,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5494,Z1358,Z1358⟩,⟨(R u76 Z2281 76),Z6439,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3352,(R Z7481 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4678,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1600,(R Z5621 u107 107),Z1600,Z1600⟩,⟨(R u121 Z2544 121),(R Z6744 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,(R Z7695 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5161 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),(R Z5789 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2704 120),(R (R Z6847 u28 28) u68 68),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5212,Z969,Z969⟩,⟨Z1833,Z5826,Z1833,Z1833⟩,⟨(R u62 Z2781 62),(R (R Z6876 u68 68) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4322,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1165 71),(R Z5422 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z6194 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7220,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4554 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,Z5528,Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),Z6574,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3424,(R (R Z7525 u18 18) u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R Z5068 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5667,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6785 u68 68),Z2613,Z2613⟩,⟨Z3656,(R Z7750 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3919,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,Z5231,Z1058,Z1058⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5954 u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u127 Z2862 127),Z6964,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4374,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),Z5444,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2183 u110 110),Z6322,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7295,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4591 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1499 u125 125),Z5564,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2443 127),Z6658,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3500,(R Z7566 u18 18),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z791 76),(R Z5108 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1715,Z5691,Z1715,Z1715⟩,⟨Z2651,(R (R Z6808 u28 28) u68 68),Z2651,Z2651⟩,⟨Z3716,(R Z7798 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4155 u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),Z5254,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R Z6010 u68 68) u104 104),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4407,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R Z5474 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z6394 u18 18),Z2242,Z2242⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7413 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z641,Z4642,Z641,Z641⟩,⟨(R u127 Z1583 127),Z5594,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6727 u68 68),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3550,(R Z7607 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z5134 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5764,Z1762,Z1762⟩,⟨Z2680,(R Z6831 u68 68),Z2680,Z2680⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u118 118),Z5287,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),Z6078,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7157,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4452,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5501,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,Z6478,Z2285,Z2285⟩,⟨Z3359,(R (R Z7496 u18 18) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4687,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5627,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R (R Z6750 u18 18) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3595,Z7714,Z3595,Z3595⟩⟩,⟨⟨(R Z915 u90 90),(R Z5167 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1817 u107 107),(R Z5794 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2719,(R Z6852 u68 68),Z2719,Z2719⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,Z5216,Z989,Z989⟩,⟨Z1837,Z5838,Z1837,Z1837⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z6881 u68 68),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4342,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5426,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z6214 u104 104),Z2136,Z2136⟩,⟨(R (R Z3092 u58 58) u64 64),Z7231,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4559,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1471 u30 30),Z5544,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2360 62),Z6602,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,(R (R Z7529 u18 18) u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),(R Z5090 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5674 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R Z6789 u68 68),Z2629,Z2629⟩,⟨Z3689,(R Z7758 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3955,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z5239,Z1067,Z1067⟩,⟨(R u102 Z1899 102),(R Z5966 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2866 127),(R Z6997 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4383,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),Z5448,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2188 u110 110),(R Z6350 u18 18),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 Z3182 62),Z7332,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4598 u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u126 Z1541 126),Z5570,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,(R Z6682 u104 104),Z2461,Z2461⟩,⟨Z3512,Z7581,Z3512,Z3512⟩⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R Z5115 u84 84),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R Z1735 u38 38),Z5698,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2661,(R Z6812 u68 68),Z2661,Z2661⟩,⟨Z3733,(R Z7810 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4163 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,Z5271,Z1104,Z1104⟩,⟨(R u7 Z1981 7),(R Z6022 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z7105,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4422,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R Z5479 u107 107),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2247,(R Z6411 u28 28),Z2247,Z2247⟩,⟨Z3324,Z7421,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z680 78),Z4654,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u127 Z1588 127),Z5611,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2518 57),(R Z6735 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7615,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R Z5150 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z5770,Z1771,Z1771⟩,⟨(R Z2691 u56 56),(R (R Z6839 u28 28) u68 68),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4232,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5293,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,Z6098,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7166 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 Z450 26),Z4463,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1379,(R Z5512 u107 107),Z1379,Z1379⟩,⟨(R Z2289 u107 107),(R Z6514 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3380,(R Z7501 u18 18),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5634,Z1637,Z1637⟩,⟨(R Z2581 u58 58),(R (R Z6759 u68 68) u104 104),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3614,(R Z7725 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z924,(R Z5173 u84 84),Z924,Z924⟩,⟨Z1821,(R Z5800 u107 107),Z1821,Z1821⟩,⟨Z2741,(R Z6859 u68 68),Z2741,Z2741⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5222,Z1023,Z1023⟩,⟨Z1846,Z5845,Z1846,Z1846⟩,⟨(R u120 Z2852 120),Z6919,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4351,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1183,Z5433,Z1183,Z1183⟩,⟨Z2154,(R Z6238 u18 18),Z2154,Z2154⟩,⟨Z3105,(R Z7253 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z573 76),Z4567,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1481,Z5549,Z1481,Z1481⟩,⟨Z2406,Z6630,Z2406,Z2406⟩,⟨Z3446,(R Z7539 u18 18),Z3446,Z3446⟩⟩,⟨⟨Z778,(R Z5095 u84 84),Z778,Z778⟩,⟨(R u65 Z1695 65),Z5680,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2637,(R (R (R Z6796 u18 18) u28 28) u68 68),Z2637,Z2637⟩,⟨Z3694,(R (R Z7762 u28 28) u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4130 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,Z5243,Z1074,Z1074⟩,⟨(R u102 Z1905 102),(R Z5982 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z7019,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z334,Z4393,Z334,Z334⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5464 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2198,(R (R Z6362 u18 18) u28 28),Z2198,Z2198⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z7340,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4603 u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1554,Z5577,Z1554,Z1554⟩,⟨(R Z2475 u64 64),(R Z6716 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3522,(R Z7591 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z801 76),(R Z5122 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1746,(R Z5754 u107 107),Z1746,Z1746⟩,⟨Z2665,(R Z6816 u68 68),Z2665,Z2665⟩,⟨Z3739,Z7827,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4174 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R Z5277 u107 107),Z1110,Z1110⟩,⟨(R u7 Z1990 7),Z6042,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4434 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨Z2254,Z6426,Z2254,Z2254⟩,⟨Z3337,(R Z7463 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z689 78),Z4667,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u127 Z1594 127),(R Z5617 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2535 121),(R Z6740 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7628,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z856 65),(R Z5155 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z5777,Z1787,Z1787⟩,⟨(R u120 Z2697 120),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3784⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4239,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1143 7),Z5299,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),Z6138,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3021 57),Z7181,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4482,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1391,Z5517,Z1391,Z1391⟩,⟨Z2319,(R Z6538 u28 28),Z2319,Z2319⟩,⟨Z3386,(R (R Z7512 u18 18) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),Z4716,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1644,Z5641,Z1644,Z1644⟩,⟨(R (R Z2586 u18 18) u58 58),(R Z6771 u68 68),(R (R Z2586 u18 18) u58 58),(R (R Z2586 u18 18) u58 58)⟩,⟨Z3619,(R Z7740 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z938,(R Z5179 u84 84),Z938,Z938⟩,⟨Z1825,(R Z5809 u107 107),Z1825,Z1825⟩,⟨Z2757,(R (R Z6864 u68 68) u104 104),Z2757,Z2757⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5208,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1830,Z5821,Z1830,Z1830⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6869 u68 68) u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4314,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1158 71),Z5418,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),(R Z6178 u18 18),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7210 u18 18) u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u78 Z484 78),Z4494,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u76 Z1430 76),Z5525,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2336,(R Z6558 u28 28),Z2336,Z2336⟩,⟨Z3415,(R Z7520 u18 18),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z736 71),(R Z5065 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u128 128),Z5664,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2608 u118 118),(R Z6780 u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3645,(R Z7747 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,Z5228,Z1053,Z1053⟩,⟨(R (R Z1866 u68 68) u104 104),Z5864,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u120 Z2858 120),(R (R Z6954 u18 18) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4364,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),Z5438,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2162 u58 58),Z6286,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3119 u128 128),Z7275,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z582 76),Z4583,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1496 u125 125),(R Z5557 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2435 127),Z6646,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3473,(R (R Z7557 u18 18) u104 104),Z3473,Z3473⟩⟩,⟨⟨(R u78 Z787 78),(R Z5103 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1704 65),Z5687,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R (R Z6804 u18 18) u68 68),Z2646,Z2646⟩,⟨Z3712,(R Z7777 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4150 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1092,Z5251,Z1092,Z1092⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z6002 u68 68),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2938 57),Z7075,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4402,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),Z5469,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2209,(R (R Z6382 u18 18) u104 104),Z2209,Z2209⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7404 u18 18),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4627,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1580,Z5590,Z1580,Z1580⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6723 u68 68),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3534,(R Z7596 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),(R Z5131 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1755 102),Z5761,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2674,(R (R Z6824 u68 68) u104 104),Z2674,Z2674⟩,Z3759⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4203,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1124 u118 118),(R Z5283 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),Z6066,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z7153 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4447,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z5495,Z1361,Z1361⟩,⟨Z2282,Z6442,Z2282,Z2282⟩,⟨Z3353,(R Z7490 u18 18),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4679,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1606,(R Z5623 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R Z6745 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z7705,Z3591,Z3591⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5163 u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,(R Z5790 u107 107),Z1814,Z1814⟩,⟨Z2706,(R Z6848 u68 68),Z2706,Z2706⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R Z5213 u107 107),Z976,Z976⟩,⟨Z1834,Z5828,Z1834,Z1834⟩,⟨(R u62 Z2790 62),(R Z6878 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4330,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1167 71),Z5423,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7222 u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4555 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1461,Z5530,Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z6578,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3425,(R (R (R Z7526 u18 18) u28 28) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R Z5071 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5668,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6786 u68 68),Z2619,Z2619⟩,⟨Z3658,(R Z7751 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,Z5233,Z1060,Z1060⟩,⟨Z1871,(R Z5958 u68 68),Z1871,Z1871⟩,⟨Z2863,(R Z6972 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z327 71),Z4375,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R Z5445 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2185 u110 110),Z6334,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7298,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4592 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1530 126),Z5566,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2449 u107 107),(R Z6674 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z794,(R Z5109 u84 84),Z794,Z794⟩,⟨Z1726,Z5693,Z1726,Z1726⟩,⟨Z2656,(R Z6809 u68 68),Z2656,Z2656⟩,⟨Z3718,Z7799,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4156 u84 84) u107 107),Z88,Z88⟩,⟨(R (R Z1101 u18 18) u30 30),Z5256,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6014 u68 68),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z2942 57),Z7098,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4414,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R Z5475 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,(R Z6398 u18 18),Z2243,Z2243⟩,⟨Z3318,Z7414,Z3318,Z3318⟩⟩,⟨⟨Z644,Z4643,Z644,Z644⟩,⟨Z1584,(R Z5608 u107 107),Z1584,Z1584⟩,⟨Z2507,(R Z6729 u68 68),Z2507,Z2507⟩,⟨Z3551,Z7608,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z843 65),(R Z5136 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,⟨Z2681,(R Z6832 u68 68),Z2681,Z2681⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u118 118),Z5288,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),(R Z6082 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z7158 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4454,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z5504,Z1372,Z1372⟩,⟨(R u76 Z2286 76),(R Z6494 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3372,(R Z7497 u18 18),Z3372,Z3372⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R (R Z6754 u28 28) u68 68),Z2556,Z2556⟩,⟨Z3596,Z7715,Z3596,Z3596⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5168 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,(R Z5796 u107 107),Z1818,Z1818⟩,⟨Z2725,(R Z6854 u68 68),Z2725,Z2725⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z992 u18 18) u28 28),Z5217,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1838,Z5839,Z1838,Z1838⟩,⟨(R Z2848 u56 56),Z6894,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z310 7),Z4347,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),Z5427,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2147,Z6218,Z2147,Z2147⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7241,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4562,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1472 u30 30),Z5545,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,(R Z6610 u104 104),Z2401,Z2401⟩,⟨Z3441,(R (R Z7530 u18 18) u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z5092 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5675 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z6791 u68 68),Z2632,Z2632⟩,⟨Z3690,(R (R Z7759 u28 28) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3967,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,Z5240,Z1070,Z1070⟩,⟨(R u102 Z1900 102),(R Z5970 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2868 127),(R Z7011 u104 104),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4386 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),Z5449,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2191,(R Z6351 u18 18),Z2191,Z2191⟩,⟨(R u62 Z3191 62),(R Z7333 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4599 u107 107),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5572,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2463,Z6690,Z2463,Z2463⟩,⟨Z3515,(R Z7588 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u78 Z798 78),(R Z5117 u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1741,Z5700,Z1741,Z1741⟩,⟨Z2662,(R (R Z6813 u68 68) u104 104),Z2662,Z2662⟩,⟨Z3735,Z7813,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z6026 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z7121,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4430,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5481,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2248,Z6414,Z2248,Z2248⟩,⟨Z3326,Z7437,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z681 78),Z4655,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u127 Z1589 127),Z5612,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2522 57),(R Z6737 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3568,Z7616,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R Z5151 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z5772,Z1773,Z1773⟩,⟨(R u120 Z2693 120),(R (R Z6840 u28 28) u68 68),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4234,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5294,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),Z6102,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7173,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 Z460 26),Z4474,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1388,Z5514,Z1388,Z1388⟩,⟨Z2295,Z6522,Z2295,Z2295⟩,⟨Z3382,(R (R Z7502 u18 18) u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),Z4703,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z5636,Z1638,Z1638⟩,⟨(R (R Z2582 u18 18) u58 58),(R Z6760 u68 68),(R (R Z2582 u18 18) u58 58),(R (R Z2582 u18 18) u58 58)⟩,⟨Z3615,(R Z7734 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z926,(R Z5174 u84 84),Z926,Z926⟩,⟨Z1822,(R Z5802 u107 107),Z1822,Z1822⟩,⟨Z2743,(R Z6860 u68 68),Z2743,Z2743⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z5223,Z1032,Z1032⟩,⟨Z1847,Z5848,Z1847,Z1847⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6920,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4354,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R Z5434 u107 107),Z1193,Z1193⟩,⟨(R Z2157 u58 58),Z6246,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3106,(R Z7256 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z575 76),Z4570,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1484,(R Z5552 u107 107),Z1484,Z1484⟩,⟨Z2412,(R Z6634 u104 104),Z2412,Z2412⟩,⟨Z3469,(R (R Z7547 u18 18) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5096 u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1698 65),Z5681,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2638,(R (R Z6799 u18 18) u68 68),Z2638,Z2638⟩,⟨Z3696,(R Z7765 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4131 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,Z5245,Z1075,Z1075⟩,⟨Z1911,(R Z5986 u68 68),Z1911,Z1911⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z7029 u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4395,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5465,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2202,(R (R Z6363 u18 18) u28 28),Z2202,Z2202⟩,⟨(R u127 Z3254 127),(R Z7361 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4604 u107 107),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1558,Z5579,Z1558,Z1558⟩,⟨(R Z2477 u64 64),(R (R Z6717 u18 18) u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3527,(R (R Z7592 u28 28) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z802 76),(R Z5125 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1749 102),(R Z5755 u107 107),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2666,(R Z6817 u68 68),Z2666,Z2666⟩,⟨Z3741,Z7828,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z160,(R Z4182 u84 84),Z160,Z160⟩,⟨Z1113,(R Z5278 u107 107),Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R Z6046 u18 18),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z7133 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4439,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,Z5488,Z1352,Z1352⟩,⟨Z2256,(R Z6430 u104 104),Z2256,Z2256⟩,⟨Z3339,(R Z7469 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z690 78),Z4668,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u127 Z1595 127),(R Z5618 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2538 121),(R Z6741 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z7668 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z859,(R (R Z5157 u84 84) u107 107),Z859,Z859⟩,⟨Z1788,Z5779,Z1788,Z1788⟩,⟨(R u120 Z2698 120),(R (R Z6844 u28 28) u68 68),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3786⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4240,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1145 7),Z5301,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z6150 u104 104),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7189,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4483,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1392,Z5519,Z1392,Z1392⟩,⟨Z2320,(R Z6542 u28 28),Z2320,Z2320⟩,⟨Z3388,(R Z7513 u18 18),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R Z5059 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,Z5643,Z1646,Z1646⟩,⟨Z2589,(R Z6772 u68 68),Z2589,Z2589⟩,⟨Z3620,(R Z7741 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z940,(R Z5181 u84 84),Z940,Z940⟩,⟨Z1826,(R Z5812 u107 107),Z1826,Z1826⟩,⟨Z2758,(R Z6865 u68 68),Z2758,Z2758⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5209,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,Z5823,Z1831,Z1831⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6874 u68 68) u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z289 102),Z4315,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1161 71),Z5419,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6182,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z7213 u18 18),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z509,Z4498,Z509,Z509⟩,⟨(R u76 Z1439 76),Z5526,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6562 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3417,(R (R Z7523 u18 18) u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z739 71),(R Z5066 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1657 u128 128),Z5665,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2611 u118 118),(R Z6782 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3647,(R Z7748 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3903 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,Z5229,Z1054,Z1054⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5899 u18 18),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6955 u18 18),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4370,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1207 u56 56),Z5439,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,(R Z6294 u18 18),Z2171,Z2171⟩,⟨(R Z3120 u128 128),(R Z7283 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z584 76),Z4584,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1497 u125 125),Z5559,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2437 127),Z6650,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3475,(R (R Z7559 u18 18) u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z788 78),(R Z5105 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1712,Z5688,Z1712,Z1712⟩,⟨Z2647,(R Z6806 u68 68),Z2647,Z2647⟩,⟨Z3713,Z7780,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4151 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1097 u18 18) u30 30),Z5252,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6003 u68 68),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u57 Z2939 57),(R Z7088 u18 18),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4403,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,(R Z6386 u18 18),Z2210,Z2210⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7406 u18 18) u104 104),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4631,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1581,Z5592,Z1581,Z1581⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6724 u68 68),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3545,Z7603,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z825 1),(R Z5132 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1756 102),Z5762,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2675,(R Z6825 u68 68),Z2675,Z2675⟩,Z3760⟩⟩,⟨⟨⟨Z194,Z4206,Z194,Z194⟩,⟨(R Z1125 u118 118),Z5285,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),Z6070,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z7154,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4450,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5497,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2283 76),Z6446,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3355,(R (R Z7491 u18 18) u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4685,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1614,Z5625,Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6746 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z7707 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R Z913 u84 84),(R Z5165 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1815 u107 107),(R Z5791 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2709 120),(R Z6849 u68 68),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z977,Z5214,Z977,Z977⟩,⟨Z1835,Z5830,Z1835,Z1835⟩,⟨Z2825,(R Z6879 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),(R Z4334 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),Z5424,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7224,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4556 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1469 u30 30),(R Z5542 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2351 62),Z6590,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,(R (R Z7527 u18 18) u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R Z5088 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1668 1),Z5670,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,(R Z6787 u68 68),Z2620,Z2620⟩,⟨Z3661,(R Z7752 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3939 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1062,Z5237,Z1062,Z1062⟩,⟨(R Z1893 u38 38),(R Z5959 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2864,Z6976,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z328 71),Z4376,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,Z5446,Z1222,Z1222⟩,⟨Z2186,Z6338,Z2186,Z2186⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7320,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4594 u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u126 Z1535 126),Z5567,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,(R Z6675 u104 104),Z2454,Z2454⟩,⟨Z3505,Z7576,Z3505,Z3505⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R Z5110 u84 84),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1727,Z5694,Z1727,Z1727⟩,⟨Z2658,(R Z6810 u68 68),Z2658,Z2658⟩,⟨Z3719,Z7801,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u18 18) u30 30),Z5269,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z6015 u68 68),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2943 57),Z7100,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4415,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R Z5476 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2244,Z6406,Z2244,Z2244⟩,⟨Z3319,Z7416,Z3319,Z3319⟩⟩,⟨⟨Z651,Z4644,Z651,Z651⟩,⟨Z1585,Z5609,Z1585,Z1585⟩,⟨(R u57 Z2509 57),(R Z6731 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z7613 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5148 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1767,Z5768,Z1767,Z1767⟩,⟨Z2682,(R (R Z6834 u68 68) u104 104),Z2682,Z2682⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4223,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6090,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7163 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z436,Z4455,Z436,Z436⟩,⟨Z1373,Z5509,Z1373,Z1373⟩,⟨(R u76 Z2287 76),Z6498,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3373,(R Z7498 u18 18),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z4694,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1633,Z5632,Z1633,Z1633⟩,⟨Z2560,(R Z6756 u68 68),Z2560,Z2560⟩,⟨Z3612,Z7716,Z3612,Z3612⟩⟩,⟨⟨Z919,(R Z5170 u84 84),Z919,Z919⟩,⟨Z1819,(R Z5797 u107 107),Z1819,Z1819⟩,⟨Z2735,(R Z6856 u68 68),Z2735,Z2735⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z994 u18 18) u28 28),Z5218,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1839,Z5841,Z1839,Z1839⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6896 u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4348,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5429,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2149,Z6222,Z2149,Z2149⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7248 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4564,Z531,Z531⟩,⟨Z1475,Z5546,Z1475,Z1475⟩,⟨Z2402,Z6614,Z2402,Z2402⟩,⟨Z3443,(R Z7532 u18 18),Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R Z5093 u84 84) u107 107),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5676 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R (R Z6793 u18 18) u68 68),Z2634,Z2634⟩,⟨Z3691,(R (R Z7760 u28 28) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4122 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1072,Z5241,Z1072,Z1072⟩,⟨(R u102 Z1902 102),(R (R Z5974 u18 18) u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 Z2869 127),(R Z7017 u104 104),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4387 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z5450,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2194,(R Z6354 u18 18),Z2194,Z2194⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7337,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4600 u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5573,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2465,Z6694,Z2465,Z2465⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5118 u84 84) u107 107),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u102 Z1743 102),Z5703,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2663,(R Z6814 u68 68),Z2663,Z2663⟩,⟨Z3737,(R Z7823 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4168 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,Z5273,Z1107,Z1107⟩,⟨(R u7 Z1986 7),Z6034,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z7123 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4431,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z5482,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2250,Z6422,Z2250,Z2250⟩,⟨Z3327,(R Z7446 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z683 78),Z4658,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1591,Z5613,Z1591,Z1591⟩,⟨(R u57 Z2524 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3569,(R Z7623 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z853 65),(R Z5152 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z5774,Z1779,Z1779⟩,⟨Z2694,(R (R Z6841 u28 28) u68 68),Z2694,Z2694⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4235,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z5296,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6110,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3018,Z7176,Z3018,Z3018⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4476,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1389,Z5515,Z1389,Z1389⟩,⟨Z2316,Z6526,Z2316,Z2316⟩,⟨Z3384,(R Z7503 u18 18),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,Z5638,Z1640,Z1640⟩,⟨(R (R Z2584 u18 18) u58 58),(R Z6762 u68 68),(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3616,(R Z7737 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z928,(R Z5176 u84 84),Z928,Z928⟩,⟨Z1823,(R Z5805 u107 107),Z1823,Z1823⟩,⟨Z2744,(R Z6861 u68 68),Z2744,Z2744⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,Z5225,Z1046,Z1046⟩,⟨Z1852,Z5853,Z1852,Z1852⟩,⟨(R u120 Z2854 120),Z6926,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4356,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1194,Z5435,Z1194,Z1194⟩,⟨(R Z2159 u58 58),(R Z6254 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3107,Z7258,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z576 76),Z4571,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1485,(R Z5553 u107 107),Z1485,Z1485⟩,⟨(R Z2425 u63 63),Z6638,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3470,(R Z7548 u18 18),Z3470,Z3470⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5097 u84 84),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u65 Z1700 65),Z5682,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,(R (R (R Z6801 u18 18) u68 68) u104 104),Z2639,Z2639⟩,⟨Z3707,(R Z7766 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4134 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z5248,Z1076,Z1076⟩,⟨Z1914,(R (R Z5990 u28 28) u68 68),Z1914,Z1914⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7032,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4396,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5466,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2204,(R Z6366 u18 18),Z2204,Z2204⟩,⟨(R u127 Z3255 127),Z7379,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z625,(R Z4614 u107 107),Z625,Z625⟩,⟨Z1559,Z5582,Z1559,Z1559⟩,⟨(R Z2479 u64 64),(R Z6718 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3528,(R Z7593 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z803 76),(R Z5128 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1750 102),(R Z5756 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2668,(R (R Z6819 u28 28) u68 68),Z2668,Z2668⟩,⟨Z3756,Z7830,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4183 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,(R Z5279 u107 107),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6050,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z7145,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4442,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,Z5490,Z1353,Z1353⟩,⟨Z2259,Z6435,Z2259,Z2259⟩,⟨Z3341,Z7471,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z692 78),Z4674,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u127 Z1597 127),(R Z5619 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2541 121),(R Z6742 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z7683,Z3575,Z3575⟩⟩,⟨⟨Z897,(R (R Z5158 u84 84) u107 107),Z897,Z897⟩,⟨Z1790,Z5781,Z1790,Z1790⟩,⟨Z2700,(R (R Z6845 u28 28) u68 68),Z2700,Z2700⟩,Z3789⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4246,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1146 7),Z5303,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6154,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7193,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z4486,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1393,Z5522,Z1393,Z1393⟩,⟨Z2321,(R (R Z6550 u28 28) u104 104),Z2321,Z2321⟩,⟨Z3390,(R Z7515 u18 18),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R Z5061 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,Z5645,Z1649,Z1649⟩,⟨Z2596,(R (R Z6774 u68 68) u104 104),Z2596,Z2596⟩,⟨Z3633,(R (R Z7743 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z943,(R Z5183 u84 84),Z943,Z943⟩,⟨Z1827,Z5817,Z1827,Z1827⟩,⟨Z2761,(R Z6866 u68 68),Z2761,Z2761⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),Z5210,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1832,Z5824,Z1832,Z1832⟩,⟨(R u62 Z2777 62),(R (R Z6875 u68 68) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4318,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1163 71),Z5421,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6190,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z7217 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4506,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5527,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6570,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3422,(R (R Z7524 u18 18) u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R Z5067 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u128 128),Z5666,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2612 u118 118),(R (R Z6783 u28 28) u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3653,(R (R Z7749 u28 28) u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3915,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1056,Z5230,Z1056,Z1056⟩,⟨(R (R Z1869 u68 68) u104 104),Z5939,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6961 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4371,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,Z5441,Z1210,Z1210⟩,⟨Z2177,(R Z6310 u28 28),Z2177,Z2177⟩,⟨(R Z3123 u128 128),(R Z7285 u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4590 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1498 u125 125),Z5560,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2441 127),(R Z6654 u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3498,(R Z7564 u18 18),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5106 u84 84) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1714,Z5689,Z1714,Z1714⟩,⟨Z2649,(R Z6807 u68 68),Z2649,Z2649⟩,⟨Z3715,(R Z7789 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4154 u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5253,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6006 u68 68),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z2940 57),(R (R Z7090 u18 18) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4406,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5473 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,(R Z6390 u18 18),Z2213,Z2213⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7409 u18 18),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z635 78),Z4635,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1582,Z5593,Z1582,Z1582⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z6726 u68 68) u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3547,Z7605,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z827 1),(R Z5133 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1757 102),Z5763,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2676,(R (R Z6829 u28 28) u68 68),Z2676,Z2676⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4215,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u118 118),Z5286,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),Z6074,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7156,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4451,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5499,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2284 76),Z6450,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3357,(R Z7494 u18 18),Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4686,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6747 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,(R Z7713 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5166 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),(R Z5792 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2716 u84 84),(R (R Z6851 u68 68) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z980,Z5215,Z980,Z980⟩,⟨Z1836,Z5833,Z1836,Z1836⟩,⟨Z2837,(R Z6880 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),Z4338,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5425,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u107 107),Z6210,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,Z7225,Z3071,Z3071⟩⟩,⟨⟨Z519,Z4558,Z519,Z519⟩,⟨(R Z1470 u30 30),Z5543,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2354 62),Z6594,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3428,(R (R Z7528 u18 18) u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R Z5089 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1669 1),(R Z5673 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2623,(R (R Z6788 u68 68) u104 104),Z2623,Z2623⟩,⟨Z3663,(R Z7753 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3947,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1064,(R Z5238 u107 107),Z1064,Z1064⟩,⟨(R Z1894 u38 38),(R Z5962 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2865 127),Z6985,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4382,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),Z5447,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2187 u110 110),Z6342,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 Z3181 62),(R Z7322 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4596 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5568,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2459,(R Z6678 u104 104),Z2459,Z2459⟩,⟨Z3509,(R Z7578 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R Z5113 u84 84),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R Z1734 u38 38),Z5696,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2660,(R Z6811 u68 68),Z2660,Z2660⟩,⟨Z3722,(R Z7808 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5270,Z1103,Z1103⟩,⟨Z1977,(R Z6018 u68 68),Z1977,Z1977⟩,⟨(R u57 Z2944 57),(R Z7102 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4416,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),(R Z5477 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2245,(R Z6410 u28 28),Z2245,Z2245⟩,⟨Z3321,(R Z7418 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z679 78),Z4650,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u127 Z1586 127),Z5610,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2512 57),(R Z6733 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7614,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R Z5149 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,Z5769,Z1770,Z1770⟩,⟨Z2686,(R Z6835 u68 68),Z2686,Z2686⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4226,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5292,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,Z6094,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7165 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4462,Z440,Z440⟩,⟨Z1375,Z5511,Z1375,Z1375⟩,⟨(R u76 Z2288 76),Z6506,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3375,(R Z7499 u18 18),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4695,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1634,Z5633,Z1634,Z1634⟩,⟨Z2572,(R Z6757 u68 68),Z2572,Z2572⟩,⟨Z3613,(R Z7723 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z922,(R Z5172 u84 84),Z922,Z922⟩,⟨Z1820,(R Z5798 u107 107),Z1820,Z1820⟩,⟨Z2740,(R (R Z6858 u68 68) u104 104),Z2740,Z2740⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u18 18) u28 28),Z5220,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1842,Z5843,Z1842,Z1842⟩,⟨(R (R Z2850 u56 56) u63 63),Z6910,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5431,Z1182,Z1182⟩,⟨Z2151,Z6226,Z2151,Z2151⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7250 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4566,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1476,Z5547,Z1476,Z1476⟩,⟨Z2403,Z6622,Z2403,Z2403⟩,⟨Z3445,(R Z7537 u18 18),Z3445,Z3445⟩⟩,⟨⟨Z768,(R Z5094 u84 84),Z768,Z768⟩,⟨(R u65 Z1694 65),(R Z5678 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R (R Z6795 u18 18) u68 68),Z2635,Z2635⟩,⟨Z3692,(R (R Z7761 u28 28) u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,Z5242,Z1073,Z1073⟩,⟨(R u102 Z1903 102),(R Z5978 u68 68),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2911 120),Z7018,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4391,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,Z5452,Z1235,Z1235⟩,⟨Z2196,(R Z6358 u18 18),Z2196,Z2196⟩,⟨(R u126 Z3206 126),(R Z7338 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,(R Z4602 u107 107),Z599,Z599⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨Z2472,(R Z6713 u68 68),Z2472,Z2472⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z800 78),(R Z5121 u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u102 Z1744 102),(R Z5753 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2664,(R Z6815 u68 68),Z2664,Z2664⟩,⟨Z3738,(R Z7825 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z6038,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7130 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z4432,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z5484,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2253,Z6423,Z2253,Z2253⟩,⟨Z3333,Z7461,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z686 78),Z4666,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u127 Z1592 127),Z5615,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2525 57),(R Z6739 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3570,(R Z7625 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),(R Z5153 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z5775,Z1782,Z1782⟩,⟨Z2695,(R (R Z6842 u28 28) u68 68),Z2695,Z2695⟩,Z3783⟩⟩,⟨⟨⟨Z247,Z4236,Z247,Z247⟩,⟨(R u7 Z1141 7),Z5298,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6114 u18 18),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),Z7179,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4478 u107 107),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨Z1390,Z5516,Z1390,Z1390⟩,⟨Z2318,(R Z6534 u28 28),Z2318,Z2318⟩,⟨Z3385,(R Z7508 u18 18),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),Z4715,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,Z5639,Z1643,Z1643⟩,⟨(R (R Z2585 u18 18) u58 58),(R Z6767 u68 68),(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3618,(R Z7739 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z932,(R Z5178 u84 84),Z932,Z932⟩,⟨Z1824,(R Z5807 u107 107),Z1824,Z1824⟩,⟨Z2745,(R Z6863 u68 68),Z2745,Z2745⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1050,(R Z5226 u107 107),Z1050,Z1050⟩,⟨Z1858,Z5855,Z1858,Z1858⟩,⟨(R u120 Z2855 120),Z6939,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,Z5436,Z1196,Z1196⟩,⟨(R Z2160 u58 58),(R Z6274 u104 104),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3117,(R Z7267 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z578 76),Z4575,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1487,(R Z5554 u107 107),Z1487,Z1487⟩,⟨Z2429,Z6639,Z2429,Z2429⟩,⟨Z3471,(R Z7549 u18 18),Z3471,Z3471⟩⟩,⟨⟨(R Z783 u12 12),(R Z5098 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1701 65),Z5683,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,(R (R Z6802 u18 18) u68 68),Z2642,Z2642⟩,⟨Z3708,(R Z7768 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4138 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5249 u107 107),Z1079,Z1079⟩,⟨Z1923,(R Z5994 u68 68),Z1923,Z1923⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z7046,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4398,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5467,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2207,(R Z6370 u18 18),Z2207,Z2207⟩,⟨(R u127 Z3256 127),(R Z7398 u18 18),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4615 u107 107),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1564,Z5588,Z1564,Z1564⟩,⟨(R Z2480 u64 64),(R Z6720 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3530,(R Z7594 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z804,(R (R Z5129 u84 84) u107 107),Z804,Z804⟩,⟨Z1752,(R Z5757 u107 107),Z1752,Z1752⟩,⟨Z2669,(R Z6821 u68 68),Z2669,Z2669⟩,⟨Z3757,(R Z7843 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4199,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1116,(R Z5280 u107 107),Z1116,Z1116⟩,⟨(R u7 Z1996 7),Z6054,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z7147 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,Z5492,Z1355,Z1355⟩,⟨Z2279,Z6438,Z2279,Z2279⟩,⟨Z3351,Z7472,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z695 78),Z4675,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u127 Z1598 127),(R Z5620 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2542 121),(R (R Z6743 u68 68) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7693 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z909,(R (R Z5160 u84 84) u107 107),Z909,Z909⟩,⟨Z1797,Z5784,Z1797,Z1797⟩,⟨(R u120 Z2703 120),(R (R Z6846 u28 28) u68 68),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4247,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1148 7),Z5305,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6158,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7195,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z4490,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R u76 Z1426 76),(R Z5523 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2332,(R Z6554 u28 28),Z2332,Z2332⟩,⟨Z3412,(R (R Z7517 u18 18) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z725 7),(R Z5063 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u128 128),Z5648,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2602,(R Z6775 u68 68),Z2602,Z2602⟩,⟨Z3635,(R Z7744 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z958,(R Z5185 u84 84),Z958,Z958⟩,⟨Z1828,Z5818,Z1828,Z1828⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6867 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31802 ok31802)
