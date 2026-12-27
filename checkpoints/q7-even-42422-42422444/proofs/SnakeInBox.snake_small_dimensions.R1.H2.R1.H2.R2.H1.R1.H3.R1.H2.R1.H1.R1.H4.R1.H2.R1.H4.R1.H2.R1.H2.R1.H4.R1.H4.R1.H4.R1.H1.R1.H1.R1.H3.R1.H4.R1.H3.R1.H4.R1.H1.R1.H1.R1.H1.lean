import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s38779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 891813892429758502) (lf 57349)) (node (lf 88521223348365) (lf 1026940571136852058) (lf 88521223348365) (lf 88521223348365)) (node (lf 846776247694688404) (lf 126456051843126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232909905995) (lf 5903633720499123699724) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 13490004101) (lf 3178801) (lf 127556637884486) (lf 13490004101)) (node (lf 12013838499) (lf 126454038577176) (lf 12013838499) (lf 12013838499)) (node (lf 1548445) (lf 15435874390) (lf 1548445) (lf 1548445)) (node (lf 108203214782563297027211302) (lf 1044928581970771988) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436088337) (lf 3424613) (lf 5436088337) (lf 5436088337)) (node (lf 15637717129) (lf 9150620974244193681436) (lf 15637717129) (lf 15637717129)) (node (lf 11953940559313576148996) (lf 5903588682303826657288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726061) (lf 855785094336987158) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615985504407) (lf 774704900767711243) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 8855256909476329340980) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 747672309497905160) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7305658338692754096160) (lf 974899) (lf 974899)))) (node (node (node (lf 1335429) (lf 3326221) (lf 8781559997477323096102) (lf 1335429)) (node (lf 6375596059) (lf 1032199) (lf 6375596059) (lf 6375596059)) (node (lf 135802505339063) (lf 109964048269376) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451407) (lf 6125039685380314759180) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9887580933094851559428) (lf 3244351) (lf 999907975236206660) (lf 9887580933094851559428)) (node (lf 12148056227) (lf 6715389547731715719196) (lf 12148056227) (lf 12148056227)) (node (lf 11732696719620923834398) (lf 125358956118106) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 135805189808295) (lf 936830091722784788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 11745468587) (lf 8486322023603420708908) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 7674512142180183867400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833839) (lf 1044943975268007958) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88520954929301) (lf 11543863340) (lf 88520954929301) (lf 88520954929301)) (node (lf 11215908654132681342992) (lf 1116991671688151092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 7453277314084833198088) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 936849888300892192) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 891813893100847152) (lf 2483101701)) (node (lf 18144022470681) (lf 136347898544135) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526455) (lf 131954281152576) (lf 12953526455) (lf 12953526455)) (node (lf 7181492323) (lf 8191147079233580695564) (lf 7181492323) (lf 7181492323))) (node (node (lf 647185) (lf 3211591) (lf 8781650089261079969866) (lf 647185)) (node (lf 30239724199971) (lf 810733703289798684) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115691421881) (lf 131956697071716) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638257865) (lf 6272613643467817746454) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004465171) (lf 3424633) (lf 29139004465171) (lf 29139004465171)) (node (lf 1351106279510458380) (lf 981879282807259180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027399305) (lf 1044917586049024008) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317913796782) (lf 6494019610548032061466) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12416458905) (lf 900819990092513334) (lf 12416458905) (lf 12416458905)) (node (lf 12953460881) (lf 8634112153373526245428) (lf 12953460881) (lf 12953460881)) (node (lf 132505178546321) (lf 1044939576281907208) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303956300009) (lf 1071984265401319456) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 73735) (lf 3162407) (lf 1044957171152568368) (lf 73735)) (node (lf 106113677861009) (lf 8855256894083166552088) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819341467) (lf 126457259802696) (lf 12819341467) (lf 12819341467)) (node (lf 195719848542244) (lf 7305586274501646270484) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1302663) (lf 3342673) (lf 1302663) (lf 1302663)) (node (lf 8486322024707295297670) (lf 10469687324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933327044768) (lf 1035953267077333092) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1630363545429098538) (lf 828753600967917590) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 99516339626117) (lf 109960223064075) (lf 99516339626117) (lf 99516339626117)) (node (lf 8707709976289488486540) (lf 11543756844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772377291) (lf 7010483398720960593928) (lf 15772377291) (lf 15772377291)) (node (lf 141303419363537) (lf 8781541976481743814682) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1286173) (lf 109960223178824) (lf 1286173) (lf 1286173)) (node (lf 12282388627) (lf 8855301946572114755638) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470487) (lf 5682263784414951669772) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884026638398) (lf 936838887815807012) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 548869) (lf 3383707) (lf 127555698212902) (lf 548869)) (node (lf 720662262378037388) (lf 15301640199) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638307680279) (lf 12214845494) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066955) (lf 828744804203675660) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1138699) (lf 3309873) (lf 1071967774337515594) (lf 1138699)) (node (lf 15235080355) (lf 10201579544) (lf 15235080355) (lf 15235080355)) (node (lf 12685058221) (lf 1032278) (lf 12685058221) (lf 12685058221)) (node (lf 135805726957799) (lf 7674638249566820237332) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879456909) (lf 3408231) (lf 11879456909) (lf 11879456909)) (node (lf 15637880969) (lf 6715425585324827770924) (lf 15637880969) (lf 15637880969)) (node (lf 47834058006599) (lf 828739306377019400) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941733) (lf 999900282413105174) (lf 1941733) (lf 1941733))) (node (node (lf 819738705199775878) (lf 10469212171) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16040452267) (lf 8043645206227906461748) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 8191102041038283653128) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 8781397864592202580000) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1335431) (lf 3260687) (lf 1044931881982099498) (lf 1335431)) (node (lf 10805829787) (lf 1035953267949748324) (lf 10805829787) (lf 10805829787)) (node (lf 105015642742935) (lf 12885606464) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357382577569822) (lf 7674566187574735667212) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 95117487743109) (lf 3375425) (lf 127558247759940) (lf 95117487743109)) (node (lf 125906229436579) (lf 8043555121041219354652) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 136354072559706) (lf 12953575583) (lf 12953575583)) (node (lf 9076843046387410583718) (lf 7674737328758622568468) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 15772000427) (lf 819749698637578284) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 5682272789415183171592) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 6125039693076896153626) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954929289) (lf 981883684142137396) (lf 88520954929289) (lf 88520954929289)) (node (lf 11879702701) (lf 8855419039062914973748) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 855785093397463048) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 7305766425083811184672) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630618117) (lf 3244315) (lf 7305766433879904206896) (lf 4630618117)) (node (lf 35736342732817) (lf 94568200896536) (lf 35736342732817) (lf 35736342732817)) (node (lf 16711622839) (lf 8855464081656258527296) (lf 16711622839) (lf 16711622839)) (node (lf 15772459235) (lf 909828289194442764) (lf 15772459235) (lf 15772459235))) (node (node (lf 385055) (lf 3342663) (lf 385055) (lf 385055)) (node (lf 10847144907794593103878) (lf 8486322014807327686684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115691389089) (lf 131956831289446) (lf 106115691389089) (lf 106115691389089)) (node (lf 136904835899593) (lf 7305631311597431685142) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 86321931657363) (lf 3539321) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390292621) (lf 1080958476085805100) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 6272586614173472079880) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 828759098794573850) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10404098780955983101962) (lf 12214951990) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8855301943827497320592) (lf 8855491096656953032756) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151171) (lf 127552476184584) (lf 5839151171) (lf 5839151171)) (node (lf 17249018089) (lf 7305676355290286866468) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1122439) (lf 3309863) (lf 891817192172601406) (lf 1122439)) (node (lf 864779649745649808) (lf 8633941001194523066392) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819259563) (lf 13422805064) (lf 12819259563) (lf 12819259563)) (node (lf 1062977070778040484) (lf 7674566191972782178324) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (node (lf 15637733541) (lf 119857237147676) (lf 15637733541) (lf 15637733541)) (node (lf 5033730115) (lf 9150666049822886068324) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962059) (lf 7674593214670058078230) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6641530511650192507012) (lf 128651921014795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 8855473077860397006892) (lf 3288719403) (lf 3288719403)) (node (lf 129207314768067) (lf 7674566185375712411656) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507057660081) (lf 8781650062872800903194) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15944730714125) (lf 1053952273028038728) (lf 15944730714125) (lf 15944730714125)) (node (lf 169328347856932) (lf 8633977046484216512566) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104419007622332438) (lf 6272559594774731063308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248952513) (lf 8191246171619522560036) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 909818389160558630) (lf 548875)) (node (lf 846764701413179532) (lf 15436144742) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11437260579116744491030) (lf 9150611981338590085174) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489244874) (lf 6125012663782550487052) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 614411) (lf 3473717) (lf 127558248497246) (lf 614411)) (node (lf 1351717) (lf 9150611964845915668504) (lf 1351717) (lf 1351717)) (node (lf 35738356211759) (lf 1053968763756265558) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805324288167) (lf 891813891221798932) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940553) (lf 3359083) (lf 14026940553) (lf 14026940553)) (node (lf 1044936279761125512) (lf 98967589650476) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 56630687948871) (lf 8781280757807751200776) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856929895) (lf 7305766419586253045782) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143619768341) (lf 1053928081825431563) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 8855301945472603127860) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 765686708007419912) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 8781415878990712094752) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597579) (lf 3195157) (lf 127554757885994) (lf 1597579)) (node (lf 10671579287) (lf 125352782102535) (lf 10671579287) (lf 10671579287)) (node (lf 9076653869361651925158) (lf 105561572687936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177917086) (lf 828753600296828940) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 11611021453) (lf 3522881) (lf 1044946177512521798) (lf 11611021453)) (node (lf 12148056197) (lf 774704906270769180) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 8855464095949909688410) (lf 12819292319) (lf 12819292319)) (node (lf 136904835916005) (lf 6125012669280108625942) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 3539313) (lf 10403111059) (lf 10403111059)) (node (lf 8633859947400709554314) (lf 8412580083304722071596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 6272568599774962565128) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090855) (lf 7305631313796454940698) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12416393367) (lf 12080734260) (lf 12416393367) (lf 12416393367)) (node (lf 16174686383) (lf 128654940913716) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226540187664) (lf 936849886690279432) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130743) (lf 936836688792551456) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 999895880608284720) (lf 9463472261)) (node (lf 10625612834976808796184) (lf 774702707247513624) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 136902151184565) (lf 1035933475868033088) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007363) (lf 7305766414088694906892) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187979) (lf 3244363) (lf 1187979) (lf 1187979)) (node (lf 11745419427) (lf 819740902544556060) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 136355146301546) (lf 106115557105825) (lf 106115557105825)) (node (lf 16712081641) (lf 6272631657866327261206) (lf 16712081641) (lf 16712081641))) (node (node (lf 10537312403) (lf 3359103) (lf 10537312403) (lf 10537312403)) (node (lf 130303739125901) (lf 8412697176895033917484) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328513094792527882) (lf 7453178234893030866952) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723713584) (lf 855785094605422618) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 120407194837147) (lf 100064887291958) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187603) (lf 1080962875072053300) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 8781541966586139164680) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 8781442902787499622436) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1122313) (lf 3244331) (lf 1071961177267748926) (lf 1122313)) (node (lf 2617548835) (lf 1035911484024733720) (lf 2617548835) (lf 2617548835)) (node (lf 104466222563498) (lf 8855491107652069310536) (lf 104466222563498) (lf 104466222563498)) (node (lf 1892455) (lf 7674584206371291693076) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3277149) (lf 1140957193) (lf 1140957193)) (node (lf 12416508041) (lf 128653330300956) (lf 12416508041) (lf 12416508041)) (node (lf 13624729795) (lf 9150666050922397696102) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458690250) (lf 765694404588814358) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 30238650343447) (lf 10201653272) (lf 30238650343447) (lf 30238650343447)) (node (lf 3154468903) (lf 1080958477025542188) (lf 3154468903) (lf 3154468903)) (node (lf 15906463885) (lf 7010501413119470108680) (lf 15906463885) (lf 15906463885)) (node (lf 141303419117745) (lf 738678304382681120) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1946329101) (lf 125351037157387) (lf 1946329101) (lf 1946329101)) (node (lf 101716973740197) (lf 1080963973643943990) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711753881) (lf 666609715228344332) (lf 16711753881) (lf 16711753881)) (node (lf 3195139) (lf 1071984265669754916) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 7453376409769309945894) (lf 77978150488493595035746308)) (node (lf 4228128799) (lf 16107233392) (lf 4228128799) (lf 4228128799)) (node (lf 11437512784544503480342) (lf 8855491097756464660534) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 745501) (lf 7305604284502109274124) (lf 745501) (lf 745501))) (node (node (lf 1663115) (lf 3408183) (lf 936853181466968126) (lf 1663115)) (node (lf 55528894341157) (lf 9150638986443679940632) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823350956063) (lf 1117021358502264918) (lf 69823350956063) (lf 69823350956063)) (node (lf 127008828350631) (lf 1071957876316946452) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7674638256168252833928) (lf 3506539) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 58826892337187) (lf 7084369473998944649260) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768159698950) (lf 6493920521460625080328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574799) (lf 127553415708694) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1261025489527685140) (lf 981879282806915083) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35737416605713) (lf 900818889976905780) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966989007) (lf 8781415865796572561416) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 1044931881311010848) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 8781559999676346351658) (lf 7158066364012550996100)) (node (lf 14966579351) (lf 1080992560946429959) (lf 14966579351) (lf 14966579351)) (node (lf 9076653868811560468630) (lf 9150566950839874437184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 7305676342096147333132) (lf 6913040483) (lf 6913040483))) (node (node (lf 11611119757) (lf 3195205) (lf 8781650087062056714310) (lf 11611119757)) (node (lf 125905692565637) (lf 98966515908636) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028272) (lf 9150666044325327929434) (lf 175926223028272) (lf 175926223028272)) (node (lf 132506789404873) (lf 7453178242589612261398) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161240211) (lf 3473779) (lf 14161240211) (lf 14161240211)) (node (lf 24741897609229) (lf 8486403088396713525292) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 7305586267904576503816) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192058031) (lf 828753601236353050) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101715094446217) (lf 1080962874132037639) (lf 101715094446217) (lf 101715094446217)) (node (lf 16174686381) (lf 8486529193584326639668) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 855758700554993672) (lf 16174948559) (lf 16174948559)) (node (lf 25233924214) (lf 8191246169420499304480) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 11074117765) (lf 3244321) (lf 7674737344151785357360) (lf 11074117765)) (node (lf 106113677910173) (lf 9150395792063801491480) (lf 106113677910173) (lf 106113677910173)) (node (lf 16711688377) (lf 1116998269160849472) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 1044957168736649228) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695889) (lf 3178833) (lf 1695889) (lf 1695889)) (node (lf 15503581351) (lf 864776898818342940) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 16644030584) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 8191093041535610290198) (lf 1925227) (lf 1925227))) (node (node (lf 10537345173) (lf 3473791) (lf 10537345173) (lf 10537345173)) (node (lf 103915460010125) (lf 126455380754476) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 6051252706886319079432) (lf 14698537163) (lf 14698537163)) (node (lf 132507192107217) (lf 891797393312874522) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671579283) (lf 1026926274868150283) (lf 10671579283) (lf 10671579283)) (node (lf 12148170915) (lf 105565330604086) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1044949471886704648) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 999900283352629284) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 9740205143286557491204) (lf 3391789) (lf 15570763844) (lf 9740205143286557491204)) (node (lf 3422871587) (lf 8486484142194890063896) (lf 3422871587) (lf 3422871587)) (node (lf 104465551409306) (lf 1117002667207360584) (lf 104465551409306) (lf 104465551409306)) (node (lf 13208400242012121219142) (lf 7305658332095684329492) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 2214731785) (lf 3342687) (lf 2214731785) (lf 2214731785)) (node (lf 11879620745) (lf 8634103132980131954716) (lf 11879620745) (lf 11879620745)) (node (lf 15235375299) (lf 1117024657439916144) (lf 15235375299) (lf 15235375299)) (node (lf 1071985919098699946) (lf 7305703369191469744150) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84022336846697872777953286) (lf 1035911486239457304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468967) (lf 8043600170231632674868) (lf 7449468967) (lf 7449468967)) (node (lf 129756332376204) (lf 8781388844198808289288) (lf 129756332376204) (lf 129756332376204)) (node (lf 9445818464107209818288) (lf 8781388857392947822624) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 103914654638235) (lf 14630838362) (lf 103914654638235) (lf 103914654638235)) (node (lf 101716973625493) (lf 8855419040162426601526) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087627) (lf 8191020978444014092300) (lf 6376087627) (lf 6376087627)) (node (lf 3285391) (lf 7305703377987562766374) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 909828290939273254) (lf 90117)) (node (lf 103914654638229) (lf 1053962166686400523) (lf 103914654638229) (lf 103914654638229)) (node (lf 846777897163456660) (lf 128655075131446) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232909840411) (lf 6051207673089068548108) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 13490069641) (lf 3211569) (lf 1071965575314260038) (lf 13490069641)) (node (lf 15235063971) (lf 128653061865496) (lf 15235063971) (lf 15235063971)) (node (lf 12953559221) (lf 15704342614) (lf 12953559221) (lf 12953559221)) (node (lf 131407277777123) (lf 828759098391920660) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436219409) (lf 3457381) (lf 5436219409) (lf 5436219409)) (node (lf 12416589961) (lf 9150638988642703196188) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 6124949611188743929864) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 101165136642070) (lf 16175177957) (lf 16175177957))) (node (node (lf 100615985488019) (lf 819740903416971292) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040468655) (lf 9150404814656219037748) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 7305658325498614562824) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7674593220167616217120) (lf 811091) (lf 811091)))) (node (node (node (lf 1597573) (lf 3162383) (lf 1044957170481479718) (lf 1597573)) (node (lf 4228112407) (lf 1106046) (lf 4228112407) (lf 4228112407)) (node (lf 101717107859607) (lf 8633977051981774651456) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451359) (lf 828750301761896460) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9887652990688889487364) (lf 3277119) (lf 127556636950596) (lf 9887652990688889487364)) (node (lf 15369281699) (lf 7084324429206577840156) (lf 15369281699) (lf 15369281699)) (node (lf 11732696719070564040734) (lf 126458467762266) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9076870068535266394310) (lf 127553281490964) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570207763) (lf 3309935) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 8633895976193365557292) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035937878814244998) (lf 8191020976244990836744) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324303) (lf 1044949472826228758) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84122774184073) (lf 1026915279751708679) (lf 84122774184073) (lf 84122774184073)) (node (lf 11216124826914795126800) (lf 119858847760436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972615) (lf 7674638242969750470664) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 999900283084193824) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 936849889374634032) (lf 4630585349)) (node (lf 35736342749209) (lf 136347898544139) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719513) (lf 136352327729216) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181459523) (lf 1044931879968833548) (lf 7181459523) (lf 7181459523))) (node (node (lf 253963) (lf 3227975) (lf 1044957173300052048) (lf 253963)) (node (lf 56628540137507) (lf 7084369465202851627036) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691421873) (lf 136354743648356) (lf 106115691421873) (lf 106115691421873)) (node (lf 136905372803301) (lf 6493974572352735019030) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (node (lf 1351104630041640972) (lf 11543429164) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128107132035209) (lf 8781325793804024987656) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855513644349823500462) (lf 828755800259641370) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416393353) (lf 12214255623) (lf 12416393353) (lf 12416393353)) (node (lf 16174817457) (lf 8855473082258443518004) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360086160) (lf 8781505937789120135176) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303956299961) (lf 828753601907441700) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 188423) (lf 3211559) (lf 8781650074967428808752) (lf 188423)) (node (lf 7084274890716363292816) (lf 9150404799263056248856) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12685041835) (lf 128656283091016) (lf 12685041835) (lf 12685041835)) (node (lf 1603336999258325028) (lf 7674521155976508391444) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433735) (lf 3359063) (lf 1433735) (lf 1433735)) (node (lf 11879637157) (lf 1026906483659030556) (lf 11879637157) (lf 11879637157)) (node (lf 9445602263833815416992) (lf 8855491123045232099428) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1630363545428901930) (lf 7010510428015306260502) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10537312389) (lf 1105931) (lf 10537312389) (lf 10537312389)) (node (lf 8707709974640019669132) (lf 8634103141776224976940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410416439491) (lf 720650711733633032) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303419363505) (lf 8781559990880253329434) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143888236565) (lf 13422362631) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466531) (lf 9150449851752004452406) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 5903624713299868942348) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884494345342271550) (lf 999889283538518052) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 1071957877524906022) (lf 548871)) (node (lf 846764701413228692) (lf 15301927012) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 30239992635415) (lf 8486529194683838267446) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 7305586270103599759372) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 106507) (lf 3375413) (lf 999913478834339920) (lf 106507)) (node (lf 12013887651) (lf 8486529178191163850776) (lf 12013887651) (lf 12013887651)) (node (lf 12685058205) (lf 1035953265466703958) (lf 12685058205) (lf 12685058205)) (node (lf 131407277777095) (lf 1044931880505704468) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940557) (lf 3424615) (lf 14026940557) (lf 14026940557)) (node (lf 828759099600830600) (lf 7084360466799689891884) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630151028807) (lf 630578719186059272) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 127555698081814) (lf 15906676909) (lf 15906676909))) (node (node (lf 819742003801809030) (lf 10470121500) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819226791) (lf 105565196386356) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1044926382142177288) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7305676353091263610912) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597575) (lf 3293455) (lf 101166478819370) (lf 1597575)) (node (lf 10805829783) (lf 1053967664244621323) (lf 10805829783) (lf 10805829783)) (node (lf 135802505322663) (lf 1026926274868330560) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967062734) (lf 8191075021639542636556) (lf 14967062734) (lf 14967062734))) (node (node (lf 9731940485) (lf 3408193) (lf 130857453862980) (lf 9731940485)) (node (lf 12148121765) (lf 94568469331996) (lf 12148121765) (lf 12148121765)) (node (lf 106115691372719) (lf 14630764634) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266164902) (lf 1044943975133790228) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (node (lf 11745452195) (lf 7379562415175108132908) (lf 11745452195) (lf 11745452195)) (node (lf 44535120453701) (lf 5903633718300100444168) (lf 44535120453701) (lf 44535120453701)) (node (lf 110620845065368920025317422) (lf 6272613645666841002010) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715631349911) (lf 12080021511) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 981883683269722164) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 101164197117960) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 1044939577892519968) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483200005) (lf 3277083) (lf 891809487940780080) (lf 2483200005)) (node (lf 35736342700049) (lf 8412490000317058220056) (lf 35736342700049) (lf 35736342700049)) (node (lf 136901614297241) (lf 9150611986836148224064) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789635) (lf 936849886958714892) (lf 15369789635) (lf 15369789635))) (node (node (lf 647199) (lf 3424585) (lf 647199) (lf 647199)) (node (lf 10847144912192639614982) (lf 8633895967397272535068) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691323553) (lf 136354877866086) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016101) (lf 7674566193072293806102) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 95119232770189) (lf 1116987273641639980) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829174300739) (lf 828747002958528520) (lf 58829174300739) (lf 58829174300739)) (node (lf 1974385) (lf 792718201376342042) (lf 1974385) (lf 1974385))) (node (node (lf 85232590831888008332066826) (lf 1026920777309929483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466419) (lf 9150639001836842729524) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 1071931485487398920) (lf 5839151123) (lf 5839151123)) (node (lf 17249018041) (lf 1044928583044513828) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1237127) (lf 3326247) (lf 936853188446388286) (lf 1237127)) (node (lf 864779649745617040) (lf 109961363914776) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12819259547) (lf 8634112164368642523208) (lf 12819259547) (lf 12819259547)) (node (lf 127558718603428) (lf 1044923084412551188) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1695919) (lf 3391835) (lf 1695919) (lf 1695919)) (node (lf 12416589991) (lf 8412697168098940895260) (lf 12416589991) (lf 12416589991)) (node (lf 5033746499) (lf 1080989263351119972) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962027) (lf 8191102048734865047574) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237015) (lf 136348502523915) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 8855491092258906521644) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478159274122) (lf 1044923083607244808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419314385) (lf 6125057710773940551712) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 18143888187405) (lf 1117002666804314123) (lf 18143888187405) (lf 18143888187405)) (node (lf 169328347856916) (lf 900819989488533558) (lf 169328347856916) (lf 169328347856916)) (node (lf 2040009) (lf 6493920523659648335884) (lf 2040009) (lf 2040009)) (node (lf 141303889133760) (lf 1044943976207532068) (lf 141303889133760) (lf 141303889133760))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 936839987327434790) (lf 286739)) (node (lf 1302559) (lf 15435874315) (lf 1302559) (lf 1302559)) (node (lf 11437512784544503578662) (lf 1026920779055136822) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244826) (lf 6272586616372495335436) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1155211) (lf 3506485) (lf 1071978769453793374) (lf 1155211)) (node (lf 29140078338083) (lf 8634112137980363456536) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356211743) (lf 1117019159478976598) (lf 35738356211743) (lf 35738356211743)) (node (lf 128108608413863) (lf 936849887495585812) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879587985) (lf 3391851) (lf 11879587985) (lf 11879587985)) (node (lf 1044936280432230536) (lf 8412526040109193527340) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98530627489893313900199942) (lf 5534689829625983565832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574827) (lf 1044939577221431318) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13745439023113) (lf 810742494416699403) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416622125) (lf 864790092957876276) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 7453250292487068925960) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 792721499911225376) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335443) (lf 3227925) (lf 7453376411968333201450) (lf 1335443)) (node (lf 12819095707) (lf 125352782102539) (lf 12819095707) (lf 12819095707)) (node (lf 9076653869361651925142) (lf 119859653066816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966964382) (lf 747674508521160716) (lf 14966964382) (lf 14966964382))) (node (node (lf 95118293049477) (lf 3547567) (lf 8781560015069509140550) (lf 95118293049477)) (node (lf 15369412773) (lf 6715425576528734748700) (lf 15369412773) (lf 15369412773)) (node (lf 864796144030826654) (lf 1035947769519194202) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108608659657) (lf 6272586621870053474326) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013723795) (lf 3359091) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 8855301941074556616748) (lf 1417261) (lf 1417261)) (node (lf 1477224663142154248) (lf 6493929528659879837704) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 132507192090831) (lf 7453205266386399789082) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520954912905) (lf 1026919677798285319) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 131953475846196) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271052884099088) (lf 999900281473581064) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577781943) (lf 127554086797344) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 127555160539184) (lf 10000343173)) (node (lf 10625612834976808763408) (lf 8043591147639215128600) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12416622745) (lf 8855491103254022799424) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 936825693676273676) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187975) (lf 3260747) (lf 1187975) (lf 1187975)) (node (lf 12282290339) (lf 105563585773596) (lf 12282290339) (lf 12282290339)) (node (lf 106115288670369) (lf 15704506474) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175145161) (lf 6493992586751244533782) (lf 16175145161) (lf 16175145161))) (node (node (lf 12147925139) (lf 3383707) (lf 12147925139) (lf 12147925139)) (node (lf 97318390243469) (lf 8486484153190006341676) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328519692063694858) (lf 7674539163777948139528) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1657386792661942320) (lf 909828290133966874) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10537361555) (lf 981890281211904064) (lf 10537361555) (lf 10537361555)) (node (lf 3691405331) (lf 1116991672091082804) (lf 3691405331) (lf 3691405331)) (node (lf 1728707) (lf 1044946173351772168) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 101166076166180) (lf 2105533) (lf 2105533)))) (node (node (node (lf 9739988966106397196292) (lf 3260715) (lf 108863999754308) (lf 9739988966106397196292)) (node (lf 2885984291) (lf 1053925882802651160) (lf 2885984291) (lf 2885984291)) (node (lf 104466222563482) (lf 9150639012831959007304) (lf 104466222563482) (lf 104466222563482)) (node (lf 61029808365607) (lf 1044925283435839508) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 2214731789) (lf 3293533) (lf 2214731789) (lf 2214731789)) (node (lf 15637880999) (lf 131951865233436) (lf 15637880999) (lf 15637880999)) (node (lf 14161600707) (lf 1117019159881777254) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458690218) (lf 1044928582104989718) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 47830836387863) (lf 10200743947) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243499) (lf 1116987274044571692) (lf 4228243499) (lf 4228243499)) (node (lf 15906513037) (lf 7305649318299359805448) (lf 15906513037) (lf 15906513037)) (node (lf 9445818464107210014928) (lf 7305649331493499338784) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10477894764999764770828) (lf 125353654517846) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99517816152213) (lf 1116992771199778870) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644636824) (lf 7305577262904345001996) (lf 16644636824) (lf 16644636824)) (node (lf 3219847) (lf 828755801064947750) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 7674737338654227218470) (lf 1106053)) (node (lf 6375612447) (lf 16107044875) (lf 6375612447) (lf 6375612447)) (node (lf 101717107957927) (lf 9150639002936354357302) (lf 101717107957927) (lf 101717107957927)) (node (lf 23354621980) (lf 7453178237092054122508) (lf 23354621980) (lf 23354621980))) (node (node (lf 1155085) (lf 3424567) (lf 7453376422963449479230) (lf 1155085)) (node (lf 55528894275589) (lf 9150666008041444212760) (lf 55528894275589) (lf 55528894275589)) (node (lf 69823216672815) (lf 128651317035094) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805726941383) (lf 7674701299961603538964) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 3539307) (lf 1204243) (lf 1204243)) (node (lf 10994466657705893576714) (lf 7379517379178834346028) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113812943986883) (lf 828743704423596040) (lf 113812943986883) (lf 113812943986883)) (node (lf 69826572574767) (lf 1071939182068793366) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261021641035644936) (lf 11543085063) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 62126769446957) (lf 12080300084) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 828759097586614280) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 855785095008075808) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1089541) (lf 3277079) (lf 1071984266072408106) (lf 1089541)) (node (lf 14966841503) (lf 1080992560946429963) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 125357211287616) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181475939) (lf 1044928581433901068) (lf 7181475939) (lf 7181475939))) (node (node (lf 6346382602072256233604) (lf 3227973) (lf 1071984267951456326) (lf 6346382602072256233604)) (node (lf 125906229436549) (lf 8412526031313100505116) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028256) (lf 1117012562812010586) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175145191) (lf 7674539171474529533974) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055082509) (lf 8633977040986658373676) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 7453160220494521352200) (lf 15638012103) (lf 15638012103)) (node (lf 131407411994831) (lf 747682205102555162) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10268876937) (lf 1080962874132037643) (lf 10268876937) (lf 10268876937)) (node (lf 106114751766673) (lf 8855464075059188760628) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174948553) (lf 7305766411889671651336) (lf 16174948553) (lf 16174948553)) (node (lf 25233924214) (lf 1044943975939096608) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 11074183301) (lf 3277089) (lf 8191246178216592326704) (lf 11074183301)) (node (lf 88521223381137) (lf 100065759117336) (lf 88521223381137) (lf 88521223381137)) (node (lf 16711622809) (lf 13422477384) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 6124994653782087483412) (lf 1876069) (lf 1876069))) (node (node (lf 1302667) (lf 3211601) (lf 1302667) (lf 1302667)) (node (lf 15503646887) (lf 109961632350236) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933595545776) (lf 8634112179761805312100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076801099) (lf 1044925283570057238) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936768500368374268044) (lf 128654404042796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772278987) (lf 6125039683181291503624) (lf 15772278987) (lf 15772278987)) (node (lf 141303419363561) (lf 127553684144154) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14698143899) (lf 1035933474257108999) (lf 14698143899) (lf 14698143899)) (node (lf 12148170899) (lf 8412580088802280210486) (lf 12148170899) (lf 12148170899)) (node (lf 1728661) (lf 1044957168468213768) (lf 1728661) (lf 1728661)) (node (lf 1720444884563640414) (lf 127555698196516) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 9740205143287027277830) (lf 3440941) (lf 130854232637508) (lf 9740205143287027277830)) (node (lf 6644097059) (lf 8855419023669752184856) (lf 6644097059) (lf 6644097059)) (node (lf 1581245) (lf 14630469718) (lf 1581245) (lf 1581245)) (node (lf 13208400242012121219110) (lf 7674593213570546450452) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288473609) (lf 3514795) (lf 3288473609) (lf 3288473609)) (node (lf 15637815461) (lf 8855464061865049227292) (lf 15637815461) (lf 15637815461)) (node (lf 1017928978064261315) (lf 5460866824533992112136) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 16175177963) (lf 7674638250666331865110) (lf 16175177963) (lf 16175177963))) (node (node (lf 84023517438318590189256710) (lf 1116976279532273688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 100067638165556) (lf 7449600047) (lf 7449600047)) (node (lf 15839346828) (lf 6494001586253917896712) (lf 15839346828) (lf 15839346828)) (node (lf 9445818464106941382832) (lf 6494001599448057430048) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 86322065875085) (lf 14630469643) (lf 86322065875085) (lf 86322065875085)) (node (lf 846777897163571364) (lf 9150566945342316298294) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376087579) (lf 1044916486805815308) (lf 6376087579) (lf 6376087579)) (node (lf 3293443) (lf 8191147093527231856678) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 936849888703545382) (lf 155653)) (node (lf 103914654638221) (lf 1080983764853276683) (lf 103914654638221) (lf 103914654638221)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 6272568601973985820684) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 13490135177) (lf 3244337) (lf 936859785516154954) (lf 13490135177)) (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (node (lf 12953559213) (lf 16107044950) (lf 12953559213) (lf 12953559213)) (node (lf 128108608643271) (lf 792714902841458708) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9731940489) (lf 3539301) (lf 9731940489) (lf 9731940489)) (node (lf 15637881009) (lf 9150666010240467468316) (lf 15637881009) (lf 15637881009)) (node (lf 47833655337027) (lf 6272523563778688778248) (lf 47833655337027) (lf 47833655337027)) (node (lf 1974509) (lf 891813891356016662) (lf 1974509) (lf 1974509))) (node (node (lf 6715326495144419672198) (lf 10469212167) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 819754096684089396) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 7453232278088559411208) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 8191102054232423186464) (lf 811059) (lf 811059)))) (node (node (node (lf 1138823) (lf 3211535) (lf 1071984265803972646) (lf 1138823)) (node (lf 6375596055) (lf 1032203) (lf 6375596055) (lf 6375596055)) (node (lf 135802102669479) (lf 9150485886046581620800) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364418639) (lf 720652910756888588) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 9887652997286160605194) (lf 3309887) (lf 127556905418820) (lf 9887652997286160605194)) (node (lf 99517413499043) (lf 7379472334386467536924) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575607) (lf 128657491050586) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266394278) (lf 1071938082557165588) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812127763) (lf 3342703) (lf 1812127763) (lf 1812127763)) (node (lf 11611234467) (lf 8855256905078282829868) (lf 11611234467) (lf 11611234467)) (node (lf 1035941177416278150) (lf 1044916486537379848) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438324271) (lf 1044957169407737878) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101715094462613) (lf 1053936877918584843) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494649641645491191824) (lf 8412697181293080428596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040714439) (lf 1044931879700398088) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 127555698163744) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1409392645) (lf 3162395) (lf 999900284157935664) (lf 1409392645)) (node (lf 18143888220177) (lf 85772107743256) (lf 18143888220177) (lf 18143888220177)) (node (lf 136902151184567) (lf 12885934144) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459491) (lf 101164465553420) (lf 7181459491) (lf 7181459491))) (node (node (lf 385035) (lf 3260743) (lf 1071984269562069086) (lf 385035)) (node (lf 56628540203047) (lf 100066027552796) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691421857) (lf 15301853284) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789388489) (lf 828750302432985110) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83417800140907063963435012) (lf 3473785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1351106279510409228) (lf 1026915279752052780) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15638012041) (lf 5903651732698609958920) (lf 15638012041) (lf 15638012041)) (node (lf 1080995317913600174) (lf 7453250302382673575962) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 6789122479188201341064) (lf 12214919222) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16174686353) (lf 9150620987438333214772) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 909801896486141960) (lf 1728595) (lf 1728595)) (node (lf 16712130793) (lf 1044926384021225508) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 319495) (lf 3227943) (lf 1071984266475061296) (lf 319495)) (node (lf 725166411895472272) (lf 105563317338136) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12685041819) (lf 131954818023496) (lf 12685041819) (lf 12685041819)) (node (lf 128108474425509) (lf 828750302298767380) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695879) (lf 3408215) (lf 1695879) (lf 1695879)) (node (lf 12416508069) (lf 1035913683047989276) (lf 12416508069) (lf 12416508069)) (node (lf 1597507) (lf 9150639028225121796196) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 747680006079299606) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12147990677) (lf 125353386082315) (lf 12147990677) (lf 12147990677)) (node (lf 8707709976289488437388) (lf 1026915281496997932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206509461699) (lf 7305631303900850290696) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507191877809) (lf 1044949473094664218) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888236557) (lf 13422878792) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466515) (lf 109963377180726) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672326) (lf 6051198665889813790732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018097) (lf 1071946878650187812) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 1044939578295173158) (lf 155659)) (node (lf 846764701413228684) (lf 15301640203) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 34638307581975) (lf 8634103147273783115830) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 7674521151578461880332) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 221195) (lf 3391797) (lf 127557308973136) (lf 221195)) (node (lf 15235113123) (lf 8634103130781108699160) (lf 15235113123) (lf 15235113123)) (node (lf 12684992669) (lf 1080989262411497558) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777063) (lf 855785094202769428) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715081) (lf 3457383) (lf 10805715081) (lf 10805715081)) (node (lf 1044936280432230564) (lf 810742496698466348) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 56630687899719) (lf 7674476113383164837896) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941677) (lf 1071957876451164182) (lf 1941677) (lf 1941677))) (node (node (lf 819742003734659206) (lf 1026906483658555403) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16040452263) (lf 8412580087702768582708) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 8781397851398063046664) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 8191120068630932701216) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204363) (lf 3326223) (lf 909828291207708714) (lf 1204363)) (node (lf 12819112095) (lf 1080989262411497479) (lf 12819112095) (lf 12819112095)) (node (lf 135802505322647) (lf 1035933474257289280) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177917086) (lf 1044923083875680268) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 95118293082253) (lf 3440961) (lf 7674755370644922777670) (lf 95118293082253)) (node (lf 11611185285) (lf 8855211860285916020764) (lf 11611185285) (lf 11611185285)) (node (lf 106115691372703) (lf 8486529214475047567450) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870067985174806694) (lf 8781541973183208931348) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 15772016811) (lf 8043645201829859950636) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 6051207670890045292552) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332299202606) (lf 828750302701420570) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805780631) (lf 12080701492) (lf 10805780631) (lf 10805780631)) (node (lf 132503030849709) (lf 125356405981236) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434569) (lf 891813890416492552) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986667575) (lf 891800691847757856) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630683653) (lf 3293467) (lf 909823886718697520) (lf 4630683653)) (node (lf 87045020344130017658339344) (lf 8855211858086892765208) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953526453) (lf 8634112159970596012096) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 999900281742016524) (lf 15369789603) (lf 15369789603))) (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (node (lf 10847144912193109417990) (lf 8855256896282189807644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197744801) (lf 15436071014) (lf 141300197744801) (lf 141300197744801)) (node (lf 15638241481) (lf 1044923084546768918) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268876947) (lf 3219847) (lf 10268876947) (lf 10268876947)) (node (lf 130303739125925) (lf 94566456410156) (lf 130303739125925) (lf 130303739125925)) (node (lf 58829979607107) (lf 693629113969360904) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 7305703371390492999706) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404368998033136959498) (lf 1053942375476805643) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 3691421747) (lf 1053941277307781172) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 8191246156226359771144) (lf 6107586627) (lf 6107586627)) (node (lf 16712016057) (lf 7305703376888051138596) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1368199) (lf 3162411) (lf 999903583229689918) (lf 1368199)) (node (lf 864779649611399312) (lf 9150485864056349065240) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12819194011) (lf 8855473093253559795784) (lf 12819194011) (lf 12819194011)) (node (lf 129757741858980) (lf 828752501322055700) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 7600842271574581133446) (lf 3440987) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879637129) (lf 125354795368476) (lf 11879637129) (lf 11879637129)) (node (lf 5570650179) (lf 1117018060370149476) (lf 5570650179) (lf 5570650179)) (node (lf 131407411765419) (lf 1044926383081701398) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 30238247673875) (lf 83571944112152) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 1053936879261270060) (lf 4228259887) (lf 4228259887)) (node (lf 15906513099) (lf 8781370829800298774536) (lf 15906513099) (lf 15906513099)) (node (lf 141303419314353) (lf 6493992592248802672672) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214830101) (lf 1106006) (lf 2214830101) (lf 2214830101)) (node (lf 1387137825643986964) (lf 12214517814) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1646745) (lf 828743704692031500) (lf 1646745) (lf 1646745)) (node (lf 3162371) (lf 8191291207615796346916) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3326217) (lf 127554489450534) (lf 548883)) (node (lf 2214846491) (lf 15704580202) (lf 2214846491) (lf 2214846491)) (node (lf 11437512784544503578646) (lf 9150620988537844842550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489179290) (lf 828747003226963980) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1269899) (lf 3522869) (lf 130857454469230) (lf 1269899)) (node (lf 55528894275619) (lf 9150620972045170425880) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823350956087) (lf 126452293746774) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526599) (lf 999900282278887444) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027071633) (lf 3441003) (lf 14027071633) (lf 14027071633)) (node (lf 1044936280432214152) (lf 9150395803058917769260) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217785703672605851654) (lf 5903624711100845686792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 891795194289618966) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143619768329) (lf 819749693805658123) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688749) (lf 109963242962996) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448523) (lf 7674611221371986198536) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7305703374689027883040) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597587) (lf 3162391) (lf 7674737340853250474026) (lf 1597587)) (node (lf 14966579355) (lf 125353654730852) (lf 14966579355) (lf 14966579355)) (node (lf 9076626847213796245654) (lf 8412697187890150195264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 7305658327697637818380) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 10537246853) (lf 3457347) (lf 1044949476047454278) (lf 10537246853)) (node (lf 15369281669) (lf 7084360458003596869660) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 8855491117547673960538) (lf 1581121) (lf 1581121)) (node (lf 15638257893) (lf 828747003898052630) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (node (lf 26941055131685) (lf 8043681230626878980140) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399367) (lf 828744803935240200) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090799) (lf 1044925283838492698) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715631349909) (lf 1026919677798285323) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953460909) (lf 136351522422836) (lf 12953460909) (lf 12953460909)) (node (lf 12396716465226540187664) (lf 127555697967112) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 136356019617974) (lf 1071944679626932256) (lf 136356019617974) (lf 136356019617974)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 1071953475719954480) (lf 11074084997)) (node (lf 10625612834976674545680) (lf 98966247473176) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 16711622837) (lf 9150639008433912496192) (lf 16711622837) (lf 16711622837)) (node (lf 15772442819) (lf 7674737324360576057356) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302673) (lf 3293515) (lf 1302673) (lf 1302673)) (node (lf 15503515811) (lf 8486367050803601473564) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 136355548954736) (lf 141300197695649) (lf 141300197695649)) (node (lf 16712016073) (lf 738672806824542230) (lf 16712016073) (lf 16712016073))) (node (node (lf 86321931657349) (lf 3408255) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915728511117) (lf 8855419034664868462636) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291233317385788735498) (lf 1044919785072312328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723467824) (lf 936849887898239002) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 120407060603027) (lf 12886007872) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282405043) (lf 7379562420672666271798) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 8781559980984648679432) (lf 1728659) (lf 1728659)) (node (lf 1941693) (lf 891813892295540772) (lf 1941693) (lf 1941693)))) (node (node (node (lf 79791760533807327459983364) (lf 3309867) (lf 114361557975108) (lf 79791760533807327459983364)) (node (lf 3422855203) (lf 119856968712216) (lf 3422855203) (lf 3422855203)) (node (lf 104466222497946) (lf 1053952272424058952) (lf 104466222497946) (lf 104466222497946)) (node (lf 56631493189671) (lf 828753600833699860) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473613) (lf 3277151) (lf 3288473613) (lf 3288473613)) (node (lf 15637733513) (lf 136349911810076) (lf 15637733513) (lf 15637733513)) (node (lf 15235342531) (lf 9150666053121420951658) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458493610) (lf 8781415873493153955862) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447000599) (lf 10201686040) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468971) (lf 7084369478396991160372) (lf 7449468971) (lf 7449468971)) (node (lf 15839396042) (lf 8191093033839028895752) (lf 15839396042) (lf 15839396042)) (node (lf 9445818464107210014896) (lf 8191093047033168429088) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88521223397525) (lf 131948912230411) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916265447589) (lf 119858981978166) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 1044943976341749798) (lf 1138821)) (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (node (lf 105015777091751) (lf 9150666024534118629430) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 8191048000041778364428) (lf 1826911) (lf 1826911))) (node (node (lf 15944059559941) (lf 3473719) (lf 7674737351848366751806) (lf 15944059559941)) (node (lf 10773132750418740527108) (lf 1116976278928293912) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 69823216672799) (lf 1117024657037197398) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805726941351) (lf 891794094777991188) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (node (lf 90068884478223274941366282) (lf 8043600165833586163756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007083520195) (lf 666607516205088776) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324327) (lf 7674737329858134196246) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1261025489527685128) (lf 11543830572) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 62125695672337) (lf 1026919677798563892) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893198023) (lf 7010555456314998652936) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 101165807730720) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 872488965) (lf 3293463) (lf 855785096081817648) (lf 872488965)) (node (lf 8191210140627843104918) (lf 128651317035019) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416639157) (lf 126456722931776) (lf 12416639157) (lf 12416639157)) (node (lf 6778806339) (lf 828759097855049740) (lf 6778806339) (lf 6778806339))) (node (node (lf 253969) (lf 3342661) (lf 8191291228506517274698) (lf 253969)) (node (lf 8412526040113556504708) (lf 8486313007608072929308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047604256) (lf 126459138850916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136904835915977) (lf 8781343815899115896854) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 1351106279510458404) (lf 9150485875051465343020) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490512009) (lf 7674521149379438624776) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994799) (lf 7674593216869081333786) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12416393365) (lf 98965375664180) (lf 12416393365) (lf 12416393365)) (node (lf 132504104607917) (lf 9150611980239078457396) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027399313) (lf 7453340364479616499720) (lf 14027399313) (lf 14027399313)) (node (lf 25233924214) (lf 1044949473497317408) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 738671712145571973) (lf 3178789) (lf 1044943977012838448) (lf 738671712145571973)) (node (lf 106113677893785) (lf 8412535036313332006936) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150449853405433594008) (lf 119860189937736) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 55531981545509) (lf 828744804740546580) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433739) (lf 3244369) (lf 1433739) (lf 1433739)) (node (lf 100617059360931) (lf 8633977032190565351452) (lf 100617059360931) (lf 100617059360931)) (node (lf 9445602264933595545760) (lf 8855473108646722584676) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61030076604459) (lf 8781388851895389683734) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10268876933) (lf 3539327) (lf 10268876933) (lf 10268876933)) (node (lf 8707709976289488486564) (lf 131952938975276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 6493974564656153624584) (lf 14698504387) (lf 14698504387)) (node (lf 132507192074449) (lf 7674737332057157451802) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111123) (lf 1116998268757737479) (lf 14698111123) (lf 14698111123)) (node (lf 1499315) (lf 8486367065097252634678) (lf 1499315) (lf 1499315)) (node (lf 1720468) (lf 1071984263790706696) (lf 1720468) (lf 1720468)) (node (lf 1720444884563640382) (lf 1071957877390688292) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 9731907717) (lf 3457325) (lf 936857586492899398) (lf 9731907717)) (node (lf 11208532131) (lf 981868290106933272) (lf 11208532131) (lf 11208532131)) (node (lf 1548469) (lf 119855223881814) (lf 1548469) (lf 1548469)) (node (lf 13208400238163494748198) (lf 8781397857995132813332) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5435957257) (lf 3375461) (lf 5435957257) (lf 5435957257)) (node (lf 12416491657) (lf 1026906485403975708) (lf 12416491657) (lf 12416491657)) (node (lf 55530236715075) (lf 5534653800828964536328) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906726117) (lf 1044931880639922198) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517546408279781031942) (lf 83571944439832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702699) (lf 8412535051706494795828) (lf 11879702699) (lf 11879702699)) (node (lf 15839395980) (lf 828753600028393480) (lf 15839395980) (lf 15839395980)) (node (lf 9445818463007429755056) (lf 828753601639006240) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 103914386186389) (lf 14630871130) (lf 103914386186389) (lf 103914386186389)) (node (lf 846777897163571348) (lf 981884782781349942) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107586635) (lf 8781316788803793485836) (lf 6107586635) (lf 6107586635)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 999900283486847014) (lf 286725)) (node (lf 103914386137229) (lf 1080983766665396314) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638307680295) (lf 136351656640566) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287405265141786) (lf 6493929530858903093260) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 7379382255801213173892) (lf 3260721) (lf 999910180299456586) (lf 7379382255801213173892)) (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (node (lf 12953559197) (lf 16643981398) (lf 12953559197) (lf 12953559197)) (node (lf 128108608643239) (lf 7305703368091958116372) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10805715085) (lf 3359079) (lf 10805715085) (lf 10805715085)) (node (lf 15637815433) (lf 1116978477951549468) (lf 15637815433) (lf 15637815433)) (node (lf 56629748359235) (lf 6493884492663606050824) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177901) (lf 936849887629803542) (lf 16175177901) (lf 16175177901))) (node (node (lf 711652314142883974) (lf 10470088732) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819226795) (lf 7379562419573154644020) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 7674593206973476683784) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 1044926383752790048) (lf 679987) (lf 679987)))) (node (node (node (lf 1204359) (lf 3244303) (lf 7305703380186586021930) (lf 1204359)) (node (lf 6375858207) (lf 1138814) (lf 6375858207) (lf 6375858207)) (node (lf 105015642841239) (lf 900825487046672448) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913148743045081579550) (lf 7305631306099873546252) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 9887652997285959254020) (lf 3350935) (lf 127557308121156) (lf 9887652997285959254020)) (node (lf 125905692565667) (lf 774704903586414620) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575599) (lf 131956025983066) (lf 12953575599) (lf 12953575599)) (node (lf 8781695141208057757862) (lf 7453376399873705295892) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5570224147) (lf 3375473) (lf 5570224147) (lf 5570224147)) (node (lf 129204227498147) (lf 9150404810258172526636) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177349128326) (lf 8781316786604770230280) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291535) (lf 8781650060673777647638) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268893333) (lf 1080958476085460999) (lf 10268893333) (lf 10268893333)) (node (lf 11216124835161333678096) (lf 8486484157588052852788) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845519) (lf 8781442887394336833544) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 1071957877122252832) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483134469) (lf 3195163) (lf 1071957878195994672) (lf 2483134469)) (node (lf 35736342732825) (lf 8043555118842196099096) (lf 35736342732825) (lf 35736342732825)) (node (lf 12416639129) (lf 8486529200181396406336) (lf 12416639129) (lf 12416639129)) (node (lf 15504023779) (lf 891813890684928012) (lf 15504023779) (lf 15504023779))) (node (node (lf 385031) (lf 3293511) (lf 385031) (lf 385031)) (node (lf 10846928735012479320070) (lf 8412535038512355262492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115691389105) (lf 128658296356966) (lf 106115691389105) (lf 106115691389105)) (node (lf 16175145189) (lf 720658408315027478) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182728842672787832836) (lf 3506553) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 97318390292645) (lf 1035922479141011500) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747592) (lf 6125012661583527231496) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1080995317645164718) (lf 8191120065332397817882) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269787) (lf 12214255627) (lf 1269787) (lf 1269787)) (node (lf 132504104607889) (lf 1035926878798266420) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 936823494653018120) (lf 6107619411) (lf 6107619411)) (node (lf 16712130745) (lf 8781397866791225835556) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 581639) (lf 3260711) (lf 104465953226814) (lf 581639)) (node (lf 864779649745649816) (lf 8412580072309605793816) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12684976283) (lf 136352864600136) (lf 12684976283) (lf 12684976283)) (node (lf 129757943210210) (lf 7305631310497920057364) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 1433759) (lf 3424599) (lf 1433759) (lf 1433759)) (node (lf 11208532105) (lf 1053928081825906716) (lf 11208532105) (lf 11208532105)) (node (lf 4765294659) (lf 1053967665586847844) (lf 4765294659) (lf 4765294659)) (node (lf 130307900137643) (lf 7305658333195195957270) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12147925125) (lf 126452897726475) (lf 12147925125) (lf 12147925125)) (node (lf 1433647) (lf 8634112148975479734316) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 7453205256490795139080) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057856721) (lf 8781587012478017601562) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214830107) (lf 13422911560) (lf 2214830107) (lf 2214830107)) (node (lf 1482805) (lf 8486403093894271664182) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 6124985642184786214924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018049) (lf 7674737337554715590692) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 286731) (lf 3227913) (lf 891803990382641190) (lf 286731)) (node (lf 846763051944411276) (lf 15301959780) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 65424633159703) (lf 8855464076158700388406) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 8781325796003048243212) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 352267) (lf 3424565) (lf 1071971072872398928) (lf 352267)) (node (lf 8338730055520019054755) (lf 8855464059666025971736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 1117018059967332438) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 101165002424340) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456905) (lf 3539303) (lf 11879456905) (lf 11879456905)) (node (lf 1044931881714614408) (lf 8043591158634331406380) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56630687883331) (lf 1044912088490803208) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 855766397136388118) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 1026906486276390940) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 8486367063997741006900) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 828755799051681800) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 1044928582776078368) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335435) (lf 3178773) (lf 999900283755282474) (lf 1335435)) (node (lf 14966595743) (lf 1080989262411497483) (lf 14966595743) (lf 14966595743)) (node (lf 7010591510958326464662) (lf 1053947873035206720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967062686) (lf 1044925282898968588) (lf 14967062686) (lf 14967062686))) (node (node (lf 10537279629) (lf 3473729) (lf 8191264204709729747014) (lf 10537279629)) (node (lf 15369347237) (lf 9150359765465805717532) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 8634103167064992415834) (lf 12819292335) (lf 12819292335)) (node (lf 132506789404901) (lf 8781587009179482718228) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 15771984035) (lf 105564659515436) (lf 15771984035) (lf 15771984035)) (node (lf 44535120453641) (lf 6124994647185017716744) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361574202983892762670) (lf 720660607338283034) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10268893321) (lf 12080021515) (lf 10268893321) (lf 10268893321)) (node (lf 12953460911) (lf 126455917625396) (lf 12953460911) (lf 12953460911)) (node (lf 1513254010252492816) (lf 909828288926007304) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130791) (lf 909815090625675296) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630814725) (lf 3326235) (lf 936845484885573680) (lf 4630814725)) (node (lf 10625473221738958618640) (lf 9150359763266782461976) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115288703129) (lf 9150620994035402981440) (lf 106115288703129) (lf 106115288703129)) (node (lf 15772475619) (lf 1071957875780075532) (lf 15772475619) (lf 15772475619))) (node (node (lf 81605370723245044590002182) (lf 3195211) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 88859811120685952352403462) (lf 9150404801462079504412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557171361) (lf 131957099724906) (lf 106115557171361) (lf 106115557171361)) (node (lf 136905372803273) (lf 8781370837496880168982) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915460059277) (lf 119858310889516) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175256455500754599946) (lf 7305604282303086018568) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 202317723713616) (lf 7453277323980437848090) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10671595675) (lf 1080963973643681803) (lf 10671595675) (lf 10671595675)) (node (lf 3557187619) (lf 9150666023434607001652) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 1044943974328483848) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315186360) (lf 1044931881579446308) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1630343) (lf 3195179) (lf 127556101013566) (lf 1630343)) (node (lf 1335331) (lf 10201251864) (lf 1335331) (lf 1335331)) (node (lf 12013887643) (lf 1035937873914544200) (lf 12013887643) (lf 12013887643)) (node (lf 129757943210148) (lf 738671707312914452) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 1187857) (lf 3490139) (lf 1187857) (lf 1187857)) (node (lf 15637815463) (lf 126454307012636) (lf 15637815463) (lf 15637815463)) (node (lf 97322144410151951708749891) (lf 9150639029324633423974) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 129207851638955) (lf 6494019608349008805910) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47830433718291) (lf 10200743943) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 14027415693) (lf 6493992579054663139336) (lf 14027415693) (lf 14027415693)) (node (lf 132506789224625) (lf 828752502127362080) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214830093) (lf 704523) (lf 2214830093) (lf 2214830093)) (node (lf 169328347742228) (lf 1026920777310191670) (lf 169328347742228) (lf 169328347742228)) (node (lf 2039961) (lf 7010429357724455305228) (lf 2039961) (lf 2039961)) (node (lf 3187075) (lf 1044957170347261988) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 3178765) (lf 1071947978161815590) (lf 548899)) (node (lf 2214846487) (lf 15704342539) (lf 2214846487) (lf 2214846487)) (node (lf 11437512780695877238806) (lf 1035927978309894198) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410617757850) (lf 7010456379322219577356) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1400971) (lf 3359031) (lf 891817184522174526) (lf 1400971)) (node (lf 29140078338053) (lf 8855491081263790243864) (lf 29140078338053) (lf 29140078338053)) (node (lf 69823350956079) (lf 1080992560946430038) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407143526567) (lf 127555698065428) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027202705) (lf 3457387) (lf 14027202705) (lf 14027202705)) (node (lf 1400875) (lf 810742499382820908) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 6124985639985762959368) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856897071) (lf 936831191234412566) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143619751945) (lf 981879282806915079) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446959) (lf 8486403092794760036404) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448519) (lf 1044928581165465608) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 8191147090228696973344) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1597603) (lf 3211543) (lf 1044943976610185258) (lf 1597603)) (node (lf 12819095703) (lf 1053968765970890854) (lf 12819095703) (lf 12819095703)) (node (lf 9076653869361651826838) (lf 8855419045659984740416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 828755799320117260) (lf 1859683) (lf 1859683))) (node (node (lf 11610988677) (lf 3178821) (lf 1044957172628963398) (lf 11610988677)) (node (lf 99517413499013) (lf 8043591149838238384156) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356162593) (lf 1053962168028708954) (lf 35738356162593) (lf 35738356162593)) (node (lf 136905372803303) (lf 7305604289999667413014) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3424627) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 675614715459846152) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507192058063) (lf 6272640667264605274138) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805780629) (lf 1026919680415924276) (lf 10805780629) (lf 10805780629)) (node (lf 11879686289) (lf 12080627764) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 1071957875511640072) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 7674737335355692335136) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000375941) (lf 3211553) (lf 7453376415266868084784) (lf 10000375941)) (node (lf 88521357631641) (lf 8412526029114077249560) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953526425) (lf 9150666030031676768320) (lf 12953526425) (lf 12953526425)) (node (lf 15772442787) (lf 1044943974596919308) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433745) (lf 3342667) (lf 1433745) (lf 1433745)) (node (lf 12282355879) (lf 8633941003393546321948) (lf 12282355879) (lf 12282355879)) (node (lf 141300197630113) (lf 16107159664) (lf 141300197630113) (lf 141300197630113)) (node (lf 9150666052579048063176) (lf 7674584207470803320854) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 99516339658901) (lf 3441023) (lf 99516339658901) (lf 99516339658901)) (node (lf 130304007577741) (lf 125355869110316) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 8781343808202534502408) (lf 13893198019) (lf 13893198019)) (node (lf 132507192107241) (lf 999900282681540634) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14698127515) (lf 12885426187) (lf 14698127515) (lf 14698127515)) (node (lf 1482931) (lf 8043645207327418089526) (lf 1482931) (lf 1482931)) (node (lf 14698569923) (lf 8191291192222633558024) (lf 14698569923) (lf 14698569923)) (node (lf 17181802684) (lf 936849888569327652) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 9740205138888510980100) (lf 3375405) (lf 122058139484228) (lf 9740205138888510980100)) (node (lf 2886000675) (lf 8412697165899917639704) (lf 2886000675) (lf 2886000675)) (node (lf 103366039781530) (lf 1080973870188331080) (lf 103366039781530) (lf 103366039781530)) (node (lf 61029808136231) (lf 747678906567671828) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3318163) (lf 5435957261) (lf 5435957261)) (node (lf 12416589989) (lf 10470015004) (lf 12416589989) (lf 12416589989)) (node (lf 14161633475) (lf 1117021358905032810) (lf 14161633475) (lf 14161633475)) (node (lf 1062978719843958954) (lf 792716002353086486) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 47832447049751) (lf 1026904287253135384) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243495) (lf 7379517383576880857140) (lf 4228243495) (lf 4228243495)) (node (lf 13960298636) (lf 1044925282630533128) (lf 13960298636) (lf 13960298636)) (node (lf 8892402629997261095088) (lf 1044925284241145888) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88521223397517) (lf 8456421387) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916265447573) (lf 8412697182392592056374) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087635) (lf 7674512144379207122956) (lf 6376087635) (lf 6376087635)) (node (lf 3260675) (lf 792724798446108710) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 8781541983078813581350) (lf 1204357)) (node (lf 4228112411) (lf 16643981323) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091735) (lf 1116992771602710582) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 8781343810401557757964) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 80999653353768227677749252) (lf 3522871) (lf 1044943977952362558) (lf 80999653353768227677749252)) (node (lf 11611185315) (lf 6641602571436743295004) (lf 11611185315) (lf 11611185315)) (node (lf 11732417495893667069982) (lf 136347898544214) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407143297191) (lf 909808493555908628) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3260783) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783047434250) (lf 100067101294636) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 927851487757353094) (lf 7305577260705321746440) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076833871) (lf 8191246163922941165590) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1261025489527668744) (lf 11543085067) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 62126769446929) (lf 1035926877187522612) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972619) (lf 792708305771692040) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 891813892027105312) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1409359877) (lf 3326231) (lf 101166881472560) (lf 1409359877)) (node (lf 1318945) (lf 131949851967499) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 128655746220096) (lf 101717107974297) (lf 101717107974297)) (node (lf 6778806307) (lf 7305703363693911605260) (lf 6778806307) (lf 6778806307))) (node (node (lf 385041) (lf 3162439) (lf 1044949476315889738) (lf 385041)) (node (lf 1368103) (lf 8855247889082935050268) (lf 1368103) (lf 1368103)) (node (lf 175926222913568) (lf 128658162139236) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712016103) (lf 6125039690877872898070) (lf 16712016103) (lf 16712016103))) (node (node (lf 29138736029715) (lf 3408249) (lf 29138736029715) (lf 29138736029715)) (node (lf 11068262641749675245580) (lf 900814491930394668) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15638077641) (lf 8191029983444245594120) (lf 15638077641) (lf 15638077641)) (node (lf 1080995317913796814) (lf 8191102050933888303130) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10805780617) (lf 864791193341919286) (lf 10805780617) (lf 10805780617)) (node (lf 132503030833297) (lf 1026919679543509044) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 7674701293364533772296) (lf 16174948497) (lf 16174948497)) (node (lf 3080313) (lf 1044957170078826528) (lf 3080313) (lf 3080313)))) (node (node (node (lf 1105927) (lf 3195173) (lf 8191291214212866113584) (lf 1105927)) (node (lf 106113677893777) (lf 8633895965198249279512) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819341483) (lf 125357748158536) (lf 12819341483) (lf 12819341483)) (node (lf 195719848542276) (lf 675621312529612820) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1695883) (lf 3260753) (lf 1695883) (lf 1695883)) (node (lf 127005875298467) (lf 900805695837372444) (lf 127005875298467) (lf 127005875298467)) (node (lf 9445602264933595480224) (lf 9150621013826612281444) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1630363545429098570) (lf 6494001593950499291158) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12147957909) (lf 105562176487435) (lf 12147957909) (lf 12147957909)) (node (lf 8707655931444491223180) (lf 136350985551916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246211) (lf 828750301493461000) (lf 15772246211) (lf 15772246211)) (node (lf 132507192074417) (lf 8191246166121964421146) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8043492070650799079562) (lf 1116998268757737483) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12282388643) (lf 8633941017687197483062) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 5534689831825006821388) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563509310) (lf 891802890871013412) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 10268778629) (lf 3522861) (lf 999907981276201030) (lf 10268778629)) (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (node (lf 1548461) (lf 15301640278) (lf 1548461) (lf 1548461)) (node (lf 13208400242012120989734) (lf 765693305077186580) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 3288604689) (lf 3391845) (lf 3288604689) (lf 3288604689)) (node (lf 15637880997) (lf 8634112140179386712092) (lf 15637880997) (lf 15637880997)) (node (lf 1459205866317692932) (lf 5682227753418909384712) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1941739) (lf 8781442895090918227990) (lf 1941739) (lf 1941739))) (node (node (lf 100615582834835) (lf 774704900767711239) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 8486322028001467220020) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 747685503637438496) (lf 974947) (lf 974947))) (node (node (lf 103914386186381) (lf 1026940568519524363) (lf 103914386186381) (lf 103914386186381)) (node (lf 828761849185206420) (lf 125356540198966) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107521051) (lf 5682272791614206427148) (lf 6107521051) (lf 6107521051)) (node (lf 3350935) (lf 101166210383910) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1772067c829019d461e0799186a45f045c2cb80eca45b045c915c59901d948a65b480a2a44f0ebc0765225876203b2908c3c52421488e45f880aa443211c460521f888e10c290ed10d0d59486e03685370d26149290cc9351211209606788cf104947e627591f8a317462c067516386e2458a90bc8c1119f25344675215812e0df4076482380c2033c411894b101601dc0039164a4170efc076518d82260992461c0cf231a05ea413c0cf1046209c4a5893b1016230c90585128ad702642b5521391b216ba908c06d06fe03b2907c5310b5d482610f808d241148363a685b0a417002403b5173881a45ca904c125081a46e2903c03d014548164078870a403160403084eb2401480e03092018a5e14528b5d16b019d20b641680cea3ff1f6425151fd819e208c4a5880b00ed47ee030819502f547e636e8554a3ef203c46e51f59046033a8f9c52f0b5d45968b282c8926b253c49a8788a3e3016c1fc81bd02d147be03091ee910b203c442407b80c201ea8f7c04100e547b60ca80f906d645ca8f5c061230147a625b83a6a2e701848cc88f710d20b1c009800722e546660308813107a46628c5d18b0599228e49088a2a3cf20e442447f98032033c3fc87f090eb23dc43a51e587061d228f1c0eb0b8547860358239030d213610f808d109922ee49d88baa3bf09fc1b048c9914e2322426c49f0392229447b884c96d32da406751dd904a033a8bcc0cf22f20722876c0cf21da16ba8edc0cf0b6a43b68768822a3b346f412651d7901e206a18dc08f063547564908872a35b2384453882086a7024c08483532359474e4a088ac8ffb1ff4470495b91ee1fea475c94f11d525064a18940905720ac06748e991d223ec4ad51d183220faa8e6c2912399473e8a483e8a39b0fa444a88b3129243428e5c4e3230b041c8c251c98b3603b28e3c5a70c6121860828860a2b3035406d9158a38b01ac11b841f0309470e06787f910dd21b64a5886ca38309dc33b82cea37f24ec43251bd90b2203e49d880ea377078c12651b180ca46c28dcc063019e46340be51b781160cec05151b587d246ce8a487ba8367014c0d951b1807e01ca40cc94d103145768ae83a2a35f435c47e51ad80b202ea8cfc08f00ca09dc8cf831d10c646ae4a6886ea317462c43251a980ca467a8c3c21503ca033c0508b699046252c40b48618126014405d47ff8e262da23fec0cf0ffe20b23f7c86110d21fbc3fe880b118e461a8d3c827019d461e8c38076a34b24ec46151a390d223dc46351a18b3e18d28cfc2770591467627585e30a31466e08a826aa33301cc0028178874b0e940675197813e0e848cac8192327253444151918132463e2ca80eca31346240674839927620e28c6c839231724ec4135189905243fc0bc43a590560e94444c7fd1111461e0048514a30b024c1009158906b252c41a518380c6010407c8195230301cc8adc0cf22b6202a8bfc921109545be8b78860a2fb08740bc517b92962182423c94d108d22fe4a588bea2f3211c3fcc94d10491fce0e5884710961fcc3fc882511a6033c005854ea2ef2154127516ba2d620aa8bac129030920ee41d892110cd45ce0bc807322e320d48b7c94b101545b64a68830a1f3026487c516b858e45a63fe8868a2cf2554489c94f1225459643480cf0ffa20aa8b1c277058d45863668666a2bf0e848aec0cf1102456e4a58822a2b3015c05d515788921f3a496c9590ea2200e401892ca2ab16ac2ba51538566442a86cc5a30c69227e3cd90d8900f201c44f4289850e0a243cb5121890e44824a8c79b229a20264048950a2a302bc2be514f8f3a1ee28a6c79b0fbd452e3de83eb229324fc446c94f111920064a08801228f22b425c48e391c62026404893d0f7945161c884b8a2871ea428685e4a2830f541fe513f8fca1b443e7513d8f361ef289dc7a70fbd44e6454889792a6225a89bc0eb0c651b3e3678772a26b03ac259513188fa44c2447c88f09762004456513392a2254c445513188a644b2897c3cd07d544b61eb815f07f924de0ba8414908724dc3c44805900a210a895c80111361052894c95311c5449e239847507c60cc2892d1230f2d0f1e4a1888e87670f1c1d980eca24700cc01a8658a243097c057820ca23f05d42f3511d873e092c25f511b870a0cc245bc7090ae9173e2e784ff003222dc4a587eca2331bfc2b08574a22f1f6c3a7911592a2254c49351138f4e1254209511188e611dc04b827f070e0cc2887c3f3025a05a2886c0990b3a13c42b5510b889a120c1fd5109825205a2883c47f08ed441606a80d90c61440e06c80e904c906ce034810d0366021a880c8c521ff248441d46858d0a1a3c3cb50fd88fa0f5c1fd428381be039401c428185020a0c3cb50fb80de167428f50f98b3e15aa87bc069022a06fc2a08086a1eb1dcc3be838321e7169c07650f1845e18b2136c0d301c209a2133c26d01aa099a877c5990b8543b64a588d88c5f0acc337462b8c5e03a431550eb845e43a62cc86308a73165c29c851ea1cf0aec1548038a1cb12343eb50e3890e1f5a870c7bb0cc2437e49f88ff929e23fa86ec70d0fad436e3ca878d046208cc21950d98f761f7449e90d792a6254286ac79f0f79434e09c81dea1a31e843de50cf8ba6175401c50cd8f7a1e041f450cb87361d52864c285070a0b82863c39b0679) (ReplayFast.packedGroup 6 0x474c25d530d82ca1002985c39b06814c26386930788fe1f5a982c87f06854c0e19486f2a6030ca423852ff84fe0cc297ec091011e4bca97dc7b925f3250448a52f7876a136a97ac9410f794bce31d86e4a5e3019446391a522d24bbe8d3800f05914bb6048858d11f54bae049810701d9486690c867aa5d314549118076a5cf08bc08a922aa203018c2f1892f220205f2972c36d096e127a971c64f0de14b861b684b725bf20ac432849ea5bb010c296851525b7488c03a52418262490296cc70d0af5182e30590d2a5af036406b925b0c9e1d1296ac797050200e432582bca5a7088c2068178a5031bf494052d1901601da8b5c08d00ca0ddc10f916aa59f08b4135524b847618ca85ec0b9041942be32b924aa15b42bc2c2858f215942be85e8583215d1a5634a869b0f2d4b362e88616a59719643cb4357a30a0d5c268518ba31646a2964c38107914b1e27a84f30f2d4b168c2820106ae13441335179811e0dcc8bc51c3811e0dcc8e152c3a2de0b22960c1c104d5134626b84d10fad4afe2cb8520a57b14d429252bb84e247bc8b782c6a5730f541fd52b78a7a021a95ac5a30a4d4ace0f2824ca563161447d52af80d608dc07652ad807a14c48d18074a55706ac13147638e0a1d8c3eb52a98dfe1bda953c6490ccd4a4e259848125254a9640b80a0a5470ed4430523580d648d23b4c7710ed21f5a950c0f1007a01ca94fc5f503994a763b785c2a53704940e45299843e072294bc40509654a56259929387ba11da948c4a901d94a3e1c0823b24594a3638287d6a1e708ec879528b8e8e1d1432786f6a513139c28952878e6603b2929c23700d6494a942c187006a147a8ecc03d03ca4762941c5a724b51e2621684270f2d13be2778788a1e70e3c87952818c921bda93fc6fb0ded46f68de824ea4fb168c28f527b8b2e147a417c82f10aa0514126927987d2223445584b88fef05ec87f87f6a4ef1d9c08385c28ecf1dac3b387d6a4eb185c31a52739016491a932c369248e499440552718bc605f28bbc8fb22ed49be01982bca4db1204105526b847647a2934d203234d499e37b86490cae0af2932c27710da0c7a931c281057949868b79162a4bf203c03b525d916a222a92dc38f0e8d49662738514a4af1c041ae435f846e04a40c2435b86be1f541ad522f8b761df2914c6ff0fad483e019813307fa0af2904c80f00e5481e3808360a40720cc0a351fb822a09928fcd17100e547d645884baa3db088447d51e9871e12ca8e0c36b230703d4023833b2305468e40688190141467e29d8524886f06548be442f885e1e3c21b519da34614528cbc40504ee458c8c5c86323560c7a3f9c0910fe5460e0459196a2cb022c914495380ca45924a7c0652315173e2e685ce8fdf019c3f7494d842e460a425c3731095252e07e920e8b6b16142da494386da47a249dc09123f124e61bb92089267019c8e0492f8b164672492c06f245d248e10b91fa9243085c8f6491d8b06480a48bc08b240d24461b8919e80ef018403b407380c201ca03cc06100f101d60308074839302340e442c780ca0b1a051c08b0145029e04580a6863b023c18e41cb811a072a0e6c08d039914560338514813f022c04f455181221542289c0670a25146603385188a2f019c28b42cb80ca0b2a167c065059d0b3603282cc82fb018c0be417b80c605ea0bcc06302f1153e048854e8aa702442a940a181160282052c08b01490c7e047831e8aab02442aa48439286210a485c9431215239e4a188e69197250c465489b9286226a480c943120121e64a7887890a3253c42847f592761fd2419c93b106523ee4a591f48fdb252c3f648cd92962472459c94b119922c645988b0912b22cc44a487f916621fa477c8fb11dd13be49784ee921b24bc48b4907925e2432481c92f120522d64a988b491f3254c48848f792a6241a453c8a7124923d645388f891c3229c47048bd914e22f2479c8f712451fee49087fa91e3248447a485b9242216a3f8c94d0fe122e64a688b890bf253442f478992721e2245ac9330f11186e479861a8ff723c430d44ef916a13ba00cc7fb00311fde3fb80188feb1fd400c47f18fe200623f6c7ed0031476607c806123b1495610f8373093d458e0329162a2fb0494031917ca49b0854926521b8b2e486a896c47d2259446e04b911aa21f016c887453980de14e2170c06d05c10cc604b83308a4301bc290418580d606120c5c06b03150636035818c810f01a404340bb812602ea0c4c06b0311061e0358186a1a7025486941df812a077a291c06f0a45149603785248a3f01bc28f50fb89e243ea864c06d2191494e1c791c8a4a31c243eb524f80d608ac0d58184a3b347640395175845601ac0d09174a49b023408f81e30391492e32a8038a4931fac3eb51b1807e03ec8d8880d10632534418814690fb24bc43e524781f646c2922c70d248712141ae524180d608ac0d48184a47f122491ec70d06b9464e09984789097023c10f884b039121be8c9886ea4771c342ba52398eba170a91bc22f04c9149e0378526a3ab20e4450484b90960c7a452c47f08e9212e8ea884a90cb23dc45244e190ca24ec45044d989c21f4c26c48d7914e235a4adc5bb0ae921164a5884490d300644ad8868a46b08ac076523382fe04ea8e1d1c3063d48c61c487488593019416448298366)) (q (ReplayFast.packedGroup 6 0x347c2958d1ca8f301ac034948c938301aca3c87cd00da2704252842e938351e43e6947f29462704297853100de41ca4e0c5eb138152961eb83fca94751e43e689c513da01ac03481751a6905b60b8816d0ff15286297853120e5527e40588bf0a2551e6a4e85eb28f152763d88445281151e64e0845928f12786037806913c242daa3cd47f00d25254a3c89e18a5e376a4e0c9c113c201ac22c94951e1127860ba89e0a93747bc40582c511f549e61e69278a5bb139c96e5499a4ba0fa29a4d34926d9221644283a2a92f123c21c549581ca038431954938f46524638a9116a8ff0394070863328fd5236732948d1a3601ac034948f832234d2a46c06b1cca01a46af4e659cca06540cb8e5c9ccb39940c98ec4a903064c783547fa8f6063c07080d3290251f4a3d85eb290252343e587cd00d251fc6eb94870fad52363e6818f00d252246ed947fa8fe06547df54818bd651ec0c780e501a601ac84585c3290e1f943eb948929023c24a45c1951f45522607080d304d6121c132548781ca034c38285c2a90b0384069826b04ca121c07294838ece170aa40c0691b6551fe0358f24a8fb116413550c59b663c240c98e94a047408c85b8677218951ee2f78970a8f301bc83f547787ba10d2a37d46f0fad51d624a913b28e712e4a38c8b112b951be00d80290e121c3415e536f891a4dbaa36c88d07d551ae1c8830ea8d310347d55467832a065c731546588fa1f5a26fc47b09bd518e037806b00d23c146d69461832a3e7aa2fc06d00d60f5421a545d80de01b4a2dc6470d51516607280d32471002640888c50a5e144c0048074a5cb0864972545786d64bc2a2ac36b12a51fbe3f782c8a8a71e443ca828ea8a311fc239544f846251360d78186a89709c4a24c3790591511e2d7925fa4be2372a22c051020a021aa21c5810a9e13fc45d88d0a8830a0c290543f8b4a1482a1ec0d901ae1d22a1dc36f01ea469a46ac5510e5623cc46a5439a68a02eaa1bc603039950d6047808d1b2a354e2368d52a3ff089c1bd91fe82fb0874092817ca867018c112882a8ef713e43cb41a18342061a3bbc7770fa21dea488c67701221b7413b895305922444435839d114e1caaa18c05b0cd94c3e98787bea85f23e4445542d830e10e29b9c47b26e550ae0358187005a03b2a14c47b0fad509e31d865ea84b10fc9be54238dbe459c3ed542188b25022a0fc5610af51ace32386b2a83b0f6c0a98400a8371c4432086dea833123438680b906c1505e24a84baa82b136ca09c3910ea1504683d8db70a5a420aa07cd7d1ffe14b4800540d9fe6400c36e900aa8171ebca04c7e70f9d501e31d866126934d244825405878e0fa2961d2c300ed1ace3598666a807026404a8614a3b308548ec54018f5e1f3a9ffd0d70fb94ff638187d68df31bdc37c86fb0e8d4fee38787dca7f30acc33453f78cc24fd64818890a7d312140498097077a4fa29f9c3cd02860faa9f8c093012a083a9f7c58d0e5a23cc41553ed8c76198249bc7ad126d4fae04c809525991a0e3418796a7d31c1c1b053e78f424f9a895d12b12ad4f8e9f18414a7cf10549f2c7bd27c7201c4a453e18b8615e29efc093012a08329eec84312ad4d9e2429366a7b70a2c1468796a7b31f4c1f193d78f2e0a3423b53d5811e0da441547ed80ca09c43f653d3824a230a9e8c0910b1623ea9e7c377044e469a9e6c0f501fe34029e5c6d906614f263d187dca78f044c9e2c22d01d94f0e08993c1845e03b29dfc5a50a494ef6092821d00c647748d391b90fe246fc28782cea19b250486653bb80aa021a9dcc7050ee94ede31d90e0a76b437c3dd53b38ea24ec64018944a75f4c3c86853ad8e121b5a9d5c6390c82303296dd2db0a25106608a81071bed10462088781083139f61b5836f1cf94ea619a831aa74b132411693a4a74f180c2a753a581ae12ca9d1d1a300ed4e86116939f870212ca94dc21d253546560239194a407480c40d5209a412206a9cec7090ccd4e6e04b838701d94e6637f86f2a72f04740928de0a72b1fc4406539380e6203440c89169187018c46151e7843a07248f3817aa40b481418d5391866e4e3e13b831aa71b04340df8086a71719443d98796a713036406b8744a70f0eec242870d01620d829c2c4e909ce415a437c369074221bc18d53838e1219b218ec36904e60cd418e51958676028c8ca83a2a70308c4098818ca6ff168c29253518b3a4d429bec3d509160ff29bdc6e126f3123c18b8470a6ef11ac9495375878e22b29b9c4a526e30f7423846218c421c8c3ed536f817208429b6c6390cc14dae33d936991ee23f29b3c3b509c54d9622a83fca6c7055c1fe536185560fea9afc15f089e0ff29aec7e70fad4d6e38987dca6b30e1c25953578fca4a329aac5a70e8d4d4e3658666a6a313c4290534f8fca1f5a9a6c7030ef94d2e365866ea69322541f45347927e44f29a2c4810fad4d0e1eb8476a683187c303533f8d8a199a99ec44f08054cee05c81d7041d4ce62e885dca66f0f3424a8414a66b120c1fe533391f221da998c1d7265f158430b532d8652441a995c7130dc54ca632486f0a64f123c23953258ac21842991c1d70c254c863f483c309c54c7e45c88daa63b1fa43eb531b82c6177298cc64d0c9600e298bc561262b174430853138122023c371520b875a482a988c7bd261f) (q (ReplayFast.packedGroup 6 0x4f4447d8ea701163a12750c06f00d606f47508f21032a25c274ece630a6225e4294806f20fa3aa485a8e89837a3a824b5c40d124125a60ca8965a37a01ca1a6ce630a6225e4294896912d6259413b82711d12038c037801b005240dc7f5834d07f20cc437e82bc9d13038c037802905fe1c3437f83311f9125ae03794871d5125a673185310a5201bca4394cc92cb398c29889790a5201bc4b29487216925963e682ff060a398c29889790a5201bca438fe720b2398c298806b12f201bc29494871e3a010c355861d01f60dac38293ad0ce21ad4164886322d220644b294330b1642b42b891b71ca925964b589650f7e24fc37f891325fa25a2737c7cd037a5362731c06f12f241cc74e81bd0a523a8403790a29cbf191c3334e53928a1efa4bcc979031e14bc296852900d6397c7378e53032a3a8478c4e5381c2034c7318e531f623f84744826b09aa0fe4a374e6381ca034c2e194871cc63a863e685f29cbf063c294806f00d65334a678f03290a53424bcc52f0a5a1aac2c7852901ca034c037806d00d2017c4bc82250bc6397ca6694cf1ffe170ca2c876f282240fc33b80fb28ae470272fc5290a5a14bc72f81bd1cdd39c6182904e9cdf3a847378ea29cbf14b429785290d5625e44b6c5e312d923d631388f5107d25e607280d300d63c0c78b8e5f1e32170c0de806b00da3b943ae8f1b0cee39c44bc54c9880a253a3fec06b00d2086c1128d2a8b671ff42d954b784e20b1a743c06d00de39e41b583051d0d525638a8678a7271c5424a93c8a5830384013848103bd470607d836b11f6230c405800500e546ce013801b091212340b44fad84ee254a74dc37123513a6619d93929d1306d4013801b07ee080c0b4485f90be220a73fc0d30036532273ec7a1236644ba73dc1d707ba11ca734cfa10a5e3e7a68ccfad0a5e3ec2355cd190d56284428689ec9cc73abc7d9497ba95236c2355c6ab1a32398c4bd852901ca034c0348e691b5614ac4be8db09ce30394069897c9cd3270429492c10d55398e4bd89c10a5201a49608db492f701bc2978e6312f6533a731c52d0a5e14a407280d300de01ac35d85c3299a3c5c0de8971032a470417f8fe09a33398c35589c1143a14a407280d300de01b403594b7037a06dc0af94a1299a533c8008f051f3e27b44d685c30ede1e7c82087b91a322482731c6ab138214a4037806929b9346649f888d225d1aae68c806f0d56347475446ab9a321aac29480e501a6170c35d8a11138228743ce87b9127a44a42ee85c5228627b268ccd190a5a3a8c68c852d0a52398c07280d300da170ca2c8e6f1d3239d433b86bb1421398e29780e101a601b40358e631d2639ec7388971032a39a413584c908823a6c20689c49ce339c422b83051cfe3a22693d171124509ee13d82791169348e3dc88b51279346603494951a45345e03580691a26085c07280d30b8601b468b806f1a3e017c3b794591a32349c73e80ff0b2219dca6f85190022005446154df918a469487f91a7001a05eaa6ed2c11b59536e03780691b9d536629485f2a9ab06d475754af8c8e19a29dec08d230d470602089c1037a01b4035802700364704729948728b21dbc3b38eaf07ee3ed47bf8f931d8e05a42c8837904e203ec10394af03fa38942028f2f01164ef2729c1bd01c2034c0368fb1202639dc13284d31ca547060de80e501c2034c03685c31f62404c1828e7704ca394e100904f096a07848e08e52a9130ddc8b9497d8d76170a4bdc06d00de1a9c387852913820394069806b037a25f42968f19202a429c2e194870eca3abc829897b1f6525f64e0806d00de1a9c38780e501a601ac85a901d1e42170ca4387651d5e41747dd897b81f60dac0ca821722e625f44bd531d8fd250a2960c1bd0be525f644f897c9d5f39dca44931c9d4b522498e826a9d3f22341f746ab80de3aaa353c6ab0f161a9a742c56f1be539c617f8e709cff01b473d836b01f609c40358e6301c239dc7349467042e24848f79173080a202c74d917b23d20b2433b8eae9cef038406992c09cdf039406985c30ede1dac3a59459290e01b473b8ea51d0a164473f8e9f0ade1d9ca148df10902022c13694d506760bfc7374e7f80da39dc33b83790b22039406985c30e96521c071802909d6235436c86dd1cfe4c1c19854d783825222a6ac06b00be03ec1b5915d0746220c40c89171bc6085c6ef54d39e0653460ca8f9ca99f41e42969080a99b41f4a65c52d20e9515ea2b80110a31532610380baa98f1d9c3b48312a40707ac90154c5a98a3cc40f48e26a98b07ac0f18e18a98701bc0358ec90326399aa60c79b0fb552fe2b086f0a97b183431854bb8e1a02e42be54b98bba174431654b78a5252d64e085f2a8ab09c4a2a54b3827a1772a58c4eb0a9d4f4e10e93d2a95f0fdc243815908b952b644683e8a95718e432f54a7881a4622a3fd47f1a0207a46a2547f83d6078c67f547b8fd21c14a145203a40602820fcc06900d634d410e82171a96357c0fc826c93c30de41b58db70ebe366a4e0c0e101a601a4a3f89c113c21f34a3d85ef04d6529c29794a98a5636aaa53c5ef0f9a518c4b854a3a94236b2a3dc9e10daa27924f0c9e128f54ba600b800725d151ee2f589e493c30384a3f80e50c6627824e0c9c128f552360348daa9a3b01bc68e852f0a623a7268ec06f00d2) (ReplayFast.packedGroup 6 0x504481f85910cee0dbc1d191a90e560ccc9e5902a824307f429480e501c2034c037806d00d60d3401f812106b2400478281932942533c83e85c328b21d2c3b7908320820dbc07d9247101a204c40c8889074e12d413481e10ece02841028e46813f0cec04f454b844a05e21acc121069a01bc294854b081e0d622a5c1210a521f340e085f289df0e6c25f440f81ca034c0e094871d5e170a1acd0a30a6242d2090c06f02423e7c1ac8f9500de0c147dd435983fa01bc03581211d9204740368f81027a0d34a61924706d6202c436883525a63ea41ac840f1c4e531423693911f15103e0fe834d024201bc7cf835903c201ac764811d027a530c0368f81248e202c41a92d31f52204c444836b01f6034c00d80bb06660e8425a8fbb00da01bc7c094c3081e0bfc7b9440f81c6038494b92ba86b301bc0358ec9023a04f4a61806d23623e02090c1fd069a00fc037806d00d6065c1ac840f09de032410b82191e0a3b9c77c92471e42202c40687cd22f645b40a3801302420b1c9f38a1c89df0d340fe819701f200fc4b2440f86b20d3407c81fd007e01bc035840f12d23c12207c34d06b207f407c803f12d201bc03583051e410d661ac834d03fa065c07c80d300de01b4035801b03c207ac0f1840f20363c7472a8f5d042e02ec19984ef06a60d247f3903523de09c41b8920489df01ac0378f1d00da406c82c8dad248e45cc405909d10da11b49c79034881f0d34037806b0a623c541a6853100de01b4807821703fa04740f0834d0a6234540f5819701f200fc037805f12f2391c72b83051c7e36b4923892122e6202c406840f0816394441a846d124638e404792651a3e23ec2e4854b0c8613ba4bcc979069a07f46928d650a6201bc18290a29a4b085c0cb80f900de36b47318e0b1c6a34942c090b09cc736b4070802703be14c4037860d214216144b18d249c6b36b4069801b01761c3410b819701f201bc3eb8e0b1a4a161c2c085ad21661d6c50c4e0b811e0244819846d22e6426a6d6c06f06d60ddc1b8904908da409a692c217032e03e401f805f230134560f1806f1eb125a610b896891c71e7c47185e492f33594692834d03fa065c07c803f00e6204442d8d1512f1363e0f1929a9a2b0d340fe819701f200fc039880b108a01bc0358d15249a3ada68ac0f9007e034c00d82171a2a25a24bccd651a4a0d340fe819701f201bc4bc94c5042e093a692c34d03fa065c07c806f00da344c4bc82171a4a38d472b83051c7e11841b591731ca135961a681fd032e04f40358069038a25c2692c1fd03d6344c4bc834d007e085c07c896892f307f4037806b12f2382a689c0d3003607fc689497983d612044c3435980de01ac1ac8217042a086475b8f1108c20d6410b806b00de14a407280d30b861d9c7904359869a07f429480e501a6170c1ac89791a4a01bc3b38769032e00fc72b905d1a3a475c9234d2581ca034c29485c3290e15bc03787d70ece1da43b090bb06f2065c07c806f00be42c482e92ed24e525e607280d30a52170c037806d0ece40721acc52901ca034c2e1834d03fa0d64692876f0e96065c07c803f00de01cc405880d1026211440c88891a3a38fc4a18e5108c225e2692c359069a07f40cb80f9007e01bc72b92091a3925e69268e1886b31f4c07280d30a52170ca43834d03fa065c07c803f003615bc039880b102622244bc8359287125e63e980d3003625e41dc943892f31d2c07c803f00de01b4034805f061e1d7469289792032407c1b792ec92f31f4c07c80d300360dac4bc83a29a4b01bc82b809100de01b40358ff91df2412c7e6811d270a1fb268ec1eb1a39347e04782770fe1347607980a09a2f20cc4244d1583c2344e23f80ba9223011407992028d57199c1fbc7910bb90d36034806f03fa36b41a6806d00de01a46c1806b1a7236b407180e1088e115c25989c5081a36ea1a6c06900de01ac69c852901c2034c2f9834d28fa35921a6c19112e107f6294806f00d21aac1a68d1d122207f468f8e8929b507f629480691a2637242948d130b1e039406994870b8601b4034805f004e006c69281bd29aa35ac6c58d150eca1d846d2836b0fae0fdc73181691a1e07f40458049230e355268ac06f00da01a43538ddd0cee2842689d48700d601a43e68e851d12344c68a85e31a2e063c2f9491181ca034c2948d1d0b860d34355806f00da01ac034805f1a3636b46be8d351b56163c6da82250bc6139ca2c876f13c250446cd86770a3223247338d090ade1d9c6d78e7f12220d3c6c74d1d869a01bc0348d1d12f636b268ec34d1a3a3a1a750c06f00d23a766b18d690a563592743c06f00d2373c737cdc90a56376268ece6f1a3939e62958d869a1b34342958d0a9b47367c2958da29ccf022c1b580f51059398e8d98e7e9a7b01ac0348d371a4314ac69e4d1d80d234746904e61a7621d3a4bcc33328710d36294806f00da25e41a690011cf23a2480e434d9d3a0d344bc852901ca034c03785c31cc2398c7338eab29aa3eea733c06f1d0a3a247334e8581ca034c2e1876b01c2070413590e304c9398e4bc852900de533c7488f9f036e5212730ce9d0a52398c02189790d5601bc02f823f01f2086c73094cf28c6516403990831016164c1bc896311f5398610d80f900de01ac02f8ea11cc23aac0ca8e8728b23ab42c980731016)))) (q (q (ReplayFast.packedGroup 6 0x1184a3f42c1842e01b4034805f03d603cc16088d51b1635ec1b78968898b081429480691ac601340348d6b049a51642b78d6d0b2211844af424d81ca034ca414205823a14a4034820509ce259c06585910a1205ec41e8865098a25ec1268d6b28b235b24bdc0691b4a51646d3424d80da01a41268d8b12d351646c644c580d23704a2c8dc2849b10349724205823a01b4034805f1b02358c6cf8db906d6085c07f84b7098a09340f5820490630484064834d0a0a09b40fc81c1031e07f408e806d00d2017c41889690b1213ac4b38d811ac6367c6dc836b042e03fca534967823a01b4034805f009a259c6ad8d6b1ac24b4c41b87f104e20bfc6ac4967809a0474036806900be259c6ce8d7b1b4a4b4c41b87f104e20bfc6b74967809a047409e80e501c201b4034897b1afe0db44b385e3297236224bdc0ff042e0474034805f06d6469c8c487f5081a09c46e082ff1ae125a6294806d00d2017c6b38d851b4236f410b80ff06d610346e991890b2251646ea4831824203241a6850504da07e40e0818f03fa0474036806900be20c46b38d851b8a368410b84e7009a03fc1b5840b108e347c6c9846d1b1e3542418c83112d21f4c3ea80d3003611fca1c49698faa15ea4b3c21701fe230a418c12103f203241a6850504da07040c7883103f9257e034947f00da017c6ad8d5d1a8a4f341b5821d11a920c608e852901ca034c03485c312be085c4b3883101fe1d9c6d249678ece01b40348da506d6362a4afc0690ece35aa418c52901ca034c2e184eb0b120384034805f1186102c2f188cf0a9e17d431687671bb514164188505012214a407280d300d215bc2b987d70b861dac6e948318a0a022c29480e501a601a4a418d0e8a0b0234045808f00d2141467f84671a091416046809100d2344c2b78d50881720dc20591dc869b0484064834d00d209b46d1836b03f2070475080ff042e063c0fe811d00be141412984c508ae257a282c0c9024220c42c18504906301a4064826d0242368c0fc81c11d4212dc4188d0d069a0dac07f8217031e07f4069805f0036259c2958db912d2093c0f081e301763534199846d1b2209dc4bcc31b10ea4f524b4c217023a01a402f84c5011e02346c8846d1a99259e0e08ea1096e0d341b580ff042e063c08e806900be371c6df84e7009a259c8ee8d1f1b2a235403481e31aa5259e034943491ab04749344831824203241a6806904da368c1b581f903823a8407f8217031e07f408e805f011620be0f584c5049d141603480e501c2163c3198dd6898b216442a883911f6102e284817a84db03240fc812103fa09b41828e86869b01b40348e791b0109b6034830504da1d946ee806d00de1a9c034811d00da017c17b8d8b1b9235dc33b84e7009a09c44b38869289509b629480e501a6170a064c1f90382063c09081fd0a5214b4136834d01923ecc20583051f25102e0368f7f01ca034c02f80fb248e0dac40585c328b215bc3b38fb51f5e344c976821d1e5d03261a681fd007e07e40e0818f00da03247c38e2105fe03c47b583051d323dea064c34d024214b40fe803f03f207040c7811d00be3ecc71280f101920bfc7b8434d81f209b4090852d03fa00fc0c7852901ca038c069805f005213141a694870b861d2c282856f08161dbc3b28771214a42ac3eb858909d619dc1bc88d506aa1b6436e83312061102e29480e501a615bc2e1821703fa0474090805f20a64134a2c87670122162427590551a260de47a5918923ba23ec0f1840d08161fc4138882e8a0b03e401f91f90a52039406985c300be0d3408e80e106b2248c2828509058218cc72c876f1c81131613681210a5a07f40c781f90a52085c07c803f098a039406985c300da017c80a8e3328b21dbc0458d1d202e3fdc40b859106de23ea262c0e501a6170c10b80f9007e0474036805f0ade40548089459060a1d9c0488589202e3fdc689836f1e7647740f1883084db04840fe81f90382063c13684c50a5e14b40369012898b14b4297805f069a39c4297852d214d0d3610b80f9023a491c1b5880b101e20d48bd89230a1a142497740c981160322136c52d00de3462064c271019247bc2829394819309c404580f123de202c41a917b0fda05ec28380c9059108162b78d0a83f307f409e81f928f2063c03481210a5201ac1368d350a5e0814a40426d83fa07e40c9806903fa04f40fc9479031e0484294948d1b6a14aca428db0840b039407080d3290e3a942e141f9824201a41a6897b069a07e441f88c9024201a46d584e71b6a01ac69a806d1afa14a407280e100de5164a0885910cee25a428c41f9824201a4037834d1b6a14a413694592822164407280d30b861dbc6cd806d1afa27840358d3503fa04749698da91b560134070805f040a342404580f50ece13140fc826911f60784952426d80d20d3409081fd00d634d408e813d0a5207146af821702f6178ca5a420581ca49dc10284c504d925a62f186331b650b06022808b023a085c68e80f31036205c41c87f511f60b040bc434d80de533c1a680fb024214b481f852901ca034c94e806f024214bca66434d83fa00fc039806f069a533a4b2c4cd2851233684990870dba40ba1acc2250bc605ea1a6c1210a5a01b47ff852f20ea204c444880b119a45ec29480e501c6034c03780690052170ca2c874b0ede) (q (ReplayFast.packedGroup 6 0xf348e750a1a41600e484dc0b706c1421e905835d06c202dc14f8038827313dc09c82830ad541662ca85c2a0af091c53f4c71890a31c2829d34f0b7617ca756cead0f792f363c286e49797054401c4bc983a6083a5e0cbc917962f347b98bc09d4745243df46c5864a02640159053219e177423f934f0d8a17cc0a68ea28d8b16ec362857d069619ba829c023016e413e2b585950af941360a69232a097008c05b856b0b7215f2824c1690bb940de07484b29d4700e427c866d0cce0d2c751503583be03a42b55033888210ba818c48526b940ae48a8901284d409e2ee85ef203b04ac0b450199d1204ac2ee5015892a4eba4f4c09f13d13a262ee85ed02d137060ee832508fe17446e08039016215f42ee81171d114046075856a9fef16f40764faf8b56342a015c02b1f5d3f861dc83649f9b1e9c24a87dc9f93095c0764fb585b61a9a7d8c1cf04193ebe072856a9f5302e424694bb1d4616543338f9389f215aa7c0c6410f3a348a7bfc4f90ccd3dee3ce92fb28353966486848f1cb13dce38a889e9ee310cc7b5c2310262077a7aec1150b853d668e787be911f223c8974f4b8d6a199a797c5a10e893c6e48a89410f7d3c4635886471dd13c3e3658e329cbf1ac472f4efb922624a43a74e25876a3892765c61f1d953bde3d187150fb53bc60df82649dd31ebc3514ecb8a1a42e2763c9151d770f1c1f74c6d8e261c746364eaf8e261c746644bc38e261c745e14ead9d3e24fa754c61f28e93a9e45884b89d4b44bc9ba84be9d471d9c2be4ea18206476a74cc4bf23a61eea744c05b06c93a1e073826a9d0b143433c4e7f8e26235273cc27f0cd931c61da8364938327046384e718d6a19a2737c5bd0af9399e99587131cc7243472cc9590fb9395615c866c9ca316ec36285469c831c549e44e3f845203b2418c3bd106138e638a88d49c6b4be48a74e33855e19ba712c2af06c938861c487769c1b4be49954e0b8d821a9a6ebc6c70cdd371e1c487749b8b14fc29a86a69b870edc1b24dc18642076c0764dbd8f0e0faa6d6c3890e89368e3cd87a11709368607e94469b3f087c8bc4d9d843e470a6cdc129241d36563d19494801303f40044d9389d2510a6c8c08b2875363e03293ce9b130894880434d8e020d32023c047236d361611094369aff03dc0504d7b87024f1a6b8c22f0c6535be09291e69acf171c9a04d6589024cea6b1c705245d358607b92ac8b6b04042da494381fe250a49dc589127524ce1ba8932925f019c497482f8b0220ba283c2350a0d081611a82049abb122c9b14d1d808a34720d0c22b0341356e098944e9ab3120c9af4d53892a44ea48bc0f1122d34561eb8d149a8b1bf49944d2d82ae5092305c2350c1534ae6a2808b011e267c5068d2b142d2646045808f13222604696898c9a9b016415e4d45933e0a645064d4386060c243bb4d3f8cee1fba69ec6d30a8d34ee2d3838901d934ce14c83429a63075c4b34d2da5fa0a64982891a9a570d0c99992fc9a530f742184d258f4a1f6a68fc9290ea1345623e84709a271ecc21a8d118f261aa2687c6490dfa19a2686c1952911342e3aa93b10f7d34263ca84349a0f45c403a4d0589924b3a681c3d708fa11ca67fc5a107121bb43a147efa5d21fba67ec3a9057927864e08c6f0e2231d24e0c7150e2631aa4bdc477068e44424b6c1af0a8251124b4c27106ee0b1a4b3c5d10c25257e329803891ab1e6c13648318fd21de2417c4e90a9d2026259847b08ed1ff6345943e8e8304442a180868e7f0a1488d45078b3e52f2282c6ff0caa157c37844c5846e12ca13ec27d05c1103e39f80eb0e810d36194835c85831c543ee89571136242c20987850cf507e631c936d0e2a4daa090c4ff263e16ba064c6772891027e04f80c9024207e4294852d00d6039406982c10b861d9c78c41f98192048404f81f9058107f610c895083f301a4035852901ca034c2e187671a81027e06481f9024207f429480e501c201b4035806929ae027c296804d1a7a34bc6958d41060a51646998d4301fe0dac2c8834d1a2615bc6948d3b023e078c10a87f30c0617d43188d3e869b01a4035806d1a5e0c14699836b1a5603fc26287d500be33f42bd81eb230e141469487fd2582183469f409f83f201ac03480c9024207f469b94d700d604f401f852f081e3c8c17f8ed71d96519c07c91ef1016203440c834d22f601ac0368ee904e20dac1648507013e38346898ebb011a047c3f6409f83d6027a207c52901ca034c2e1874b00d6103c0368ec71dca3c6407c8197060a516477b8f1b06d6491c33b880b102645ec44491a912863bc422f8f0e8a0b01a4035806d1a5e017c1828d3306d6477440c809f05fe34b2262c06b00d2023c0468d3108ce34a21a6c3051df50b060358d3d0a5a14bc78b40c9819207f41a6819305810d360fe812103f20324262819129b214a403487cd1cde16ac1a644c581920b060908529058217ca205c6130ad50d360348dd9081e35aa160c96d138109b640487da849b17d431642058c1a077a064c0c903f207040c781fd023a0484036806900be09b41a685051062081426282170ade09346c08d9f1a160dac07f882e849b14a42b78217023a01a402f84e7009a093406680c10b22102c40c8d1d1a1e5164688424d8ade085c036806900be0b046818d071a1e0dac07f824d11aa) (ReplayFast.packedGroup 6 0x3ea29c8c54915da2bdc357879b284a2bba7dad4a709023ed438285491876311461986af20221e6c61e8641240a4f34a1b89150bee4e425e6c5dd027a1ef45e6893ea02346f48088e78a68f0b7c3564fb58e0a44342a49483062e1cfc7da878d0f22174c2b580eb0b4239e43568ca1198a31fca1a8cbc9f6b17747da813d198a2f349a35483a91a1654a41856b0efe1e1427b94d18f7a177449f946d827a51b2a46c4810e0a15242be80b529a21e6ca6a879508e211dc24781c7286e1ef449f893d11d6435c3ef948d0d5e328c6b38c80a9ab12042ee813d03f61ef423b893f079651b2a68c705005602646628fb50f22433ca4ac2a30cd9520e2a48595285e15ac6958cc509ee525433891a92905529e5a68aeca5f7529c4bf92faa98b123c23a50358f2a174c2ea903508f14bee31d861919561e6ca62863b0a92533c18b92fb25e5533e1dc870508fe0d74a66c29121c153165a794c385324382a53c97f294d525665e9495127a435ca4693aca96b1e4c23854a78a9218646558ca10f361abca128ca2a92b453c65e548d9942521630f8c7e969b1c145a6942f237a1f4c2be856b01d603640748e790176007c8a4497fa8f625faa3fc3c728af52cc1f64ec7827a44ba4bfd47f176a51fc4bf85d10bba04f43578549290a3b1ca2b54858e065212a3fc97f28fe17447dac5dd027a1abca46893f0f7a1e6c7da548d8e0622341f794858522375aa3fc6af0a922ebc843893f122648145db547d8c9a0a8c33450b38e06076c23f8dc12165421e8a78bae9f6b1e74666497f92fe3ed4843521193222452843cd3115e93ed6843897f0ba234c43098bb5198640645af8c43053218ec2e885491322245436f870f19b21c74665829928fa22ac87d9211282e3ed46035211853218ec0f6945893230f1ca3c497fa10e4844698947f1322174430990190a925214a43863b0ba223fc446891328fa4bcc36f829505320a6c1ba897f154a0c6c438942709fa17743fa813d07a20faaa42cd3115d95206a5983eaa8ff51fca428c3aa8ff17446988613210e484480c854928fe5202a42d087242217442a48d310c264064a3fcd2b290a0a64a3f5487927e1efaa3ec5d128f9521631d85d113362cdc3df893f11fe223448986610cbe4bcc36f8295053613f41ba85dd063604f443883eb07a21fd2a40d08729024842a41c72317fd52065ab947f29021dfc3c286410f7a32f449f8949111a22c466283eb03da050c25d941714fe123c5ff844723e952062a487bf127e252448988b10dbe1b9419a84bf0972331412387d9092a481453f8bff197a111c35d9090a8ff17443df893f28fb2234a3cd4b307dd51be3d982db087148469088d31157148465d68b8b0ab2174430981db038e2c445db863b0132152471a913d175e24fc47f88511226198497982910672177435d813d03e6091c52a81bd03760c549088310a8cf0b54329828ea1430b6c97250198e0a40642dd85dd00ae15f2843c5d10c2646c485085590aba1c1c23f81db013228748435459a7ee0fba850c5d10c2646c469885590aba1c1c23f81db0ba20264a2c863b28ce370490590a106ba0a44140879921c1519e00d9019217151662ac855d0e0e076c04c8a0b1b825162843cdc1210d518e1ee84af08e15166383847f0132282c843545799b248146654723892a0f34868901527ce24fc49e8949042e22344898897116248cc36f911309721c8ca27c0ff28a951262e8944780b61772993c1c7264d510e38191bca8771b4422c83c3061950de38e920522ce4f22a1ac61f279950ce1ee87b10f2d39e673c833090631c1c418480190021eeaa17c7030b2a46f42b546af8e06191c3578666a84b4bec9025411896611c27dac6bb1f694f561ee8478a79f125493c4557813203ac0748557007212cc1f28470a76b4ed4a13529787224a5a71ace3524094f36902916727592d363818b4ca797097410853c78f1e1aec3514e798c9a39e29d6c71d0f461f6a691c3cd1a4547d616d91f4a723123c42183cb08e14e3e1dc9418a4130c5c1b14b4da37a48242b54a5196522d340ba8a50a70b0cc4238537587ba11dc88d81dea293077c8a48474a6d750bc1f4536387ba4dcc25287b1088a1cfc218535f8f621114218533b8a1a4cec3de534191ee24f299dc945120e19e2999c6390f3a4382994c3cd0f5622d298fc79d16fd2f364468913179a0faa982c6410e3a3a128a2c48f22894bbe1e184daa5db4fd41f752e9a8e63f328f2d1e50ef94b961ee92c18f6610d2956c7930ccd4a96603924716bd4a7614c90ada15a4342934c7e524d14a5e11f84bea52b0e242385277891e11c2912c3c5244949ce1238a548d9f16ec36752698f621b448ab526585b6487a923c29924670f341f4477b89ee1dea917c47b26b9483e14c83eea41316542d086c70ee54816320871d0dbd480e3e782eb0ee947e623d83dd094a11ca8fac7b31a51479e3f285950b421b443b951d7879a470a447c495111d30c63cf8c30a3a70a441ae51cf89f219628e1c29107d146f627c91b78d8e199a8d9c5950b421de28d8c5d903ba184a774c6b71dd146a61ee938aa30f473c89e5179a3ea25728b9c2af06b91db63b683530cdd45260ef9294a2370f742588470a20311c4871c23303bd42e604f89e4a16311fc85850b3a4164284153835ca16315bc3b48360a15b))) (q (ReplayFast.packedGroup 6 0x13e4a61856b025603a42ca94d703bd3706336829117f73a8c1f74b4d885211e216ec2dd123525fe89e90e1127e1e14a56491b96b632fc14c8c831eb21e7c3c290e085bb0a2416e870919a6246c2b5803509ee13e42ee866d0cce155c60182fb05fe47e425284d9045207d40ef491b8e12334c3cd80eb01b2165473c857d26e6300c2ab87910bba5354425c0570175155e1e687090cda0a448c342dd999e2d6c61f839b1f5e1c2465287b70afa155c2b584f90cda186416e915115e1155e38487b701d6036473c82dd0cda1e443238cc70c321e74a6a8af085bb01643f594388513006c5d8828905ba006c3b642dd85ba0a245fd891b01721c14825847f005602648678325053e0d8a16ec55700360a2416e876d994a1b1630c8af085bb334c5fd8cd10f361b145fd8b5b197e0a64a5982dc8d8b2fec382802b0132174c2b585b929b2433c1378cd10f3612040f08549194a320c7d486c50f7a04f404d893f041e23ac0e38d668d8b1e6c6528b5b190632fc3de861f053224fc49e8879111a23ac86b834307d2359c3ef83d11095155e00d8bb10e0a0a24a17857d0d5e006c5fd947b005625fc23f904b29764c1c3b68b4d0d8a17741ae813d26ea0a4415385570ad613e43da879707960fb444a89490f7e33425a6c02b013240d419290ce92ff1c14a3d8b4d1db246f2144c01b17620a242e886131a62006c4bf947b0e0a1f9498387e5187e334c65f8b5b053249a46018495246649e4445839121ae3f34368870f0ee927a638393068513006c69891b10ba2184c04c855d0ab20a2480885d1203227a42ac855d0132334c668879b0f7624fc44685dd027a2ec438281db1f520fbc23f920b1b82474a808c5d1203227a438290b30d5e17742be80570176035c08487490d8e1dda16eccd11d5a2ec2144c5d10c26006c698901913d20b742ee813d05121abc7d48cd285bb15642ae87050132370485842898ba2177400d8d310c2640644f480990ab2076c2df80ed0aba1c148d885f302ba06ec0de81a700720f8c19590b105ba1ed496a828907620c2a16ec2dd095e10ba7d4ccd1176232fc7d48b5a9db319348db48ef82ea3b6200dc01b11de2fee3f28705268a479c2b58035004613dc2f79048979b10e4694844b030d006e4778d310ba2006c309488f95021f160a18247111d006e4bf87e50e0a1f5c23285d10bd615640ed8099204e1774010801b2892015c029857d21f616fc0768bcd239e1e5c3e287c707620c525e6c7e50d6e1ce4353837f0ee925fe38285d10d8619bca24902691df2f345da870512fe00ac04c942511de412c5fd948d219d2feea1288ef123752ec2dd89198bba05642f948efa84a1204a3d8705179a25fc015910d0132152448d85c50f1a1e443ca85d30ad603ac07485b90b4253648679011268e12cc8938471038e0c5c39f92f30d5a537c48c88ef17f6181c97d8cd897f72fec61c849519754d1e2e9856b0b4203a42ea87950f1a44342a49347294e123ca6f54a7890211c439f84391a5249de0d88186a0231e544bf8bcd0e0a152466186af202249dca6f491ba8f6246ca538cc30c7632a46218b5f19b2301c24a8299079a1e9ca3f923312ae222c3ef85f71169529ea1791bd07c6536a48dc4810e0a0f74a5394db1236330aa6fccd9286e332a48dc4810a9217742be809b03f611dc18b92f3123621fc6998b5ea9bb1ecc3298796a9b7120438290110bba15f40fd8476a84b2f344bf8e58a7b3015c9c7c10901754bee30f8c869cb332a430c8af48d8b1c143624bcda8f625fc72c8033006e15ac07580e9179a11fc192938f229138d65db9437175d2f364bf8e59179a38d497d53c78e7e11c271ac0370ad616e4a3d8705176e4d1424080370ad6168407480eb07c644342be93c70f1a1e4471a8baf0d5a4d1c39f94109c6b152471a53478f221e349a353c7976e120401b856b01d203ac04c85490bba07ec71a912727b212cc3d98bae9cb325fc382802b0132396423f904b219e4bec05c94250af94dd61ee9375025611da72ccbcd12fe4bec8de8705090200ac04c8bad176e529ca6d8481294e1e6c31d85491c6a2ebc98d84810e0a00ac88680990a9215f42ee815103f600e427c93c70e1e1ce436f8e59224d4f1e9e394c2a9b7433ca6cc0b50af9535e2be94cf83f61772a61c47708e60e1c19854a78e0a16542b584f7284b17740ac9052a37b1204a3d8705005650bc8de9011284a15f42b583dd016a155aa12c4810e0a50bc8de90110afa15ac23b80b503a60a0a97dcbcd12fe438e55c861917452f36a3d8bcc9f531e6c14c8eac979b3ea44bf92fb21c650945e64c7d8f3631f2a12d39128495236192938ea7231e6c9c84bcd979a18ec6228b2f0f36530a5e6c549291a38d4240863b0e0a00ac8868099179a1e343c887950ba615ac07580e90b7216842be80b5219e529c356873f05be5042a53c79b29862d625e6c65b1a56152471a879b0c762f342ee8317027a53543918ead0afa0a642ca8b59163e46a42b54c7d8f3e31f2a46c63b16c2520e14c90e127231e7c64450e3a9064e4281ac7950baa40d48719106a9072bdc3cd863b0e0a412c01580990a92533c18b8325219e2f329c8c63b15ee1e6ca618aaa9f534bec4bf8fa89f6b04f47564fa99f6a4e447d48cc50f365096382854929761654858856b062e13dc5e64fa98e0a) (q (ReplayFast.packedGroup 6 0x25c8e952ad812a025c23a527981a2036c13593dea4cb12048e9803923cf074ca6151d387c60f9401c4bcb8e12192c5e58093209d4736105820f020e09aa827d04f0af546f62bd91b78216170a8dacb5b187e461e1cd84b8a28f0df419851178f3e1e845f650c189f600e2136c48104da42ce2e893eb1a62075c30b859f1dae18ca858c703236d418e38994c084db18ac13650618c821c749bd93c8a0bf1e6ca48505b82b24f2a828c7b305b6191c35a86a499931e6c389904b0e9d17ee2e2878729010d063818481116e15ec3b386670cde1e443c994cf222109b61a08cab04da332466c84811e22335c669870912f215ec72f8ecb081e33340fd87110bf53c46381934e999309b47888cc89cf31ecc9324cc98f6e288c513870912f215ec3f580b51cf22f2c604866d0aaf0f348e64341868233247888ca70e262d3c13685569fdb51cc3ee4f63894a0f7421c8d290886061a2abc9f913fa1c2445b857b0b56026c05a8bcb0cda199c148874f125221e41a2834307360c5c61993730d962fd42ab8ca897971e44326864b17961772664c3411fda3c441368cc89a4b187c6924cc9916e1c242bd810b20a216ac4bc8cc90e2617ec0fd8ecb1ec61e9464350518b36103c5e685c29ec74bec88b4e79812647e49b981fb1cf2177419590ce8bf7414486085fb1ec541462fc85ff1ed1332666a8e5f190a103c7578cc90c3e4f342ff8f6903f63b2e76585dca0974bd44954fed9e2209b47f650498e2624fc49e891321ae4cac2fc94c09fdb1e6c45b85ab1fda1ef281ad1f926e612940fb8e7906fa13627f6c93f128a24f4489880321ae3fb480cc7130e9d3fb63848fdf1d5e3324a6085f924093f9e30f94c09d774ecc89e43419e2209b46678fe719a20d0475d8c3e86832d6c240839b0e1222dc2bd8e5f0b56026c66387150ea624a4493887921ae0d047208fcd062e123c9b88c029fcf333c3cd8709116e1ef42d5894510063ebc6638fdf8c8e3d2a7d7c7150e9d3c461368f109e4b1aa435285a50a3d3c4638183e7116e15ec2dd809321721c0c24088b71e221d9c9564f118e06120445b857b0ece02d4333866f0f221e2c88881d325a909b6240809904da167c28386311daf039c11d912684db0f9c1364ebb8fce25e25e6c7090d6525e638493448c4312043104645862e5312310c7091d464d4a25ec7130f4e44f444f893f128a24f424d849d1226200c86b932b0dbe1d443a786210c8a040c4bc42dd8c3e1f6a136c2dd051212f4240826d0e124d72136c2891a620b7425e8bcd090209b466c8c090f421c2475183cd0cda0a448da426d851234c416e84bd179a12041368ca91d762fd276ac6cd0be509b616e82891a6212f476a8713179a12042a4870904da0f343d38ed71d46199c2ab86b519953b5ea0d8641279a24542fb884284db301c5f693910c3e09b276ac48119ae1c249ae8cd5179a301475dc5571d471e447514bcd8e1247e49b98e7901ae03ac2b584f709f2535c33388a98a7e170a25ecd310902152425e8b4f16c21c243eb87eb1cbe2d0ca1a8b58897b34c424085491daa3b5c45484bd05221c249a548f98f620f74240847108e61cfc0e781d3179923b638987a50fb922a66198c4518521c2430f8e5f279a30f225ecd310a920e6c25e88a911f204f475d848f1a6212042a4887b11da2454863941b062e11d40e38f1110ee3332788c49517ea359c5f648f98a9223e41e3923317ea30243848e5f17da50d460048f99e4a23be3ca85dc915349e46049437180221de3848e5e897b12041ee84bd10ee11c418b90c71d7621ea43bc48f1d760e6c8a344bd87ba12042a4813d1e4a12f42388317218e21dc47c86e50f0a501225ec39b221a12042a4848f095e3cbc78888ef097a22ac454891321ae506c6668f6d8e261b7c3bf87dc91df04f41cd823f0422026c47783449e4b0e6c240887b115a431c1a28317013611c4108848f047e12f276bc7eb24a13b566988ca719ae1c249a287eb1cbe33249e68e618c3e32126b9c6bf281523be43e88af09711b16430854685bb23bc36282dd16b6334465f82990ba217ac63185591a622bc430981db23620a242ee90270bde512402b8053190643ec54181871daa15b46b98fed1fc614c46ba4d739cc23b5c298852b1ae53b5e76b85e31fcd3b56667857d0b86045c08a8ed5245e30fa76ac39b048e3db2730cfdf0bc63b52477c2dd0ba234c430986c511dd37062868d9491df17446688709204e51249a546c58d8a246a364c2990f3625fa362c28905ba46c404c855d0ba2177409e8709142a333c669879b0d8a00e402b94310afa191c2d58cc70f761c5473046c58e1219346e042dd994a334c362828905ba1b2465f8cd1203232948868c830c3e17745ad8299263605440ac8a831e4a15ac01b84f9057a50cc601818911dd3c965418c8301d6036407485950b42061c7d79363180605d478487cd1e49406614482dd19a2329488685d30baa15ac64180eb01b203a42ca85a10c3e3ebc9b185ef180606345418175202311647844faf96b6333c61f83c907364144831905f20b61c542958cc720c21af46314ecb8f223b2a364ccd1194a1b143848e5f198e333c652910d09024d14669840f0e2a1b247518ecb8f92199a364ce5f198e1e443338c830d923b2c6314fa987363b6614c92789d47177438487930c9a) (ReplayFast.packedGroup 6 0x310c9ff8d5d150d4ffe2408165080244440eb80191952336464385c725f60ff49ff843d180d4ffe3d281751aa623a647485e69ca7394c33053c788824bbe3f492ee872f18ec1cb497f853225fa9b5c95512ae53fc49a53658f1a17725e0c48102ca0ff42268bc0a6c7174c2ee4bc1890205941fe843d0902059420082a1056212040b284012222073c8f385dd0ba62f02974c2a105624a9686785dca4bb0a841588038a36b1ecc16d86510a3a1aa2885d11103ea0ff286fd0e10522442a850c7050af940ae8b386e0a0231fa44764f6d9166205a729c9031ca53c9e81594ea91f323e43df4ed982061d341b7915c9d531c142bd4d238f42348a692c3170e1e1b822e0cc072a0a4a921e2c3c50b821dda47cd0df27d923b6382934490eb1ebc35b94088ff71e9c3d68c888033006401587fb0bde1204a748ca126c62ffc53f8c7f0c5653e40ba8cc50c3e40423fdc02b003230ec2409357198253a465087fb10ea2ffa473d3ff124d21d600c802b197e33143898b57073631fc47c861f0f4a123ca3987e28ff700640158c3b16ae12049ab8cc1073632fc66287e1892a1c4c97440198fc24d8c00c936517622d6c60183cd05324d246b98cc68fc300642408b5b26ca2ec461f94e926ae333c6698ca50532320c3d2861f2266300c47c848f0fbe257445891b48a9b033c478862689db0f749e38d28872f0f34a4c4019890253a400c93630c764d5c1cb854d09da1fec3f08b108ff700649b183970ff62fb45cd83cd05324d246b98c808ff753a400c936309024d5c1cb863b0a9a13b43d2861f0ff60a6476c8d731d5d1fee31d94e900324d8c24083970a9a4d5c276861f0c562dec5d987130bde53e452a81751ae6103c79344ed8c7607845d18b4f18f62fd465382990f4a0f3438987fb2a02234c48a89570dbe4ecc1f486251116153c27688b48fc32d0c58f94f516b91536655925d16c10e5e24094ef00310c6e8308ca280334d94a74863b005612049ab8d2507ba23e4258848f29c63aa48f390a111da34ac3f0899b16862d743d285c70c3e1c4c3ef94f112aa257447f8913126a22c436f83d1079e15349f6829b003212e443a839706351f8614c87e1190a1e942e3861f0fbe25544ab895d111a239c45885ef150a12ec1f781910bcd1f8614c839b0e261d4c3f087dd0bf21e049b58f6c91db2c445d988ed073651ca850c48126ae2d845db8cd705320e6c85051e7890200cc8f350a18bde061c25c88ab11fe4db466684492141538e5978c45186630a45c58c4105321e9430f87131db353cc3ed48ed976e2e6c4768bb29d532e8c5a78ca71956542c14c839b0e261d4a692d3570c7654346928b1116c22d3c5a18b5d163e1c4c2e38fcd29fa255a692c63b2a0e0e6c76c950f0e263aa414c87531f9a34945f647538c7625544ac88791226200c1a286df29c61d4a754cb7b1d522e6aa87c63b24bb3024644925d176d3b665d18bf52a123b62a86cc45186630a45c58c4117b253d63d285c70c3e53d2a85cc7b194e23b4655550997ea12546555507980a329c5d98c8524bb0a641e685c70f5a497491955058f5a0f3492e5503816a08429efcb7b176e4ecc5d94eaf9d5e4f7c66b5501879a53f4a7fc5c528fd53f61e687ad1085535e14c94d6a9df0f5c22894eea9eb0f34a7a54fb8da25082a7cd381031200cca7bc3e5298553d69ee93b29ae711646b954f3a35e4fb2a78d4eb22ce1f82a77c16507f953b609e8198a9c7026c2a494e2a267354c89992329cc7398ca75c63b0dc11ffe38e87fe97872f0c3888bc6a7af4f5ca61487f90fe2412a74c5d11daf075c24086172646156476b8632a9cf116426e53f5a7ea4fb2a03c299280d4d9624083d702ca4d92a72d4cf0971538e2d58576a9c3223442054df8b421dec2b54ff78b6e3fdaa6dc1d72599535e1e69348a9ab036431954cf900622baa62c135031152b624783171a29529e2a491549abb114c6ae54958e263aeaa48c91512ae4182a46c5490ae92f0624083d71d9600e45e080e309663452a1ac459264150be22d87cea84b1c4c7e6535988ee4d64239540587361d429f0c6cb284123de47b892687270e641c980cea7bf1c4466653cb86fa11c29d9c7130f4e1f6a9d8c3170dc14e467d793b1229d4cfe381933ea6f709cc3fa887106354dc613f9146a6a71c0c337534b8d8e4d1e15a866ea5eb0e6c40052658e12008c05a904e89c3138424f42c18f4e0b0276bc0db1dad439e2cc85590ae942ce049809901a2037c9f05035812a009496a4f11a3a611c25e0cbc124c93b5628f86a69d97025401794c2982f1e6c3d0879d182d3a8e0c3842e9c6b1934a4a4bcb82a217724bcc6410e221b82015c481216600aa310c59f0c6500ae01584811e221c244bc86211d9622dc2bd8163015e17ac2e187c901ca2f2c3334bc181c60cc21a0c42f0f6909b624091cd08e60716116820a80570d04240870912f21fac0e2802b1782199c33787930c9609b25e0c34112f21fac0e28ed484db44440fd904e80571c2413684810bba17cc9f887910f2a174c2ea8bcd0cda199c888904f0a7e02d42ba8549005604e4873827f08e2123c71a8bc0838b1c24240815904ba1774108820b0f2219b433383011d464e0417f81c49d47110c81a43418c561c0c24083411d460a2433683d705520aec0b291110272177296ac47308ea))))) (q (q (q (ReplayFast.packedGroup 6 0x14c40218074800b0654004852f21fe248c00a800525b50eae1dd83ab01d954f60298086a6c312249b051c9822a472294dc847253554ee24690dcaa73050c8a5553787064f0a8f2d1e50ee54fe632393f8a527039c07487449fc31c0c949848d01720abc7f05535812602642bd5533812a026430b55318fa61df2a97c43305ca10e2210c4210f2d082604a809301a2036c104552d82fe10d2a95c3b10e721ddaa94c78d0f1e04eaa93c3b10e6a1dda949c7030d8e4a9c00c50358902025404b80db01ba4a4c81a55258c8e548e3d982db1e494d2e381934aaa4310bc17186692a3f1e4c3c58432aa3b211c406469d8d3a1e5aa8dc1bd03760c4aa8cc7b30d5151fe8e9947eaa2f4fc40ac9278a8ff433ca3f8038aa2b04bc107551381ae3a1aa87d2fb1951523e01c81d325a9053e2458211041a053ca874e6587aa4e2a68dce651abe523c68d55118e621bcaa87c0950071543604a809708ed542e3e98210aa0f419c83b87d920f5541631885072a0308ec23954ff8fa61dd2a7ec5990c6545360ea914ca9f30df41c186f2a9eb123c44f54f18462061a6bfc0491afd53be1188131030953a608e817aa9c710d421894d1846e061aa4bc6210c2d52461c78748a66f1e9c99b53d38bc64f4aa41c55d0ae939a67348d5ea57f4afca1f8776a8ff054424081d30276082c0d6826ca7c71e6c9f1913c847b073c2588257030208f2a36c7b31ff21e5aa2cc435286f04d43cb43db87b20f6c01c4ff987be0f8401c4edf9ff2178c76f542d9a82178c6e751c19dfa178c82e4bdf80ca47025eecbdf0e3a2f729ffd08f0fb241aa9fac5c70c3e450a9efc61d11a94dae05c857882af055c20153278f2a10c2990ca7525d3187c537529d8f6a1e5a948c89b12ad3f263d88fc8a42304b40978796a3cf0364074826a9f930f84218425b84b63f22225c44b0861082613582089b3b09dc6ce514d8bb2184a88fce9f1251442e3808329091a02e41578362a0a7129c94843fb8902442c1fd499b93364d6a815c48f26b53d8e14c94589eb3125444f4f178ada1f5a78ad2ff1a293b5e14c899110f60cf269bcf171a6e14bc78a4ecb97be29a40ba8c2e9d0b0c5c74245b38e9a16ca742c5490dc939fe06b80d50965357631d86de9a570c4c9dd830c8e47187c3914c87889a4c824cdd37929d5256e7ac87851ca521fe92e83fa8ea7125425c401b803611c2391c5c7223d1b6e2d587548c8b1c44742460190fe0d122f3c39b1fd912f624a91791f9900ae46788da80370c5ca754019803600ac00c8cc30bce1e541e583d707ba2eb425e8bfe8bcf00ac00d8019198633143cd94e91942120463f87bd0c3e1e6c49f893d21ae179c99387de8bcf435c65f891320c232f489488eb0f36171c30f8d670bce1f7ca6086db091e24d423884090e7e35745ff44bd8f4253421cbd46d0bb9006e00c801b07ae0f741cb8bb119a22d6c94e8c02872f19141cb801b07ba00ac3a987231d96266c58f8b4f16c212f4a3d8b5c897b18ec6918e7f0c0212f2391c63b1a563b2c58f8b4f16c22cbc69184950bfa50dc39147538c8a0e5c00d83dd07961e5424081d72646185c30e85490bba321c09e895a8c8b0e5c31d801b07ba0f5c1e58b7b176e1e843228ba30ea61ef449f893d126a435c2fb947b27bd1d4e5bd87a117161ef424a893f127a24d486b85f72299191600d83d7072e0f745bd87a1176e1e5424081d72646185c30e85490c890e5e00c801b07ae2ed43ca8b5f079618ec14c947f12ae0f746038cd90f4e1d4c65485dd027a0fb44458397116a310c2fb8d52990f2c7c5b087a10c89256e14c895a97831fa41d984e28c8b1ef449f893d1226435c97986452299256e9fa83ec8ea7006c3ca8ed680372f043a98c870c76006ca748bc123ce256c9b991f9062e1cfc0e78f630f321ecc8298b43169e2d845ac861f0e3a40ac3ed50538036321c5e094e912b64dcc39f91e723f2073c7b187b30f1a0c5c14c863b28f63abc90886e092b718ec7658b43169e256c58f4ecb8532445c9db4397853232a431d83cd072e4dac2fb947b27663352643cbc100322d7c14c94e91952321c2e38ecb180e1eb41cb4ecb8032006ca748ca917822d7c14c91e726e647e439f81cf19b23d8c97d87b319964db48d793ac80372f0400d875380323344015891a8037006c5e0863b29d21d4c3cd8ecb16862d3c30f895b163e1ef4240893f127a244c86b9061229a2d6424787b305b6487c9744ecb80362f04364875292bf174c79247538ea62d824adc5c71a451d4e00d863b29062f022e0c65112bd13b6382895a80370064a748ca91782321c2e3863b0b8218ac6218bc107ce00645af829919b24bec64387a50ea6335400d84811d96414c22384ed091e53cc3ef50538e0a12048298574a5d3479c240847108e61cfc0e7942c9d971e343d989912922332a3a9c71307361d4c3ed4d5d8f66525a5e0c4811d962f045d8848102ca100450a92e89783538ca748bc11aba4ffc5d18b9b0c3e39fca3d8bb2a9c72f049ff94e917162c446ae879b174618ec24087bd127e24f44a4891321ae22c48308baf29c62dec24a8d53097217e4372833521c1538e16d87b3292e2e6aa4cd4dd0071525e89490d70b8e187c2f387df02d6525aa39c61f16854ffe5db84811d9605942008a2325d1357600c8bb5003212040b283fd089a) (ReplayFast.packedGroup 6 0x4c401c49c58cee42024d6c7a7225644ea4cec32d064200624c3c229012a04548c74971820648324b1c1fb03bd248e03091fc839700fc08f81e301f2072ca8e807490a30444034823b24551c8e2c484eb0a2519d608f82150395198e11292708bfb1bb46d645cb9f2e3e542f18ec287db192437943a581f601da13dc13d267109d6327930281cb0b1433d40e19e12522c6d940d3a0e219dc834409f890211ca04ec59104e2248a02fc7e92519006e4f690b9143a01bc03680690f3e006c04e8a1100be26b404f89e50d821a9c38780d3138a05d44b8845306260e440708a1901c7412c3a840e180da01a404e8a11013e2794360805f135a006c06989c502ea25c422983130786288c071849513a9034e3d9843d28bd017e04e8a1101a627143d9801b217228743cf806f00da027c4f286c10d4e5464aa2805f0e1e172c2478971088227543de89871292452c45881910975034e04e8a1100360394070806f00da0f3404f89e50d821a9c3878a230c66038c20680d281c701b404e8a1100de027c4f286c10d4e1c3c85c88511439034e00d80d304ea27547e692912225034e037806d2002178c803409d8036034c04e89c481a7038c1f690b9143a111c4b88441087a26b404f89e501a60384135827b003601b403485fd17f60a4418783b9133a0e9414c8a0a81c70fb485c8a1d088e25c422089d5087a26b406980e104d609ec338801b0f3e0394071806d00d228642fe8bfb05220c3c1c88a230e8e3a6438a81951bb917f60c981911ad50fb613d90b9143a1e7c036806b00d20c4c2178391091e0fb440089d48b9701b403584d38f261e2c21a43ed80da01ac217848f00d209ec18990b9143a0f0c5118f73143109ee13d89c5217228743cf809f0f76279449f86d30d9a23fc50c8a0b26da0a4426983ed1359134e21e90fc87db42e450e87bb127e23fc9b689130532267485c8a1d08fe288c38a8e5084f7006c04ec175013a25c213ac01b08ae11044b881751389027604f85ed13c9017e037806d00d6111c689401b813e27942f690b9143a09d404e801b142209ec33b805f080e214202fc01b142209ec28782750cea027416190b912e228743cf87b9128e201449f888d11fe24d42e285cb09a6017c07c94b30331017e04f89e512c601ac02f85fd272a00fc02183ed0cc626b450586cd05663b6a2fec0410fda4b42269d4b30335006e04e90b912e228743cf87b9127a44a486b89451006027c4f280e501c60384037806d00d601a4360801b0d4e3c846a0870f09a61e343c78a230c661d147e68723113e27544fc848f0c2211ec376847089a742e450e801b143201b404f89e50d8201bc353870f28ba1aa450586371ca61d3c02085831b41027685c8a1d0f3e1ee44a28803127e244c446809f13ca01bc036806b138a027450886c100361a9c3d995191e162864387945d0c6e193c21e8a0b142a26b44c390e1276a35743a7893507d6012c2fe8d92813b271485c8a1d0f3e1ee449f8275013a09ec33a867709a624d44c3d0b9143a01b403583cb0872123c428c89f1445134e13a827b0cee19c404f89e500da01ac2ef84d31e1610bc7848f0d0da64a0a269d0b9143a1e7c3dc893f111a10f42fd89ac84f742e450e879f0f7224f48948945120e027c4f2806f00d63c8478285e9060a14fc36987831df23c7450c874d0cf102764e28971217228743cf87b9127a44a449f888d04ea0384069806f00d601a451184d3087a11044d6826b013a34e476485e9032e36f204ec9c52172287413a8a2309a610f44d6844113aa039407086330f1a25c43cf87b9127e214449e896300be19d433b850f0a22227c46a8377044e177c30f88b504f627e41e882c71a62184c43191bf130e071c3f891a7048e050c04e81f289a701bc036806b1e0a10bc33b94f484eb01b40358ee104ea42e450e879f088e114c4e291c1135909d6035806d217228743cf80e501c217cc2948ee104ea134c09e94b91dd5134e035806f00da3b9c2c790b9143a25c42f9852900d234bc3cf896300be09d401f81971d7e39dc26484d31dc63b7c11380fb06da47f213ac06d00d625c40378ee700d234bc07080d31cb63b94273804304ea26b4226816513aa09ac4c382471d7d09d64b8806b00d201b469790b9143a258c07080d300be47044e2844113aa09ac75f8ead2296092c13a83d1272b4e5403b51c1879a4f9420b50b98bd642e2728c89f091e0f742388317065253ac50a46b9a9d60a4418b835c8c4b1c1c3f483bd0ee90e9603780691ca1006e3a5896301c601bc036806b00d2017c014809f13ca1ae4353870f0e62288c50a913d11aa227c49f848f044e244caa289c5092a126c4ea847b00361e3c23889ed06621894a168333077a470407d83a4803701b403786a70e1e1aa4a2e87930036282aaa2c06f00da01ac3d995190f2610e2980c47f2601550e1c884daaa831c2c1fb866caa7f4c0c19494b4a6071c0498146b38e061aca434c27110d225a2712c4851c4907e63d181f8877706441dd55118df65442a95c6bb2a55526e05c92d882af122c0ab4c878906321a8dac6c1236939563868e549e1f1c2c787434d88fe0d32023c0f5008d507e37f941ea7df11f4a5241a182520682970c065293505b6031816ca5b702449f7518980c646228cec21925c1248e33b919d01910eee10b94e88013)) (q (ReplayFast.packedGroup 6 0x2034aa8c8191a39553e2c185aeaa9b18e4994554b844653a2aa4c0fd0011551e0c2803305c1551639c8774aa874c8454444e186ee103427082ccaa6f1ecc21c54f3a9e64d6aa8ec7010c9e1bcaa8cc2292319544622c92f6aa030d748a28d14a9eb0e4435c460989ee18242b554f18532256aa60c325220d52e635a94b38c8e4e72a45c10d04c951c62d39536a2af1ec48ab545f8b4e167c971545d846a540242fc06110bd50d607d80ff020635a242fc06300ce34e21d0c0fb06d209cc02083350742217c14e5183896e0db48c1542d8faa0832014c037005e00a401084811e2141362e883dd03ba4132a0ac5d1265d23a63d288e90fbd502638986e0a7ff40aca7553e580b6443c0b481dd08e549c62d391aea383193ca88504ba4e2412c8e0475f8ebe33fa9eec58712e14ec64318819008d4c9e384866ea5bf04ac0978612a57310f495c52d18e624b8a8e4c09707124722938c1eb2381490e37e9160a457157427d520d8f1a4c9a69fc5911a7d47f60788076a3af0864080882ca39b165c29251c3a8e2505a8e0ce2303c63852825c1e91e591d568258754a35f0e3c3a2518f806605a28afc12502f5454e9088168a257121c10651098bea077a870c37711f5437e01e8074a173152430850718472062a81ec08f011a384a815c273066a21ba7cbc1911bd93e56086822b04d53d2e8e6822b04153bee09894f09df3014c8844ef1821a09aa775c18b0312035400f80869dcf167427885269dcb0044771c01712a53b7e6228af7048e2a221f6c6fd07d939c63238e709d93164c3974ec380c6019420b4ebf8e0e490a73bc8390fea1724a7441a5834a394609481889baf08dc0c54d1f82be100a442c0fb110a01da689c5810b61052e1ed803902960ff2511c47d080126169ee87de92ff1bfc9ae47e38e2a4db450a88ff091e24a4a0a463f9dea0ce4707433f95a60cfc3ea87e312fe261457a8a230c7e2bca511c45907861b44a1a92ef062a08b40868ef08c7f116457787d50fa21c5431f8391076a2aac38486ff15da2bc46898d1e8c7f116426d848f1c82256431f8aed0d9650243c5866a930b0cfc3848984943b227c50e8eba930b25fc5778ad3067e1f8c3828af30e2a26244c28aed1446110444f8e77229e2b1424e849b1d7d288e576870515e61edc511497f867e1c14569833f0fc625fa697ca1d26b5344e47f8d1327d925fe6b98af50f3634bc2268ab90e122bb44bf870d155534be5798d7314461c245764a2395ea1e6c3ea87d1227a24f486b8a2315560ed438084db20562bc2511caf50f3625fc51147e395a60a443848aed0fc62bbc6b98af50f36438431d86ff15e11f8e3ea87d10f4618e47288af30e0e0f0c37d8aab15e21c7473b8d2f09b62bd42478dd724d22ae456283cd15c21f8c1f44e778f46113422c8ab912fe2bd2728c6390f461c549b68a1511fe123c870892915ea1d4422c95429baf35cc3ea83c3190e4bbc37d86d1045a50243c783fd036e440c1329491022a1dda697d36d1206251489e4a1d891e550a50cc2db0f6627e632786a48f07123c15f84308d03241c4ac4669890627e231fc7150c721e8c48189071006197c6ca867b0e9e14ac15f8adb0daa0c3219fcad3143224fc4a2893d11fe2234483880321ae0cfc6b984590fce2bbc3d1863f15da18e4334868115e61c54720936d0ea2123c1c884db090a34ba340cd7315de1f9c1e186d128761df43ba82bf143a1c3c3408adb0a1a2b82334ca19127e223431f8aed1ae62bbc47f829126d918fe22c86cb293a5024562878f0f16454c33491d715710cfe5698a19127a435c49f888d15ea1e6c19f8aed08f618fc3ee848f0f062bcc3f483c31bae136c15984411572475c562478395a6286449e90d70f3618fc3ee94c108f62514401893f111a39443c14e5b876a0d323c1c93f122624f486b879b0fba123c3c193829ca3089c4c48985055e0acc5558ab923861d3c75d83cd0b0a0e541ce92de8f0718dc3c9864908e24ec4578463f8e1e18fc57987130e2a2bc457786491e9518fe3f483c30d8e1dd219fcad315ea1e6c50c893d21ae2514401893f122651ec5798e51155625fc55c844d067e53043ee87510c3a123c1c884d91316006c68a93ef21fa340c18b805b054204ac11494eb0072077c57885d70c0f15a4308433f95ea1e6ca3d8af3155625fc55c8e5b089a286449e889721ae2514401893f11d621e447f898900361c3c38987190e361c545788aef0c9e4b8c379831727de43f4197832d00b60a4433087830c7e181c3ef8e77094a2b142098415044a254c1ce875501ee0cfa73bc44d21fa1c3c8378d0305f6136481e89870e9a4ffa303c5491316006c24787d91a06071c0958607007215a45744e5b8f0a0f2c86f4e5195a651ec5798af5143224f486b8945100624fc47f8485076a396c73b8e509d7f24f486b894510061d3ca608ead93da1d4273bc7130d71396e199879b15a626244c282910cc24fb431b8af106524c0c9b9870f158a1d3ca6087dd0ea2089c24d89ec9ca30d345784dbd889a36b615590fc9a5f2aac689c299144743f455c4a1d88b2150418a47e39116435c44b88b50fc6178420a4a19a27a48bc57a4a159c8246bc9b64a118886097426c4a0b887645024fcc43b257127b6081858522bd1ae631d8903121a1ae433049e59df61b7a4eac06b25aa) (q (ReplayFast.packedGroup 6 0x56fc6f3840d1bf6084ca44896901f6588e6f282fb1bd558863b285c2ac3f45c403d561d845a08dc6f181951bbd3436adf8de7042608e411d822f1bbe34346f756138dda4a7c2b54d0d9a1a378ab07c53526a1577607d95c792e233ea8bec22b0452377c8be8de0886f08b411b82331bc610dc6ef519fabba37ba396d6191bf601848cf8de3045608a4117822d1bbe37846fc8def2b7e37b46f39613060a583c396519f9bf637b48cf82f31bcd467e074818f2c3237ec0ca8ddf1bda1f34b0e8df301f2084c03082371bde0dec1188de1011a469c8d2919f0be614a4ae38514ac3b14ecb0dd5bd0a3d467e3388677233e37ca396c37b0fb2023410980e9105a24e445385e30e5a37cc338919eac3316442c3858d1be637dc6fa96178a6a43eab0ac5e30a2d584e07480d50e960c146f5874d115237dab08d5f919f5583e07d8deaac1b03ecafe55bfab7e37eab05c36f2bf910de21b8de0ac130bac6f65607ac0247aab02c0fd1245580e2d28526ac03010446355ff8b0213a42a855fd9bf60bbc6f555fb85da1362afcc2f11bd957de6f582cf860a37b20bec2cf107605f2750c74d1d41094eaf98252a86f04cca1b516fa2de01daafac4c724d557ce0c781952be306146ef53a986d24ea2878c5e321e11a363468dfaa3b716148ed55ef8a6a37daaf6c23b24eb1bb493a55cd8e9a0e8a463cded05ca37920bdd5cd1bc9004e46288c721fe45a40bd8013059101a6034810f01d957ae10c836d11f51d7e67f875f0eba0462addc08f06e6469aaa3c59b0c654f4620c92418b0616042c38df31bea37f4ae58ee68a7313c429c516b835a47824b8c6891bf51d06138836b0b06019c08185a70b4237e46fa80910e82378c10d88fb11b25784aa747418122160c03395e10e82231c8d29169234e0b1c1128221080a377c9208de08e831d046fd4429abc2019c6f58103008201dc405917b0852379c1b582712baa0b1c6fe84050b4e16846fc8df527a208941108ddf27023782214d5e11bd6040c0208077101622fc2bf89710ce257046fe85a70b4237e46fa80910e46178c6ef81ad2a8e3bec2148de11bde087cadd4971a40237d42d089711bf943c60c68dde90a3163c4288df88e8313ac2c487230a2a1d046fe867705ea379a3a0d5eb21e2377c1158740a1e3178c6fc933921e11d0608681a9030e3bec0c5942b003e37842028383071e0e241c687411bd637bc6f48de71bee040c13b916aabd703a42d38df90bc6377c0df8545030e57a600f938cabcf03f403b55e59bd6578e1818decabc314ac6f855df866a0e8a211c4231bd925c629789708c13167c30455dd883a37b2aedc065105a254c46b80170aa93eb60478facab9f5754ae755d9802e0322aebc1c31bd9575608183790a5e34fa428c5890b0637d46fb809910a1574e047808d1bd257462368de08e570dac032895310564574137827711e60ccc6f4872b08be11b436c84692985573e67d95cd85fa37b2961c003001e4b0aae5c68b1bf55726240821092e3160c4b895c789ce37c2ae2c1ab1bd925c628a91a511ba25c2ae0cdeb06de040c2978d3f1bce5704ae1c2e51bd957066f5852f0b06040c6f2804100ee20544708970ab7f0bcc6f655b1846e55a60c592d7836237b2927c5830b2237dc6fe90f30b7e4b5a0d5d5691bc6493c0d581311bc2087c6f784c91cfe3412ab4c2151bc206c4a774689861237b2341c6890d05534e38383b92ad13b4e13e8314982743446094e0788fe56c2701ce0306720cd47034e039c060cdc7694daba9a636aaadec4f30bb956ee1b68922a4bf03f492f8d12ab73164c47d55b7843a216c12755b583b6340aad9c7af13f31cc44fc4015802a144aad8d107046611c2a34cecd28d23e1aad7c7930dd62022ad6c3b92b570a441a646318c624fac07655a7822254f2a0ad5a70b3218cc3158235282956a612384bcab4f44643154ea582863a92ad2c6ed0af1568e16d8312ab43026404b927ea7f3026404b809508f21e5430b498b8e124fe20a7c7092a69009601280930062007401793eb2b4226c40a7898aab4318644fe559f8126025489553e9852239c2712c70b1c491be69f480972b2e00643c991c10df15676081902aab37122c0b293f0a387470c6a955998126025c3e887d306c5565e23d950cab2b0ee43ba5223807a488c8fe46a38f1e1e4c351528ba5161bd2746c1931d19564e2c48922ab230f74a86558f812e02541ee9106ab1b1c0c98e558b8faa4b52688c78f1a21562604c80930aed1be606f80dd0132025c37c558783ca093aac2c7b32b094bde24292f6ab0b0b6c35487930861229604b80951149560e04b80952b0311ec23a5343812e025423e9342a44324bc9108d848dab1b548ab41578556055a1fbc3f7270544d63f586330f6244d2abfc0b108fe1c346e1557d822e15f2abdc47f06920e0423b823301d955e65698619186555de23f9575064a3c42abac03903ba4b52ab9c55d25b155c604b809925010a9e32682a7270555bea5d949b0b2a55ac7c9956d855e4e0aab5d4bb2936165405c847f1a62075c6b8820caad31224155835c82830f440a083eaaacf156c2ba5565871e1bcaab1c5a124b5558630e9324aabf1834878427984e209e41f442cb84e20b2aaaec32108e1556e3c283e8aab3488c391555786524dca19fc33f15ed55561b582c8aaa7) (ReplayFast.packedGroup 6 0x9dc7d68e9b039a162443185f51bea46ac2b586d9063d219e93a868c881700b4013800501da18a48bf80c1036204c46f0821f0846379c08d803510ce102c46b8df5110e4a7c87c48d78262378410f862922fe046c2ff81cc881703040d881311bc2108c6f38035026a00b4013800501da219c314917f023637e434b8de10816221e03286d90dda36746f44867ac0637cc2c18df70b7e1d1a314c0c1036204c46f0821f0846379c032808d026a04cc06280cf0c52160c2c08df31bea1a547734629806a04cc09a80c10262378410f808d018a108c6f380650362033c0168027000a15fc07688d71bf2221c433848f006637dc20c922d1bc637ac25b83a70e9618a46f985891bea1d1c3388e9b1bd21bb434648d78b0a163c6f986298d2a57bca1f41b1804e00b400280ef086e03b42cd8df6818304c46f0821f091e108c6f38133018a009c0168033000a37f40d880ef086e03b46fb85970b3216546f98df91bea19dc3ec86030182247c4698ec912761b643468de8818310dc6fb85991bf216546fa8603018223c431441b19bfa250c0d846999dc614620d8c1311bc20234062821f0846379c032919f105a235c41588f3006a06c46fc86990cee37cc6fd8ee7124a37d46fb8603105e37c234cc7d9018a3b2436c86988363467c01a92b51be637b48ed81b120e1476e2118de70cee04c46f0808d018a087ca64519f8b2216346f98ee71be9250e6fe84231bce019409880050ce21a644a1857f0b26466e3198df892871b643388dfd1bc2087c247808d018a00d400f80271056033c479917f0e5e1f646fc89432b16517a4a1c21f02360014350d29f0c691a660988de1043e123c2118de702660314019868d1bd23eb401a8027005a00142c385911bee37cc7fb927a8d1b51441984423884604d4099803305c21a346f986990d421e5a346c135026600cc17083711bfa04c46f080c5128657e467d960d0d1a08846fc85991bee5824ae0468d86e257e467d8dfd0b22019c046868d2335250eb08802d004e001407680ef026a04cc01982e106e237f42c880670262378404680c50d1a250c8cdd6012301250e0168027000a03b411082151bf2378c20c93c32b811a36002818f031503161b389431bfa00cc062919b0d1a0b828cdc0c52c1237ac1b6919e9287582c062484f8dfe4b8a34ecdf90d2f36146fa43718d2e1a72066d4510e7e11e2062c367004e00b401980051bce0de41b583711bfa37ac6f480c501da0334198920b271103366f383711bd20ddc6f7846d018a0de46fe8005019a15566fc8553abda176431a40cd9bce0dc46f483791bfa1bb46fa86d906ee37bc2368de1019a046c3018d85109e235c2a940c59bce0de46fe85a11bea16946f984eb0b4e37e401383711bd20dac6f583771bde033406380c5023600d400f802d23a611b422f8de10c063614424884f11ae155436c897b1bca09c43fa80411285343610d91da9a0f010c6d049258a6e49ea0bec3790bc619dc0be46898b0e16442c68df71be637d404c892483cf06b48cd4005ab8e00143448df70a6237c2002c6891bee10dc0f385851bf200146868cfa800b1a246fb81e70b0237d40028df3058b14f487d41e783ce33ecaeb81e719f600146f9853d0d1237dc21b82c51a0e56fc6f3821301aa4eec6f294552bc947ce01180869a0f00146f980e9012237d4278872d8a7a147a0f3c72d1bc61a246fb84372b7e379c0f3808d000600346f082310466377c6f781951a0e4b4a0f3c72d1bc61a246fb8437058a56fc6f3821310460ddc6f78237046658746ef8de100f620440f395b68e5b1a246fb8437058a56fc6f3821312e208a41168cfb1bc237bc0468377104510de07e95c6858b19c40028df3058a33ec29e80051be61a249a88576858b19c40028df304260b148f993511bea37c4048872c858b56fc6f38377058a37bcb0e961f086d47ce0028df322fb14ec6fd4bdf8dda1d22396c043124500163448df7000a377c1158de30202160c1188de1011a084cadf8de700ca08dc6f7837711f6236439691f319f51cb6adf8de700ca1a246fb80051bbe08ac6f181010b0608c46f0808d042608dc6f78377234e46fc5ef81af0e5a101477549398a564a22002c6891bee160cadf8de700ca084c49c8de3020200142f18df9047608d46f78de1272e0ddc206808d234e46248df818f032a33ec3968bdf8a8a37ea396d5bf1bce03549dd872c800b1a246fb89391bc6160c08080052b8d24e63448df70b0656fc6f38971045208bc1168cfb1bc237e46f780fd0bc624e24a1d5e319f51a263448dfa9103163c4408df28e5b25a46f246898e5a1a2467d472dab7e379c03282131bf61cb46f7822d046e08cc11d961d1bc6377c6f093971bf203e4046894317be37cc4408ded060a37ac6f8836b00864602440c5930b1637f44408df497bf1cb46f782331bc202341168de301f208ec6fc82371bbe4e5cb0e8dfb2b7e379c109858f0bc60d645ef90ff1bd620448f79626928714a429b8df11be6010c68383588e5b37ec39695f6910313c43fe472d8e5a377c1158de301f208c46f0808d047237e46fd80e901aa22a4adf8de706ee0194109874b0eba250c6fe95b911011cb66fd80e901aa45f43968dfd0a7e48e28bed5bf1bce10341bb8dfb2c4a45f46f180f912d64aecb11562785f63792b12c83d22d2)))) (q (q (ReplayFast.packedGroup 6 0x37dc2a9c4eb0bc6578428943859bd603046ef95bf1bce0e142068def080a05f40e38035003e009c0168005084603046ef8005038e05ec6fe8deb02fa0e1420295bf1bce10346f78ded0aa637e4016802701da577410e80c5011a018c31491dd108e046ca1e86ed0d2d154e016802701da00d400f943d24d613048e9855308ed18a60608ddf2b7e379c1c2840d1bde10146f5817d02f637f40e383b31be600d400f8027005a00142bf858901da37d4a1e86ed0847474c40443859bd605f4adf8de7076637cc0608ddf004e00b400281c91bde0e142bf858310a203b420c8cfb1242378a1c2cdeb2bba05ec6fe80c11bbe087404683b31be6031408d80052372178c6fc85a70c6507260be95dd2b7e379c0e483b31be603046ef8027005a00142bf858301da37dc088841919f625ac6f1417dabba05ec6fe95bf1bce03046ef821d076637cc062811b000a0e3c1c48def1bd210341c28423039a163c2fa91c71bf105eeadf8de70182377c10e83b31be6031433b859102f605f46f595dd0c52103434e8dee82fb05ec07583b31be656fc6f380c11bbe087408d800506fa0e046f48def04ee10340be89331bf2218c42386a082f70ecc6f995bf1bce19dc0608ddf0236009c016800502f603bc21b80ed1bee16642ca8df9244237d20bdc3b31be61644adf8de70cee03046ef821d011a018c062882b105a45a446486290d0637ac0bd80c919f6005c003851902ea4602341c0c11bbe56fc6f38ded076637cc2c8821d018a0234031882b22d219dc17b944b1bc918a61d98df30b2203046ef821d018a0234adf8de70cee253a2d2c3b31be603046ef811b004e00b400280ef086e03b46fb85990b2a37e46c48df4839303046ef808d043a046c0629189031e018c415886523ba211c8ce849f0392378c25a81e104cd108e0608ddf011a087408d80c52312063c031882b10ca4774423929924aa07848ce84b504ce378a1d9c6830766379c3498dfa876725c467d86830ce218a40608ddf006a10341d98def017a089410e81711bf237842d1846d1bd23a6c8bd880b08450ece0608ddf0c5210346f780c50d0619c4346869d080a00146f683b31bd6131c25943b38d061ba42d280c52bba1a34338897119f63eb46f480c11bbe18a42068def006a11b46f0851f011a0eca374c0c52bba1a3434186711f5a37a40608ddf0c5210346f78dfd1bf61ba4395808d2ba11ba66fe80350e9a24946fb469d87020e1c6f58de92bba3eb2346c68d248237da346c0350afe14d428f46859bde4e6c6f44683806a149c31484050182377c062811b003e00cc07580d90afe168c2ce859705c237e46fa8df71bce08940488437081a37bc6f686831186063c8be80871a0a33ec0ca8de28d07165c6fb84370182377c031857f0b4637e411280c50b3a37d404888fb101618a401a81750a4614f4004cdf1001233ea314c0350c5245f429146298c52168c6fc80c11bbe15fc11285971bee10dc062859d1bea0244031882b22d219c46fd8693059a379a314c03522fa147a2aac077000e0b1a1c2c849237e09dc10fc40d058d0306060821f1bfa0e241c781312325087e060821f1bd604c41c0837d2325087e1c28df3043e379c06080eb006a0b642934385843e379c4b88cfb00c204c46f080c1071637bc1c28de92bba035c08d80050b22367c0f08555096a12dc6f192ab1bd91556aee902b118d05eeaee867728aa05ea216c0431be1108e03d85290a3d087e01a821f0b0e16446fb8df3081724946fd421fabba571c10f81311bc2023406280c101d600d4002840b1be619dc4a784052ad1102e293851f0ce20ece2948822843f030407580d70262378409a8133018a00d4013802d017a088410f8df91bde43cc4b8838b1bfa33ec6f383b31be634fc0d5c52d1be1030609a8133006a06ac0608df30767149c3428dfa874f37d43388ee681830e9c6fe802d004e00140d580ed01de03046f784231bce04c46f080c50cee16441d98de3042a18a21d9c0ef12e21064af08d3f19f50e9e00280c11bde108c6f38131026a04cc06286830db20e9c3cb86eb2b5e465c6f443a783561a343a3874b000a04c40998135018237bc341869d1bea00b401380ed01de3784062811b085a102c25984b5076637ac1d38883108e36142aa468d800a04c40998135018237bc341869d1bea19c434a868d1be51a7637486ed08161e5a341c1ab018237bc09a813329221a0c6fd468d805a009c00281ab01da03bc0608def0846379c0988de1018a162431482151bc625c420c95e10fde33ea314c08d129e1014ad8440b885a20220d5c1ab018237bc00284371bee25c467d80fb01f237ac6f184cb03cd06ae0608def081637b420f81aa881715fc2118de700ca04c46f0808d018a007c067882b234e45fc8b491a5081637f4314859d0b2a37cc6fb86772bb215fc06c8515123a14a467d81af010d18a60988de1011a03142bf84231bce0194067917f081637f48d391a501b203046f7811b003e37d46c28df90b4616646f98df70cee13ac900851519f614a4ad8817f010d102e08d868c818304c46f0811b018218a48bf840b0d1b169c2d0869c881718a48bf80c1036204c46f0821f091e108c6f3808d026a04cc0628033000a102c33886951be6221c6f4868d10ce1b643768df91bea163c30195da910f087c062811b006a) (q (ReplayFast.packedGroup 6 0x3b9c0768df51be20e2421b8dfc884705ec6fb8971059e33ea205c8dd0b5d0e9e0bd8df7035601ac6f981c92b7e379c1b5897119f657746f880430a62248c9618091074d0b3e6f88277808614c4af3417b82f601ac6f9859700de25c467d81c92b7e379caee8005084614dc9cd8de91be2010c13b88d1101e46fc03980c522c509de205806b1be6165c13b86710a4213941678df51bfa001403784230a6e4e6c6f486dd0356154213bc2cf1bea37f40358df30b2e001403784230a6e4e6c6f486dd2b7e379c13b81c906d6462a211c2cf1bea02440358df30b2e06ac03781c92b7e379c1b595dd000a154c7d684230d09154e0358df3081619c48e6442383560724adf8de706d625c467d95dd00c2004c0028953129e001c202840d2302108c6ef45379bde165c00282272335102e03585351be50b3e0358df32c1e56fc6e2806b21f637ca131cdf309e2102a0d5d6191bfa01ac6f98df1035637dc29a95cb277d06ae4b88cfb0086032c0358df3039256fc6f385810a62579c6fa880b04c63b9a0b8d2d7030d03162028013000a063c0b895f080d725c467d81ab00d637dc0e495bf1bce0dac4b88cfb2bba34fc0bd8dfc80d7140c0e495bf1bce0dac4b88cfb2bba0014aea80c50a5e160c6fe87ef0ce237ec1678de9012e0e24076806b1bbe14dc2a9809112c237d43698cfe8aa7018447d91a71246209c40591bf000e01ec0ba82c68a6f088c2a98dee859f56fc6f3897119f607241b585832bba14bc3f78dfb0ce257546fe8503018a004c29b8def071e0b3c2a98ddf255e02546f08221042a37e48b58de28aa708741128de11bf24a0c3ad875708c21f5a167d5bf1bce09dc047858312e233ec29781c906d657740308013000a23ec8d38827101646fc03d82c7031e05d41674537ab7e379c13b808f0b0625c467d852f03920dacaee80610026001429b88fb234e202c8df807b058e063c20682ce8a6f25c467d852f039256fc6f3836b2bba004c00282231bbe14dc163917b101601ec0c781868a6f088c6ef84052b8907260e48dea898f14bcaf344378a62497c27495e70e22202c4598550885357cc6f142cb859601048b74423831e06121d9c36f234d0e162c1852b24b103166f98de7018a37941c28dfd2baa571a062c36b00ce10dc2bf8013000a573c6fe85a10b4e37d46fc809109d657840e3882b11f6469c8b4880b234a37ec28990f1080a155406241c7843608946f181c71bbd0e161b583910b4237d42d38df92bc2024421b857f01d600143a08cfb008210a4491821b1bc50c768be937e84c70dacaee80610ce24b0c47d85871bf61a2c6fe41cd8c9219b20bdcdfb039237ac6f681cd05e6379c17f811119f63794020836b01ae098c6f195dd0eba166c00980050a7e1f340bd84231be60e141d9867100ee1d0c40586d910da49dc18e8ddf1bd225343af80911be9108e34587fd0e861b5c27a86fd0cd90ece1b595dd002600141c2850d24ee377c0ca894d23de0034693438584e20dacaee8013000a0b248bd880b23de063c0ca82cf830e377a0bdc17b00d301a46fc41cd839a37ea131c115039b1d742cd88a883930b3c6fd41c7802600140d8c1ad030d05f6380836482f7163c6f98537110104dea448de680d315fc002863280270ecc6f980691bc2004c2c785891bf2141c6fa40c5860233ea009c0131bf201a46f081dd0c5503062cf955e8027004c013d5bf1bcd004e0098de3026e37ac1d98df302fa37f433b80c11bbe03146f6802701f2071a013c2250bc605ea009c17d1bfa04dc6f580691bc20ecc6f980c11bbe046c0e98013070237bc20691ff23aa198a009c1371bd6044c1d98df302fa37f433b80c11bbe08942f180691bc203140138005036210dc2d28df7081a261c6f78ded1bea131c4978263031e004a0d8c3b31be605f46fe86770182377c11285e3018a05ea0bec1371bd603046ef8225076637cc2f180691bc2031408d8005070606c40be88c3237207240c7840d1bc637bc265811303a6098a0bec0691bc200d40be41c9826e37ac1c181b10182377c11283b31be6178c062811b118606547cb81c7860633ea09bd5c72bba03046ef8225076637cc2f180691bc2031401a817b0cee37f46fd813702fb023c0488de91bea168437681dd0ad504de0608ddf018a08946f683b31be6178c0348de1026e046c46191b9031e0654202840d1bc61f346f784c908ba0bfc511417ba5e23b9428c4069876637cc0608ddf00c60314046821d2b7e379c0348deb070a5774338817b1bf2178c2c7882d11921a620bdc1c91bde00b40348deb02fa009c00295dd0aa603b41c2817b1bfa56fc6f380c1038e54a41d98df31bbe00d400f81cd0b12160c4288df51bee106467d924f1bc61aa4490875d080a17f421141cd805a01a46f5817d004e0014aee855301da03046ef821d011a018c062811b23ba211c0e685f5220907260348deb2b7e379c0608ddf081a0722034c17b1bfa56fc6f380c11bbe087404683b31be6031408d8027005a00141c181b10aa603b40348113022e33ec6f18df7032a160c6f693d3231237e4202840d2bea37ba2a9c17b1bfa03046ef821d011a0ecc6f98063018a15fc2d085a70b3620b46fa8df91bee23242a9438582f637f40608ddf043a02341d98df300c603146f595dd0c5220b446483850b42169c2cd8df51bf2) (ReplayFast.packedGroup 6 0x7322d8c5830b6129de14c88ff111a556c3304a538c6e1dfc9fd86f2948f10643c8932e833b018c030819c9447152498a4a0b838e1a924b8d0af24fd25ae0b190c08397065c0e549638d061964891802102d125863f295948767192420c8709039a507c13f805906960eca4a9c6cd0c5d250e04d8e031da20cec777493ba58e147a499c6bf22ad24be38994ea924b162c9d344c7898e160ca4f491f841a015c105491d80b6016410748f381a2036c13448d7a462524423848c78e0240c2454c667254e192c827488787aa3994a4c48838256077a440c12b0452077a436c143033253848974867a58e148a428c44d27dd213ea878cd8909302143608314908f1bfca5f482d8cae1062413c1bb2b4d180630086608d3f1c04194847f06c505860b0869e9047174ca9148138cce4d1c98c48098e6209d23f7c735250d19ae335866f0f261f54200475f89064cf23abc6ff0e8716ec2be4741890619a402d8a0a887f0f5421f815b07fd1cae123930e8dd70b6c70546e98f7e066440289468dbb53943a846a189120aac95c469f856e004a34cc73f2a6d1a0e01a802302d1159604c859f278101ae0358e431c5e0cd471d433f8fa21f5426d406d80da1a32102cf071d26064c6d8406d840a07d43418699090e137428380e1085e13641bf87e902561594a4e80990a9201b42f9816305b60b4c77380390a8e16ac2ca87470a0a0cfc653869f196632dc7bd8cba867f0cfca87861f1cc24e44640433f99b2335c6698f7b1999081634c812b0d061594a4e84b503be081411483dd08f6038421984dd0f661fa477385f30a8e16ac19f8619194e32ac34fd50f2722328a34ec47b09b91a0e346812b0aca12d421782bf0d3a077c11483dd08f6136426e84330fa21fa43d982e3076a548433486830c320cfa34ec68d02c6121c34681f509ba1fa4217869902561594a4e809900da0b6c169803909e217ccaa185470b562a245438a8520be2a0234cc42f0d3207d4afd4699885e57ec34bc22929151a4e2ad80188d1b1a142ee468394ee29ec53e8a5314f2291c14c81f88acb10bc036868304520b5c17789870aca11ec26d87d104ca041c2be45658d0610bc036822905ae0b4c17782f505d20264243825f03ee07d407684db0fa231c400c81d30aca017401c4689a20618ca342c78d0f2a10ca341c42f05de136233fc50d0cfd198e1de84da8c531f9ca4e935f05de136a310c3cd2a711696388874e8aff1c3c1f6455589164c32216c4810859154e07f915c8a6f1524a4d45178e0254741ae870f282510de2cf8d70885b4c8ca6d945d0c4110a638083290ded108e0b39449002510662b092a8876702ec06b810b22320cc21d3c6ff0e1a006218ec7d1059f15d4166c57b04c7042c05d4253816a15ea0e4c70d26d5071e3c9878b0861063638582af1ce105ee2c2822711f504de1c793c4823304ac4b140cb81fe0eca062c053256d01ae035902906723f3a035c33b066e3f2a034c1012561009e2418a0a801f103c3a385a10ded00260498481016a523a003c55b109d00160138ded000a0dac6f583051bf50016003800927a200244b88005000e04640348df5001e098a034c58b00d1001609b8009019601ac6ef800701de035c4b88cfb000a045c08986891bee378c6fe8585018a06546fc8de71bda57d4a448dee826f002420281371bce49040358ddf000e25c467d8df70832045c6f189211bd504de0078df3018a37dc90d8dfa818b003c6f985850b0e37e46fe869f0639003e2c78068801303146f3800f00d6377c003897119f600240ca8ded1bc610749d2401387ae288a004c1370012202c436806b1bbe08746f0800f018a379cae980131bd611b46f488c704e64ea209bc00f018a379cae9800701de25c4b038cfa818b25c467d817b1bca09c400380ef001e0634405917b058e031443681371bd64ea46f482c900d6377cae9846d25c208746f040c582f63794138818d101645ec163800f000e03bc4b88cfb00c20314ae988fa831b05ec6f2897119f601040358ddf000e03bc03981951bc60b3c20c417b9bda0bfc6fd4009800e01ac6ef82171bc610640778971001104de00795d3002701ac6ef80070226378c10b80ef12e233ec030842d2301003e0358ddf000e03bc4b88cfb1bde088c0078deb0226378c0ca81372bfa003e00380ef12e233ec030806b1bbe37bc111800f11f6202c0c68df112e233ec0218012801f06346f7806b1bbe000c007817b1bca37c4009880b22f6087cae18de68027001c077897119f6004c002827700e61064214417b831a01ac6ef8def0446001c077897119f6071c6f184192b7e379c206817a838f25c467d806b1bbe088c00380ef002600140ca84b723de204442d8252831b063401341ab82f245c48f7418d80d6377c6f78223000e03bc4b88cfb291210140358ddf1bde088c00380ef12e233ec0ca8de3083205ee6f8804304ee14c4491880b001e05c68bd82c680df19c428b406b802600140b8400780d637cc1d380070b46071c6fc400780d637cc0e495bf1bce0e9c0038ddf044637bc002821d1bc2025403782251bf243cc6fe8dfb02f637dc3a6939b1bd20dacaee842310262224aef8ded05fe3792003c17b1bee06ac0358df300de0724adf8de706d625c467d8013000a06342028423101645ec8b182c7059a37a40038671012e))) (q (ReplayFast.packedGroup 6 0x18c2913c01b244d472600d91c89e23006c78843ab80360eaa4c3c01b130d052e00d814aa723006ca3848138036204a815c01b2055096e00d825aa713006ca3f50538036414a1edc01b07b53fe600d8ff89fef006c7fb4bc180362f0292ec01b24b9474e00d91d2a5ab006c96a5215803648529bec01b273535ee00d8d7aa5d7006c97552e780364b9a879c01b21e54a3e00d928ea45b006c91650f5803643d2076c01b01d900e600d8038a19f006c867536b922624229b4cefb08654d861eb845326c14d7e43f9302a68f006c05c936f2976526c4c3820ea0631c34818533d90fa240c8638661062e18dc37943638e1a02e41b150a5900653d43a849618e0e25827add0a9214a180c7ad52f18c92211c978875b2135496600d932f03b64c942b086fb223216fc92c87ef065a1bd299dc01b265e077499285610df611b44b886f521e616fc99ac0ab0af14cc619494b508514c3e02b85dca5074a0c236932ea5071bfc2b084190dea193c94152e3a64a1e44971530d8ba24cc297cc13d00254bc637e934507654bb64949404a5c7158420c846d0c29181e00d92170c0e00e2857c79710ff006c857457f803621fa27bc4ef299e5012056c0ad23d90efe18b857e875b0c9405c83ad09ee4b621d6c01b090240ac01c846d2a2906ae07d81aa8393006c05c9287075a0efc9b7820f1c7e16e40e4855b0b3e004c14452e18252061a96bd437030d404e29690128c8b190432252b787ae4cd2477c4e709fd100668485dc84ab23bc200425182ca4ada05ec255017a09427dbc52d1f6d4b4e38894048c5f1c243174e7b890239ea968d17b10160e92961c5830a254aee01e8da09d7302440468eb8a56f23bc2aa52b585561552958c2470dd14a9e3ce92a6a5570ee494352a78e22038a94fc70f28094a6609e83f6a50f123405c870d06c949fe24495008917059424594a4a4ef18e4286865f26d2365293ac8470f224c92935c32f08ed497e2e890d29ab323bc6ac4e9984963a6407d819ea4b316e42df86308d571c24355524f8faa15f2921cae915c2187c57b5241a476218271fc0951c7d46ae8d58ba29c7b490472581031c79490607a80f72085486e0d78eea9c37022c0488e1aa1b7025486d921b11053d1e047808d1e8d488623f8470a35b16042d791ad0145486e3cb92178bb2175c01c4e6589ee39927e0cfc11f7619dc7c3520b8d96455a900c7bb127e244c07183350dc147f621485a1260547be215830a9d1b3a346d451ed88fe0ca49034ccf9d5e333a09dc1dd0bb204ea69dc0971a75476e04691eca3ab035407485c2a3572edc30f8b9aa33f5214662519d88f611c28a7d14f25f225e24e2d095138a4022750c5871d4110867fc8420a33703d40504073807e03e40cb80729bd7045c2e14de99bd637a28cbd0f1242e1c8a8cac32907d9464e21e937ca3171e542e985d524ba15528bcd1791c81462605c870d209d29ee53d84baa30318645d4517f95da1864650517d95de18646514f6f95b6186462e4f418c32291279bc09306b52eae5d58ac09e5700b40b44eb3853e0ab401c4bab8c322eaa124c59306de086c124915c9a933d047958f371d6624846a4437386ee0dcc7f9421f84e24ec410f4e699f3a3e7c6af8f6f1f4239a4273804f098d45ce3ea8827288a15f2578cc3f15e2091c54151718d8e0abc9a945e58b8e187c2f25127829a057401c4f0da55a449a719c2151e19378e3d18de294f329e471949618da225820e5c215039545be11d9546843f0ddc10f515f8b1e585289cc4852a2143c62c494b09bcb045c6f24df78e1a37da49cc583127103160dd80c49df31adcad941e78456079a0d8c22b0361055e22981568347068c77c50df8c92490a860c0f121bd3afe1de8ebe9f2b00f48fe41a983523e522fec5a10bf90f1636983c48ceb078c33a4fad80623eb2367c7050d9d209e2a08826910307d4440509b8dfa4a9a82fc6fb25a140f6045903ca06b167ca82502b8902523a814c3e128b13b662c38ed89f9f1e7c99d4fcb81ea46521fdc3d707f5366e00f8d9a9f5b007481a4fa787be5372367c7e50d9d04e630781389cdf02ac73748f591ea53a27cbc47b25a93b4e76983129e1b03ccac34eef843a457a772c58b105e00ac4a541b98372569a771c7d10ae93b4630690f89d930e2437692fe9a131e346844e9ba94641f2738c16302a21702730c2892629390e38790509c771fac98446db87221b6a719d53b0031382e44d84128dd305d43744e058e1a11bc84d91d29c071ebca5782e528b51af635e940a9bfb43bc2cc80d50c651a26117868885bf0b7c1474dfb864a11da409c6cd10251d162d387449bf3191c9c14df78d9a38ca6fac6cd264d37ce38a87a311cd05be0b9816f0ff137c62e986830bb937be3858485076a45ca331c4850fd2198a6f6ccb7219211c26f5cdeb19e21c7467a4deb8e261c546774de999e633e43888cf69bcf3e9c78681951b6d37962cd96209bc7190438e867a83fb086c0fe4de188fe0d926efc6391dee1a046ca4d9f8dee1bc41c4874691cf239c3a749439286380c7024d9d822609aa6c4c2bf07220c326c2c7151c821a0433d4d3f82ea105a693c32f051d3416976936c99ff1b2ca4e4cfb9efa3b840ca8d7c99770c2c65bc38b05c132ce1c58b35846612ca53ec619166929ee89c841294f31bfc9a241cd8dfa) (q (ReplayFast.packedGroup 6 0x220c91585f2851f4d0c1eb828f02ca462c2aa8ecd27dd0a3e1478c0515e6221c62095b919ad221e5428c852562310221fc2a105620fe49524435887a43f49a1847d087a450415083d50f660b6ca52843f1a5a221c2e090db298510c61ea87b3087a0b6c2188435046e11f4a6e428fa2620a3a766c3f90bb92ff630c8bfc851f0a3c6c9c7b70be534be655861915ed34962e18576954b057cacd945e944723a492e840287b30f6447485dc925f1c4ca4a8aa528111386389892912aa34bc3a8414b88a60f6c0a5428f851e108eacd946c851f0a3c226848326860f5c87e93ef0542444478a88e92456220a16ac44d09061e542ea85d30afd0a3e147847d268646d421e91412572054c92e428f8d8211f41eb913104ce4d0c2948671125e17d421193392456054c72888e924ba1efc2e082d5051e24fc49e8949062e0cac48990d711623494ada8ff714463ef47668fb31eee51a47c38fab009e2ffc1118d9309c24bcc2778b2294473b7c5118af09a4b11b4259945d12cd24be3b687bf127e23fc48995f117fe34943cc892f181157c63df8949116255e489895ef19563b7c30c84ef155534961eb847d26864fb431d8291002650740b385c10f2e433c16a828f1a4a1a92af3c64314fd53b615783b506290b2616a95e6827f04fc164464382ea2bb430c8c3b1942415ca7693388593225c0ba8937082e09c41bb82c910c61fc432185c9116948ae328851d0bae48aaaf7c7131eb1052e0a580330afd57b63e887d306b90aee0b282510553177415d82a8947728ec97e8a2e8ebf1704a88415b8562056c3af55e7864a0a3a9e1d3c3219d5796386857d0aea02dc058855920a64e9288bcbad17fe2bb488b86210bda29faaf1caf30c32329aaf0d339027a39f2670c71319c15576aae80eca7870c949e142b782ca0ada8f4c23323d15716ae28edf033e2a22ae2d5c51aba32947f38c82abbf340c68a81cf133a03b2aeec1db2bb218543ca945cabb3076c30b52d58b7657620ecc47f006a007c78892d50642076407655158a6a13ea98fc7a1263d2f2e3c88bcb26311b1638285bb09da15f477386c4a9ef0774a7b413b87ca04ea1c5c3c3062a0c4c13e838d07165452aedd0ad1715576628e8d3cabaf091c52d4b3587ae11f487e95d7166a4442aebc3d708fa43f497f8470abab016c01c55d381ce0cc4ae8c4a91a29212622b8848a9a7122438394d305560ee48648365061e0c342299444ab9f0abc9434cb388e232cc23b42a98552433aae5c48f2339288e8318a232655571ea22830eab8b227c61d849517fd570e3cd87dcab83222c44b91129e2b039c2548f148e4b12547ac872512a156fe24a8e62ab7307b480a47258e4a43444a488b11eb2164c80a87530436154aad9d25d002534ae06b82d91a552f062e086a4889f120c22784a920a609845e055b182524782ad7c64b2739565606c83c8ab17016402d8210ab0f096c108557b862a10741875525904646a4a924fb5a64e1aac1488fb4aaef1754aaf55759dce15d2ab4c3dd20c1557e15a82a3007142e630e90b89c43192c32688e886fb0cc41be8e2083030604258842eaab72bbc1238a80aa8f439c319553f8b7e16e40765123a2464842a9cd225061d54c61dc834caa5b3b9c69e552987720ca4a0c53c788f612949e3505b890e416a8cfd19f1941548e0d0842eaa43258c8a955158fd20cfc3ba469987ba129400c8698a9ab0354a6a4699a3f24dcc7b58698aa2317443cb550f8faa54c2a82d0cf273554061b88776a9ff0c941ae54f58faa53faa72c4af096203b2a70c0b7209d53761ea841f030e04a41fe48e982ce23a2a67c633046a185aa64cf07032a36c2a5fc763061d288e30e8a22a96b186453a54b18a9213b2a4fc5d1293d52be2dd8776a95b08ec0764f7187ba12947b891f894171e5498d8ff891d3054c01c469d894a1a72443c7b305b6111ca52843f110d05ae30f85c7086210d4247816b11d10e063d983810706282aa52c3e12a59528e77d8438a93f5124931549982a24a92a47c4a5088247d2a44c129086940a681494e2887f0ac421f548588fe54faa3fc795263524be49e90d7127e244c49794ad26b551c62af831ca6bf0a4472d4aa5ab3a1d3a428c16510a129f653e8aa482c30f5c0b0932d03a64d7aa36c16528bf462c2ee4c5d98ba187c62d50bd891a42f2a2dc1750c3e26b2852c713214951663dd913d0f422faaa25c73b0e7a03b2066c3dd047208d40668438a87f091c436543d8bf624d26acc15f1ab150de1c8834ca827091c27742b78912177412a85d50ba60adc1528038a81708ac0c546db8db652ea9fdd233225e0a4409e9296a7a717ec69152b587ae4ad29e8c4ef132222b29e2cff908694a5e9b79297250d4f0e16a945291f323e45d84363891a0d8a9e0c10f010d3d2e77d8f4aa75353bc7a5519382ca464a411c7911045071611981c4a44f02ec2bb4d3b8782489a00dc01b1a7538fe00d8e3ea1b7006c86d52178036485a8c5c01b23153ace00d8eb2a24f006c8934f9780363e5a210c01b084139c600d8e709c0b006c7025225803648924b8c01b12e125ae00d896a8acb006c2b245c180361702443c01b110d1fbe00d87ee8013006c00451918036464209bc01b026d4a9600d92a4a74f006cabd53a5803655da9cdc01b28d94e5e00d9574a633006c98c46318036) (ReplayFast.packedGroup 6 0x1ee4640864124e618bc5cd42419b26066c36687b704ce2bc40cecfa50c5e11720cdcd930ac6305c3dc8947100a067412282411852579c3dc8529127e244c47f93ed284e4bf40278ad314ca1ee44a289070a2203944a38805033604f4125d3392af109061228241033a364c2b18c170f72251c40286e92bce305c3dc8945120e14440728529128e2014401893f1226223447f93ed284e4bf4148804f0cba092c52492d30c862a12125c24b0e3e04f499c90e28dd31ee44a2880316864b4c64286438da61b12122c24515e228dc310c13d26721db2122cae714e630bc12390151935090612285631b2606743108241222d09163db85631b260674310824108ba305c3dc8945120e0394294893f1226223447f93ed284e4bf4027865d048a1444133898b1f4a14fc2a28fa11abe5814109817703163b12122c563182e1ee449f888d11fe509c32e8b9a8483190c6148c3b055612242948c170f7224fc48988ff27da509c97e804f14ca1ee44a289070a2203944a3880515a63eac0cdc1750dd2066c12082451245190e60b8a0314e229fc3dc8947100a190a538cc170f7225144838511055612240728529128e201449e90d7127e244c47f93ed284e4bf4027871f07ae4184544471fa5f2092e0ba86e90336090c12589228a23190438f85110cf1280e1558529182e31fc24487b9128a241c0728333129222c44a38805127e244c47f93ed284e013c570825514de04f43868247033e49fc25f831712f22212072c6410e420392310ca711762280c56b862114d1280e5388bb11cfa44e409e8563182e1ee449f888d15f242b414d819d0c721edc22e8d930a522524458893d04ce2bc47d284bb265214ec29f8545092612442e393391f3e3e846af8a030a225812538c2ab19062bc4009813d146f1ba4541419d8ac6305c3dc893f111a28dc5cf8a93187a1ee449f88ff1226251c40289491162067465e87b9127e23fc9f6829125f22bfa0cecb47185a2b945388c8b048e4fb4277819c973f305c3dc893d173e04fc3548bae973f2b945cf862114e12a4e2b18c3d0ac62a4c155848904aa313609e8affaab61ba45404a93985a2b945388247202a325251bcaff189a28dc6488a9327e6091c5d886e9226a04f49cb4a8ba4664a64897413f94262a2c09f8bb8a72f0a8415892a4a72b2e7c3548c8aa663158c60b87b9129222c449f888d256a4fec5d852db8d8e4c9a958c1ed09dd4ab68568e7d25330a4494c5273927e223449e85fb265104fe856813f1cf9462e1598e21a706053c71083f6a26b3244549913518990676123872b097e40540ce849309220e6419a92f325b653aa57ccaf9151a4fcc5d8465da15a19749e9513995ce050c539505795da415c61d5135848e4be43744fab827a09521ecc79507b1076601681d887030dfc1c040cd896203320b0d34302c1072624681c88bcb1e942f242bbab360aea788c47f266139de3f391389c37023470d416f80c605ba4b5c5db12d518a60938e76888b1114314486980ca21a2765c061272938162328e049d430dbc7504e8581264e9a701c6b11c05131e29784c691531c2445446218f4218826e1c0ff2bd501a610d80689a7b08ec89a4d1fa7f24e5a4ead2ad13a9229645293a48c8b4ab4788463d8f5219122b1cd93179a347c2b1863d003234f45ff463d9806158e6c98bcd1a3e006401287b708ba347c3df8945127e23fc6c985630c7a123473e90ad027a0a440e4463d8d822ec431e801893b317542ee463d891a370c785863d14ae05d45ce463d87721c1c9f686b905221c3c18a85410eed158e2b187a10f7e2524458893d1a3e19c473e90ad027a0a4474286a90c7a2762742d0ad052239f409e8d93004a1edc22e87bf129222c468f80190d8212346e18f0b252e3b2a6e1ce512751158e0128d1f0ac6370c00c4563804a158c5d84dc3976234f63df8d2d927e244c47f8d2b8c7630ae9f68a678522197a4ecc9d914ce30ac09fc04b112e0f34761813e8cbf0d8c742949a8ac700942b1463da52e006227ec4fd0c7a197a68fc0251b261b043db845d04ce3e945e68af11316321e88b86a917b22ae6aeb8ac493172e2c39bd27315711aa63df893f111a18ec9e94563977e2df45dd95ef17190b2618a868706150a3e23f828e804b009424482ab0592114c68f42c9804a0aac00981650591113e38680b11b8510d601194e0859300941558013027a36f41eb93430d4212240c687b7283a059c9e185c10f2e0b243cc88e90f7624fc49e89471226435c40284350d760ee42f9922b09da16ec96a85490eee01c438795c4886b122438687d71b7a10c63db87ea87f713ec3c686a8851f381ca08415ba27a42944a2414ba88a0d92012c0250d6a262a012c025086a10c2012c28f0d76009422983fb09064d0c0ad83c3190e4bbc0a5803707ae4fbc22784a729861cdc4408777242e158c973861087f70094229828f0d764fbc59a83b105b2546a012c28f004a120c22683c3190e4bbc11690fd07ae0fec888925f0d76099408681152a020c4a443c495187d155605a805c804b0a3c35d8025166a1ce41d8952b05b2371469540258f6e17cc147801907ae11f41f38025087e09540b385db0e0a16ec2be8861017634f434a83c4804b034406d826b00490a3e89884310f6e0a3c241844d26860f5c9f790fd02ca054c8888f1524ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0408684510be529768fc84a514073bec21749b38dfe15ea2b6c56d1ab217ca2b6c56d090625fa48dca5d1af9238e0c98f0490eb34dc4d98d211a7115b66ac85f30ada21d43688a028adb35642b685f28ac7238c2b143db87b6246a538c30705da3442533cb37138639347ec8339205d2976800852f2009003e00786f2946f1bcc37a809910fd114624184510fce138a501d49d071527868368f09081a401a4e0d3bf09f526d64da89c09393035c0738264868f0d1c9b84283a58e0a0c49d49c19382361a4e1cc5d18d127066c0852b1b0526d64da85310a5e403a4dad0132035238e4f088e2936714c42968f1c93174e3c2bb4953a11a36d4298907888074eec04381670805239e38988e68e4b3a6c39294cb1b61248e13893b12aa915b69a182d51b7a114424183d721fa4fbc8888f1505620a840a9888314464d742b6855d0c2215dca6a80ba8cbb4d0c1eb93ef0cba1e4c3288653123723a41fe48e398da31da442c6d721291c96a5094a88e3f02642bb46a9a2063d722b6c56d1bfa4c5232ec5db0f2d158e4e08c748927053c5e543ffa6821eea153c3f7029e1c249b1904f00b24a9415380bb01b2042c2b588b68553244ca468d5c83931e6c389920082af4e2c2e0939a82831c1c1dc82db0d76571c1b2413f82ae300c0a0813f055207221eccac50c322fd20e4c14102ae1efc09f81c9003209141488b7b158a2fec30c813d26722fd2122c14f07ee4e0c0a6815d263107260a7893f111a0a9c0e49127027a192c9c1829107de2dea0a0c157027e05040af936317fe272431d8e5307b20a4422983fe828305040ab85628283055c09f83330f7e24fc47f888d122609145ff8b7b0c76394c97e82950536270c56285fb0c3205045f685ed17ca13f43fa865d11a243c42a7858b11c509165ec87bf129222c4249824517fd124e3cf8159252e368c5f782b98522256a0e4c2b92a81055e0ab813f03920aa60a7815f055107260e48bb10f421eec49f888d24660a441e6914b027a0fdc0abc157039204fc249876d02be44b42e88ecd0025124e24981578392055c48d8bb082af055c9b0813e82af07240ab87a117620f34310914a82af07243d0813f0d521eec49f8949111a22c49fd815717611aa60e48c3e85730ae4952465da5fa3574979837526f507260e49131027d124e552813e8393124c0e487a10f762514483813f0cba053c3548bb321c617b499c8b95029a057498c939d173618f435a8bae8d53053c3db81590bda24641fb93632aed197624981c9027e053c7f090e3267205340ae93192161124e95681c8882b0c5c8a7424ba3022afa0e4c1c904961054249865d175a1e843dd8949116224fc446912f15da33049588b568cbb105400c44938496072432e44158392092c32e8bad0496072432e871f0f421eec49f888d225e04f45768619267232820bbc49302ee105232ec7a10f7624fc44693b50cba2eccaf78bb68393072412586a9175a1e843dd893f111a44bc57681ed202a3312354c6a921c61e843dd893d21ae398430e8d53176d0726125813f003205643a583330e4a0a440e447258f4242b49db89b513661c945df42b781a203741e442a985523882125c885056e04fc0af824a910b22149568b8a910b2e2c3548c3a857700dc1dc8eb30e0e11fca7f42b7827e0adc0ac83f705760a44aed42b78f421ee449f8913111a23fc61d863b27da0a44128865f056d1cae1488df48e3f1e843dd8949116224fc44693fa8dd3091c57946dba1f20a22335c16302a24c62321c3f72706058c0a8814f263118be36d92868ac72ffc58f94f116f5144615592aa8a1f0db44f64489a3a24cda1bfc6b527390ade5c59247165d09562968db484834324185419d8e1e350a0b9c37f05c104fe6c981730f6e1b3409f8bd90482099c55c819c8483158c09f81731b261b3415d8b7b182e3ed20b9c13f180604fc5ff82b702e6090409f8d930ac6305c3dc893f11fe4fb44a488b1128a200c4898c0104aa2c7c55c92d3097e0cd4979854909da301212ac4890666305c3dc893f11fe509c9f6804f052214a44a488b1128e201448989451572095438684bf097604f41c8836d247e1ae418b871125e622142a4819f09da29820b9c241027e364c2948563182e1ee44a488b1128e20144a28907127e223415b850f16fa2b1c4e58a5d17de302c123872b02863a6428884bf033e0fbc0cc836d008205cc491450f856e090409f8d930ac6305c5bd8c0104ce1ee449f88ff284e4fb4027829112264bf431d87b708ba14a44a488b1111a0a5464384bf1f4a17ec29d853f0a8a24d47cf94351cd2357c1e8850f1d950ade09f8bff0032158c60b8244848304fc5ec419b8c322f5a09fcd93033604fc6fb8018827f04fc12085630336006460b848d2a2e0adc3dc8245171a18bc62342459a5a1ee2120cc3f027f066c00c82410336158c60b848d2a2e0adc09f82448c5f1904939413f8f7224fc48988ff027e19049398c2b175904fe3dc893f122623fc49e8d2b027d0ace31d8a66848b1ee449f891311fe4e54320927318562e72120c19b00324cc40cdcd930ac6066c120824504ce1b343db957926721c2409e89531cfa11744c58fa4848b305c3dc82450d9a0acc32082670d9a1edc939862f08ba1cdc7d2462f8d9a18ba159c2670f6e556c7d2845d0566313433542458d9a) (ReplayFast.packedGroup 6 0xb6414e87391a2a4bfc00987050fae2f2ca5f429d992a039435d802507ae05dc23e82d90d4e147409f837d08a60fc49a18455053a0fe492e813b1cb10a7664a80e5078a004c0b380bb051f1c143a1425181ce0cc4688417781ca0df43988809192a0f14147801302ee0df40728731192a0944147c6bb05ee52ba0bbc16701761d5a0a9c325051d03968c58153004a348409f837d08aa37a42298745051e0c5c0728cf519e233a462b8c1d19f21e8cadf40e5804a0df422a8453192a054c6908745051e0c5c199813f1bd214a41f3835f19ee33cc5218ced1482316460f864129d63c9c3d589151226240444d890b12524db407286790cf616943a8804f09ce160c138839f053a217445f87ed11f64b0c1e9817686bf00941be845508a6054c6908745051e0c5c19983d708fa04fc6f4898b0752277495a835f092a301a1afc7a31cc62a441af917893bb305467787a72b7d0ea66728cdf18221904a12916728110a3e15583d7004a0a3c1d4923e931704fc62a8c4f18962f8c4ee89df131625544ac88ff1226200c9b689790b4a293eace8750931741847208ef71226127424d89291d5a16923a2c13f1bd21d1454d8c57183a33e425e824700322c123a2c13f1bd21d1454e8b7318b213dc1238019160d1d1609f8de90e8a006454a8aaf149e298c4c58b26949f12549c9917912b2091c4019405149d2a5654a8c152b522c02557cb03159e2abca12911525a5262e12384f68e8b04fc621465d8c3a1c3c93a45c187ae00941558329069a0ea414743f585a234521f8d4ef26b208dc239435f848e2c0a0a9c15306fa009422a8e3a82a70df40a983f107ea0b9415883f91a4232543608453004a4d0c88894ef06be3134353851d24ba04ec0e986a7221a035c05d8dc50aed0d7e97f8d1482a7348400c80251a4211f41eb82d906fa114c009835f268604fc22a8c950d8219c4294815302ce17043cc865d091e326423887450d4e1474474832b1b8a14f418783c901de262c2a48bc119b2306c31d8c0b28461c4c66a4c0b84ce1f646058af587b62bd2605cf891ef235b4767840d05952f0609f8c9b181519760128c950d8234849a1847d07ae0b641be84530026054c0b385c10f320d7c22a865d061e21842a0853d0aee1a9c6268f2e8cbb04fc64e8d03131611c42a483170cba3c4a3a2cc4d25263cbc3a28a23a62a288a2e0c5c12a2233845e042d985b21cfc68a4d2186fa115401287eb08fa48a268ac47109663446238823308ed340e73f92c8993f03ac1704c9d822e4b249e583c89933312c608849519d9306e62a849518352a660758c3f2709197664e8a910cba399c60d817519312a4654c8c9b1cc62a4264ecc9f193a2a72670d293144532760ba8c1e99372a6454d8713153932561be845508a617ca648d34311d256ca645d3bf239a1dca643d3152a85320e9b2913e94e314f45384c778a8215f21bec47d06f931d62be8c6da0b215ea62ed3d92afa0f22201cd5f08063e72626c0eb235e4a52623c1d70bae15a430b4c3f81d640da617c6fb269d30b68f38d7089171a04720437d89160df2328c0d701b21d1a1fdc65107f530ae3d387dd1c16255a605ca651512296c7ac8a8686fb44b41be4b3589e2146c6cf43fd89f6146c28e8d9e82e70c540b9831087b7091c621437d87b60ff436990fd05620aac15080250bd64d0c1eb93ef219e054c605854105f21ddc6158b3506fa0e3c2384c2b90fe1cc494e4c0ba7de43f4150934311d20f6c1fe86d305564b5436243fd87ae0ff40a9802507b617ac3f590fd05560a849a188e924522cd407380eb0c66288c2ae931497df04fc72c4ad7ab421fbc51b465d983a05d464e44038a5a3e7a1edd3431b5a0f6c56b802507ae2cd487e82b101ae02ec20183b1054219746f683130ece428256bc3db004a0f5c87e93ef166a0a84158815311d2035c07380eb0176288c2e1855d0aed197632e87af0be5181e075959487b736b487e82b105420f6c30386fb15a751c43eb4607a1fa0a8415883db0caa433c01283d70f2e00d48678ad30ad2576430386330b4e1412569c0351446039c07485f30f5e1d1c2824a9381ce03541e44a2383be4d621afd4ef06be11ca440cde9212500966ac80248d7b195435e444d844a3d5a012c44d256e05940124851aa461362012c025094a4d0c0a98ad305620aac150844d14ba0b8c44046bd8abe4aa227cc2010af5120e3888ce0804b214401243f3a92e184a16ac55f09f5009601284510bd61ed40a9848326862b4c150844d14460b541f982ab05621af4a8884f90c2e18440ed94fd15ad1af68578a92804b054c241934315a60a842268a2308a21af4012922b1cb1220626c8d1511021a244e48607066100960a9848326862b4c150844d1446114428e82d50562170427d855f0049220644084d897971f4443088270af92e7e6da8fa5032a3c2a5cec87f001d2d1e37f800e95ff3a347804af98abe4a02573c0930132034406f8d2495cb1bfc859887e95af15d42bb87d10e1a262c8e54ad3889a43f2563c40f0ac6425255cc6031ba515b655c856d0a5a14c484e4ab9a13236e4297909694e729cc6a04aa59aee369419a8d9688a32144226845095272a4c24193db27ae574444148819102340a549c3d70906530cae9888294e73c8c2988f188adb36ec2958dbe88a33564241856d0806)) (q (ReplayFast.packedGroup 6 0x53c4404819b027e44f449f8949111a22c4497898312b607b41489437097d260e1f583ef0796250e1488a9a925f154c0e4813f0c322c7458285610ba21844327861d160d066e09f8b19137e262c0cd4809839253c409f8ac315422b444c18329227a256c35e8949052222c431147638aa6072409f8da3170a2acc3dd893d21ae1864581864f159d1ae65588981155a4e4c54a45538d7207244978553039204fc3b1848f1012305c4d5880107220d3414890ad07b11d8e19486bd08fe521498084750ec6250a4d5c13f17b256b485645538e9604fc6d187bb127a252486b8809176e22c42a98b8a8c471a7c54d80b723a5154e1998ba3135626bc5bd8baf1f9a354c3a994170e521c9c3118552925f072435c8625027d19767e6865d1aa521261948d148d73072409f884916c21ae41de4849839204fc4248aab0d7204fa424c6c921c61ae69f585d124b118861978644877b53c45d541c9802607241de87a118110ef60e48621077a18ec3dd893f111a17ec49a83cd181118860e48cd30c4207245db935f12b518969f5898a8c430ef40e48517a9e22d821dec1c9176d0906a788b288393004c89e893f0482072424289450e1a429444683bd180a578c5e08bb2877b121438683bd0d721c3c41887670c490906009824086bb4d0c386892f26860f5c22884850b6e16f482995b52ab9090628b913d127e22345d88c030c4244ba042c457010a0ed4242835d109209025e0c27b225d24bea4195e48393004ca3d913d128a200c49f891311fe12d40e48bc10c764fb44978b5c9783072428b8b5a8393145ca3d913d127e23fc3648bb10c764fb40e48bb296df1c3c13a498b8ac210a4788879113152c86194930123fa4e1c82945178026145a58fc5610dfe174498a932f046a551a28bcb210a2e438ca7890ad0522396c555cb4f0c322aaa28bcb2128f644f44a28803096a2c7c1998485180a438c4ad829116de145c8be4b6fa27a24f486b89451006241c31c8faf1c821c5477b8d951d76089c03389c70a1d2c7e58f86c921c52c86590864f16012c862b0947b0dfe44f449e90d70f361a843c886550cae4c9430e87df091e26cc2ee847b00ae347a583d13d127a435c56794f1164a3bdc5904b05960653c45808b1c96072de4580c5d115a7211c992870f27bd2b3e5c08b7916fe3bdc2e895608e7b0ca413a873d1a292abe02d8a9da4de05a2520c3e314812a6e980914506992a66327939a952b42b41e68f59266e1d4c24a8d5322261c64112944f275d0e1e37d80e7070e0fc2548cbad14fe2bb49f98bfe94c718e46e04a438e2a3f3a520c6571a4d0aee01782ba944712349a34653a21655ba16fc65305bd28563ca90da92d705444b5462980c618a2501d3f12b0d277e009926293bb040468649d98bde24621d6c0970759262e99d928325c5250e04a8e0491eb042474245178652145a007c70106524c0c703944b001d16ce1b785b291d31e2ca52931891af0f74a51847290eb03dc8d6485d837a4ce23f6d3390f07449c2f9475785a6349a335c7910cd617723a2c4410cc51d0e4ec818687eb0f7423d84a526e61cfc1fa42df87be0b7a39cc23912cd1a9e19793888d43158434ac8471b3e17062cd8574819309c49d880c88aff089447a456d9fee15f221ed53f2a1d0ac62ad80ec85030a0496542a78f221bc2150c2a117e61ea460a42a18f561eb46494251a6720a9a09dcf771db606546bb40138026464c23e801325720a8421e91410d420f5c09d837105624d0c90b9111025615fc2ae861104a25354a7e92268277004c23e86a125720a8421e813b22811446194835e88ab569c6da4453804202ea21fc6550031108e068808687f7250c5b743f9a09e015c13180bb0aea03647c943f5940611ca1f8c7ef0de50f6e17182e90ee9054e0a995a087a700e42b4897083f328543c181f88753317418a437da8964e6216cc5a5294e3dea155c6390cf50a762d38d9e83731c54a0241778e9e059e2d582a882a71e44a99413b88fa4d0c0b388e90dfe2b4a072c24715550096a848c32802704ec95a813b02a60aac009934311d205dc1eb80e506fa115401281b909d9009609d81530556004c9a188e9004a0df422a85c1027e039423e870702ee534c3b394831cb104ee211813a83731ed43bd413b82ee009409d81b907ae11f446b80e9153216842d38033144506e601280e50df611f409d83d70e6a345437687d70ec215d209dc0e502760a740bb86c482770df422a802505b2114c23e83d707e206e41fc82a126c6324409d8bee83730df401282d901ca06e414e817707ae11f49a1801307520f4c18793d90ed242821e9d0c907e90ea66f68a9904a254e20dcc2fd1a8606e400942d986fa4d0c21f82d901c90a761be8455004a114c07281770da60bfc179830905b20ea41eb83c508fa1d9c009816704ce04fc1f890a1017639fc5438c67136a21d414e856d081a0f6c56743c5a6a24dfc98a43a9804a0df422a80e505fe0b645f74371a986094444142d98df60b621afc4771a22220a16cc01308fa4d0ca0e8167146e21fc19786f10abe23a214ece9d1a3214c47db417781ca0a74288829d02ee006214ec0e5004a05dc09f837d08aa1aec1eb847d2686325414e82ab07721c1c0a9801306ca015ca5793c311d20dc434a83fb0aba396214ec0e502ee1aec1eb847d004a) (q (ReplayFast.packedGroup 6 0x110469d92e10a36547c4b591910a8d2c1622084a508f64d945e048818f1a2c120d0c4a503411a3629f857c8a4f103c315884f1101068622084d90a4e48340d0842e8a4f110426c8c93189e32442208c5d0d0a0b5c19f84d9192a1a342938c9983ea47e2293d1030d0647ec29385468d1b110462e868c992b0ba42ee8c710402440c9754c91888213646488c93845247e2648c44109b2317434285dd230a0b5c19f856c98bb110426c822b030e04d40d0c1a10bb93166019801f0579315e800858f200d31566cd8186989f11142f94c4d8c56103c2b189c32125312e35887ce98630e3c3ba4c1fa9360f743bd4c1d8f46361260dcee70a4613cc3084c159dce47342ba4c0b8e12192435042d98f72251440182d897fb437c1fa49c18e061b1ca3e934b2b5e00e2326c9c10c9a4e725f1d36b0dc11a063d293ad0d024c124e0d5af224e1aaa1bfc64906fe27024f2c55d13c9270632482451c6a0ad486792a51382449a5ecc6b52a492f463d886b10f9e1f4472f4bcb848e2b825e0c3dd26d211ca5d5c7b107be2c1c5ced44705792a8ea9f90a095431c5467349e58bae520ca7e86108a6f1ecc551448b8a6e27921dbcaa1280902ce34195bc815b122c6f1400f87ba4c0499684af0166003c1db80ac97274b847a540b38caa074c43f8eb301661a7a222c3dd094a11ec2224b918fa21f542714a0ba36a282a5c2cfc91d45129e77d83f285ab1bfc25382d4966b058c99c4b298c72524c85c89e4960f1ec4582c7910f2a40a239ccefb0e722af228bc5d10a2d2c0e98d938895cb1b0416d87b3003e0204a7183110f2a511a0aac48704ba0552569c3dd260127e63d982db13f12b4687d857a959f174c4e04ac388fe144215dc2bb00712b06af18d2f21c62aac14c81f922f92afe36095a2957b17441f94ab5862206bc217429d8dfe4c942b0829c95630b6c9604aad80b60af2551d2c10252538a550c70f26792a7e3cd8c308eaf0f743ab4a378ba24ce48d48fa7224d27e635d89f887e31bec1f84137946e1bdc2d0813695371da42bc4a95816e4a92014c32500512946386857d25b2156c6f5407f80fe29420bbc71302ed294e07380e90e91294605b815d00b92706282855f1381276635e855f069615ea3b8c4a51a511d6e04b8f3687bf00cc1ef82d329c517060ac8a0284af1dc418a41498b821d6c2dd87b70be6066c2e0875b02921d8447641498336017c09f85c10eb63eb42df85bb02921e444ec41498292095c15849bf89021bfca6c89d10c41052624081488eb7066c02f813f13a21bfca6c85c10eb626fa4e8c6ff0abe15d23adc05f027e17040cd86ff29b223b47d6875b0a0a4e243538657273126fea9384811f5a474c3538d1480f747dc03d49bd857a09fc93349ab811a3a8214ec29d0de120263f5953a8ec7157c01c45c180be1edc3f5813f0dfe4d140cd414982aa052447a405f8026017a1fec5bd22a1059e389935b11ce059c4aa43278c9e20220a4c1d30292082a0e2c6ff0ab6170202fc19b038a097c12c805f0e1a526ca5d95350b2a46441d5899d283107160cd805f26de054424382412b3e1efc49f949b038a157c01c832713550716a5d949b0b2a15249b7813d017244acacf8913039e0eaca0c9287062e0a449798e9f1761017e0cd848700be066c0e2848700320e9c4b2958307fa1e4432a931b0c410ff61d389652b06097c12c848705621d8c2fe855f233a51fc32241c58336121c120959f0f6e071400c83a728f6002431085d30abe0ff448c44a78a3a2cd2120c1632a0507160cd959f091e071425380190952193c40487bf224211b449f93990e1e227c1208bb7079a4f9c53b8a50894f066cacf84870f6e1ed400c83a728f6129c4de9503041611b40e98b9c937b05440b1887f168e0cbc23489b9a19e42ba0e2c19b2b3e121c0ac85ed20b6055410581c5015e26e400c947b03a62b9440449b98336121c0ac820b08da05542f6801928f6074c2538ae5168d11364dc844d1d6926e610e82211e1126be2ac857693570ed4a0c4983a88a15ea497c11122a123d62829399065e00e2404d44b056105560aa95028ec71bfc95491c90ae91ae62ad90528013195c32a87930dfe467400486ef0af50ac637f93990de2267415846218c4240aa0c2d4ef030a0f9404f424184822e122a9c15d04c6507a28bd325223243bc085941e877b48145d8419b8026066a124d09f0cee40320e4c47f065212fc39e86bd07ca3aca0cdc553039204fc0cd8249077a42b414884bf0a2d0ef60e4813f0aa6066c12487a103921eeca788949116204fc8568e7d052212fc1de81ed282e2cba25fc47f06520d3434f86bd012602dc8e98645187e23d21ded4f10f421eec4a488b1127a225c86b86b9154509263d087bb129222c449e90d7097e09245e889bd17260ef458b898b17550ef63dd894510061bfc1de90cb0ac24552124c7a10f762524458893d21ae1bfc3b18329049218644048753092a0e4452994cd069909261998b91137626e46a987531f9a0924a0b47638f421eec4a488b1127a435c3b186191012354c3a98fcd0c3a0e6c3879275161d20265c485610ba24c54569861d0c9e3bdc5c747639722354c7e6861d0e1e49d412544bf956a2b0455f87531f9a4e4c1cd870f157a09d454f419b839204fc3b194f11012066c59489d113162ff20cdc1c90ec6) (ReplayFast.packedGroup 6 0x1f423d83dd2b2e4dcc19682b128ba48b4171c6ff0ae90ac622091f9094a4244177842f05623daa130c47b04c2135c91442b180fa1104a4793c7030216c2130c61d00fa110423d948f278e4dcc19684a509ba1f440c086f112d615d20c0c7910f1618447b8407d8882523c9e3937323f2129425a86e70dde17f462e850704c20ac403e84d705c6146c03e82b108820f74acb91f9094a060228dc40505de0bb484a906f1f4a36d4350822723fe03e47b58865173e466478542e3880a41b48498fd91f4608641bd849f114246fca5b900705de424203ec2b123f20f74acb844100264dcc19684a500f90ac61ee95970026129417191f9039e0f74acb9373278e17f437783c10561098662e93732aae11ec130851b09ae0becac5909b0d09146e13083dd2b2e004c25282e394221a52130d1f907ba565c220801326e60cb425282e300fb136403e90330a3609842ad8e3e80fb4dcc19691f91ed6183c2b3807d04c238fa171c44107ba565c8fc84a505c6060652e842f03023dac2b38d3a98bb4dcc373942884bf097c0764c5582c6433a34bc7e90d2d313e1488d88989b08ec9be4b218ca6006257cc1cd24c91cf63248e5508fe262c194930308522be432291d32ac64cb45908e070e7a434c54c4c4b891e39da60fc7af18952ff63d38413252244ea5e0c0b90d3d2eae1238ea4970b1924ab64b778d8e426a46bd21f11ad2d3653b92ec968f123c5694b1b889247d2583c31707ba4882582c4490bde0172572c64f20be43ec7744ac196ee0a6458d4423803a108a55fc7bb227a1e746374a6788fe0ca48a4454b823a152a528d1d308f121762f9885d0c55282e03380910b12469a4d5c36b296d252eaad8c3c8dd31ba46204823929626ac3d9882291f3256c47c4823929626ac3db870510461e44a9a8e710bb926ae02f813e90471aec16d8a0b0f2a174441189ab09d9282e38295350f2e282c48c49aba9be48724a5c9f9029124766d78db30c06352a466c99d0902025c466953f1fc2073c48e8684919b1c14a6c8fe10d09220e3f288ec8d2f1bec3ba468584fe004c15e45b18dfe1a822c0c29900262e0a2aac7691bd500ae288802b105d145e34593be8a2316044a544d38a5616c200ac835117e178c2c7801506b1113602180752a9203e47c1443fa3ce1944743874687532a2452d849514c90d568f38f5c869b2b6c1238c2085cf149429180d923e5068e059852280fb08ac253405d80ba17cc58387b100fa0d542ee407d85ce17cc3d8805d00fa068c029868327890b9e34a805d0be61ec4173834d06ab05441ee94e2869b2c1c1aa848d1e960d321aad26917560c2c5498b851b3a4b2408495c885cf1a5402e85f3160e49a43d883a905ce1a0c21f83551d66443ca4443558be60c4418587c90e1a43741aa8a51209d10fe3d883df24d22ab41858a9325c251da03ec07d0be50ea639c834d89a650ca173c5f300ba01f658385dc80bb017493485f280bb01f402e414b832e3e8a03ec5f30f620b5c169870d00fa1f3c3e983a9069a0bb4173814a875317cc3d88a2302c6054460f8038869b0b6c2f9807d0f621f3c3e98df1069a176c1d491d529fa10fc759910f11064b7c288443fa3aa1c3416d82d7062a113c6f2919118da015c1a481690dea220a1d4cdf10be61ec4386857d00ae05a48138ff9265a220a1a6c2d3069a0ab4952407d85b617cc3d882d305de0ba494383a900fa1c346f0407d80ae433c03e816887530ba417a834d85a62a5434b407d869a220a02ec05d00f909b63e9950b041e08a4778407d84da51142f987b10f9e1f4403e95a70af901f613694450be61ec43e787d105a64a942be807d18d909b62f987b10f9e1f4416b82d30d2a0ea41368aad062a0f2408b915084db1ec43e787d305b60b5c2ee83dd003209b45e0879108da2d1a1d4c2d705a61a543d887cf0fa210fc55683a8887f1ec43e787d30fa21a5413382d3087e527c6a6862b0afa475462a8d1b2a86424221fc2d705a60c541e481090d2d017617482f505a610fc867805d0807058c2aa405d8d2a0172055c7d31781017616990cf05b61b5c17482ef05ea0b5c2ed85d10c561ec43ca88670f2201743e480ab08061cfc914845f08ce1a1496b80e9042647543a38725138636cc822908b21263d5c03089aa8807099c315844d168e10cc68d840f189a5394aa18725080616544668af0889b0f7477d8b4c887f0b6c36b943305a61a54226843f1605113616d86d70f620f74433943305d20bbc17a82d30d2a37c432c85170dfe177422686ef1366217e02b82ce889b18ac1ee8a6700ae212c1319159204e194439292e1089a270c42f90452116424c7a38ea094cf1ec43158a6704ce100c560905692d7166c3a3488387c2449234ac6950a3701b428d82f505ce4c9a28dc06d0a36110436694ed08822ff228dc51b00d91a761da95ce8d2f0174952451b99fe17ca036c06d0882146c1768a5c8d2b110452e451b8882313c036851b094a110426c8c990882136434b91f88a37020495282d3034322042ee406d989e110403687b305b62afc36083df076a0c4457282bc80db110452e8b0503420bbc1698c4f088247e4252847b17823bec3c5806d039e146a036c441076a0fd425291f90786546434e87d10d2a03a40ed806d1b3d1a561e18d3b1106159c34a451b82c6054401c83af0782)))) (q (q (ReplayFast.packedGroup 6 0x1634077806980d2484a051c08b00ce042c80285850b1a03bc1b7874d27ba277446d88d91efa20640bd91db021a3ff479c8d7d007a028a005c1051afa042c80290070b1a3ffc2c28d068003042c80290070b0a000471881051afa239c46e880f04ed0006803810b200a1614000882111c2239a000d007000221d480184f101a2002c6be810f021a3fd47be836f06d2402c7f986ed221a011c68e8fc31cea4b7c13f95d4949f203c7ca41e583ca3ce243ac10b200a16142c680d511ce237446d880f119e206443a8ff50212044c0878e311efa35f468e90c11cea063c9708cfa90eb042c802836d06d23ff47f98fff105e180c450427784ee3ffa000c10b200a401c2c280011c62041408388e71afa01847be810b200a16142c680ef11b221d48ed818f19f63bec79c48e78b1a042c80280ef0b5d21d603088dd11b2203c034800300e900060859005200e16142c680011efa043495d8d7c810735f4005c03d021640142c2858d1b410006045810b200a401c2c2858d01ae239c459806900c200040058d7d021e3fd4041900310ea1544199833b066e1b647e192ff1fe5020e0308d7d010643ea473c58d0216401407792128b1b402447385290a2e402c08590050b0e239c29480ef01b2035487d8fff2006147c2988091006a008c6be938d021e0414a268f7d1fea38c4770858d06de018c10b8b6891cf042c802900110bf14ac7ff47779e72356c7704591835e3b822c6c04706023f0a085c10b022238c46be85912542163480581110eee503c294851720111dde2c6900b022204547be810b1c62045c42f95531cea1ddc29a8517062522862368f3890bf086c10c900722de3ff23bbd0011022216c2c8858d201604446be8061022a3df40858e31022e3fd407780d50eee162462b900322de141c7fe8f39096e4aca3bbc80b0116370c7fe916f200e005477081a7834e4b822c8c1111afa04547be80d50eed16360888d7d021638c401e81151efa03bc42f90070b1a503c2c880750e17063c67d81972b6239d22c8c58d2002164442f9007022e3fd41b781111afa01840858e31011604547be80ef10161c2c47d82151e71163642f9007022e3fd41b781111afa01840858e31007a04547be8535114243ec801858d277a3ce438592a090bf045c7fa836f022235f4030810b1c6200f404581151efa03bc06a85930436364440790090a7e217ca0791eb1143044408a80d901aa063c9428cfa90bf35f47be8831a1821dde0c78cfb0dd3065c374470b901a206440581171fea04446be8061021638c401e808b022a3df4077870b1b863ff4051c0a3066e1cf62368ff28e171634801860d22091ba69708e74891718ec05c857d0b56122a350c2911a1d1a5e2478b1a8bb31eac24a87151fd916c6207909483ab07542ec932e8a374c3400c444b8f62112a26bc39b279d10f6912843c899f1ba454244c98e164c1a260c17b2425106e885873c83830704133429d90fe0a7220bd53f10611046190836087a73fdca5d43a1a6b625644018e6329e6293c473433583ba0f4a0b0c84926020e3c0b042dd8f4a1c4c16e42ed89d224947b680a085af1664a5642d1831e14a416882e70a46473401a818914e50b460c782d1281606947758fbb1d56065c6e742d18f9a3c82143c2d1050e3452160c5bb2a5a13b2155cb09162e444c585424b97162ecc1cd8b10815b004c5db8013015a0bac17882e505e60afc160841d08360b5c16982ed00261e6c3dd8945120e378c5d8833505561c54387801315a61bfc28283a12a6a10441258561283e217c99c4411a9ea1ddc239953f03b6438a1d0cfad080640aa19acd0f17590bb60098bae85831e6c3dd893d112e0afc864813f1a1e0b045dc8b7f171e066c88983cb090232ca160c13f1a1e43243cd87bb127a225c86b82bf05821bec0a48b8d16fa3f34889870f079653d437986571bd90b060a48b8d16fa4e4c5dd40ad85ca0bcc22080ad00be4c9c16042e38042463a056c01308b20bb458a80ad0882115c52c90c9096a0bac17882e505e62a9419a82e308f60e8219ad0c9162a01ac52c84b5099e461419a819307410cd67398e81066a3a2a1d0c41709820e842088ef28983104477e44179db61046a77847485db110486482eb05ca4912056c4590026110486482eb05ca0afc24784c105da2c540568bd285db115c2208cb70066471426484590026296486484b505d60bc417282f302762a9420b82e385c6065455240ad978a495c75f8bb1015a2f3a160c4412192116417582f105ca0bcc15f801317722ef45be82ed1776104414382c1177d105e77983a11df90bb617982f10882017c864845908ae12d417582e50e961fa417682e3099e4a32160d5cb0581104602f8bb9219212d415f82e1071a2efc89e8945120e378c5d8869717761c548328ddd20760e847f842eda1920afc0098411263e4c9c5dd8a5716fa3afc5898aa5032a1ee449e889705d910465e7935317790bb620b84110796572a171cd6b1eee3e641d08f8e813b0b8c18382ed05f23f6c804809d21290b8e6db86771b6a0bbc6be42b18db21542130d29b118106062fa862a80fb0064004c6ff030201f41ee9597291e4f1c9b9832d094a0024378896b137d060622084a504c20cfc26c807d08820f74acb948f278e4dcc19682b10de2060497382e2856325ac171426184c2) (q (ReplayFast.packedGroup 6 0x167487d8e3f0a5214f41b3915b02251c7e29585830e170d642f1883f11924a22098c13103611ba600f83e5265a02ea331d55900e918b6802802b1cea01140058fff1ac235fc6be881b1066051c0158e75023a047c3bb45918016079229cc7e50d765002288c02b1cea0eecaa8883681e715bc2888e311036207440c808b01e620e442d862d1e7214e42c8462d801638ca2c8c591046a183487445b587763b822c8d00100ce00ac73a800b0002401c62b821b0a1e4774a7483671dc208c48c84573805601cc73a4511805639d42b78d1d1c61143e2f184f91df63b8227cc5e30b210e061c08312894f07849204357aa9247dc28842038b4652f2100d00b06de3fd20f2d0c101e2468a089cd7d001601e203dc101001601ea051c5a30a0e08d480180a30c59043e0dd953c818b0f34ae0912e80d349042bb402b805640147ff810f018a01a46be40c5818a002c0219549101a22e447782ed2001043e01590051ffe031400581130376043a089c02b200a3ffc062800b000254f4087cd7d0086552440688b911de13fc80084e921f6400a062c0010a5614c480080c51af9011e005862b2a86401a015c02b0016209c6be8fff0086044c023810f2002503c47788bd102a430403a8e3101f64b147fa410f8a6a165c7ae928d040651ec13340479ffe209c6be80011efa03e40878047281e40242cb85c30be61adc8e641139ffe209c6be8001036e17b47be810f281e40242cb897d239900ae01581b7022500ae01581139efa00044138d7d1ffe03e4023810f281e40242cb876b0b85043e07c80470086002c03a880d117223bc27f900109ca49ea023c043001614a429a807520020794406402b805600f629f90088057569c3e987d10056531c7ae402b8b2a13e4881400b808e38c41008d7d005640140058f7d031e000401e8265246e08ac8038ee1022614a429a900118ae3ffc2f1810e8227002c7be8001031e00ac802803d04ca099ca3d91d4807b07840058f7d005640140238e31040235f401e80f106ae07d41018f391ffe531c08985292745044e0238e31040235f401e80f10056401400090ef0b86401c2ca811286af002c7be802b200a08046be8e7503263b840f38487040235f473a81931dc2011c0c7820f14ba53ba100c02b200a002c7be818f0002150441393bb00df01bc2f98c8306aa06863f38a7880df099413391d5287617ca023c02b200a002c7be8047016a01bc87b8d7c80df00ac802856f200615cc0058f7d008e07dc79c82011cea047c0f0818f03263b840f3870b094e259426890071ffa3fd42c5860306da03ec3f9404780163df40c7800104ca16d46be8061005640147ff800b1efa063c1098229045e08b41158f39200e3ff4770808d032639d49628ff50ade03ec1b6900309d2162c412892480570684015900100ce011c0058f7d031e00041328267042608a4117822d096a3ce48038ffd011a01bc43092a30666143c7fa406f805640040058f7d0002063c0d0826504563b8411790070bc608a479c808d045a3ff4109910304ce27242c18067008e16ac6be891b01fa064c73a918506ae198c7fa8ea106da402c8d38747234a01ba0d0c04700163df40c782011cea1ba46be81931dc208ac0d0818a894f08ac253470b80163df40c7822b0442401c253d16b026a129c31546e9808e16d60c7858d80d25112015c047031e00ac29e94448057011c2d5800b1efa00ac73a82ed21f648ec8c2402b9afa3ffc0058f7d031e064c770822b00560bb629d9008814b35ec189402b9df63ce487d92852006168c80386030055011e7ff8e3101ee063c00080a50a5214ac29890011afa40241808087060e3f0c0118ff50676011c3fe881f201622241b795cc814b38c42d580a505da1c7c6be804900163df413b8da0821722f408542ed814a35f47fa8e31149e206c46888dd122e011c9ee8333066e3f0c8058ff304fe3b241c4833120061b64aff40a59c62029401180551f860bb4804446983623b82176c0490a8a0c1c7fa80471036208445d88e127ba402c3fe88ef200102960c780a484ef161c2c2900b2722401a005c00b1dc2063c0c882771ce9002e005818f1df5002e0058d7d031e0bb4205c40b026a1772205c0691cea000479c81e3277651147e18e3120120c1c7fa918329a23ff2176c18f04ef002c6be8053014b00040348086801708fc0c78071032e33ec73a81290016401c05282770312061c77d853701d23ce477385251ffe400c29a86031dca401213bc0711ffe503c800804301f20794406807683cb22e4477411385da400a087c4e72446144a085c8151f290296038823f032e39d467d818f07ba3942041c0831ff9028e2fa882e810711a47f94001a9aa0002034c5452011002e7be870b1af9000680380012002002c71880691efa043404140698116019c08590050b0a163407780690146042c8028585022635f40878ff506da0da47fe8ff311ce236c4678819014a400c27589251141029607780d70dda011c7e192ff066611b40f280a48227042c80285850b1a03bc2058071047e163406a88308147402c0518ff5021e35f40898f7d00ce1634085900501aa09dc37485b511ba20c640788308dd3028c7fa81131efa043c6be810b200a16142c680ef0e2e102c2c680d5234a203c8af90c11dc2063c37442779efa022c08590050b0a) (ReplayFast.packedGroup 6 0x39d42948fff009a13a4090401580f6086c0379003005639d40058fff009a005401e85290a8214d46be900101f201d44078a0a807b00ac73a8fff009a01ec03790030016020c79c811f03c6180c01e81468107005403790031ffe13a40158e75009a01ec2c5821b0122000404185c30b2e4004033809d234e477441c88bb103213fc68e940f1c6225b428785b4813b03e407f881c810700ac73a800b010608c4770811d122238c404e80f901fe35f47fa8769077207fc430409d805639d408e801500de400c03d858b0436024400588c30bc60272041c0830056028e92f85dc810701ec11f806f0056020c99c85dd0f225724476901112da1f443b087e51a121bc409f884e810700540158e751ffe0134037900300f6162c10d8091001635f407c91ea807b345c33a4015802a35f40518541000200f4800927b06ce165c01880ed01063ce41198ffd06da0dec7fa8de52015020e00a8d7d00f6028c2a08001007a400493d8023010e06bc77080bf00de400c7ff84e9005639d400581e32b6e234c492403d80f600ac28785e309f2044a00ac03d00e20054a0790090b2e1494345868f201624ec1bd8375010500560158fff00f6005404ed00126c649ea00ac00b005639d402680bf00ea202c1b3806f2006162c96e80150ce23b840638ff5013a1d944b5409da0161c5c804809d18c9028e05f802b1cea3ffc026806f2006002c0518ee1023635f40bc81cb2002503c33141cb86ce00042cb927b0a4a00c495790091ffa1a2c1bd900a82f300ac73a8fff009a01bc801807b0b16002c2948075101622fc94485352001046e0518ee10fe6031e000836d06d20dbc7fe8ff32016025c92940a3818e0d9c03790031ffe13a40158e75009a01ec2c5821b0122002c08e83bb0fee20dc46780a31afa144471881791fea0da408d8ff3013a0c341a588cd10c105e6137806f20060be47e182731fe60d241588330823700041b7900b0b3615042e140a3a1fe20442b9409d8ede1d74100407ba00e01ec800809d0146217c80240a3813a401c051806f200601ec80084eb0b12019c048802b1cea00042cc85c3281e0794804876f0eba3fd480580ff06de477446788190aa2347436c940d1c6201443b3834f003202ea04ec09d200d03060158e7503d618b204ec0a300de400c03d900109d6162408d85150396030407c80ff1fea379404e40c183961664037900300f640042c484eb1ffe030442b8837101a00ac73a804d00ce0244005800100ea35f40f291dd06ce080c770811d02f2085404980ed05ae08d47fe8f39092246ea10ac0010396166403780a31d52170a101c239035e50aa0e5c06f200601ec800858909d63ffc06088db101a046c28a8067047e02440059005089a04046898d7d039647740f2c215042e1dda0e5c74b0ce20d9c38b93552015046e037900300f64004275858911820306467806f200606042a740a3807a3ffc03790030016401480485451afa552440588b3030220ba03dc02b1cea002c7ff807b200a030429e8d7d2a92202c42288b30146493479c40f3a99e18aa060c5a3014b147c279802b0bb901ee2d185352c3501be0158e7500de3df403d8e3103d618b4b0b807b1c6201bc7be802b1cea07ac3168fff009a002c07980c11af901ee2b7900500de3df40e590070b0a046c8008101014a43ec2d7853d00f635f20e5c11b200201bc7be802b1cea43ec0f285290a7a3ce46be81810395079611a8202823701bc7be856f200a00ac73a800b043a3ce4046821503c6088413b811b03ca0264000836701da08ec7fe837b06e60db48058ff50dda0d24229833084ef00ac037821d24d908862c18067020245da10ec507023715bc8028fff0a56160c0378f7d020200ac73a800b200e046c10d824f0b5e078c46e807b1e7246946be850f127107962b790051ffe14ac2c1806f1efa04040158e750016167c2ac90070236086c12785af03c2078c46c8f39002a3dac770411b9ffe002c42c880f2a9235f408d82c52001046e42a80a500163ffc42c880f2a9235f48d2900700de3df401589390a1e13e400a811388163b82052cfff0a5214ac87d900080df01bc718856f1ffe02640058001200a044c6be806101fa5524405884502360794800859d09e2029407685651c7e084c11690071e723ff42c291db06f60dccb09900a83d317d42b540a58002002c04c900502260794800859d1dce43ec29d81e91dc23ffc6be9549101e039c8028d7d01fa018400080a51ffa088c1898277242a56ec7f941e9835a08ac0c58381246907960058fff022635f4aa4881511c2202c45f880f01fa01841c281e51dc204c41158f39011a07a41108437200d07a62c18fff013200048d3836701da1684805871709a507962c1811b00163ffc0898d7d2a92202c41a880f01fa01840008359200e141c2b28f3906ce023410e91a6823700ac73a811b023a11a2089c1bf00de163471840c1a81e0792037c02b1cea00040608f3903d218b402a806f0a5243eca07406f800200ac73a80c11e7207a431680551afa3ffc026859080ab43dc0df854100aa01ba060c08b005639d400581311dc204740609007044a044c4c383672c2e400462b85e3118603c407a881d9afa1fce7fa83072011044e0988ee10182401c112802b1cea0474031808b1ffe01340058001200a03dc38f85852002))) (q (ReplayFast.packedGroup 6 0x1c14a328121026201340ef80cd0ab23b4430481ad0d761f5c0f28281036207fea24868483cb1e3ca4f41ad83be033404181210e0a5194098804d1da215640d687d70362527a0f1d4e527a906b613f8144819b077c0d685b90199077e38294651cc104c6098940323622702098c7050242020c15186c7028a174436395af01060ad49fe87052a66474c4e081dd0c2e11e42ac823b244a30c421e4083a5b604c40a9808283ab414c8ce41538e0a15840a98a47105a1bd419a81db0e6a1fbca9f9334835b1c142ba408381061c140d685748397160460841ad810616e438294651cc203362e880f2810704c43829465013215642ae82890c1a1f5c0d880cd00420f8ca338a51010608ec91281ac83630a2404c87050f1e11e411d92250362020c0d6d4fd0ef10336382813128ca0a24306931d0fae4d142ae8559013204840d681b10476033423c83cb0f26072c35d81d521424f6499c41d58b7649ec6f286a283971c1435d855d0a92543c6b187750ade3c94387827b057e01ac0e5891516b635745ab41cb878e226c1f582aa83631aec382843d244a55120d6d1cf0e0a519414486090aba156404c8549268a4c743cb83cb07ba06b48f281b1285e1c1430e94fd14a617743ba813d0722072c1f5888b21ae07540ef8c3d15de223c60041df8f464f343ef8887180507566048c4515ee2eac54441cb97622edc9e68bae8363156438291e50b76157404c87ec835b1b4436987ec82631c1409885610aba072c0d681b10c124a3423186bb03aa1e5c9ed865883ab048409885610ab21c140e581ad03621824946845f03aa1b4436986bb0ab2158438292310ef21cfca7e87b50472217421741d58da21aec39f8097228e489418293db04720d020e5c4670fad06b6090851b02621584382855d036218240a28033004215642a481ad0efa1dcc8f2870f03960fcc92595b51d11072e1c8828d0516048439f83170c66048430e945d047608e423e847b2a6e3c9409f87990f5e072c3ed895519a2244c37141cb96e62f4c76b8cec835b048428d81310ac21c142ae81b10c120514195873f0ab2025c2dd953f27b606b43d78ed50eca17cca8d9338835b0514146828b0066008439f8097246206b43ba41b1a8ca0a220d6d45d0c124a3c23e8797267205a42f7885d156a1ed20a2c331228e371a098c7050fae119c9664121828a4fac0988121035a02e405b81790c1603ca0d6c70521ce04820bcc47f0c2e1e546fd9216828b11fc38287d7077205142ae80990e0a3acc23f83652bda02dc1928038828b04842ae85590c1a026423f8033003e0f9468f945d08ee4df419080b115450486a0181212362500c30885d7026202dc15d413188fe5774382857915361044a9f41219316004c144411f8e261c34245411b844e127a089c7130741031e11689c929163b4a060c013170102fe3c5939c814f4e740a7866a814b183c869409d80122ec203dc7b70fd629e203cc5d103aa2c0498d887e80eb015c09581fb02d101be2478b0680ab1e741ff867a809b00dc01182bc808f2b3438a8ac8807f08b4a45403d84fa0e341ed402ba9de41c4a628612803704048764015a4c23e52005c00b05da006a005c01b014a3ffc0008d7d003601bc801800b0b2e0d5c80240018002006c00a8f7d00de14f40df94450aed000600a8f7d0056000402a401b802a3df400d822b036206b4098813507e6011a00dd001002a3df40008ee1007a006c2f19007037e48dc0f0858d002a3df401580011c620154316401b807a00ac73a8ee1023a01bc801900109d6162403380151efa02440268723007e20dc467881921e215442fa86d90036401c3018f3900ea07840fb8e31008a028407a80a70fe23fd4199826f0632451c7f94075802a3df411485292bd2077a00dd00100de400c27585891dc2013428c803f106e233c2a886410db243c42fa883d10ca206433880151efa0004117807500363fcc03d807901063ff404e8f3903be007c01a847b0c89027625a870f00de400c30292550f56102490c40838b4e524203dc1e1010601ec79c408383c200547be802b1cea02540fb93911c623fd4022919a80f7002c6b74075a00201bc80184eb0b123b840268519007e20dc467855121e220f4432803d20165034390871d20120c047e180750bfe3ce203cc0151efa08bc000826880eb019c0379003012200ac73a811d09d6012c3f880151efa08bc000846d1ffa088c03a8269005639d4025916d103200547be800b03c207dc0a28e310526029a03ac4b5094100fe037900320023b842758589007a00ac73a811d00ce024400583591dde552c8038f391ffa40241808fc3009600fc2a888d10fea09cc39e403f80020254879806f007d01360158e75023a01bc80184eb0b12002c00088c1118a233c87f855106b23bbcaa590071e723ff404a90f3007f11b4a06403d805639d46be803f1dc2047403790032002162400a8f7d00163ffca07870b200e00f480290eb0bea43c4468880f00f100f600a8f7d045e01bc80185890016552407e880b102a4b7445988e12bfe20bc68987110bea471c80540159ffe00f400a80c11c6201ec802810100de400c2c5821b0122002c1ab8d7d288a01342959009200206bc1838ee11fea018c2d985172015013608085af11be216c253824e807b01ec00a9005020201bc801858b0056) (q (ReplayFast.packedGroup 6 0x2edc3d187150bb23fb45bd848f0f62112405586d4846308a45c582b1176609945d78079176a2c441188bb70f461c542f382bd280a123c5bd892b07ba112c48582bf0cfe2e6a118c22917160ac45d98265175e092c5888bb70f461c542f385d9280a13dc2478b7b124e1cdc86b8e7b23563bda114c9b1055608a41628694845301e45da82c10d962e541328baf173614345d682b1176608a45db82311bbe16ac88c91aa858b01e42f78bb485832dec1328baf172a01e45da8b9b0a1a0a0614082c0856301e45da86d105610b062f78a54856309945d782b1172a01e45da8229282a1bec3f28b9b1916143485b931723550ac603c8bb50fca08a437d826524d20ac41e184590efa15041c542b180f22ed42f8926916f62edc11486fb0fca2e2c9a28079176a1cdc25e870f0d9d09961148079176a0ac413287af0fca3be437d86b7240509961328b8b176e0ac4114864f00f22ed435f8a1916f6092ca3a884723550ac61328b8b176e08a403c8bb516221c3c3988bb304965014493893121ae22c47e68b7b0d2e12e2155c0790bd62ed2132c0791ae62ed2114c22917662ec403c8bb505622dec1328d731716092c3f08bb684cb0ac45bd82ab175a08a45d98b11176201e45da8baf0e221eac5db840f0032438c2f585d1172a2ca415e8b8b07421f9c22c9429091e0cfc5cd83c504ca0c1c28692770a62374215ec4950bcd0ac603c8bb50bd601e45da82ab0bde11244d8805c855701e45da82ab05622dec15dc44917a10ac65db8bb104522ecc03c8bb5055635cc12587e117150aae5d78079176a1b2c1148bb30556112422c8b7b1716092c2ec8bb685572ebc1148bb317621c442d8428b8bd62e52132cb9b176e2ebc3888b950a1a1a0485d861d183646aa114c019051507de3dd893f128a21e4401819da18e0efca02407983ee2ebc3ce8bb700f22ecc11487bb1c7209fc49f89450496244c401819d1f5e2eb42d5861d136219ac9c182b505464a9486781512646557c5d189d10bf20ef2114c229175a01e40fb90e318160992114c1f7175e2edc03c8bb30e2a09fc114824a80f301e4145419d80fa017a03ccbb703ee2ebc3ce89b10f7624f4894819d172a006403c8ba327ea2e6a0cecbb7175e1e743dd893f122613b40ce8549077906765cd86d3175e1e743dd893d21ae2edc4d88079058216ec5d1862b23563f9c0ce9090852705245d641f7a9722eb40a481f705260aa6a5c8bad10460a2e04190e283ef2c44a5c8bad0f6e27e45d981f71716092c5db879b1d764bd4387848f143247d4360828a85272ecc5d8948f049652545db426597622edc3cd801921c61c240418bb305b252e45d74229962218e43ce87b7176607dc9999201176107de0f28bb483df12d43a58bb703de2ed43f58ebb2612092a0f7cb9b176e1e9487184b50e9617ac5ca81ef03ee1b7c2a493150c3a53543ed90ef12aa256445b8803175a0aa43a8870d049507de3d28915121a242c4ac863d0fba1a5c5d741ef8c7619045d68877175d06de0db829907360d140f781f107dd07be44688ab03de13ba0dbc29910f621f41e388af25620fba042c3b508ae121408387b70e1a48f404281b708da12a40fb90c9061a51ec12286d683ef017c0c68abd22fd06de3868c71016e0ed4242923d064a041c04284570eb613640fb938d062a0c2c1648691219e06dc3cb936323a507de22b8485076a1edc97784d90e1a31c408380850525041e1da844523f2523c9e384a508820cfc26c8c71020e07dc11482650bda0a4e05b82450dae4e3418a417982f202c42ac94e4851b04f4682428b888e17ca140c18f02ea0b4484082e7239a254a13fc7151d7509f65e1875084f73eec7d9852d1ad5072e0e58b2684ef1c248b0401b803617b42f58a8684af37c40fec0830db5006e2f68a6f21aa24fc00d8a8503fa08e453f828f09da158413b8a4914ee095a13bca7501723d0211cc649267d07f62f6801b150a07f453f86b315024cfc3c587930c6e29bc3cf87b9127a435c4a2890715062a2438e8de3275a08e444f86790bbe296c2038f8084731c746f193ad113e0afc990848f0e7210e20fec5ed00362a140fe8a811046291404194b483fb17b45418a6f0f3e1ee449f891300362a14a5892051511006e2f68a890bda006c5418a6f21aa24f486b879f12e625bc2948cc920c652549ad858506da040c260401b8bda437c53f823915122a0453790d5127a435c3cf8529003609dc3ed401b94de43544a488b1128a200c38d87190e1e25cc4b781e504ea299452484ef219607f400d423984722a2213bc61d262e4c82137c5ab0a8214fca358d0a84af004c52a4239963e550c71c42338ba2184c99c9449203908c638a8a63044f23dc3a742218e622b9210ec1a304ce1cdc10acfbb0f9a3e7a101d41f0ba24ce403a932e84031b840ffc31726e50796004805e83bf11fcab441b1a0a6539409f403da2ae00f20d6ce2b1c4e178c70041538c822f8c33c41218f463fb2066c0dd01be1d22041c01302a60f7404193eb0ba2496499c87d302421c1473080cd0042015ca61860d0af5054e009808326721fa43f280cd00ae05740299449214211743b58256819b4fac2e892590242146c38280cd059d04c601994f6819b020c3e9828927d615842ac855d1da2492c8e984728107020c09080cd02a64bc40ff40cd8106) (ReplayFast.packedGroup 6 0x73c08c437180520064190832f01121bbc62a9432864306d422483dd09020244047902d206a40bc51289fb0c3e27ba0dac029003202241c341398e2a1c4451e41099ed23cfc33b8f5e80b719dc70c4043811203b4202808d011e40f47a192eb020a042420f841d1a9100a6ab5949b008646840144043891a4d5c1d380d50bd60da2014c0b92ad612349ab949b074e0234045808f0052384c70e90bd041e0ca419085fd221a10d470f8e19075a010c25991751c2e37fc3ec85e313ed010e046808b286638547c981b523cd00a653c80b90116023c014846d0f9638da014c0292ad6194c1d3805b01ae03ac4ce804306c6506467e8383290a10d202dc0b92ad652ec04483d3091a4d5ca4d8a79074e16548c8892f14460dc4943941923da016c23791891f2604e43bd94330f5e1f043e18ed2874308344b3822f15790e361c68a1f13f60e84243861913110e864fd935d0c320e9c4c4438d943e0e342f78972871b063c009844508f61f9c048808f023e28944e387390fae27bc0ba838d13121bfc9f98a1711221c14486932b14350e36046808b03ae536c2b88dfe82c30f5c0b0438b933a54fa1c3c5d1188e10b498d91d2870b53c40964381ab4e17721bac01d1e550dce04b809901ba037c945435987560d621b4c0b906d10dc608b870d18d90da663694ba86cf0bb41338fa50696066c82b4359a3be0d921abc03923a653021a9c0990ec50d2e57a8a86868b414c239434181ae478a19fc06521c10cd60ba8a6a8657148c2928037193d02ce059851e863b004c5d943199a5e2aac89e893f111a004c8d586c9233e1c24128813d07de0a44122866d1be20fe2096c013049503f60198151025a0dc2072ca4901ca2cba078c0f101fa03dc68040f19ad203c47144309835a172c19b8f8b1f1a178c76042fba7da2ec2179ceaf198d074e0e986bd10fe1bfc32291e90de50bb6009845c85cb020c6f8825103fa0fe4a1882ce85b3112400985eb00b909961328e4085af0a449c142d18522041a166cd650a350756acb81d485932f345ec42c580120fd2160c70d13b10aae32b8756854303741c34293ab420fc2145c14f0c9909e660b82a0800f1cec0034171812e1a9a090d5350ad901de37d8ad680874d0caef404180121a6200bc7a1092a2002000cc5f17ca0a4c1f387090556192c00086c71fc24b6c9a581fd22e2005c1a9857a802f0c7438482cd2699000662f8be505260aac3238709051631942b1840f02e219bc090800105ea0bcc6db907b1fba03ec0278077101a22e428084e709d2420c9a890888003317c323801700820c240008fdd13564ec47278093288a014447440419af2372c6c689ab009e218c45c850109ce13a46e893511ba9005e07d8017202e3f1c0278077101a22e428084e709d2407c9a89020802f0dac0208fe50086005c1d2404180824b444d5412198be191c31b82790882111c182830920aa3f446d3804f0ea224a449589311226250448588b1157e27ac63c8c2518e6332c0908a6d0dbe365424c8497223a564a13cc78b208e0bbc0e38771091e048455f889f12923a9c613412198f230940908cca82e3191c149840f0ac60a2c157866502e2425417b906482e3103c2b18c65212a110417e82e505822afc8558ddd204a24fc02183a506d62234405827902e10b06612839b16790aae62f8709216219b433386b505f60bfc17483010ac6103c0058db7208e41ec02183a506d6005e405880d22f622e416380170a010a4e14582928553433ca3c42938dfa55c41bf85f285171b2c84d86cb264e0f7490587d32a1a1b2c3e8947d07ce0abc15a80192222433c813424b823e08765da806f02b62ecc03c9171175a4f1c02f411f823e01ba0adc21d02b62ec40378bb50462017c5d686492ada01e2118c15b176201bcaab8078843b056c5d88079118e01ba0adc06f00f2056c8188bb482b708745d6807900de1214386815b176d087603c818d175e087403780791bde33fc18b914f17690876037807904622eb410e8bb5031a37bc20a8bae843b01e410e823180de017c5da811f8fce08c2052d4e515a501be0378baf00f20a2c5c58bb7014a2dec24a87a700f21c341408bb3023e059c5d8411f80f226c408f898b21c5047e0378baf05022ecc0528b7b176e2e2c03c83292a3a50643878391125a3f32052cbb7014a2ec41408bb30e2601e45c5806f175e063408f8bac814b2edc1258293176a01bc5d7864f050201e44d8832907ba50cc99684291c0e003c052429380de2ebc03c8b6f113d0a2e0c68bac85030a045da806f05522eba140c7e504634c2403c41ef8fca1322037c67117162edc0f78bb5210e24f486b806f16f63f343878079027e4654149406f80f219c40f78bb5210e2524458893f12262edc5c5806f1762092c44f870f00f20f748ca8bad12864cca037c6410e3a1b84037889e83df2edc1188bb3171607bc5bd9393051601e4132821d9e1e2eb20f7c671171601e40f78bad0bd62e543298b9b0a1a08720f7c5eb04622ecc5db8715171601e45ca82651c82092c5d8811f823e07ba132c6390e2a25544ab895911fe242c40194ab1b2a14ac3a74231a4d208c2125cb4700f108c62f586d1172a2e6c2868b7b0ce20a02114c47f109108762f7821c81571eac38a82bc80f30ac45d98265175e01e45da82291716092c1188b95058a))))) (q (q (q (ReplayFast.packedGroup 6 0x363a155c00311850a9600187f0819f000c06742818006477212ac00311f5094e00191a68467000c41541f38006253a0f3c00323710716001915c837f000c2e741b5800625320a0c47f028106ae83c8255210104661a5811581ca0e1482b4109a9721b1c8b8828b014e1b142f940c3837a1c9205dc61f17d9027614c93f72465024653a82471865023e5d48b5529e232c2046c39b18fa038a045caf909264e0a044ce0f1dea18fc19b8edd05ee3bfa042c5f301024a9202dc01300d901666c58dcf0cee3772014c47b2985009e4e492e680231c24337939d2136029cad7823307f10036a169534800700a4a4380590006009c25a801300dd000e446800305220fbc09e93632466022408c809d127a435c2ee93390baa0044aaf800c802317742ea87910f1a4d8c04286ff268a00447f08027096a10c40144011810a010c008828080871bfc2ad81c50de1004624080850052022400888f50c421c3c24795c31449004624080850dfe009c25a808929b2090408a81e729ca54ba001c0850dfe027401384b5000607340088561001a12049a28163016a090420181bf04d9003643c808b011e0032008c0850dfe21e4045808f04a626cc02b9339001b003469989990c322602006c9ff0c322632001c089111a046404286ff000600dc01a85d30a0a157c32a84fb137215d434d85351829000e044888d023202744a28907010a06d4021832f254a0224042811900860cbc01c90cf079a0034061808d012204f40a8812b02520fbc997805b230a098c05d886127b2456406c80031e663ae46a88f4f032a06aa001c129025602140088003011a1bb4377938324220a043d986351dce284c1558109054a07cc7b38ebd1ec2355c2f184c6854b1e043c282a50cf90aae013808d084a10ac7968f51096e3d22152c00d011a04247588f3b1a8e3cf479481950e3d07ce33b8d4f1e623adc4908f4c80b70224042832f007204ac8938027096a00a43db808d0116386c70a86ed0dde0bb470f95052422284c2128ee700b63842021c3cd0f0a021404482a50556010c81e812b10fe00e49c181f305010aae0428089011a02440478f45255204ac43f4043810a02242ad81cd050207cc01c8151025602ec8ac847901ae010a140c28100510a961e68785005202241fb92a503e60a060a489ca83e700a404280890066290432b82df11ea0afc509870f00a906d649e90d7111a021404483eb027a0fdc1cb87910baa433c47a870f0556009c014814913963f3451941198f2a0f2ca40409d804e2524458888d010a022419486bd0c46021423f802706520a441f783e9027a0f2c99693011a22123c25d823f26de028a042c0850052285c78d92fc810b285c0148f1b0052009c25a813f010a284c04e81192626390c519409d8052009c25a813f010a284c3d9808d012202745178a3f0c8e44f449f88eb07ba54445028d6713e902760148085142602743bf87bb127e23ac357808d012228cc04189ff1ace27c204ec091011e1b92042c091011e1904372402780b2275c49f8913004e0214a3d8029145e079451d4085802624fc44680852b1a02720bcd44303f902764dd8a8b139d02169e38a1a804f275c013802900be283404e893f02f21d2c0448013010a106c5d84085810a027449f8179127e22340f981b5139907ce3a58089083506d616b9232810b00a404e8013127e05e4242893d21ae1e4c3248647147a284c720848f08e6194c71282af010a01d41fb417992260244047932b14490276014805f127e244c048808f013a4cac5198913011e25e45098709179a11449f4888d10f206d40bc8994836b022c0478342813b00a402f893f111a21e4045808f013a273451589a500262ec489792990685027604e899e82f348cc4c9409d8052017c49f88790116023c1a18291039a2832013c029127e244c4eb817925fa009ca7880130139009e4eb893f11fe05e448992fd036a009c014800917620b444ad402781120234048808b0e8210ec1ea8669004e0a94148936d0cc2284c31b87b30f2e07cc7a98e4903f628520f9c7b32422399401c41b5805207944d24179927e05e40da8009142d041e1578106836b244c014808f229e4c4c7218a1282f300245158a33023300a4048808f1c1a44f202cc7bf005300a41c689d6805300a402c899e8053287c2f7811912e6004c1258029048e287c046808b028607cc42983c727e6286c93489c6823300a4045808f261621f4457941312e5016602c80290c3227ea014c029131101665128059023104e60098280823317440da8119143e11fc984838d011202340458033003e00d41f281dd1a3e51749ac81790f96385208cc1b5143e4c2423f870d26ae0e340448091011e0e0c50d811906ae2294306846d24e234f481c83210272284a1c1c55d2bb227920dac47f143e4d5c8d886110aba286c04481b50f321e8c50983218232474c3af41b58c22285c2ae8a1f08fe4d5c048808f1cce123c4528119816e1c342f594492afe31d202cc089131500a650f838d0052004c0da89d70bde27ec4e38a25092a047c4f78973079a516a014c02900320c8419783dd0f62022402c9389006a26e202cc119005200640448059039a0dc62f782d882330464190899d0052006424080910116084410784491c921b9c4c394d8823306d41b88449011a02440458f531c92) (ReplayFast.packedGroup 6 0x56c4d6861d1a62270a0adc3bf0bde0cd462d41138002318203cc23f033d0006634800100f2004c089815b18c9000603c8b37000201e40898235009e194c0fc8c5e846b013c1df8c65245e30841df849522f20d34113c5ef14d507e624683cd26920a442278368800301e402783bf245e044c63280011841044e02783bf0fca27a49a78481010629f2000c7150002044c032817b0932125c0fc934926da0f3c47e88ff058e435c49491691dee1d3c15f875083f307e424b849900ca18e438a87a305360a544b4886310d646fc4648253073e1d44494892b124e23fc48590d72956365477b84e725120a942ef83d1108507e631c87150f4607e46ef86790b0a089a0fcc5830b1e524a0bdc6390e2a4f248bc86dd1be6255c4ac80ff04fe242c4358d9511c2553a089c6390e2a1e8c60e867b092e241c485895912563bdc3a787510b0a0e7c2d788d913c605ea03cc0790226319438a83db046a013c1df922f07b6044c632807917aa0f741df87b10002112414c81f8846b2d34000411380f20efc9348be480f308d40898c5f0026013c1df94d700f108d60898c5f0c72027400980ab18ca0ccc15841138f460efc01e8c650e2a0af461083bf0d96013c9f0878b0ccd01e69178b86809f004c027870d00f1013e089870d046a2cfc0278c270fa20bbc63281b714f22b7a177c7d526ae0efa11ac70d009e1f541778b2b05321bfc3828c2318ca1c4ca0393ed07961e04480823485df0efc3ea82ef26ae3192177c70d166e2d340db870d0e261bfc00c8adc837f112402e404f8e1a013c1df84510faa06fc4bf8bb0837f1f541eb83bf1ae6013c3848c5f12fe2fa459d94d718d5044e3848c5e809f013ca3d8c64809f013c3a586d907ae11440898c5f17322fac1e694070e1a2cfa089c3bf08b235cc3658ac6809f1d2c36c83bf0e26013c62f8d7308b21b2c2d8404f87ae013c22884b5077e35cc5f38b970f4e0f34a03811318962ce2027c63b0e261d2c36c83d708a212d43ea87d1077e19c43d1840f07d6123c22c8e770fc616c427084db158223fc4898391060e0bbca13941b29d61d446db800b009e09cc495892700c2101c485884321ae36540df87db0bbe465a1f5c7a302250f5e22283bf87ae0efc202800107b7004c5ca43bf877e0f5c62f8c67027e11445f287a10f7624fc44683db1fc23194956815a87b72e54763825087af319c1df87bf128a200c49f83d718ca0f6c3868c6902ee318a1edc385166d0f5e6338385166e319c1df87bf127e318c48988ff1a56020c7b743bf98ce0efc1eb83db0fd6317c1c2922908fe2cda1edc1e518bd0f5e1df8c6707ae319c0098c5f172a256c1489531166d0e2e240847308e226fc0e7838a87af0e1462f43bf8cb6004c1df840500022e521dfcb77077d0f569c98342877f3194009864917ca0efc49f888d27060a44919815a877f51646334315a7060ad415194992abd08d648a89571335079e11285e303cd07be15a866c812f025c04c92a8828b0f8c93540cd97e62d2ca6b8c8e807b00f43f286c30e0603341de94d529fa43d2066c03d047608d406d87030d8651f40f787e5282a0514ad7934b14a102fe6e68f1f032a3ee201ec7030d8600f405f82f70cdd02fe36187e5017e1f3a01ec7e50d8600f4381877d104e1aaa01ec7030d861f943be803d0a6a56bca5992be807b033404c87030d861f9418a803d08b61c0c361947d002607bc9a590cf00221772066c7030fca0c549a586c30cce1dd40f780cd0cd60b3a18ace03183d00f63f28313007a0c521dec0db01be18ca1ddc4c513a90eb62dc85a88757020c81a8288873b09142f940cdaae203321c4c38923662f7a1cac245264e4c243e48df50be50d0e7e68d530b2612541e688b1112a201c25c84bb2466444c07f821b05a10afe0818585046509fe3d187150c72240c483936d135619ea02ac7150c7210143df80551c7209fc999889f128a26ac4838803237e36547d7858302060afa19ec4810c410c7e16d8e791df654da17fc7950796515a10cc2190b0e04042518865046507c6662838516c1046e4d08385141d0286384857c808b0a4419f887b1256067408d8317067a0d0c1ca839d05fe0024148833f12ae2a7c3dd893f111a0fa41f78785079e07c402280a085ff002415a82a305220cfc495874f0e1e41446a2835301360cfc4958a9f0f7624fc44683ef027a07c418f8faf05fe2b6218fcad505ff12045e440a180122a7c3dd8945120e026c37e84050b561d34050881b102e46fc163867b2b4a414462889db2b8605ec46a411b85220cfc43d892b033a0024a78840507da4a0438787510e9e0e541ce85ab05fe2a7c3dd893f111a0fa41f783cf02360d0c0f880450142206c8df82c7063d046e148833f10f624ac0ce83ed0e1e1d441ca811a863f192437e90df0cce00043fe830105d226d217fc6fd2ae2101401a84f11efe204c17f83010e4a000208dc0090db20a4419f8957080a2a7c3dd893f128a223448383e90f0a0f3c18f887110e646fc45191630cf60eacae1811b11a90eae1648c50867f0f1c866400380060cfa1d2c0030fed0e5e001917682df000c0b740cb8006032a0bdc00302f50e4e001854c871b000c8eb4387800618a21c1c00310d10cde00187f88643000c4f642df80063b6216bc00307250b46001945482db000c0b642bf8006)) (q (ReplayFast.packedGroup 6 0x200c02d8caf12b60a44317405b99521efc02080451956251440190190b5652ea022c00f0551005e17d8ba4801f32a40098017008a023c0228a070082003c0228017196205246544045995202340a4804100b632a4046816129e2011459689d3001d0116654808d02c253c4655913d127a435c4a4804101160a6c14a83d5008a2c744cb805516a60f74080889f091e027a080c64f0f660f743cb85c505b644f449f88ff0f36078438787190e36286435686c10a06000427e8101091e2544400839f02dd027e18f809e82df44f449e91290f361f64988821b07260e5c0b785e8808b32a4655913d128a200c022862f008105866548cab227a24f486b801300b62e240b0819d16f23d649c9870f03bd06766558161002626a4007804082c3016c0098b89195244f44a488b1128a200c3cd8041161e0e6c0dc92f50ea62e9c2478b7902030b6c1ee87b30902235a046ccab002e28046548041227a24f44a490d7011a003c0b0408d995244f44a488b1128a200c02d8c3500822d441cd918709de02340dc90cb0ea6123c24b84990fb21c3c38c8cad02022fdc8fa8a190c9e07cc24087b305b60f741828ffb0d5a517486c4045852232a400b805b008a022c4ad8c34811732a400b8041215a256c5008bf70f7e0cfc49f887b115a22341f483cb0902003c5a890c726f2461a022c2911952005c009805b174a2e244d49333174e193c37f80450f7e2514045829f055a0b04a82408b90062e941db8b0e808b32a40a48bf7215a2e9200bc01300b632a40208653002e30dc5c48b2d036e0a4402290ad17ad005e020808b1952005c3df893f111a004c5d486fd0c9207bcab88264802f06dc1488ca9002e0674655879b03ee32a40208653163a1efc49f888d07d21e141648b4116a6290c86f8000836f022c020419d8082194c0098b0f0f7e24fc4a28879100606dc0ce4017995632a40098017175242b414881cc802f32a400b8ca9092a3dcc020865300260e6c5878b530aae37e20efc275174d0586020848d17ee016c61a8cab02c24e4c1a18ba480b7077c02084871952016c50095910291016e0ef8ca900820b941da82b100be1294508805a85cb077c65482a903ca328215fd13d127a435c4a288030f364d6ca4a90192766127424d83208563077c65042a9803201020efc12d195201040ef86fd0c9207bcab88cab227a24fc446808b04cb0a4415182a883bf010434e8018836f0a440454179803216eca5d40ed89020f74a728471013e0cb40e780ec8283367c2af8314827316dcab3411f8fd6120412c8fb0812329e4020c01321c604e408f926915d22fd40bc8041012232ac0a087c52a86470a0bdc0ff038905e62f7813882830104abc4139995204e46558041027e0f7465280130f7e24fc49e90d7122623fc08f817919420e149f68b4f03be0a4423f8ca307560ee435d82db061a13b422381408273047c6548109194204e41c28b4f06520f7423f911b08ee4dd486985dc82f345c40bc870305ca09440ae82ce823f05ec08f80411866004c1258ae919561f142f78a74823f047c1ec417b82f6010408f8bee82f70104009811f02f62fe465c81b7176505ee020801302f62e2461c8bd7036f4ab404d417b99562fd465480410136005c5c2839b169d047e57480412af2047caf181b707ba32a45a787b105de578c1588ca1023e06dc5a789fd008232ac1ee8405091e12bc25882bf194a4cb453390d3003e00d454c8ca304ca05ea15fc70d18f61e940b342b1823e578c0db8b4f195232ac15f848f05620aec65142b180820ac48bc42bf87ba51447b587b1057d0bbea288f6b057f112421941b79956004c1258041195255e40db8ca10e12397c651871509ee0ac62f78090823f01043db80130fd6047c15882ef011e0afcabc8aab036e45fa177c0410f6e38ea158c013156e2baca7893091551047e02087b70fd613245a78cab0082196c3df8945100630cc65381b905dd010608f82b11cb21efc655893f127a244c86b832307ba11ec004804106363292191c2b1023e39643df8cab0646329c3868485128a00249b98ca5062e453c85282ee864727f408f82b11cb21efc49e90d719561d1424784ad0956570c387841685df328c1648ca0857f2c3c1c28ba4857b41dc6d9852d20fd0ac6222811f823e04e40098bf5255a438a09cc19b1941047e72c85ef18f61f9c009811f15d22fd453a83cd27e605d4445886d112e08fc49b848f08f6539a04dc4050336026c61d40e38cae00cc19783e3028a1064880409b8026026c49f90d0813704e4202819b177e026c09f888d24660a4425f409b880a066c09c8afd01361864655409b8f4210140cd813f02722bf45b280830dfe33ac1cd87bb0eaa038c49f85ab0e1e21e430c8cab0ac21bd42bc831701364c2a09cc405027e066c3d0813900261eec49e894921ae0d0c55d86190cba2e9209cc40503361e843dd8949116212547b98aed282e04e40f68e7c827304e466042a581fe086c0e2427f997a0e145ac427d8222166c91c41f983f21c743888cea846b336c2418cdc844f09f45d941f99542338a0adc32329f2481a089c70d017215742bd404f80261a52000c3bf0002318402781131cbe317a089c9e702260efc32d837082270efc0898d73184231a41df8be502b62b6c009811f0f8a089a0adcbe5077e1254009811f079a) (q (ReplayFast.packedGroup 6 0x4bc0069535014a0b8c6f886cd0d82151429f8aad12c615f48a9842127b247ba08ec10b002604141718115001a54d4027881302d22ab40408e6f00ae4b242be853f2af50416085800d014a4ce4a9a8015009e094408a85eb0fd61f5c23f8104822b0294276801304ae042e0528179014a0034a9a804f0bd60064078c7eb260d0296006953501e216f42db85ed014a005407885b70b7a437c00695350026080c076810481e30034a9a810b0aea156c078410b801a54d42be85750ab6042c05880a48217446486f8015020b45fc080c385155501463ca930f1ff1005600a800d2a6a014409c80f187fa03b2028c015002617b41018050818714d4aba408d9f3a14a42be8e230a8214d40248d5f1f3e01e608588ee80a317ac72c4015801a54d42f58013002a4c1c2f6869500a202e4038c28f0fd50146009800d2a6a00542f686950bd64c1c6f880510fd500562f685eb002a006472c405183fa13b200ac5eb00260034a9a8695010600641a58bb50bd64ce409e85d116be33542f58051002a22ac2778c42802b17ac44683ef0e56330a006c0130bd61c2438686ff0e0a003400a85ed1986092c00993eb0d2a174400c811919aa2d7c028c29927a2310a00ac00d0bd61f4453c8e58801b023438487050f7e251440180c30f660b6c0068079070a00542ee87910d4a330494f8c3a802b1f4403c83850e12005453c917e802b04f400680c305b646d43d987bf128e201437f808d0e1a1c143848013080a14a49f585ed0ba2527c080801b1f4e014418780711526451c6ce811527b2067c7c78f87002a38b203cc70d0fa203c42f68079267103c653c8aaa80f304f408087090e1a023438280c30f7e003416d91b50f6619c44a38805080a14a400d85db00b63e9c028830f056e2a4c6ce8085027601c408a8b5d27b2067c7c3826f01e20b2a038c4031ce25412028c7bf128e201437f870500e201e4028410181860b6c3d9808d0e1a1c2400983df11022e742ee8311061a29c429b400d81860b6c3848013088217b40368881003a00b406d85dd001a05a2061c1010dfe1c343e887050e121f541c280c3024211040a0408d8e1a1bfc3e887050e121f54360808d020a110408e83850242050666d8ce319ce07e450e4121870a1efc49f891304fe19040fc8200823b015413f8441096a004c5ae8711143a046c47c8b6482371efc4a28803229e16949538273020621ba02acb6716d62d8c02a8b6c820b0234382870d0dfe1b0438480c302031c24386870504fe2d5c5ae805503e1030e1c28c3b070a1efc4a28803018609fc9698cc081870e1465f408d8d821bfc2f580131996030c0808c4319a21c140468cd482031c3422085ed0589030e38685eb16bd023638492d31252330c53b824a801b17ac04a80930132034406f93eb029e0034147857725b226cc13585350a7e11040469585235e1baa046c01308821a5408d8526801b024c0064085a5c21d0a028c051010a31dc38687d10e12110403887bf128e20142a281c30036023409e819f14f20452046c7b726720844315811906323efa042c0510f6e110492487d10e1a29e443040518f6e110403887bf128e20144a28803127e1f543e99535011a31dc02885450386006c33782f1018602142ee9453069e50e2061c7d5027a081c0cf84cf1dbe2bc40bb9056811b035c06a81050241012e025808d0186012c046804506020a2a061c045017b51149dd81110141029e2cb80b28097012c6c9408f827e0abc014404b808a1c240a7837f008a023c128809f0e12012c05380ab95a2165c8db40a7800201140478251037a027c02591d529fa0af4046814d029e1c2405389e52abd029e00786192485027e00088b721f6030a047c045014e012c04786b50123053c33580430e120502047cb2100890236022808b8f6e0e72025c0450d8e51ec84d813e808b0524022804b1875016ea2389de809733145ff80450026125403783cd00b6405473e93e7127a25240c890d7112e39f4856804b079a1e8476188b1202a3d6424a895127c60d0c3a991130b260dbc10d8673058603fc12983871a4501160228d9280b744f46094045802e0114af0805a808b017c8bf818f008a005c02f84b503c2121c12e815904164e0422b851b233e18ac02d8f091f4642b473e804b023a051c8b688570179016e02f8bfe808b0ed402f8333002e12d45ff8cc5141251ec66082bf215a56ac65f401788a2092a007c017001e30ca020c7250001003e00787e70121005e00b812c804b1c340e491fd2606056c3a34017802e17bc0074017804a01145fa8025002e32ac020800f1942328c01e80ab194d01066558017004a003c650803d0d62329c1cd87e109ae1a846524025802e0a646558025194e135c5fa800f13fa196c16c4025801e220c0204017969e29d425a804118f6005c5fa8025079a24dc44c889b111a22b49fd4017801e12d40208b4f091a49e416c8017169d0116022800f0bde280416c800e808b01140538040808b1b2c007c041001e3f846508ca90292011402d8ca9070a2d3a02dc041001e3f8465040458082003c24680132a520f741d5949a802f194c020400f80820114329805b008a32a400787bf127e244c47f804100262ec400b82b31749016e02080451952003c3df893f122623fc02d8cb51a5632c202dcca90082011400787bf128a) (ReplayFast.packedGroup 6 0x256c148865f0e1a4c1c1ee847f2b1e01e400680010cb61edc046808f0af602dc04d8325219e4a9441385f3029a06f40ab91cd03561d9c36b409b87ba4dcca318d112a7e1faa047c70d0a9215bc90492f2811b011423f870d0aea15f42a480b701624bcc02f831706be441c68880a2811306bc200407baa6a4a9203cc0550572052402280792b1e11fc1ee898b01c61a7c5618a9480f32f0402240778ab61ccc1d6405f8e1a520c452855903610156009806f00260524a3d823117650116022805f278e011402f948f00aa011402f87bf127e01e403b8b7112261ffc0ff94ea80f301dc022805503ca2daa02ac07900f6011403b805f0f7e24fc47f84b50cb619c49b6811b00a90206308800e80f701dc022805f291e2d6203cc1e5008901de022805f0f7e24fc53b807700f2004c0048bb10e261c44a478bc680f31efc49f8a77063901de3df893f14ee0c74022801300be1efc4a288030ea21d3c081893f14ee244c47f84b500122ec49ff82fa80a3259c0074045801a364c022819b00a20e1403b81010ba2413451b8083283e4ce402b829c80ef4fac5554071801e51cc5b04051808a040400680450336196c3db93eb010628dc22386d7070a066c32d840f00aa3abc84a4045890205649f8814900320b341ee862b047a01ec37d9363071612bca9f94d9271205c4019865712e201dc2ad80af140500ee006804a806f0034022402b805600dc006847f0e1a1f5cac787eb26e60c5c01d800f0be6110c51b8483081e221201dccc318fe331482490d4806f0034009958f160900ae66082af072900a600685f2804f1a1c34887968037142416840158a36003a006c5eb001900463d68d3e801b004400a800d02ca006a006c3a707fa54d4240800d0bba4d8c3c885d5004e4a9401480b9003204e419e814511ea414c8f44029aa6a1204108904f067a0cbc09b40278bba1e549b183a707fa12042f694d9016a540c2db904f041e073c71f826b065a075200dc015074e54d4008815102c6006c62a8039004e02e400c855f13a221fca8a4027802a0e9ca9a80110036058c0a88a79051e15f42bd853f06a622a400c8027023e0f4a013c3a7090226741b18cfd06c1006e0b183a707fa54d4240800d006e006c8278139067a0cbc0a2905303a5006e24080b903f6051400c40158022003400d8709002a05248bf401b80223964008800d0292006ca148027027d006e0068149005251ec09f8239003500a6006814900221fac015917f002217b400982512a6a0b8c6f8904f00ae01d48e98df7005100ae00681490022009e86f917e8037026c5ff40159cb2004604185ed267200445e6801b004e0054a2480131539005658f8027001a17b40088bcd003600ac23d8131002a4ce400986c102d2020402b830f0e7e00ec0a4806b16ad00ee99c85ed00362c7c013800d00222f34015847b0262004c0b48057002a1b04040830f0e7e01ac5af402b8d820d9a00ac027003600445e68b1f267217b49f5800d27b20054360836708f60f0469d83af20a6076c78640278036004491593390bda4fac38680f1090a0d74af285bd0b6e014482993e518e1006e28d80b9297600ec038953a802b16dc4d740118022005405c851a802b0044147851b002252ec01d8808802300343da8b1f00264ce42f693eb1be20b8c06680111bee1c34891857d18ee3acc29f8c7105da05ca008c5ed163e00343da80cd051e004c99c801b04f204f401585d10022527c4b18797004e11bc0ed8015047e1a248c693150a9201e43de8149127e22345484079999601e40618175014a0fea00ac00d0f6a17442f69339163e004c00889630f2e009c235846f07965484040949f019a0a3c207801b04f204f401580890fa202346658de900f2030c00a81751c1e3b7419c8b5e811b1ef40a4813f128a137c401914b0722089c65f4089963e004c00687b5267200442f682e30ba2258c3cb802703b611bc23283cb2a420204a4f80cd051e006c13c813d00564fac2be87d70b6e14fc3f581731a760c3c044914b015902262078ccb1bd201e4061817501122d7a013cb1f002600343da93390bda0b8c2e880cd12ce185c55e859f249635c407383311e1a56043ea813f0119004658f85ed001a1ed4066801326720b8c6f893eb0d9a09dc6fa8709014200443c982b5059e16dc01385072496023c7cb808c819b004c99c805700ea548455e8df722b102362f6800d05da0d2c04640c3839630446828b82814b05d40cc8841111a244c897941b176101e60668ba080a3174499c85ed0ade185c0098074807702e4242870d2a6a16dc99c8113166a0e840a881d106b200e200acd991f22065477a400d8bda005408a800d2a6a013c2f580f0802b003400a868d021600340528013020a37c403a80571096456416780d9157a15aa00ac11d020a004c0858df1001a54d400a805100ae21848ac82630a8e0214a3780c2802b0034a9a8015009e042c1338105027a1efc4a388050bd6004c294857d003614d4090881302d2046401d819f1f6638b403c8fba824300342be85b70b7a004c0858df1014a413c08282e32a6a04ac96f863301ce0cc40f1411d820a004c0858df1014a003408e8121025e15f482785b724964b7a097c0130216047400f8105025e0b8c006886127b2098c2a3957b01860b245ce41218026042c08e801f020a)))) (q (q (ReplayFast.packedGroup 6 0x264014804b0416247c0a8887f0085012e04784810fae01bc07491f9096a0064025814500720784266825d09a2135423981850f261bc439d85a705c200dc784904520da3d5c4f0812506da2132037c08f0d2500a604780190096120404c8147123e0834057808f01320064049879523a600a403740999f5a1be41b98018807300e404c80d101b6037406f8631027100e60478019009600e4066813901e2169c153404b8902267423b84750f26559201cc08f0032027c24081450292247c81591d3007211dc02594d51899052604780190282051e12c825e813f027c05b80f082831204a8b80a500fa03c40a2931b016e4e2205cc3512859023e04780b8827f120423b847504764dda08fc11f210904e6052800e825704ac884408faa761f9404740b9801a02e4404905b0be504de6ed8ab91aa904c67de8fbb020235aa097ce4b20860cec7eb41219e0e06447d0411fa116180c7aa411d8f22257a08dce7f187e170a08cc101211901e6117824c806f01e401b411580fa0202089c0e30511042e2948512800314cc00041098a160002083c52b000104162d68000820714b400041018a5e000207ec531000103d62868000801f185400740f18c2e003a076c559001d038e2b0800e819b159c00740c383b6003a05bc569001d02c62ae800e815b077400740a583ae003a04fc5d7001d026e2c781e6812711ec1a24089826203f2015c2850055021e32a8ace807b00f408440838a8609f2038c4cb2741018e2cb92bc80bf035c150403b80c60e92015c2d3050d00a632a82d48047024c044802300be0ecc01585d10bba04f401b87130052057c122821d052200ec88f874e807717442ee81bb001a16ac04f4023801a17cc02f933900be004c038802b0012020c044803727d604f40a6815d010e01143868023260e22941ab87eb091e11b49b981670f4e00ea043c05f002601c4015821d00120a649f68905112a483a038c625267244642a9820280471c34006855d2ae64c5405890ef2905006e36887e50222006c18187cf0f1a1504050401b8bde49a436887e502221504087800105ce021c211944527763bac99c80230bba1e343e794fb05e21c142bd904f0eea0e243f7821311da18ac0e0809b0612172c0d68071014a03d47ba8f850a1a006a052c2670c5603940388fb8814709ec00040a1821e177204dc06b01c9023e04d8013011d026e041952900bd01ee23f80e3013202dc01c807b02561ba2047c08f0127020c02f408f810618ac144949a811734c400740098012330a044c00919a901e600492fa80bf002472c404580122d7a01dc009180d00de0048cd880573344004c045006e00240158078806f00243db8108801300243df893f111a1c2471a803705220ad403d813d07de04b201bc08b001301140158aed0012011430c800f007630ec0228037198100ee02f804516ad00de01d87bf129222c44a28803008a0e6c865918709de50142d5848f048e446401b8a31011d00de01d83dd008a525401b8e791519017e006805f1b2501fe309800e80bf00ec1ee8089088e063c03f82af05221efc49f888d001a00040098045049631fc1f783e90f3e04f43c28787079e4d8c02f8eb3197a05fc55840898076111c03f82af05221efc49f888d005600240098045012a024c4c789b707de23cc825407fa6121f4c227803b001a1c3404482db00fe43ec568923b0146165c2e1407f8112566403f86bb01350226acc87d3011600ec00680010e1a1edc60a807f0dae1d9c2f984470e4a0bd40dd808880ff00ec00680010f6e17cc223807f035606ec0d785dd254a0b4c684408b801a022a025d14d001d00de0fc8234805700dc006804b00121edc48c85d10ba6003c04b80a12b1200aca6c90cf05a6514c0b88018805700ac02287bf127a435c37f8705197e31fc66082dd1989028601b83a7090254d400687b71232012c00487d7014202d486782d30fd6028e3b38769061e0c34223944481431edc00689190fae54d42e985d1009615ec8278595013616fc076409b801210c204bc48d0e1a02e494394bb089e0ee4636407d8ba2003a037c5d3123100de004802b008a0a44006804b0f7e24fc44680130f6e00dc007806f05fe0fbc09e85f30bba111c3c6862b233e31fc662909105d205aa01bc00d0f6e174448c402b8026190c384829105460ad403d813d17f6092a004c02b0012194c03e804b21be0062004c02b001a012c2208107001212949b991f9058a1cfc122842f068e3dac4289338805751ec01b8097008a00240158cbe812f011423d803b0f7e00249b9948f07ba24fc49e83171226435c65f827f20c2453c66b408f880a1efc4a28949100622c4a0290cb09de461c1bd8218811b193c04b80d701ce0cb41be4079810645fa02fc7bf127a44a44a28907080a14348a186790cfa17a41bc82c71076152a02ad339001d01160a483dd008a11fcac78079001a000402a83e70e1a196c3db895b0522023402f928706ca48f405b80b1064a433c03d810f011e1a0c9c5876d037a0f1404186d70355023e022870d08fe0d9405b923d064a01ecac787b70f05017e0a4804500f20034047870d260e0f7423f958f0f6e028405b80b10692441c688809b24be15d42ee805f06bd02862bd857d0b2a1552047c70d08fe52ec08b876906d102360a487bf127e244c31d804500aa) (q (ReplayFast.packedGroup 6 0x5c049807e80bf001c02f809b00f243ec3d78ee30f9d01e687d801726fe01e204dc00700be005c35f937f26a201e6643908a80bf41f4033908d20ea0104a2281b3017254f418083071c960bd47d08f0701de3f5c09790430092002c10b836b124604248b240178136003402f90fb002d017e01f80c71f42033404d8205031e099c8f385db00be07d403c80f0819b00fc00380c71f4208ac0c78187281600b409a83e10f621e5c133866b05b1031e006809b1b62063c0cb94c91d2604a402091e121f63bec08f80508137001c2f58007031e026c06381211d26014c9e09043288a392ca9e80ef1e0e41d4024908d0d7e0bd418082e700163f5c83e827112460dac9d884e7021205b416340c7800e063c2f584231dd60b64365908c8173001c2f592e101aa54f204dc03f021a063c13391e72a263bc40d481e11c7e08bc7838f552116026ca22853d20ea41f427385e30b1e0984085409b9c96026c02490748137026c00582f52119026e01f81a91e0e063c778822d20d610341bb91e7021a544c71f8f55024a08bc845907501723f5c17c93bb1c7a14f404d907c817310341c184e509ce1cb483e409f81d203640758599013d02966178006812f00fc03e80a5011603c4037813f0b3e35c405c4009800e17bc003803f00123224009824b188a2a249348c0902ea50fc9ab848115ed0026009803f000e335c0048cc5188a092c51085ef1512025c5b08299169a0e6c53b88ab1252447427784b92196090c1bd8105071a0a044538819018e3d8c68e8600818f18e431d872e812f00fc00380c70bde2a2424680970e1a526ca5d83690b2a47547ae81110fae2e4c3e58b9e812f001c1258009198a031c51386bf199a025c148829f055a0a349524009818e194c00440c7807e2bdc62280bf007e099c01f800704963b7c0638a89028632246668cd7144e0334449888d100a22ac0cc84ef02ea2d84604818d037d03360038a2727e6302415d81be818f00fc76f86710346031c07a8c88818f085400340bf8bde001a055c449000d02a6934800681131b2c0034087810e052c6d94085800e14e4645908080db187c570404f806631640b9403f88f6001c2f780bf009e0c1c3e680ab0fce138c01f84da809f001c05f87cd015617ac22885ef009e1b4436580890d5247542ee8ae7010a1e5492f806d1a36001c36885eb0fce1f342f780ab0d524d9c365845108f611cc4bf848f0199022600380bf0d7e1f3405585eb08a217bc0d18040809f001c2f580bf0d7e17bc22880ab0d06148c3e6804f0da21aa4020404f800e17ac22880ab0bde0dd402780070bde17ac22880ab0fce02fc3e693670d962abc36886bf0d06148c17180c707824f6404484dd0faa31b40204089800e1f9c05f87cd26ce02ac35f85eb08a217bc17186cb155e031c1d783c10da21a0c29184a901120104054809fa3220452044c007017e1f3435f80ab0bd611442f782e30fce4d9c3658aaf018e12a434184c3091e0ebc1e08e510da2148c0c08041232225fc04480cd1b56027c06b91091239035e0819460819b295453f8a89150a2924541829914b61feca7940c79976136205fc00708b2031c05f8b91245d02fe00394210f1a17ac2f783c1017e54f42ee40bf800e50843c685dd000e0334261949d017e11646b980ab0bd611442f787e705c605cc9288aae819b001c06380bf28421e2c3c68d7308b2527405585eb08a217bc3f384dd0faa177433382e3155e05ca063c00728421e3422c8d73015617ac2f791030a4a031c8c683c323aa20a402040c7800e17bc05589c928421e346b98459293a17ac4148ed2817f001c6b98459293a02ac2f787e7076a4d9c06392f6816b02d46e481071b9d02de85a81031bb1008609b8f5b01fa008205ac0fd0202428a057d07b211e041c84140ab8342001a054d0ef26fe0102012c0252101027e00385eb1a6a3c0c08180fd1e0a3c1c78586bf00c5026623f848101c9024e9748a8881231afc003408f8da2001a046c0f50c3e02fa043ce9525c2038203fc181211501ee03e80e301e601de071811480df039c89b405f8bb607d408f8080809b04044718e90809743ec0558574808b320430f8ccc804b04646da402386521c041b9847f008a1e4c1f286f7009611d4012802301aa02a488480b723a500963c9870106e611fc012404b865201143c987010dee0dcc23f8e7f004a008e3808022808b0ca438082292602381c06b939f071e47b437a80238abe01ea003c0070045010e052807e80730f343d38a7a806f419c0819068805336a407e906680433d948618603217d005e83a8db1020641f2003c007011e00267f080450031001e006800914f20e9c3f58039011e00640c08007182a01dc1d3800d001229e43f5808f0132006424080170042195c0a2832f039e074ca31804b0525005e006808f0032001c043800914f20e9c3f5809909022c0c9c485f30f221e5405a838b00be1702003c00d001229e41d387eb011e026400c8481000e02348e0905f065e157c9c485f304b60902004c3a7002e0034047809907ce0064004804d0be6055482d89bd067a02bc35c4009874e00e40218017006e00248088029001a073c0c0808f01320a6400c84811fde1b5c1938007011a012e05785c10be5005e0068016808b52e40484043811e011201cc0a5007100a604780190902) (ReplayFast.packedGroup 6 0x12e4033817a8007065c0014037a3e2000a01ac1a5000500ce178800280630514001402d8606000a015c2eb000500a617b8002804f0bf4001402581c6000a00fc09b000500162a38004802f02ac001400b8c72005c14a829b01fe002c14c8495079a1e9c00f80651d8630ac44c8715126a0e8c44485f70c35007e07f801704360f340e280cf2726216c4aa8957049e223444d84888017086c1e687a70b263f344aa8957111a24d444d912f266e064400540178c7212541e687a72266354c4d6898523860a5414d8955042e03fc446912f23a2002e1c38859049d001600180e3016a0262001c0bf000a000c16d92e50006001416d801702b21f4c048800b0622568c012801f0f12109c3278efb12f50096048818d0006004c06d8237030605b416495851d66147402e401f800604fc21781c725ad005e440800280170034005400f826a2f2c537400b800a02fc001801308460b2402e4005817e003400180a90006001432d801315ce0172002c00500160034002803d01ee02242d8400b8112426a002c00d000a25dc001801300b900160018013000a28d402e4005800a000c09f801307be002c007805d003a00b401880d101b6037406f842313e65104a1581210119003e001801300a2025402e400b8006004c1de805c800b000c0098a29001a0172001c00d017e00140c6803d0006004c047921b0316062402780e707723b4a002c0bf00090026010800e800b000ca62818b0312039c01981330016001401382e0800b000c0c580e90312375c00580d5000a002400181891bae062c07480d503b2004c0448c590615002e0018189006a007c019818b01ce002c3e981948017000c0c580e90312038409c80e71bae03540028ed3001307640b640058006003490d4003801a000c00281710fa23f7a002c0bf000600241578089007a002c00b80250682001200bc00300120abc044803d0656149403f83128017002405e80028013000c044866f0e12000a002c08b1da5000e0258013017e000c52a800501722a0452d8a7f0c7202749848a48800b000c05f811914b6000c002800d017e012c004801314aa1254063906f0c3a2a04974816b24b601f40288081138a11840154005817e000c53f8013017e000c52a800d00962a045378a5b0c7203d404e80851491000e05f800d0012012c002815100be1494005800303660102001c017001a02fc0a88525023e078403c804d005205e401b9445033a000ca834037a18a2bfc3ec8db680534d940b2400b817e047c0068185026e23b2002c00d001200a4005882700aa06040028fa30c3e02ec7d28135092a023c08d8f9a800b02fc00680290016209c0048055030251140028e091cba3c240f595c900d9001605f80290016209c02a81810096003417381911d2e3a5404782f501060014022811b01a5002e02580bf001a00a4173801700164204006810720f1002e00b804b017e003401482e7288a023c17a83070602002c71e803720e63c0c7ce80bf001a0b9ca228191207e39147478fd30192043c32880ae806f01940838f051f3e391c8208fd5042e01241b5833b1f9604148b24029801a00240258dab006e005c02080fd26fe14949df8db31b6e05ac3ec8028806f00dc0478b9e806f012c03180bf001a00248ea8341023625aca7e80371bce1f640434085826e023c38380848013003400440c7879a12548999475189e2ff2045c1170249012e05f8091001a04e407087d1031a022c74b9079018e012c84040c7820e040c22a8016811702440068013049604e4070813d0116296c0a18ac51e16064c6da944502e5022e048800d0012022c009824b027203843e887a7018e04644ba817714fe3ea40b38a4903322a0a063c13d01220034004808b0026092c0a180c7030205540ba80b71e1105560048013049604d463f8ae1092a3ea48378b4300be4dba063c13d00a9022e009824b031a30140638a85190a05541e687c502ea26b4a2d8af30c3a022a07bc19b00110016a22800506020c1c17a8e6d1d06087c0054003820e3c14723907f2102088c07b8d7f0b0a0bd440b800300150676833810720d100de01b8da883370bcc38a8cce82ab031c24a8c04805700ac65b405f82aa017a069c0d30015020687d937f010105060749108816f187c0044099816e429a01fc03f0131046e01f811a804700fc0a0401b807e008a003c01b000d066601f81c8832f00fc0e04195807e0eea0c7c03f1295063629c800681cb00fc0724187807e4e7a015c03f0055061601f835482ff08840034179807e10fa0bbc03f075105ce01f826c82e3307c003416f807e08220b6c03f152505ae01f8c3e82cb44fc0034163807e2bc20b0c03f20ad057e01f826882bb00fc267415b92c2001a0acc933000d055e01f8ede82ab00fc73f4151807e479a0a7c03f17b905369ab8006829700fc9ac41498d9e001a0a3c03f098905163e38006827f1ec400341398f5e001a09bc7e5000d04d601f8c28825f00fc6244129807e30ea092c03f0791048601f826a823f00fc1334119807e2992086c03f14d1042e01f8c52821300fc58c4101807e2dd2077c03f17b503ae01f8be081c71f3400340e18f9e001a06bc03f1661033601f8b32818f00fc62040b98f92001a04dc7cb000d01fe01f860680f300fc616405f807e4b3a00bc0070bd6001c2f7805f00aa))) (q (ReplayFast.packedGroup 6 0x2c1f292110c9e43749eb400b803e00943eb800d002602fc01182e3000600dc0b4805300ae002c0598005014600441a08deb26121bfc072833100d5004600f87d7000204e4003802513d21d6437d86a327ad002e0118025000202fc006801302d2014c34180e9001249ec2cd86a3002e052a004c00d0026008c01280bf0d06001487d927d00420042000c0bf001a0004005802d0011002e0038380801300040068027288a00242928023004a007c005800f031e1ea407a8feb1cae417419d80e5007e05f41ad89e902c60c5c0ae871102a5002e00680090a4a000c0128fbd1f76041c7d94009801a000400380d901410006012801f00020034018800910ce473487d937f0a4a0f9401080e914f24422004c00d003e29e405f80010006009400c4001801a000408a8ee700a202b40048003004a007c009800b002a007405180bf006e01d4014d3091e2e044c07284671bd601aa00ec0070bb9005600081151dce0094002400b800203b408a40018012000c012800b0b46027c2d3800d026202fc0078157031e03d400090ba80171874003800b002a03c43198ee70a9211f40048003004a003403d80b103fa475405f813102ae063c9e681628017002c00ac0c30c65002e00f87d7000e03c4037924b08ea1b9c9848f0c8013007c9a280970029000e0118002800f007c0038a790005001e012800d002602fc03e80070046002405380188013008c003807d004a1e340c0800d0baa1e5400290fb1276050400440078bb6003405f94452b920074074802b0f1a007c012800d017e0074019811d004e00b4a22807d0302176c00991d514f227a40a6870529ea260c0038a530dda003c7df800b00d639ac553814316190076012800d005a02fca22801d0bb6004c2e987952b92497c0148111002e052c3ea8c6d29ea1fbc0fe89828057007c05f800d288a174c03e8069249e48a40f44029817e0034a2285db2b92497c3ca8017249e052a00ec0250f1a176c00680bf00fa17543ca802f003a034406d842302de0a0c0af80188047007c53c401b9fc635d40818fe880330604051800f016e42dc85481031bb5004603e90fb022a168c87d80f280030094000400b812601da000c00d0022000400b871500161c7484d8c188023000400b871500161c7460c8c0f00222c9400d8701008100460008639002e1c5400580c10e3a306405f8a610ce23d8c53b814311ca011c5f880f50bca008a005c013002e02fc00580010e3a19c4387813700222ec452a86fb282a1dcc3ba804b0056408c3ec824900e23f04052824709022aca008c70f02b600f400b80bf00021c740088a5f181a4eac5918f630286006456540118002005c387813700161c9c39486710df650543b9877500960e441d8802d0056016481187d9049212e40c3814700e222ac109888d00c23f0407c823304aa45a4405807307de06d4a5b8eec8017000438a86710e1e002c00b8013029e040407586fb026e00f40ad877501de0424014802b05323f1433b8fea8017002c00087150e1e005c0a480ea8017000438a86710e1e005c0a780eb026e1bec0258772800304b4012803b001619dc00080110ce204d42e385c5080a17ec2ee888b006a003486b80811e4210342f0913a802318e41e687a32a9a24d444588e5225e04f402a85e5026900060058065008600ec31c83cd0e4e1c5439487a3092a011499b805d009222ac49a85e10001002e01d83cd0e52004424a9113018a00e444c889b111a22b491984b903da002a008c03b001a18e41e6871d0f4619c409a80f50cfa24244878935100e17142e3841300221f6404090b7282a02fc0864043a9ae00ee01d80430251012e2cb93510a4213d43784043811200ec38a871d007a426c085403b8ce200ec01e8089008648cc1488d0f0335010e1e6888b078e225c03191128077012c1e687270e2a1ca43d1870f009e019433982c300be4cdc03183c7108648cc8978297009a51d402185e1044a049c01d85cd0afd010ea3a85e10c3a17143e28ae30bee010a026c04b0e1e1e8c39487150e4e013c03183c724660a5c03286730586017c99b83cd1086049c2e2912f07220e6403391c30c3a08942f085f70556010c3e2804d15f5019e10b91d1070e032a031c7a30e521c9c02580650ce60b0c02f9337092a22b44ab84bb0972354c1cc821b079a018c897888b116a17842fb839280c706440f6839680bf12541e68899100e226c446893512ba22b4919912f0246354c25d84b9052e086c1cc82d7066e23c42e485cd0c4d013e24a83cd2226226c45684b907223304026c137011e4ee2025c71d0e2a1c3c025804d025e056c06b404d807a042c5c280cc80971c3c38a871d009a012a024c4bb009212e2026c3cd0e3a1c9c38a87290f461c3c026804e80bb470c0249474809b00f424a80bf02b6292c4d1804c809f125405f804f00ba2e1452689a70099017605f8495145a0134547404f817e125454b8a39009b011449b404b8096325c5a48b851919012e01e815b1689000609a87a3092a18e41e68001097222ac446943c8083007c87240018e4e04d43d1849529ae1ca438a804100ca011499b8049238608940e280fb09760b7c45688cb0cee00340004049842e05ea022c8071136257445687df09760a9425c40418c720f3424a87a30072104c5fe821b113a226c48388ad0cfa) (q (ReplayFast.packedGroup 3 0x4074029800b000a01d434191d50e0a05fc0fe857a801f00940118013017e002480e805300160014074812b013d002e004800d0026008c05f868321f6147c93e811501d204aa004c00d017e002c8b98025000204e405f800d0026008c00480b300161f547ef800708fe016c0018005014602d40b0803f025a0a644c8892b001e46f48ea815d0ade069c6bb813b1e6a432c8ec8e2e801f00940008139004602fc00587d51fbe000c0068013001202cc0518161007e04b414c800f000e11fc02d868302fe07f40ab80f3022a187c00d400980161f5423f800d017e008c06c953d109600242ca857a8017007c0008139000e) (ReplayFast.packedGroup 1 0x1c2ee8023003e009405f800d0026000c0038009203a01d4029944700160014051800f000204aca7e80290229000601280230002003400980bf0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38779 : (runProg 6 (evenMask 217) (s38779,get4 s38779 0) p38779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h64 h84 h93 h98 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3333,(R Z7590 u28 28),(R u1 Z3 1)⟩,⟨Z689,Z4628,Z689,Z689⟩,⟨(R Z1339 u122 122),(R (R Z5489 u48 48) u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2306,Z6902,Z2306,Z2306⟩⟩,⟨⟨(R u84 Z183 84),Z3545,(R (R Z7752 u28 28) u52 52),(R u84 Z183 84)⟩,⟨(R u65 Z845 65),(R (R Z4884 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2639,(R Z7116 u52 52),Z2639,Z2639⟩⟩,⟨⟨(R u7 Z343 7),Z3778,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1012 84),Z5049,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1735 u38 38),Z6716,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 Z2807 126),(R Z7248 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z525,Z4055,Z525,Z525⟩,⟨(R u71 Z1163 71),Z5324,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z6810 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z7416,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3380,Z7622,(R u65 Z22 65)⟩,⟨(R u7 Z720 7),(R (R (R Z4669 u48 48) u112 112) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1374,(R (R Z5591 u48 48) u112 112),Z1374,Z1374⟩,⟨Z2415,Z6933,Z2415,Z2415⟩⟩,⟨⟨(R Z269 u38 38),Z3609,(R Z7800 u98 98),(R Z269 u38 38)⟩,⟨(R u84 Z892 84),Z4922,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1577 u29 29),(R (R Z5817 u48 48) u112 112),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2659,(R Z7147 u98 98),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z395 1),Z3823,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u93 Z1051 93),Z5217,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1814,Z6743,Z1814,Z1814⟩,⟨Z2838,(R Z7276 u52 52),Z2838,Z2838⟩⟩,⟨⟨Z573,(R (R Z4228 u48 48) u112 112),Z573,Z573⟩,⟨(R Z1203 u20 20),(R Z5388 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),Z6833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z7448 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R Z7690 u28 28),(R u1 Z38 1)⟩,⟨Z759,(R Z4729 u127 127),Z759,Z759⟩,⟨(R u84 Z1425 84),(R (R Z5635 u48 48) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2518 57),Z6989,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3644,Z7841,(R u7 Z306 7)⟩,⟨Z928,(R Z4951 u127 127),Z928,Z928⟩,⟨Z1633,(R (R Z5840 u48 48) u112 112),Z1633,Z1633⟩,⟨(R u84 Z2702 84),Z7190,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z446,Z3860,Z446,Z446⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5277 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z1862 108),(R Z6762 u52 52),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2873 u127 127),Z7332,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u108 Z591 108),Z4322,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u84 Z1225 84),Z5408,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2075,(R Z6854 u52 52),Z2075,Z2075⟩,⟨Z3102,(R Z7488 u52 52),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3498,(R Z7730 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z801,Z4810,Z801,Z801⟩,⟨(R u93 Z1476 93),(R (R Z5688 u48 48) u112 112),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7046,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3696,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z969,(R (R (R Z5022 u48 48) u107 107) u112 112),Z969,Z969⟩,⟨Z1657,(R Z5856 u127 127),Z1657,Z1657⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7217 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z483,Z3927,Z483,Z483⟩,⟨Z1126,(R (R (R Z5297 u48 48) u112 112) u127 127),Z1126,Z1126⟩,⟨(R u102 Z1905 102),Z6784,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,Z7382,Z2912,Z2912⟩⟩,⟨⟨Z652,(R Z4478 u107 107),Z652,Z652⟩,⟨(R u121 Z1277 121),Z5440,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2202,Z6885,Z2202,Z2202⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7541 u98 98),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3341,(R (R Z7595 u28 28) u52 52),(R u1 Z7 1)⟩,⟨(R Z700 u110 110),(R (R Z4649 u48 48) u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1353,(R (R (R Z5493 u48 48) u112 112) u127 127),Z1353,Z1353⟩,⟨Z2332,(R Z6907 u28 28),Z2332,Z2332⟩⟩,⟨⟨Z194,Z3550,(R Z7758 u28 28),Z194⟩,⟨(R u65 Z853 65),(R (R (R Z4888 u48 48) u112 112) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u126 Z1544 126),(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2644,Z7123,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z363 71),Z3786,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1016 84),Z5193,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1770,(R Z6721 u28 28),Z1770,Z1770⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7254 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4095 u48 48) u112 112),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u71 Z1171 71),Z5344,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z6815,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7422,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3386,(R Z7641 u52 52),(R u65 Z26 65)⟩,⟨(R u71 Z733 71),Z4676,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1384,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1384,Z1384⟩,⟨(R Z2425 u48 48),Z6941,(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨Z285,Z3614,(R (R Z7815 u52 52) u98 98),Z285⟩,⟨Z899,Z4929,Z899,Z899⟩,⟨(R u93 Z1582 93),(R (R Z5821 u48 48) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2663,Z7153,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),Z3827,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1058 93),(R Z5221 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1818,Z6748,Z1818,Z1818⟩,⟨Z2843,Z7294,Z2843,Z2843⟩⟩,⟨⟨Z577,Z4284,Z577,Z577⟩,⟨(R u84 Z1209 84),Z5394,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2024,(R Z6839 u28 28),Z2024,Z2024⟩,⟨(R u57 Z3032 57),Z7454,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3445,Z7698,(R u1 Z42 1)⟩,⟨Z772,(R (R Z4777 u48 48) u112 112),Z772,Z772⟩,⟨(R u84 Z1429 84),Z5640,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2538 121),(R Z6995 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3651,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z940 u20 20),Z4961,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1638,(R (R Z5844 u48 48) u112 112),Z1638,Z1638⟩,⟨Z2706,Z7195,Z2706,Z2706⟩⟩,⟨⟨Z467,Z3864,Z467,Z467⟩,⟨Z1105,(R Z5282 u107 107),Z1105,Z1105⟩,⟨Z1871,Z6767,Z1871,Z1871⟩,⟨(R Z2877 u127 127),(R Z7343 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4344 u48 48) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1232,Z5412,Z1232,Z1232⟩,⟨(R u57 Z2097 57),(R (R Z6861 u52 52) u98 98),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3114 108),Z7505,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3505,(R Z7734 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z808 u112 112),Z4834,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u93 Z1484 93),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2608 u122 122),Z7077,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3722,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1000 84),(R (R Z5029 u48 48) u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u1 Z1666 1),Z5860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2757,Z7222,Z2757,Z2757⟩⟩,⟨⟨Z487,Z3959,Z487,Z487⟩,⟨(R u7 Z1132 7),Z5304,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1914,Z6788,Z1914,Z1914⟩,⟨Z2920,Z7396,Z2920,Z2920⟩⟩,⟨⟨Z657,Z4498,Z657,Z657⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5450,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z6889,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3305 126),Z7549,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,(R Z7606 u98 98),(R u1 Z14 1)⟩,⟨(R Z704 u110 110),(R (R Z4654 u48 48) u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1362 u28 28),Z5497,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6919,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3568,(R (R Z7766 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z864,Z4892,Z864,Z864⟩,⟨Z1558,(R Z5807 u107 107),Z1558,Z1558⟩,⟨Z2648,(R Z7130 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z367 71),Z3801,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1020 84),(R (R Z5201 u48 48) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1782,Z6730,Z1782,Z1782⟩,⟨Z2826,Z7258,Z2826,Z2826⟩⟩,⟨⟨Z547,Z4107,Z547,Z547⟩,⟨Z1182,Z5349,Z1182,Z1182⟩,⟨(R u7 Z1996 7),(R Z6821 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7433,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,(R (R Z7665 u52 52) u98 98),(R u65 Z30 65)⟩,⟨(R u71 Z742 71),(R Z4689 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1389,(R (R Z5624 u107 107) u127 127),Z1389,Z1389⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6961 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3619,(R Z7821 u52 52),(R u102 Z289 102)⟩,⟨(R u84 Z904 84),(R Z4936 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u93 Z1591 93),Z5825,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2694,Z7175,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),Z3832,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1072,Z5241,Z1072,Z1072⟩,⟨Z1831,Z6752,Z1831,Z1831⟩,⟨Z2852,Z7300,Z2852,Z2852⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4288 u48 48) u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1215 84),(R (R Z5399 u48 48) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2053 u38 38),(R Z6843 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3048 121),(R Z7463 u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R Z7709 u98 98),(R u65 Z62 65)⟩,⟨(R Z781 u48 48),(R Z4783 u127 127),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1433,(R Z5646 u127 127),Z1433,Z1433⟩,⟨(R u121 Z2547 121),Z7002,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3665,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z944 84),(R Z4965 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1646,(R (R Z5848 u48 48) u112 112),Z1646,Z1646⟩,⟨(R u84 Z2710 84),Z7203,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u106 Z473 106),Z3880,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1112,Z5286,Z1112,Z1112⟩,⟨(R Z1894 u38 38),Z6773,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7353 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z629,(R Z4368 u127 127),Z629,Z629⟩,⟨(R u57 Z1245 57),(R Z5416 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6868,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3201 126),Z7521,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨Z141,Z3521,(R Z7740 u28 28),Z141⟩,⟨(R u1 Z814 1),(R Z4871 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5702,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2613,Z7090,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),Z3746,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1004 84),(R (R Z5038 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1698 65),Z5866,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2766 u125 125),(R Z7230 u98 98),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z499,(R (R Z4022 u48 48) u112 112),Z499,Z499⟩,⟨(R u7 Z1141 7),(R Z5311 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1960 102),Z6797,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2924,(R Z7403 u98 98),Z2924,Z2924⟩⟩,⟨⟨(R u46 Z670 46),(R Z4599 u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1316,(R Z5478 u107 107),Z1316,Z1316⟩,⟨(R u108 Z2288 108),(R Z6893 u98 98),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3319,(R Z7566 u52 52),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7612,(R u1 Z18 1)⟩,⟨(R u7 Z713 7),(R (R Z4662 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1366 u28 28),Z5503,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6925,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3574,(R Z7771 u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨Z882,Z4899,Z882,Z882⟩,⟨Z1563,(R Z5812 u107 107),Z1563,Z1563⟩,⟨Z2655,(R Z7136 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z386,Z3808,Z386,Z386⟩,⟨Z1030,Z5209,Z1030,Z1030⟩,⟨Z1791,Z6737,Z1791,Z1791⟩,⟨Z2833,(R (R Z7270 u52 52) u98 98),Z2833,Z2833⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4223,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1196,(R Z5362 u127 127),Z1196,Z1196⟩,⟨(R u71 Z2012 71),Z6828,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z7442 u52 52),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,Z7677,(R u65 Z34 65)⟩,⟨(R u71 Z749 71),Z4709,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1393,Z5630,Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z6975,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z293 102),Z3633,Z7831,(R u102 Z293 102)⟩,⟨Z909,(R (R Z4945 u48 48) u112 112),Z909,Z909⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5835,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2698,Z7182,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z431 65),Z3839,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1082,Z5253,Z1082,Z1082⟩,⟨Z1851,Z6757,Z1851,Z1851⟩,⟨Z2858,(R Z7322 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z586,Z4301,Z586,Z586⟩,⟨(R u84 Z1221 84),Z5403,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z2059 102),(R Z6848 u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7471,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,Z7713,(R u65 Z67 65)⟩,⟨Z787,Z4797,Z787,Z787⟩,⟨(R u84 Z1438 84),(R Z5652 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2556,(R Z7034 u52 52),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z322 71),Z3689,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z950 84),(R Z4990 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1653,(R (R (R Z5852 u48 48) u112 112) u127 127),Z1653,Z1653⟩,⟨Z2719,Z7212,Z2719,Z2719⟩⟩,⟨⟨(R u106 Z479 106),Z3884,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1119,(R (R Z5293 u48 48) u112 112),Z1119,Z1119⟩,⟨(R u102 Z1899 102),Z6779,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2907,(R Z7370 u98 98),Z2907,Z2907⟩⟩,⟨⟨(R u93 Z637 93),Z4447,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u121 Z1270 121),(R (R Z5436 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z6876 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R Z7528 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3528,(R (R (R Z7746 u28 28) u52 52) u98 98),(R Z165 u20 20)⟩,⟨(R u1 Z825 1),Z4878,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5707 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2634 u52 52),Z7100,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3757,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1008 84),Z5043,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1704 65),(R Z5872 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2771 u125 125),Z7241,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z514,Z4030,Z514,Z514⟩,⟨(R u7 Z1148 7),Z5319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6805,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2928,Z7410,Z2928,Z2928⟩⟩,⟨⟨Z681,(R (R Z4622 u48 48) u112 112),Z681,Z681⟩,⟨Z1328,Z5485,Z1328,Z1328⟩,⟨(R u46 Z2297 46),Z6898,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3324,Z7581,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3335,(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨Z690,Z4635,Z690,Z690⟩,⟨(R Z1340 u122 122),(R (R Z5490 u48 48) u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2310,Z6903,Z2310,Z2310⟩⟩,⟨⟨(R u84 Z186 84),Z3546,(R Z7753 u28 28),(R u84 Z186 84)⟩,⟨(R u65 Z847 65),(R (R Z4885 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u126 Z1539 126),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2640,(R Z7118 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z344 7),Z3780,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1013 84),Z5052,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1765,Z6718,Z1765,Z1765⟩,⟨(R u126 Z2809 126),(R (R Z7249 u28 28) u98 98),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z531,Z4064,Z531,Z531⟩,⟨(R u71 Z1165 71),Z5325,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6811,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z7418,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3382,(R Z7630 u52 52),(R u65 Z23 65)⟩,⟨(R u7 Z722 7),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1375,Z5594,Z1375,Z1375⟩,⟨Z2417,(R Z6936 u28 28),Z2417,Z2417⟩⟩,⟨⟨(R Z270 u38 38),Z3610,(R (R Z7801 u52 52) u98 98),(R Z270 u38 38)⟩,⟨(R u84 Z894 84),Z4924,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1579 u29 29),(R (R Z5818 u48 48) u112 112),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2660,(R (R Z7150 u52 52) u98 98),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z396 1),Z3824,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1053,Z5218,Z1053,Z1053⟩,⟨(R Z1815 u107 107),Z6745,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2839,(R Z7285 u52 52),Z2839,Z2839⟩⟩,⟨⟨Z574,Z4229,Z574,Z574⟩,⟨(R Z1205 u20 20),(R (R Z5390 u48 48) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2021 71),Z6834,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R Z7450 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R Z7692 u28 28),(R u1 Z39 1)⟩,⟨Z764,(R Z4731 u127 127),Z764,Z764⟩,⟨Z1426,(R (R Z5636 u48 48) u112 112),Z1426,Z1426⟩,⟨(R u57 Z2524 57),(R Z6990 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3645,(R Z7846 u52 52),(R u7 Z308 7)⟩,⟨Z932,Z4953,Z932,Z932⟩,⟨Z1634,(R (R Z5841 u48 48) u112 112),Z1634,Z1634⟩,⟨Z2703,Z7191,Z2703,Z2703⟩⟩,⟨⟨Z452,Z3861,Z452,Z452⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5278 u48 48) u107 107) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1863,Z6763,Z1863,Z1863⟩,⟨Z2874,(R Z7333 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4341 u48 48) u112 112),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u84 Z1226 84),Z5409,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2081 u112 112),Z6855,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3104,(R Z7491 u28 28),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,Z7731,(R u7 (R u1 Z99 1) 7)⟩,⟨Z805,Z4811,Z805,Z805⟩,⟨(R u93 Z1478 93),(R (R Z5689 u48 48) u112 112),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7048,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3716,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z997 84),(R Z5023 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1658,Z5857,Z1658,Z1658⟩,⟨(R (R Z2743 u54 54) u61 61),Z7218,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z3947 u48 48) u112 112),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1127,Z5299,Z1127,Z1127⟩,⟨Z1908,(R Z6785 u98 98),Z1908,Z1908⟩,⟨Z2913,Z7387,Z2913,Z2913⟩⟩,⟨⟨Z653,(R (R Z4485 u48 48) u112 112),Z653,Z653⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5441,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2207,Z6886,Z2207,Z2207⟩,⟨(R Z3237 u61 61),(R Z7543 u98 98),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R Z7596 u28 28),(R u1 Z11 1)⟩,⟨(R Z701 u110 110),(R (R Z4650 u48 48) u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1355,Z5494,Z1355,Z1355⟩,⟨Z2334,Z6910,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3563,(R Z7760 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z854 65),Z4889,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u126 Z1545 126),(R Z5802 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2645,(R Z7126 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z364 71),Z3787,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1017 84),Z5195,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1771,(R Z6723 u98 98),Z1771,Z1771⟩,⟨(R u126 Z2816 126),(R (R Z7255 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4096 u48 48) u112 112),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u71 Z1172 71),(R (R Z5345 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z6816 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7427,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3388,(R (R Z7644 u28 28) u98 98),(R u65 Z27 65)⟩,⟨(R u71 Z736 71),Z4679,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1385,(R Z5619 u107 107),Z1385,Z1385⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6943,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3615,(R (R Z7817 u52 52) u98 98),(R u102 Z286 102)⟩,⟨(R u84 Z901 84),(R (R Z4930 u48 48) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1584,(R (R (R Z5822 u48 48) u112 112) u127 127),Z1584,Z1584⟩,⟨Z2664,(R Z7156 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z418 65),Z3828,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1060 93),Z5235,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1819,Z6749,Z1819,Z1819⟩,⟨Z2848,Z7295,Z2848,Z2848⟩⟩,⟨⟨Z578,(R (R Z4285 u48 48) u112 112),Z578,Z578⟩,⟨Z1210,(R Z5396 u127 127),Z1210,Z1210⟩,⟨Z2030,(R (R Z6840 u28 28) u98 98),Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R Z7459 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3446,(R Z7705 u98 98),(R u1 Z43 1)⟩,⟨Z775,Z4778,Z775,Z775⟩,⟨Z1430,Z5641,Z1430,Z1430⟩,⟨(R u121 Z2541 121),(R Z6996 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3654,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z941 u20 20),Z4962,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1640,(R (R Z5845 u48 48) u112 112),Z1640,Z1640⟩,⟨(R u84 Z2707 84),Z7197,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z469,Z3866,Z469,Z469⟩,⟨Z1108,(R Z5283 u107 107),Z1108,Z1108⟩,⟨Z1883,(R Z6769 u28 28),Z1883,Z1883⟩,⟨Z2878,(R Z7345 u98 98),Z2878,Z2878⟩⟩,⟨⟨Z621,Z4347,Z621,Z621⟩,⟨Z1235,Z5413,Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z6862 u98 98),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u108 Z3116 108),(R Z7510 u52 52),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3506,(R Z7736 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z809 u112 112),(R (R Z4842 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u93 Z1485 93),Z5698,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7080 u52 52),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3735,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1001 84),Z5030,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u1 Z1672 1),(R Z5861 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2758,Z7224,Z2758,Z2758⟩⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,⟨(R u7 Z1135 7),Z5307,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1923,(R Z6791 u52 52),Z1923,Z1923⟩,⟨Z2921,Z7398,Z2921,Z2921⟩⟩,⟨⟨Z663,Z4507,Z663,Z663⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5453 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6890,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7550 u52 52),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R Z7607 u98 98),(R u1 Z15 1)⟩,⟨Z705,(R (R Z4655 u48 48) u112 112),Z705,Z705⟩,⟨(R Z1363 u28 28),(R Z5498 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6920,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3569,(R Z7767 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z869,Z4894,Z869,Z869⟩,⟨Z1559,(R Z5809 u107 107),Z1559,Z1559⟩,⟨Z2649,(R Z7132 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z368 71),Z3803,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1021 84),Z5202,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1787,Z6731,Z1787,Z1787⟩,⟨Z2827,(R Z7263 u52 52),Z2827,Z2827⟩⟩,⟨⟨Z548,Z4191,Z548,Z548⟩,⟨Z1184,(R Z5351 u127 127),Z1184,Z1184⟩,⟨(R u7 Z1997 7),Z6823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7436 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,Z7667,(R u65 Z31 65)⟩,⟨(R u71 Z745 71),(R Z4691 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1390,(R (R Z5625 u48 48) u112 112),Z1390,Z1390⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6963 u98 98),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z290,Z3620,Z7822,Z290⟩,⟨(R u84 Z905 84),Z4937,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1604 u127 127),(R Z5831 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2695,Z7176,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z427 65),Z3833,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1076,Z5244,Z1076,Z1076⟩,⟨(R (R Z1843 u44 44) u52 52),Z6753,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2854,Z7301,Z2854,Z2854⟩⟩,⟨⟨Z583,Z4289,Z583,Z583⟩,⟨Z1217,(R (R Z5400 u48 48) u112 112),Z1217,Z1217⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6845 u28 28),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z3059 121),(R (R Z7466 u52 52) u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R (R Z7710 u52 52) u98 98),(R u65 Z63 65)⟩,⟨(R Z783 u48 48),Z4791,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u84 Z1434 84),Z5647,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2548 121),(R Z7011 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z945 84),(R (R Z4984 u48 48) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1649,(R (R (R Z5849 u48 48) u112 112) u127 127),Z1649,Z1649⟩,⟨(R u84 Z2711 84),Z7204,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u106 Z476 106),Z3881,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1114,Z5287,Z1114,Z1114⟩,⟨(R Z1895 u38 38),Z6774,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7356 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4440,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u57 Z1251 57),(R Z5417 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6872 u52 52),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3203 126),(R (R Z7523 u28 28) u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3522,(R (R Z7741 u28 28) u98 98),(R Z162 u20 20)⟩,⟨(R u1 Z817 1),(R Z4872 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5703,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2626,(R Z7093 u52 52),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z336 7),Z3747,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1005 84),(R (R Z5039 u48 48) u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u65 Z1700 65),(R Z5868 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2767 u125 125),(R Z7236 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z500,(R (R Z4023 u48 48) u112 112),Z500,Z500⟩,⟨(R u7 Z1143 7),(R Z5312 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1966 102),Z6799,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2925,Z7404,Z2925,Z2925⟩⟩,⟨⟨(R Z673 u30 30),(R Z4600 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1322,(R Z5479 u107 107),Z1322,Z1322⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),Z6894,(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,⟨Z3320,(R Z7568 u28 28),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7613,(R u65 Z19 65)⟩,⟨(R u7 Z714 7),(R (R Z4663 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1369,Z5504,Z1369,Z1369⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z6926,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩⟩,⟨⟨Z247,Z3575,Z7776,Z247⟩,⟨Z884,Z4901,Z884,Z884⟩,⟨Z1571,(R (R Z5813 u107 107) u127 127),Z1571,Z1571⟩,⟨Z2656,Z7140,Z2656,Z2656⟩⟩,⟨⟨Z387,Z3809,Z387,Z387⟩,⟨(R Z1044 u29 29),Z5210,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1792,(R Z6738 u28 28),Z1792,Z1792⟩,⟨Z2834,(R Z7271 u98 98),Z2834,Z2834⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4225 u48 48) u112 112),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1197,(R (R (R Z5383 u48 48) u107 107) u112 112),Z1197,Z1197⟩,⟨(R u71 Z2013 71),(R Z6829 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z7444 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨Z35,Z3427,(R Z7687 u52 52),Z35⟩,⟨(R u71 Z751 71),Z4711,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1421,(R (R Z5632 u48 48) u112 112),Z1421,Z1421⟩,⟨(R u57 Z2512 57),(R Z6980 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z294,Z3635,(R Z7832 u52 52),Z294⟩,⟨Z910,Z4946,Z910,Z910⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5837 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2699 84),Z7183,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z436,Z3854,Z436,Z436⟩,⟨Z1088,Z5254,Z1088,Z1088⟩,⟨(R u108 Z1852 108),Z6758,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2863,(R Z7324 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u108 Z587 108),Z4303,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1222,Z5405,Z1222,Z1222⟩,⟨(R u102 Z2068 102),Z6849,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7472 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3472,Z7715,(R u65 Z69 65)⟩,⟨Z795,(R (R Z4806 u48 48) u112 112),Z795,Z795⟩,⟨(R u84 Z1440 84),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2560,Z7040,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z324 71),Z3690,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z952 84),(R (R Z4995 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1654,Z5853,Z1654,Z1654⟩,⟨Z2731,(R Z7213 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z480,Z3885,Z480,Z480⟩,⟨Z1123,(R (R Z5294 u48 48) u112 112),Z1123,Z1123⟩,⟨(R u102 Z1900 102),Z6780,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2909,(R (R Z7375 u52 52) u98 98),Z2909,Z2909⟩⟩,⟨⟨(R u93 Z641 93),Z4449,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u121 Z1271 121),Z5437,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6881 u52 52),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7529 u28 28) u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3530,(R (R Z7747 u28 28) u98 98),(R Z166 u20 20)⟩,⟨(R u1 Z827 1),Z4880,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2635 u52 52),Z7102,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3763,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1009 84),Z5044,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1706 u98 98),Z6713,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u126 Z2800 126),Z7243,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z515,Z4042,Z515,Z515⟩,⟨(R u7 Z1149 7),(R (R Z5320 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6807,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨Z2929,Z7412,Z2929,Z2929⟩⟩,⟨⟨Z683,(R (R Z4623 u48 48) u112 112),Z683,Z683⟩,⟨(R Z1336 u122 122),Z5486,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u46 Z2299 46),(R Z6899 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3325,Z7585,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7592 u28 28),(R u1 Z5 1)⟩,⟨Z692,Z4639,Z692,Z692⟩,⟨Z1341,(R (R Z5491 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2313,Z6905,Z2313,Z2313⟩⟩,⟨⟨(R u84 Z187 84),Z3547,(R Z7754 u28 28),(R u84 Z187 84)⟩,⟨(R u65 Z849 65),(R (R Z4886 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5799 u48 48) u107 107) u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2642,(R Z7120 u98 98),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z361 71),Z3783,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1014 84),Z5054,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1767,Z6719,Z1767,Z1767⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7250 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z540,(R (R Z4093 u48 48) u112 112),Z540,Z540⟩,⟨(R u71 Z1167 71),(R Z5326 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z7420,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3384,(R Z7632 u52 52),(R u65 Z24 65)⟩,⟨(R u7 Z723 7),(R (R (R Z4671 u48 48) u112 112) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1376,Z5596,Z1376,Z1376⟩,⟨Z2418,(R Z6938 u98 98),Z2418,Z2418⟩⟩,⟨⟨(R Z271 u38 38),Z3611,(R (R Z7806 u52 52) u98 98),(R Z271 u38 38)⟩,⟨Z895,Z4925,Z895,Z895⟩,⟨(R u93 Z1580 93),(R (R Z5819 u48 48) u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2661,(R Z7151 u98 98),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z398 1),Z3825,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1054 93),Z5219,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1816 u107 107),(R Z6746 u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2840,(R Z7290 u52 52),Z2840,Z2840⟩⟩,⟨⟨Z575,Z4239,Z575,Z575⟩,⟨Z1206,Z5391,Z1206,Z1206⟩,⟨(R u71 Z2022 71),(R Z6837 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3441,(R Z7694 u28 28),(R u1 Z40 1)⟩,⟨Z769,(R (R Z4744 u48 48) u112 112),Z769,Z769⟩,⟨Z1427,(R (R (R Z5637 u48 48) u112 112) u127 127),Z1427,Z1427⟩,⟨(R u57 Z2525 57),(R (R Z6993 u28 28) u98 98),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3647,(R Z7852 u52 52),(R u7 Z309 7)⟩,⟨Z935,(R (R Z4959 u48 48) u112 112),Z935,Z935⟩,⟨Z1635,(R (R (R Z5842 u48 48) u112 112) u127 127),Z1635,Z1635⟩,⟨Z2704,(R Z7192 u28 28),Z2704,Z2704⟩⟩,⟨⟨Z461,Z3862,Z461,Z461⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5279 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z1864 108),Z6764,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2875 u127 127),Z7337,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z593,(R (R Z4342 u48 48) u112 112),Z593,Z593⟩,⟨(R u84 Z1227 84),Z5410,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,(R Z6857 u98 98),Z2083,Z2083⟩,⟨(R u108 Z3105 108),(R Z7499 u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R Z7732 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z806 u112 112),(R (R Z4831 u48 48) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u93 Z1479 93),(R (R Z5690 u48 48) u112 112),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2590,(R Z7072 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z329 71),Z3718,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z998 84),(R Z5024 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1659,Z5858,Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7219 u98 98),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z485 106),Z3951,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1128,(R Z5302 u127 127),Z1128,Z1128⟩,⟨Z1909,Z6786,Z1909,Z1909⟩,⟨Z2914,(R Z7390 u52 52),Z2914,Z2914⟩⟩,⟨⟨Z654,(R (R Z4486 u48 48) u112 112),Z654,Z654⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5447 u48 48) u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2210 u44 44),Z6887,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3301 126),(R Z7545 u98 98),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R Z7603 u52 52),(R u1 Z12 1)⟩,⟨(R Z702 u110 110),(R (R Z4651 u48 48) u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1358,Z5495,Z1358,Z1358⟩,⟨Z2336,Z6912,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3564,(R (R Z7761 u28 28) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z856 65),Z4890,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u126 Z1546 126),(R Z5804 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2646,(R Z7128 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z365 71),Z3789,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1018 84),(R Z5199 u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1773,Z6726,Z1773,Z1773⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7256 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4099,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u71 Z1174 71),Z5346,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z6817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7431,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,(R Z7646 u28 28),(R u65 Z28 65)⟩,⟨(R u71 Z739 71),Z4681,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1386,(R Z5620 u107 107),Z1386,Z1386⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6944 u52 52),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z287,Z3616,Z7818,Z287⟩,⟨(R u84 Z902 84),Z4934,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1585,Z5823,Z1585,Z1585⟩,⟨Z2665,Z7157,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z3829,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1064 93),Z5239,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1822,Z6750,Z1822,Z1822⟩,⟨Z2850,(R Z7297 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4286 u48 48) u112 112),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1212,(R (R Z5397 u48 48) u112 112),Z1212,Z1212⟩,⟨Z2036,(R Z6841 u28 28),Z2036,Z2036⟩,⟨(R u57 Z3034 57),(R Z7461 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3447,(R Z7706 u98 98),(R u1 Z44 1)⟩,⟨Z779,Z4781,Z779,Z779⟩,⟨(R u84 Z1431 84),Z5643,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2542 121),(R Z6998 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3661,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z942 u20 20),Z4963,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1642,(R (R (R Z5846 u48 48) u112 112) u127 127),Z1642,Z1642⟩,⟨(R u84 Z2708 84),(R Z7200 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u106 Z470 106),Z3868,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1109,(R (R Z5284 u107 107) u127 127),Z1109,Z1109⟩,⟨Z1888,(R Z6771 u98 98),Z1888,Z1888⟩,⟨Z2888,Z7346,Z2888,Z2888⟩⟩,⟨⟨(R Z625 u29 29),Z4355,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u57 Z1239 57),(R Z5414 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z6866,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u108 Z3117 108),Z7515,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3517,(R Z7738 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z810 u112 112),Z4847,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u93 Z1487 93),Z5699,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z7085 u28 28),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3737,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1002 84),(R (R Z5036 u48 48) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u1 Z1677 1),(R Z5862 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2761,(R Z7225 u52 52),Z2761,Z2761⟩⟩,⟨⟨Z496,(R Z4014 u107 107),Z496,Z496⟩,⟨(R u7 Z1137 7),(R Z5309 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1953 102),Z6792,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2922,Z7400,Z2922,Z2922⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5474 u48 48) u107 107) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6891 u28 28),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3317,Z7558,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R (R Z7610 u52 52) u98 98),(R u1 Z16 1)⟩,⟨(R u7 Z707 7),(R (R Z4658 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1364 u28 28),Z5501,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6922 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3570,(R (R Z7768 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z873,Z4896,Z873,Z873⟩,⟨Z1560,(R (R Z5810 u107 107) u127 127),Z1560,Z1560⟩,⟨Z2651,(R Z7134 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z369 71),Z3805,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1022 84),Z5206,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1788,Z6733,Z1788,Z1788⟩,⟨Z2830,(R Z7265 u98 98),Z2830,Z2830⟩⟩,⟨⟨Z551,Z4195,Z551,Z551⟩,⟨Z1186,(R (R Z5356 u48 48) u112 112),Z1186,Z1186⟩,⟨(R u71 Z2007 71),Z6824,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7437,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,Z7668,(R u65 Z32 65)⟩,⟨(R u71 Z746 71),(R Z4692 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1391,Z5626,Z1391,Z1391⟩,⟨(R (R Z2453 u107 107) u127 127),Z6964,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3627,(R Z7825 u52 52),(R u102 Z291 102)⟩,⟨(R u84 Z906 84),Z4939,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1606,Z5832,Z1606,Z1606⟩,⟨(R u84 Z2696 84),(R Z7178 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z428 65),Z3835,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1077,Z5250,Z1077,Z1077⟩,⟨(R u108 Z1849 108),(R Z6754 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2855,(R Z7318 u52 52),Z2855,Z2855⟩⟩,⟨⟨Z584,Z4291,Z584,Z584⟩,⟨(R u84 Z1219 84),(R (R Z5401 u48 48) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2055 u48 48),(R (R Z6846 u28 28) u52 52),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7467 u98 98),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R Z7711 u98 98),(R u65 Z64 65)⟩,⟨(R Z784 u48 48),(R (R Z4792 u48 48) u112 112),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u84 Z1435 84),Z5648,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2550 121),Z7017,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3668,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z947 84),Z4986,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1651,(R (R Z5850 u48 48) u112 112),Z1651,Z1651⟩,⟨(R u84 Z2712 84),(R Z7207 u98 98),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z477,Z3882,Z477,Z477⟩,⟨Z1116,Z5289,Z1116,Z1116⟩,⟨Z1897,(R Z6777 u52 52),Z1897,Z1897⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7357 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z632,(R (R Z4442 u48 48) u112 112),Z632,Z632⟩,⟨(R u121 Z1265 121),Z5431,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6873,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3208 126),(R Z7524 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨Z163,Z3524,(R (R Z7743 u28 28) u98 98),Z163⟩,⟨(R u1 Z819 1),(R (R Z4876 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5704 u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2629,(R Z7097 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z337 7),Z3754,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1006 84),(R (R Z5040 u48 48) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u65 Z1701 65),Z5869,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2769 u125 125),Z7237,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z503,(R (R Z4024 u48 48) u112 112),Z503,Z503⟩,⟨(R u7 Z1145 7),Z5314,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),Z6803,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨Z2926,Z7408,Z2926,Z2926⟩⟩,⟨⟨Z679,(R Z4611 u107 107),Z679,Z679⟩,⟨Z1325,(R (R Z5481 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R Z7616 u52 52),(R u65 Z20 65)⟩,⟨(R u7 Z716 7),(R (R Z4666 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1372,Z5506,Z1372,Z1372⟩,⟨Z2401,Z6929,Z2401,Z2401⟩⟩,⟨⟨Z258,Z3577,Z7777,Z258⟩,⟨(R Z885 u20 20),(R Z4903 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1572,(R Z5814 u107 107),Z1572,Z1572⟩,⟨Z2657,(R Z7145 u98 98),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),Z3818,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1046,Z5214,Z1046,Z1046⟩,⟨Z1794,(R Z6740 u98 98),Z1794,Z1794⟩,⟨Z2836,Z7273,Z2836,Z2836⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4226 u48 48) u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1198,(R Z5384 u107 107),Z1198,Z1198⟩,⟨(R u71 Z2016 71),Z6830,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R (R Z7445 u28 28) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3428,(R Z7688 u28 28),(R u1 Z36 1)⟩,⟨Z754,(R Z4719 u127 127),Z754,Z754⟩,⟨(R u84 Z1422 84),(R (R Z5633 u48 48) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2515 57),(R Z6982 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3641,Z7834,(R u7 Z304 7)⟩,⟨Z915,Z4947,Z915,Z915⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5838 u48 48) u112 112),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2700,Z7187,Z2700,Z2700⟩⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,⟨(R (R Z1098 u30 30) u54 54),Z5256,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z1853 108),Z6759,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2864,Z7327,Z2864,Z2864⟩⟩,⟨⟨(R u108 Z588 108),(R Z4312 u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1223,Z5406,Z1223,Z1223⟩,⟨(R u102 Z2069 102),Z6850,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7481 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3488,(R Z7716 u52 52),(R Z87 u98 98)⟩,⟨Z796,Z4807,Z796,Z796⟩,⟨Z1443,(R (R Z5680 u48 48) u112 112),Z1443,Z1443⟩,⟨Z2570,(R Z7043 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z325 71),Z3691,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z954,Z4998,Z954,Z954⟩,⟨Z1655,Z5854,Z1655,Z1655⟩,⟨Z2735,Z7214,Z2735,Z2735⟩⟩,⟨⟨(R u106 Z481 106),Z3886,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1124,(R (R Z5295 u48 48) u112 112),Z1124,Z1124⟩,⟨(R u102 Z1902 102),Z6782,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2910,Z7378,Z2910,Z2910⟩⟩,⟨⟨(R u93 Z644 93),Z4461,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5438,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z6883 u52 52),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7530 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3531,(R Z7749 u28 28),(R u84 Z179 84)⟩,⟨(R u65 Z840 65),(R Z4882 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5795 u107 107) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2637 u52 52),Z7106,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3775,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1010 84),(R Z5046 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1715,Z6714,Z1715,Z1715⟩,⟨(R u126 Z2803 126),(R Z7246 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z519,(R Z4046 u127 127),Z519,Z519⟩,⟨(R u71 Z1158 71),Z5321,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R Z6808 u28 28),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨Z2930,(R Z7413 u28 28),Z2930,Z2930⟩⟩,⟨⟨Z684,(R (R Z4624 u48 48) u112 112),Z684,Z684⟩,⟨(R Z1337 u122 122),(R Z5487 u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u46 Z2300 46),Z6900,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3326,(R Z7588 u28 28),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨Z695,Z4640,Z695,Z695⟩,⟨Z1352,(R (R Z5492 u48 48) u112 112),Z1352,Z1352⟩,⟨(R Z2321 u61 61),Z6906,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z189,Z3548,(R Z7756 u28 28),Z189⟩,⟨(R u65 Z851 65),(R (R Z4887 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2643,Z7121,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z362 71),Z3784,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1015 84),(R Z5056 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1768,Z6720,Z1768,Z1768⟩,⟨(R u126 Z2813 126),(R Z7252 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4094 u48 48) u112 112),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u71 Z1169 71),Z5340,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6813,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z7421 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,Z7636,(R u65 Z25 65)⟩,⟨(R u7 Z725 7),(R (R (R Z4672 u48 48) u112 112) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1379,(R Z5597 u127 127),Z1379,Z1379⟩,⟨(R Z2423 u48 48),Z6939,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R Z272 u38 38),Z3613,(R (R Z7810 u52 52) u98 98),(R Z272 u38 38)⟩,⟨Z897,(R Z4928 u107 107),Z897,Z897⟩,⟨(R u93 Z1581 93),(R (R Z5820 u48 48) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2662,Z7152,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z402 1),Z3826,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1056,Z5220,Z1056,Z1056⟩,⟨(R Z1817 u107 107),Z6747,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2842,Z7291,Z2842,Z2842⟩⟩,⟨⟨(R u108 Z576 108),Z4241,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1207 u20 20),Z5392,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2023 71),Z6838,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),(R Z7452 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3443,(R Z7696 u28 28),(R u1 Z41 1)⟩,⟨Z770,Z4776,Z770,Z770⟩,⟨(R u84 Z1428 84),Z5638,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2535 121),(R Z6994 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3649,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z938 u20 20),Z4960,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1637,(R (R Z5843 u48 48) u112 112),Z1637,Z1637⟩,⟨(R u84 Z2705 84),(R Z7194 u98 98),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R Z462 u42 42),Z3863,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1103,(R Z5280 u107 107),Z1103,Z1103⟩,⟨(R Z1867 u98 98),Z6766,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2876 u127 127),Z7340,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z599,(R (R Z4343 u48 48) u112 112),Z599,Z599⟩,⟨Z1228,(R Z5411 u127 127),Z1228,Z1228⟩,⟨(R u57 Z2095 57),(R Z6858 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3107 108),Z7500,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3503,(R (R Z7733 u28 28) u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z807 u112 112),Z4832,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u93 Z1481 93),(R (R Z5691 u48 48) u112 112),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2607 u98 98) u122 122),Z7075,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z3719,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z999 84),(R Z5025 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u1 Z1663 1),(R Z5859 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2755,Z7220,Z2755,Z2755⟩⟩,⟨⟨(R u106 Z486 106),Z3955,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨Z1911,Z6787,Z1911,Z1911⟩,⟨Z2916,Z7391,Z2916,Z2916⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4488 u48 48) u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1288,Z5449,Z1288,Z1288⟩,⟨(R Z2212 u44 44),Z6888,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3303 126),Z7547,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3353,(R Z7605 u98 98),(R u1 Z13 1)⟩,⟨(R Z703 u110 110),(R (R Z4652 u48 48) u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1361,Z5496,Z1361,Z1361⟩,⟨Z2339,Z6916,Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3566,(R Z7762 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z859,Z4891,Z859,Z859⟩,⟨Z1553,(R Z5805 u107 107),Z1553,Z1553⟩,⟨Z2647,(R (R Z7129 u28 28) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z366 71),Z3792,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1019 84),Z5200,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1779,(R Z6729 u52 52),Z1779,Z1779⟩,⟨Z2825,(R Z7257 u98 98),Z2825,Z2825⟩⟩,⟨⟨Z546,Z4100,Z546,Z546⟩,⟨(R u71 Z1175 71),Z5347,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z6819 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7432 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R Z7649 u28 28),(R u65 Z29 65)⟩,⟨(R u71 Z740 71),Z4683,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1388,(R Z5621 u107 107),Z1388,Z1388⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6957 u52 52),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3617,Z7820,(R u102 Z288 102)⟩,⟨(R u84 Z903 84),Z4935,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u93 Z1590 93),Z5824,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2693,Z7166,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z422 65),Z3830,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1067 93),(R (R Z5240 u48 48) u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1825,Z6751,Z1825,Z1825⟩,⟨Z2851,(R Z7299 u98 98),Z2851,Z2851⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4287 u48 48) u112 112),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1213 84),(R (R Z5398 u48 48) u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6842 u28 28),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z3046 121),(R Z7462 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3449,(R Z7707 u98 98),(R u1 Z45 1)⟩,⟨(R Z780 u48 48),Z4782,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1432,Z5645,Z1432,Z1432⟩,⟨(R u121 Z2544 121),(R Z7000 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3663,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z943,Z4964,Z943,Z943⟩,⟨Z1644,(R (R Z5847 u48 48) u112 112),Z1644,Z1644⟩,⟨Z2709,Z7201,Z2709,Z2709⟩⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,⟨Z1110,(R (R Z5285 u48 48) u112 112),Z1110,Z1110⟩,⟨(R Z1893 u38 38),Z6772,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7347,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4359,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u57 Z1244 57),Z5415,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),(R Z6867 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3119 u122 122),(R Z7520 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3519,(R (R Z7739 u28 28) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z811,(R (R (R Z4869 u48 48) u107 107) u112 112),Z811,Z811⟩,⟨(R u93 Z1490 93),(R Z5701 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z7087 u98 98),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩⟩,⟨⟨Z334,Z3739,Z334,Z334⟩,⟨(R u84 Z1003 84),(R (R Z5037 u48 48) u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1680,Z5864,Z1680,Z1680⟩,⟨Z2764,Z7227,Z2764,Z2764⟩⟩,⟨⟨Z497,(R (R Z4021 u48 48) u112 112),Z497,Z497⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1954 102),Z6795,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2923,(R Z7401 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5475 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6892,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3318,(R Z7564 u52 52),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R Z7611 u98 98),(R u1 Z17 1)⟩,⟨(R u7 Z710 7),(R (R Z4659 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1365 u28 28),(R Z5502 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6923,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3572,(R Z7769 u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨Z881,Z4898,Z881,Z881⟩,⟨Z1562,(R Z5811 u107 107),Z1562,Z1562⟩,⟨Z2652,(R (R Z7135 u28 28) u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z370 71),Z3806,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1023,(R Z5207 u127 127),Z1023,Z1023⟩,⟨Z1790,Z6735,Z1790,Z1790⟩,⟨Z2832,(R Z7267 u98 98),Z2832,Z2832⟩⟩,⟨⟨Z557,Z4221,Z557,Z557⟩,⟨Z1191,Z5358,Z1191,Z1191⟩,⟨(R u71 Z2010 71),(R Z6827 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7441,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R Z7671 u52 52),(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z4696,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1392,Z5629,Z1392,Z1392⟩,⟨Z2507,(R Z6972 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u102 Z292 102),Z3632,(R Z7830 u52 52),(R u102 Z292 102)⟩,⟨Z907,Z4944,Z907,Z907⟩,⟨Z1614,(R Z5834 u127 127),Z1614,Z1614⟩,⟨Z2697,Z7181,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z430 65),Z3837,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1079,(R (R Z5251 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1850,(R Z6756 u98 98),Z1850,Z1850⟩,⟨Z2857,Z7320,Z2857,Z2857⟩⟩,⟨⟨(R u108 Z585 108),Z4292,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1220 84),(R (R (R Z5402 u48 48) u112 112) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2057 102),(R Z6847 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3071,Z7469,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3470,Z7712,(R u65 Z66 65)⟩,⟨Z785,Z4793,Z785,Z785⟩,⟨(R u84 Z1437 84),Z5650,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2551 121),(R Z7020 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3670,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z948 84),Z4987,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1652,(R (R (R Z5851 u48 48) u112 112) u127 127),Z1652,Z1652⟩,⟨Z2713,Z7210,Z2713,Z2713⟩⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,⟨Z1118,(R (R Z5292 u48 48) u112 112),Z1118,Z1118⟩,⟨(R u102 Z1898 102),Z6778,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2905,(R Z7359 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4443 u48 48) u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5435,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2126 121),Z6875,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7526 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3527,(R (R Z7745 u28 28) u98 98),(R Z164 u20 20)⟩,⟨(R u1 Z823 1),Z4877,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5706 u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2632,(R Z7099 u98 98),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3756,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1007 84),(R (R (R Z5041 u48 48) u112 112) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1703 65),(R Z5871 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2770 u125 125),(R Z7240 u98 98),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,⟨(R u7 Z1146 7),Z5315,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),(R Z6804 u52 52),(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨Z2927,(R Z7409 u52 52),Z2927,Z2927⟩⟩,⟨⟨Z680,(R (R Z4619 u107 107) u127 127),Z680,Z680⟩,⟨Z1326,Z5482,Z1326,Z1326⟩,⟨(R u46 Z2296 46),Z6896,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3323,(R Z7580 u98 98),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7617,(R u65 Z21 65)⟩,⟨(R u7 Z719 7),(R (R Z4667 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1373,(R Z5508 u127 127),Z1373,Z1373⟩,⟨Z2413,Z6931,Z2413,Z2413⟩⟩,⟨⟨Z268,Z3579,(R Z7780 u52 52),Z268⟩,⟨(R u84 Z891 84),Z4921,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1574 u29 29),(R (R Z5816 u107 107) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2658,(R Z7146 u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),Z3822,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1049 u29 29),(R (R Z5215 u48 48) u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1813 u107 107),Z6741,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2837,Z7275,Z2837,Z2837⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4227 u48 48) u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1202,(R Z5385 u107 107),Z1202,Z1202⟩,⟨(R u71 Z2018 71),(R Z6831 u98 98),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z7446 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3430,(R (R Z7689 u28 28) u98 98),(R u1 Z37 1)⟩,⟨Z758,(R Z4727 u127 127),Z758,Z758⟩,⟨Z1423,(R (R Z5634 u48 48) u112 112),Z1423,Z1423⟩,⟨(R u57 Z2516 57),Z6985,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3642,(R Z7835 u52 52),(R u7 Z305 7)⟩,⟨Z917,Z4949,Z917,Z917⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5839 u48 48) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2701 84),Z7189,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z443,Z3859,Z443,Z443⟩,⟨(R Z1099 u54 54),(R Z5257 u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u108 Z1861 108),Z6761,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2872 u127 127),Z7329,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u108 Z590 108),Z4320,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1224,(R Z5407 u127 127),Z1224,Z1224⟩,⟨(R u102 Z2072 102),Z6851,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7486 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7724,Z88⟩,⟨Z798,Z4809,Z798,Z798⟩,⟨(R u93 Z1475 93),(R (R Z5687 u48 48) u112 112),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7045 u98 98),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3692,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z958,(R Z5001 u127 127),Z958,Z958⟩,⟨Z1656,Z5855,Z1656,Z1656⟩,⟨(R (R Z2740 u54 54) u61 61),Z7216,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z482 106),Z3923,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1125,(R (R Z5296 u48 48) u112 112),Z1125,Z1125⟩,⟨(R u102 Z1903 102),(R Z6783 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2911,Z7380,Z2911,Z2911⟩⟩,⟨⟨Z647,Z4463,Z647,Z647⟩,⟨(R u121 Z1276 121),Z5439,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z6884,Z2200,Z2200⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7539 u98 98),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3534,(R Z7751 u28 28),(R u84 Z181 84)⟩,⟨(R u65 Z843 65),(R (R Z4883 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2638 u52 52),(R Z7110 u98 98),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3776,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1011 84),Z5047,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6715,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7247,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z522,Z4053,Z522,Z522⟩,⟨(R u71 Z1161 71),Z5322,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z6809,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z7415 u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z686,Z4627,Z686,Z686⟩,⟨(R Z1338 u122 122),(R (R Z5488 u48 48) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2304 46),Z6901,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3328,(R (R Z7589 u28 28) u98 98),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38779 ok38779)
