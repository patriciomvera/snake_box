import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 7674521149379438624776) (lf 57349)) (node (lf 15235063971) (lf 13422878792) (lf 7674755369545411149892) (lf 15235063971)) (node (lf 954873085387358340) (lf 94563771777068) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 125909316706469) (lf 8634085142770878251080) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13490069641) (lf 3244369) (lf 7453151215494289850380) (lf 13490069641)) (node (lf 102816082649251) (lf 1053967664244621323) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 102259682132020) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355080093896) (lf 1035947767908483158) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1712273) (lf 3383707) (lf 6125057705276382412822) (lf 1712273)) (node (lf 26941189365801) (lf 900805692481929244) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 954873077803057206) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 666609718919331852) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539944263818) (lf 102258474123275) (lf 1071957877390688292) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 116553870131240) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 128655343566906) (lf 6510321749) (lf 6510321749)) (node (lf 2105537) (lf 1103486374122078256) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597573) (lf 3211569) (lf 6494001586253917896712) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 136348502523980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 105564659515436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 14227767372) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 3162463) (lf 6493992581253686394892) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 85765396955164) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 109956934729780) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458690218) (lf 1117021358502264918) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7748434236364146507923) (lf 85771235803164) (lf 7674737329858134196246) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 8265096193911231774748) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1035944469373550646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 1103490770289606676) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684861589) (lf 125351036878859) (lf 999900283486847014) (lf 12684861589)) (node (lf 175926223028272) (lf 1026926274868150312) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690001951) (lf 8412670166292385923136) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 134705745166440) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 7453277314084833198088) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1117009264881107028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 8265096202707324796972) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526567) (lf 1053965465221333068) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 3457383) (lf 8560081960708442816524) (lf 647215)) (node (lf 130304007577741) (lf 8633850931400998748188) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 981901273039798324) (lf 14027448523) (lf 14027448523)) (node (lf 61030076833839) (lf 125359358771296) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117108525670533) (lf 9328574504) (lf 7453277323980437848090) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 123155772080156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967253) (lf 15033172022) (lf 8120967253) (lf 8120967253)) (node (lf 1007707) (lf 101166076616740) (lf 1007707) (lf 1007707))) (node (node (lf 10671579287) (lf 119852807667723) (lf 999900283755282474) (lf 10671579287)) (node (lf 5570601027) (lf 981901273039798312) (lf 5570601027) (lf 5570601027)) (node (lf 15101321425) (lf 8634103152771341254720) (lf 15101321425) (lf 15101321425)) (node (lf 3260687) (lf 1103512766159634536) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3260741) (lf 7453376393276635529224) (lf 1105927)) (node (lf 57727649128457) (lf 1026940568519524363) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 8634085127377715462188) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 8265123246295321624660) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842271574581133446) (lf 3252619) (lf 7305658332095684329492) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 954848888547098652) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 15033172020) (lf 123709085524113) (lf 123709085524113)) (node (lf 974947) (lf 1103458883646619656) (lf 974947) (lf 974947))) (node (node (lf 1515657) (lf 327691) (lf 7010528450110397169700) (lf 1515657)) (node (lf 105015911276699) (lf 981879282806915112) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 1008908577555447866) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153055660864929980) (lf 882796794684669990) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 15101075613) (lf 981886979388424203) (lf 891820490707484740) (lf 15101075613)) (node (lf 55530505183301) (lf 14630469672) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772475619) (lf 8412670170690432434248) (lf 15772475619) (lf 15772475619)) (node (lf 3244315) (lf 6051198663690790535176) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548869) (lf 3522857) (lf 7453178234893030866952) (lf 548869)) (node (lf 12013887651) (lf 9060401228) (lf 8560289157077627813956) (lf 12013887651)) (node (lf 1026937276696404100) (lf 1116987273641361452) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 130307497435301) (lf 8634103157169387765832) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 221195) (lf 3539285) (lf 8781316788803793485836) (lf 221195)) (node (lf 6862972516324592599178) (lf 15436144742) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981897982089117834) (lf 1053944574500094004) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076604459) (lf 1026943867054456918) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 85770967089180) (lf 828753600967917590) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 109961632350236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933397) (lf 1053952271081603126) (lf 5704933397) (lf 5704933397)) (node (lf 991349) (lf 765688910721662988) (lf 991349) (lf 991349))) (node (node (lf 15944730714125) (lf 9060319284) (lf 7674755351953225105444) (lf 15944730714125)) (node (lf 34638576148511) (lf 128649974431784) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820701) (lf 8265042170506912530496) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 936845487368699952) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3391797) (lf 7453232278088559411208) (lf 1204363)) (node (lf 125355869642914) (lf 116557561380948) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 8265042159511796252716) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 125351037157452) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 8560027917512914272268) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 85767007567900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114897932) (lf 13422362676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 8634085152666482901082) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465157) (lf 1026906483658555403) (lf 6272640667264605274138) (lf 29139004465157)) (node (lf 3959873587) (lf 981870486714236956) (lf 3959873587) (lf 3959873587)) (node (lf 6376054807) (lf 123151745466422) (lf 6376054807) (lf 6376054807)) (node (lf 2023655) (lf 101165137092630) (lf 2023655) (lf 2023655))) (node (node (lf 8117414155484147122316) (lf 425995) (lf 7305793449980110340134) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 109956934729768) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 1026926274868330560) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227913) (lf 1103490773510832196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3309887) (lf 8781442887394336833544) (lf 4630683653)) (node (lf 126455045701766) (lf 123154631229526) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729259970569) (lf 116559775957036) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143297191) (lf 15301640268) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 3441003) (lf 7453376395475658784780) (lf 1302673)) (node (lf 8707709976289488486564) (lf 900805692213329948) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1117009263874179124) (lf 13893198023) (lf 13893198023)) (node (lf 13503516619794991923246) (lf 128657893703776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256632915856606773254) (lf 9328754728) (lf 999900282681540634) (lf 10256632915856606773254)) (node (lf 1531963) (lf 9150611967044938924060) (lf 1531963) (lf 1531963)) (node (lf 1549291054145634376) (lf 1117018059967332406) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 893021) (lf 1103492970386636836) (lf 893021) (lf 893021))) (node (node (lf 14966579351) (lf 123154631229494) (lf 936849889374634032) (lf 14966579351)) (node (lf 13624713411) (lf 1053958868151468072) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 136352327729216) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195157) (lf 5682227753418909384712) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3227975) (lf 7674755336560062316552) (lf 581639)) (node (lf 1400875) (lf 14630469643) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 9150611975841031946284) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500738601) (lf 9150566961834990714964) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957261) (lf 3449251) (lf 7305703368091958116372) (lf 5435957261)) (node (lf 11879702699) (lf 1026906483658768412) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751184) (lf 15435874356) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007667) (lf 1103478674856214536) (lf 1007667) (lf 1007667))) (node (node (lf 50031738724379) (lf 94563100622859) (lf 8560054952304818077732) (lf 50031738724379)) (node (lf 855787295844221082) (lf 11543085096) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 8634031091878768312378) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248805055) (lf 1044926381270302758) (lf 17248805055) (lf 17248805055))) (node (node (lf 15101075601) (lf 12482723851) (lf 936857586492899398) (lf 15101075601)) (node (lf 97926090784102505085681668) (lf 15033172008) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442787) (lf 9150539933640156676168) (lf 15772442787) (lf 15772442787)) (node (lf 3391773) (lf 7305577260705321746440) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 6493992579054663139336) (lf 286739)) (node (lf 29139809902627) (lf 123151745384459) (lf 8781587036667273412678) (lf 29139809902627)) (node (lf 98531217785703672605851654) (lf 11543167020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 128656283091016) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1269899) (lf 3277145) (lf 7453160222693544607756) (lf 1269899)) (node (lf 8633913991695749628042) (lf 15704342539) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 954868679756480564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245323) (lf 1117015860944044118) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10403094675) (lf 85771235541020) (lf 828755799991205910) (lf 10403094675)) (node (lf 106114751766673) (lf 981870486714155036) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704818709) (lf 123151745384502) (lf 5704818709) (lf 5704818709)) (node (lf 2040053) (lf 1103490769752735756) (lf 2040053) (lf 2040053))) (node (node (lf 10478164980977407000588) (lf 116553870114827) (lf 7305703377987562766374) (lf 10478164980977407000588)) (node (lf 11732412989545260630046) (lf 954865381221548072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853149) (lf 954868679756578880) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 1103512762401538096) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3522869) (lf 6494019600652427411464) (lf 1597587)) (node (lf 125355869642884) (lf 1026937272333533268) (lf 125355869642884) (lf 125355869642884)) (node (lf 40136939708425) (lf 954857684640301100) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643271) (lf 1008926169741606988) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 774704907278172292) (lf 3514795) (lf 7674593209172499939340) (lf 774704907278172292)) (node (lf 103915460059301) (lf 1026906483658653724) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 119852807847988) (lf 6376005711) (lf 6376005711)) (node (lf 7315693645) (lf 125358956118106) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981046450943836164) (lf 10470088732) (lf 6494019610548032061466) (lf 10182981046450943836164)) (node (lf 29140480991253) (lf 10469687324) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 704566) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456441) (lf 936833392740794394) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375596059) (lf 109960223064118) (lf 8560181054193896308774) (lf 6375596059)) (node (lf 12953559225) (lf 13422362664) (lf 12953559225) (lf 12953559225)) (node (lf 15101321375) (lf 8634058116775067467840) (lf 15101321375) (lf 15101321375)) (node (lf 3178765) (lf 1044943973456347206) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 1044936277747367944) (lf 11074084997)) (node (lf 22542605918217) (lf 128652189450326) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028745) (lf 1026915279752052780) (lf 7047028745) (lf 7047028745)) (node (lf 8781695141208057757862) (lf 15704342604) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433739) (lf 3285391) (lf 8781559983183671934988) (lf 1433739)) (node (lf 8707709976289488437388) (lf 981870486713958428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 128649974693940) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 128658162139236) (lf 16040943823) (lf 16040943823))) (node (node (lf 86871553228934) (lf 5771689995) (lf 7674755346455666966554) (lf 86871553228934)) (node (lf 11585104751532957909034) (lf 94561490010152) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794139) (lf 1117021358502264886) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 1044925281758674980) (lf 2105565) (lf 2105565))) (node (node (lf 15100797085) (lf 128652189450294) (lf 7674728336952530599984) (lf 15100797085)) (node (lf 14161600707) (lf 123151745466408) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1008916274136842312) (lf 7181492323) (lf 7181492323)) (node (lf 3162391) (lf 6493884492663606050824) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3162443) (lf 6051198665889813790732) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1035951068658057312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 136350985551916) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282196222757367775272) (lf 9150593983432754987092) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9731940489) (lf 3219847) (lf 1044936278552674324) (lf 9731940489)) (node (lf 11745452199) (lf 7379562406379015110684) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 102260353220662) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 1103490769484300296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 1008900880973791243) (lf 7305703376888051138596) (lf 102815008792731)) (node (lf 12953559227) (lf 116553870114856) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253867162) (lf 8265123232001670463546) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16040845503) (lf 1103489672254357546) (lf 16040845503) (lf 16040845503))) (node (node (lf 2885984291) (lf 1008911876090232843) (lf 999910180299456586) (lf 2885984291)) (node (lf 117111478853827) (lf 1117018059967332392) (lf 117111478853827) (lf 117111478853827)) (node (lf 55531981545509) (lf 1053952271081717832) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359011) (lf 8559955857719852957704) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 7453223270889304653832) (lf 1106053)) (node (lf 55528357437477) (lf 128652189450316) (lf 55528357437477) (lf 55528357437477)) (node (lf 113812943986883) (lf 7822284272944942678060) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273482279) (lf 981901273039798348) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 24740957921293) (lf 3440987) (lf 6493947545257412608012) (lf 24740957921293)) (node (lf 24741897609229) (lf 16644104312) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140421) (lf 1026926274868150324) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407411962059) (lf 1117018059967332438) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013723795) (lf 85771235721244) (lf 855785094336987158) (lf 12013723795)) (node (lf 864788446912544912) (lf 10469605404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 136347495530550) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 1044912087619141644) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684861595) (lf 119852807651339) (lf 882806693175001126) (lf 12684861595)) (node (lf 12819325103) (lf 1053944574500093992) (lf 12819325103) (lf 12819325103)) (node (lf 1008927827197329564) (lf 1053947873035124800) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3318163) (lf 108864000188486) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3522871) (lf 8781415865796572561416) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1053958870366240852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 1053936877918847020) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 14630469708) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647185) (lf 3457381) (lf 8560054939110678544396) (lf 647185)) (node (lf 103915728511141) (lf 774704901304713244) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 128649974612020) (lf 7449731147) (lf 7449731147)) (node (lf 15906726061) (lf 9150639022727563657306) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670547) (lf 9060122664) (lf 7305676349792728727578) (lf 117108525670547)) (node (lf 11363716796102272647188) (lf 8634058096983858167836) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510272585) (lf 1117012562409111606) (lf 6510272585) (lf 6510272585)) (node (lf 1153058410315284664) (lf 1103475378200330276) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302683) (lf 116557561364534) (lf 7453277332776530870314) (lf 1302683)) (node (lf 9445602264933595545776) (lf 125351037075496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 8634085138372831739968) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 1103512764146368586) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7453367386077380771848) (lf 13221601413)) (node (lf 57727112241161) (lf 136348502523990) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 1116987273641639980) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1035944469373567060) (lf 1908841) (lf 1908841))) (node (node (lf 1695879) (lf 3359091) (lf 6493992585651732906004) (lf 1695879)) (node (lf 4228259887) (lf 10469408796) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1053962166686400564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1076488969238724782) (lf 136354877866086) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1515671) (lf 126453166161960) (lf 7305658340891777351716) (lf 1515671)) (node (lf 105016045559979) (lf 900814488306286632) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 8265042167208377647162) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007229) (lf 101166210785318) (lf 2007229) (lf 2007229))) (node (node (lf 1581213) (lf 136348770959414) (lf 7674755358550294872112) (lf 1581213)) (node (lf 8338874188302428700867) (lf 704552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 1117002666804346952) (lf 15504023779) (lf 15504023779)) (node (lf 3293463) (lf 8190984947447971807240) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605864921497911300) (lf 3457357) (lf 828743704692031500) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 15033524320) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979623499) (lf 5771804724) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899593) (lf 9150611997831264501844) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187977) (lf 3441021) (lf 8191291198819703324692) (lf 1187977)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1008911876090232886) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 1103509461182251016) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 11543863340) (lf 8560081973902582349860) (lf 120409073901723)) (node (lf 12953559197) (lf 426024) (lf 12953559197) (lf 12953559197)) (node (lf 6510321755) (lf 8634085135074296856634) (lf 6510321755) (lf 6510321755)) (node (lf 140753462083774) (lf 1044928580293558314) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 87650737709102135901454371) (lf 954873081225707592) (lf 1071984267011932264) (lf 87650737709102135901454371)) (node (lf 117111478853765) (lf 16643981352) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678058756990325784612) (lf 8412697192288196706376) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162407) (lf 6272568599774962565128) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 6051225685288554807304) (lf 90117)) (node (lf 11476983971) (lf 13422911560) (lf 8560199085085080240196) (lf 11476983971)) (node (lf 1026930679425286276) (lf 981879282806980652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 123158724870216) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 900799099506311300) (lf 3342673) (lf 7674512144379207122956) (lf 900799099506311300)) (node (lf 129204361715875) (lf 15301927012) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509461699) (lf 954865381221548084) (lf 129206509461699) (lf 129206509461699)) (node (lf 136355080077512) (lf 1053962166686400598) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14027202705) (lf 9060024331) (lf 6272631657866327261206) (lf 14027202705)) (node (lf 35737416622125) (lf 7822320292945868685340) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 109956934729782) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1103472078054785036) (lf 1859763) (lf 1859763))) (node (node (lf 8043618171440365453450) (lf 102263909990452) (lf 7305793448880598712356) (lf 8043618171440365453450)) (node (lf 35738356211759) (lf 5771804712) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 136351925076026) (lf 6510321741) (lf 6510321741)) (node (lf 17249018081) (lf 1103489672657010736) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204359) (lf 3244337) (lf 828753600028393480) (lf 1204359)) (node (lf 125905692565667) (lf 136348770959436) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 900814488574951468) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 65428391780423) (lf 1117009263874179148) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017453136196747268) (lf 3211615) (lf 7010501415318493364236) (lf 81000834017453136196747268)) (node (lf 11068262641749675245580) (lf 85765531172892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939109294114947140) (lf 1008916274136809524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1071986469458493610) (lf 16643981398) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1220629) (lf 981870486713761803) (lf 6272631660065350516762) (lf 1220629)) (node (lf 3959857203) (lf 8634031075386093895708) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653250196) (lf 14227767350) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986667575) (lf 1103509461987557396) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832345237) (lf 125353654517812) (lf 1044936279760633894) (lf 14832345237)) (node (lf 21475369022) (lf 1053947873035026472) (lf 21475369022) (lf 21475369022)) (node (lf 52232909938767) (lf 8634031095177303195712) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 127555697860712) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 7674638242969750470664) (lf 2483134469)) (node (lf 127005338427555) (lf 1117009265149542484) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120437257) (lf 8412670155297269645356) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 15033172044) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 3228009) (lf 909828289194442764) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 94568469331996) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 1008922871206674484) (lf 14027448519) (lf 14027448519)) (node (lf 13503516619794991923246) (lf 9150612004428334268512) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954848892909928580) (lf 102263909990440) (lf 7674638252865355120666) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 9150593952646429409308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120868937) (lf 1117015860944044086) (lf 8120868937) (lf 8120868937)) (node (lf 1007675) (lf 1103489671851704356) (lf 1007675) (lf 1007675))) (node (node (lf 12819095707) (lf 119856096297014) (lf 1044936280029069354) (lf 12819095707)) (node (lf 5033746499) (lf 1008922871206674472) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 125357211287616) (lf 17248821471) (lf 17248821471)) (node (lf 3293455) (lf 1071984262918291560) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 3342661) (lf 7674737322161552801800) (lf 73735)) (node (lf 10920940892388331929636) (lf 1026940571136852058) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128106595131529) (lf 123156845821996) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500754985) (lf 8412697198885266473044) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3375481) (lf 7674593213570546450452) (lf 1187857)) (node (lf 4228243495) (lf 85767678771228) (lf 4228243495) (lf 4228243495)) (node (lf 123159329751240) (lf 1117015860944044084) (lf 123159329751240) (lf 123159329751240)) (node (lf 974899) (lf 1103463281693196296) (lf 974899) (lf 974899))) (node (node (lf 101165137297544) (lf 1138728) (lf 7305676355290286866468) (lf 101165137297544)) (node (lf 105015911211163) (lf 1008900880973791272) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 12482871354) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249001695) (lf 1103490771497566246) (lf 17249001695) (lf 17249001695))) (node (node (lf 1581201) (lf 1026922976333217803) (lf 936856486981271620) (lf 1581201)) (node (lf 55531042054213) (lf 1117012562409111592) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 8486457146985404858440) (lf 15504007363) (lf 15504007363)) (node (lf 3277083) (lf 6124985639985762959368) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 7674539163777948139528) (lf 155659)) (node (lf 15235113123) (lf 9328836684) (lf 8781695121958818873412) (lf 15235113123)) (node (lf 1630279) (lf 94563771793452) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 125357748158536) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 352267) (lf 3178841) (lf 5682272791614206427148) (lf 352267)) (node (lf 8633859947400709554314) (lf 15435874315) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053955576127045770) (lf 12482723892) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 109412288176133265261609034) (lf 1035951066443415638) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5570207763) (lf 85765396856843) (lf 7674593214670058078230) (lf 5570207763)) (node (lf 11215841098488869093392) (lf 9150485866255372320796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 13422362678) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 1103478675124649996) (lf 958565) (lf 958565))) (node (node (lf 1279038238836817932) (lf 5100699659) (lf 828755801064947750) (lf 1279038238836817932)) (node (lf 96111964126363120197550110) (lf 442408) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241755165) (lf 8633977051981774651456) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 1103496269726875696) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3424565) (lf 7674593206973476683784) (lf 1335435)) (node (lf 1026915284114751620) (lf 981901273039798283) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 8412616112101741101100) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118569510) (lf 128649974693964) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 702640716170477700) (lf 3342687) (lf 6272640659568023879692) (lf 702640716170477700)) (node (lf 97318390292645) (lf 954848888546983964) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1117002666804314164) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 123159932829786) (lf 7315742821) (lf 7315742821))) (node (node (lf 46732801187861) (lf 1026906486276390940) (lf 828753601236353050) (lf 46732801187861)) (node (lf 12550824099) (lf 1008892084881113116) (lf 12550824099) (lf 12550824099)) (node (lf 7986667591) (lf 125351037157430) (lf 7986667591) (lf 7986667591)) (node (lf 2039929) (lf 1103509462121775126) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1138740) (lf 7674728331454972461094) (lf 1302559)) (node (lf 12953575609) (lf 1008916274136809512) (lf 12953575609) (lf 12953575609)) (node (lf 15101321435) (lf 12885606464) (lf 15101321435) (lf 15101321435)) (node (lf 3260681) (lf 1103509465208782916) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 882806691161735176) (lf 4630814725)) (node (lf 126455515504774) (lf 125353386082390) (lf 126455515504774) (lf 126455515504774)) (node (lf 7047094345) (lf 9150539918246993887276) (lf 7047094345) (lf 7047094345)) (node (lf 135805189808295) (lf 1117018059967332428) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 3457387) (lf 7674737324360576057356) (lf 1433745)) (node (lf 8707655931444491223180) (lf 85767007666204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 123151745466420) (lf 14966972619) (lf 14966972619)) (node (lf 16040943847) (lf 9150639026026098540640) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256777031044682629126) (lf 116557292929064) (lf 1044936278955327514) (lf 10256777031044682629126)) (node (lf 34638576115739) (lf 126454307012636) (lf 34638576115739) (lf 34638576115739)) (node (lf 1549304248285167688) (lf 15435874358) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1711434936395595868) (lf 909817292937314340) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14966841503) (lf 125353386082358) (lf 999900284157935664) (lf 14966841503)) (node (lf 14161584323) (lf 14227767336) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 954873077803089992) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 6051162634893771505672) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122439) (lf 3260743) (lf 8560226073697495678984) (lf 1122439)) (node (lf 58826892337187) (lf 14630871130) (lf 58826892337187) (lf 58826892337187)) (node (lf 8560226109437932765320) (lf 126455380754476) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 57731139051561) (lf 8412724220483030745172) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288473609) (lf 3473785) (lf 7674638249566820237332) (lf 3288473609)) (node (lf 11879702695) (lf 10469425180) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 15704342580) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 811091) (lf 134702523547656) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 954857684640038923) (lf 828759099465662500) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 1116987273641295912) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 116560715481146) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577847519) (lf 1103512761730449446) (lf 16577847519) (lf 16577847519))) (node (node (lf 1008911880251736208) (lf 12483387450) (lf 999907981276201030) (lf 1008911880251736208)) (node (lf 97926681079912863791333380) (lf 1117015860944044072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 981894675970048072) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 7453151213295266594824) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3326251) (lf 828752500516749320) (lf 548883)) (node (lf 29140078338083) (lf 123154631229516) (lf 8560289158177139441734) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 1116987273641377836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 9150639012831959007304) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1400971) (lf 3342681) (lf 6051225687487578062860) (lf 1400971)) (node (lf 1417261) (lf 15704612970) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 105558888153140) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245291) (lf 1035953265466703958) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013707411) (lf 837755296490422283) (lf 7305703369191469744150) (lf 12013707411)) (node (lf 864788446912544912) (lf 1008892084881031196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726246480931749908) (lf 125351037075510) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007269) (lf 1103492968776024076) (lf 2007269) (lf 2007269))) (node (node (lf 1279072873654419468) (lf 9060401204) (lf 7453277330577507614758) (lf 1279072873654419468)) (node (lf 12953575611) (lf 102260353220648) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 105558888251456) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 104465953677374) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3359031) (lf 7231889363602151653384) (lf 1597603)) (node (lf 1368103) (lf 1026937269984591883) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 94563771973676) (lf 5436416071) (lf 5436416071)) (node (lf 128108608643239) (lf 1026940568519524428) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 139275) (lf 3375461) (lf 828755799320117260) (lf 139275)) (node (lf 95119232770189) (lf 1053928081825529884) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 123151745384500) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 126458467762266) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981059645083369476) (lf 10469212171) (lf 828755800259641370) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 1116978477548617756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510272597) (lf 136347495612470) (lf 6510272597) (lf 6510272597)) (node (lf 141303956185273) (lf 1103509462390210586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228112407) (lf 5100716043) (lf 7674755353052736733222) (lf 4228112407)) (node (lf 12953559217) (lf 116553870311464) (lf 12953559217) (lf 12953559217)) (node (lf 14967070927) (lf 119859653066816) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 1103512763877933126) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 7231979435594699227144) (lf 13221568645)) (node (lf 57727112241189) (lf 1106006) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1035922479141011500) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076843046387410583718) (lf 16643981388) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695883) (lf 3309935) (lf 6493929535256949604372) (lf 1695883)) (node (lf 1433647) (lf 1008892084880834588) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 704564) (lf 16040845519) (lf 16040845519)) (node (lf 16040943791) (lf 9150639028225121796196) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237141) (lf 123151745089547) (lf 6272640672762163413028) (lf 1237141)) (node (lf 11585104751532957909018) (lf 94561624227880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398212635) (lf 16643981366) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105533) (lf 1103512761596231716) (lf 2105533) (lf 2105533))) (node (node (lf 1581215) (lf 1105974) (lf 7674737344151785357360) (lf 1581215)) (node (lf 15235342531) (lf 125351037157416) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 1026930672914759752) (lf 6913024067) (lf 6913024067)) (node (lf 3211543) (lf 7231754255613330292744) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3195211) (lf 6124985642184786214924) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1053965467436007520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 102258474139700) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 8486529211176512684116) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187981) (lf 3375485) (lf 7674728321559367811092) (lf 1187981)) (node (lf 12819226795) (lf 864776895462899740) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 12482723894) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 1103492968507588616) (lf 2023669) (lf 2023669))) (node (node (lf 102814874558611) (lf 1026915282369413164) (lf 7453277329477995986980) (lf 102814874558611)) (node (lf 12685107373) (lf 5771788328) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 8412697184591615311930) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140753999085790) (lf 1103490771766001706) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 3422855203) (lf 12886007872) (lf 1044946176573243466) (lf 3422855203)) (node (lf 125907571876035) (lf 15435874344) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 13422477384) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 8781316786604770230280) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 7674584199774221926408) (lf 1138821)) (node (lf 55528894308389) (lf 1105996) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486189767) (lf 8265006130714777223212) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616135) (lf 1008922871206674508) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 3473755) (lf 828747003226963980) (lf 42334217805837)) (node (lf 59926403964965) (lf 16643981323) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 12885426228) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 15435874390) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161207443) (lf 954848888546885643) (lf 891813891356016662) (lf 14161207443)) (node (lf 105564995960976) (lf 1116978477548535836) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098999269653364932) (lf 981901273039798326) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147479) (lf 1103472078591655956) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186381) (lf 119856096297012) (lf 891813892429758502) (lf 103914386186381)) (node (lf 12819325087) (lf 12482723880) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 12885524544) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 134703731900490) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 828759097586614280) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 14228185172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 11543347244) (lf 4899528713) (lf 4899528713)) (node (lf 135805324288199) (lf 1117012562409111628) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385035) (lf 3539301) (lf 7453277316283856453644) (lf 385035)) (node (lf 97318390243469) (lf 774704902915325980) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 622644) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 136354072559706) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312389) (lf 3489988619) (lf 7453250302382673575962) (lf 10537312389)) (node (lf 1387172460461588500) (lf 119857237147676) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120967255) (lf 1026943867054456886) (lf 8120967255) (lf 8120967255)) (node (lf 1121531563521933496) (lf 1103478676735262756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302679) (lf 9060401206) (lf 8560081977201117233194) (lf 1302679)) (node (lf 1597507) (lf 622632) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 123158187999296) (lf 6510338129) (lf 6510338129)) (node (lf 3162383) (lf 1103509466014089296) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 7674728314962298044424) (lf 11074183301)) (node (lf 26940786647049) (lf 136348770959446) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 8634058105779951190060) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 1053958868151484500) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 3391859) (lf 7674584206371291693076) (lf 1433759)) (node (lf 7449485359) (lf 1116978477548339228) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 14630469684) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 136355146301546) (lf 958563) (lf 958563))) (node (node (lf 1220745) (lf 128652189450280) (lf 7453232293481722200100) (lf 1220745)) (node (lf 105016045559963) (lf 94563100622888) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 109963645616186) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1941725) (lf 134702523793446) (lf 1941725) (lf 1941725))) (node (node (lf 1843357) (lf 864793387331960843) (lf 891817192172601406) (lf 1843357)) (node (lf 1613893) (lf 136347495612456) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 954873077937373256) (lf 15772459235) (lf 15772459235)) (node (lf 3326231) (lf 8781280757807751200776) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205152082650513412) (lf 3490125) (lf 7010429357724455305228) (lf 9740205152082650513412)) (node (lf 102815948431523) (lf 1117015861950873696) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 125351036895284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 126458065109076) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456905) (lf 3473789) (lf 8560226080294565445652) (lf 11879456905)) (node (lf 16040583343) (lf 8412580074508629049372) (lf 16040583343) (lf 16040583343)) (node (lf 102157552558725185994768402) (lf 1026926274868150326) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023651) (lf 1103512759717183496) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 9060139060) (lf 891813892295540772) (lf 120409073868947)) (node (lf 12684992669) (lf 136347495333928) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 123157785346106) (lf 6241869909) (lf 6241869909)) (node (lf 135255903944894) (lf 1103512761998884906) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 11208532131) (lf 109960223178824) (lf 8560172060188781084734) (lf 11208532131)) (node (lf 125907571875973) (lf 94561624293420) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 8634058121173113978952) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 6493929528659879837704) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3408169) (lf 6272586614173472079880) (lf 155653)) (node (lf 12013854883) (lf 116553870311435) (lf 8560226106682844512324) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 1008900880973856812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132901) (lf 9150593976835685220424) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1138699) (lf 3277139) (lf 8191020978444014092300) (lf 1138699)) (node (lf 129205167055019) (lf 15301640203) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 981886979388424244) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 14630469718) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 85770966990876) (lf 6493992586751244533782) (lf 1204243)) (node (lf 35737416605737) (lf 900805693153017884) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 1008916274136809526) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 738667312957390860) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539877081226) (lf 105557411659787) (lf 7674737337554715590692) (lf 8043618172539877081226)) (node (lf 35738356211743) (lf 125351036895272) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321693) (lf 900825483691229248) (lf 6510321693) (lf 6510321693)) (node (lf 17249018049) (lf 1103490772168654896) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335431) (lf 3309873) (lf 7231871349203642138632) (lf 1335431)) (node (lf 125905692565637) (lf 116557292945492) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 7822320301741961707564) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029808136231) (lf 119852807929932) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3244383) (lf 7453223273088327909388) (lf 95118293082253)) (node (lf 11068532859376786292772) (lf 837755296490520604) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947084) (lf 1026930672914726964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1062978719843958954) (lf 8412724223781565628506) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 29139004465171) (lf 981870490002604060) (lf 6493992588950267789338) (lf 29139004465171)) (node (lf 3557187619) (lf 116558702215196) (lf 3557187619) (lf 3557187619)) (node (lf 5839151175) (lf 1117009263874179126) (lf 5839151175) (lf 5839151175)) (node (lf 2040055) (lf 1103478675795738646) (lf 2040055) (lf 2040055))) (node (node (lf 12684861581) (lf 126452897726516) (lf 1071957877524906022) (lf 12684861581)) (node (lf 21475369008) (lf 12885426216) (lf 21475369008) (lf 21475369008)) (node (lf 105784551419033653416149022) (lf 116561118134336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178761) (lf 134706147819630) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3244351) (lf 8191147077034557440008) (lf 4630618117)) (node (lf 95668720124038) (lf 119856096297046) (lf 95668720124038) (lf 95668720124038)) (node (lf 7047028805) (lf 8486457131592242069548) (lf 7047028805) (lf 7047028805)) (node (lf 135805726941383) (lf 1117015860944044108) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 3359083) (lf 999900281742016524) (lf 1187979)) (node (lf 130303739076749) (lf 9150359765465805717532) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1026937269984591924) (lf 14966989007) (lf 14966989007)) (node (lf 1648378493627121710) (lf 126458870415456) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1237015) (lf 109960491499560) (lf 8191147086930162090010) (lf 1237015)) (node (lf 16711688377) (lf 8634103132980131954716) (lf 16711688377) (lf 16711688377)) (node (lf 8120967241) (lf 1035953265466703926) (lf 8120967241) (lf 8120967241)) (node (lf 1007725) (lf 882795695173042212) (lf 1007725) (lf 1007725))) (node (node (lf 14966579355) (lf 123154362794038) (lf 7674728333653995716650) (lf 14966579355)) (node (lf 6644392003) (lf 1026937269984591912) (lf 6644392003) (lf 6644392003)) (node (lf 15101305041) (lf 126456722931776) (lf 15101305041) (lf 15101305041)) (node (lf 3326223) (lf 5460866824533992112136) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3162439) (lf 8191246156226359771144) (lf 188423)) (node (lf 10920940888539839889416) (lf 1053962166686400523) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128107132035209) (lf 8634103141776224976940) (lf 128107132035209) (lf 128107132035209)) (node (lf 57731273269289) (lf 8634058127770183745620) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1140957193) (lf 3408249) (lf 8560036929110215540756) (lf 1140957193)) (node (lf 7449468967) (lf 981870486713974812) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 15301640244) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007715) (lf 1103472077786349576) (lf 1007715) (lf 1007715))) (node (node (lf 1269787) (lf 94561490010123) (lf 7453250307880231714852) (lf 1269787)) (node (lf 102816351084699) (lf 1035922479140667432) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 954865381355978810) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248936159) (lf 1103496269055787046) (lf 17248936159) (lf 17248936159))) (node (node (lf 1843345) (lf 1026922978950807610) (lf 999906881764573252) (lf 1843345)) (node (lf 55531042086981) (lf 1026943867054456872) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 8634031099575349706824) (lf 15504007331) (lf 15504007331)) (node (lf 3293467) (lf 6272559592575707807752) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 6125057697579801018376) (lf 286731)) (node (lf 8338730055520019054755) (lf 119852807847947) (lf 8560199086184591867974) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1008900880973873196) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229092) (lf 9150611991234194735176) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 614411) (lf 3211609) (lf 6124994649384040972300) (lf 614411)) (node (lf 8633913991695816810634) (lf 15436177510) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1053962173398212746) (lf 900825483422728244) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 109412288176133265261609002) (lf 1053965465221333078) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1812127763) (lf 85771235524636) (lf 8191102048734865047574) (lf 1812127763)) (node (lf 11215908654132681310224) (lf 954848888547278876) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241820741) (lf 116553870311478) (lf 6241820741) (lf 6241820741)) (node (lf 958549) (lf 792710508485935116) (lf 958549) (lf 958549))) (node (node (lf 1279072873654468628) (lf 9328754740) (lf 7674611237864660615206) (lf 1279072873654468628)) (node (lf 11732417495893935505438) (lf 136347495350312) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305051) (lf 109964048269376) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 1103503966308384816) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3473717) (lf 8191102041038283653128) (lf 1597579)) (node (lf 125355399856260) (lf 981901276328181844) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528773) (lf 8633977040986658373676) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 704588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 3408225) (lf 828753600296828940) (lf 774698310208405636)) (node (lf 97318390292621) (lf 981870486713860124) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 116553870311476) (lf 5436465227) (lf 5436465227)) (node (lf 7315742797) (lf 9150593986731289870426) (lf 7315742797) (lf 7315742797))) (node (node (lf 46732801122309) (lf 1053928081825431563) (lf 7453232287984164061210) (lf 46732801122309)) (node (lf 12550824083) (lf 1026906483659030556) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 126450683002934) (lf 5839052823) (lf 5839052823)) (node (lf 8121147497) (lf 1044917585177280534) (lf 8121147497) (lf 8121147497))) (node (node (lf 2080595991) (lf 102258474139659) (lf 7674737338654227218470) (lf 2080595991)) (node (lf 12953575601) (lf 1026930672914726952) (lf 12953575601) (lf 12953575601)) (node (lf 123710025195679) (lf 1116998268757917760) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293449) (lf 1103492972668338246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 891813890416492552) (lf 9463472261)) (node (lf 1035923583015338118) (lf 125353654517846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416009) (lf 981879282807259180) (lf 5436416009) (lf 5436416009)) (node (lf 9076870068535266394310) (lf 1053968763756265548) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695889) (lf 3162479) (lf 8191246158425383026700) (lf 1695889)) (node (lf 8707709976289488486540) (lf 954848888547082268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 125351037157428) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 136354475212896) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777044239291965446) (lf 116553870016523) (lf 8560172040397571784730) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 128653330300956) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549304248956272712) (lf 1117019159478976566) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 2105589) (lf 1103503965503078436) (lf 2105589) (lf 2105589))) (node (node (lf 1302685) (lf 125351036895243) (lf 1044936280431722544) (lf 1302685)) (node (lf 15235326147) (lf 1117009263874179112) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 109956934762568) (lf 6913040483) (lf 6913040483)) (node (lf 3277077) (lf 6124949611188743929864) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3293511) (lf 5534689831825006821388) (lf 1237127)) (node (lf 58827831877675) (lf 1117012563415990362) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044945627757707400) (lf 128654404042796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500509225) (lf 8634085149367948017748) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957257) (lf 3539321) (lf 8191147083631627206676) (lf 5435957257)) (node (lf 12819243183) (lf 1116978477548355612) (lf 12819243183) (lf 12819243183)) (node (lf 123159329702032) (lf 16643981364) (lf 123159329702032) (lf 123159329702032)) (node (lf 811059) (lf 101164197568520) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 94567328825388) (lf 7010555471708161441828) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 3624304680) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 1026922976333447226) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577847487) (lf 1103478677137915946) (lf 16577847487) (lf 16577847487))) (node (node (lf 1335331) (lf 954868679756480523) (lf 1044943977549987910) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1053967664244621352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139264549) (lf 1026930672914841672) (lf 57731139264549) (lf 57731139264549)) (node (lf 3490077) (lf 7674512142180183867400) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 7231862342004387381256) (lf 548899)) (node (lf 55528894275619) (lf 125351037075467) (lf 8781695128555888640080) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 8633913990591875072044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 136352864600136) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3359067) (lf 6125012663782550487052) (lf 1663115)) (node (lf 26941055131685) (lf 1117021359509012586) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 981890277923356724) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307900334283) (lf 1053967664244621398) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14161191059) (lf 864776894657298443) (lf 7674638250666331865110) (lf 14161191059)) (node (lf 105564995961004) (lf 1026906483658948636) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510330785989) (lf 128649974612022) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007253) (lf 909804098797781004) (lf 2007253) (lf 2007253))) (node (node (lf 10537361557) (lf 5771788299) (lf 8560081975002093977638) (lf 10537361557)) (node (lf 12953575599) (lf 1008908577555300392) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 1008911876090331200) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 134703329247300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7305676339897124077576) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1035944471588290644) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874311) (lf 981879282807177260) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726957799) (lf 1035947767908483148) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253969) (lf 3391845) (lf 7010528436916257636364) (lf 253969)) (node (lf 103915460059277) (lf 10469310492) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 125351037075508) (lf 5302214727) (lf 5302214727)) (node (lf 7315497005) (lf 9150621008329054142554) (lf 7315497005) (lf 7315497005))) (node (node (lf 10537312403) (lf 10470121500) (lf 7010528444612839030810) (lf 10537312403)) (node (lf 1387172460461703204) (lf 8265123215508996046876) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5839167561) (lf 1008926169741606966) (lf 5839167561) (lf 5839167561)) (node (lf 1153058410315284712) (lf 1103473179177041956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6375596055) (lf 116557292929078) (lf 8560226090190170095654) (lf 6375596055)) (node (lf 12953526449) (lf 5771984936) (lf 12953526449) (lf 12953526449)) (node (lf 14967070879) (lf 8412724209487914467392) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 1103509465611436106) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 7305766411889671651336) (lf 10000375941)) (node (lf 26940786663433) (lf 704523) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 1053936877918928940) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1008922871206690900) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302663) (lf 3342703) (lf 7674521155976508391444) (lf 1302663)) (node (lf 3288719403) (lf 1026906483658752028) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 136347495612468) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 136354743648356) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659209) (lf 125351036780555) (lf 6494001601647080685604) (lf 10134659209)) (node (lf 11585104749883086422042) (lf 837764092583575592) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 7822320309438543102010) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 1103475378334548006) (lf 2007277) (lf 2007277))) (node (node (lf 1843359) (lf 442379) (lf 8191246178216592326704) (lf 1843359)) (node (lf 14161633475) (lf 126450683002920) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 1053952271081635912) (lf 6913024035) (lf 6913024035)) (node (lf 3227927) (lf 7305541231908302716936) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740061023700435124228) (lf 3244363) (lf 6272559594774731063308) (lf 9740061023700435124228)) (node (lf 96218878664867) (lf 15033491552) (lf 96218878664867) (lf 96218878664867)) (node (lf 50033081294923) (lf 5100716084) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608659657) (lf 8634103163766457532500) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879456909) (lf 3391869) (lf 7674737328758622568468) (lf 11879456909)) (node (lf 16040452267) (lf 7822284264148849655836) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 1116994970222805046) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 1103496267042521096) (lf 2007267) (lf 2007267))) (node (node (lf 120407060603027) (lf 1053936880133685292) (lf 7674638258362913259556) (lf 120407060603027)) (node (lf 12685107357) (lf 119852807651368) (lf 12685107357) (lf 12685107357)) (node (lf 990912328639266970) (lf 119859250413626) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140753999085758) (lf 1103503965905731626) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 6644080675) (lf 12885426187) (lf 999913478834339920) (lf 6644080675)) (node (lf 125908377182403) (lf 15704342568) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 1117002666804428872) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 6051207670890045292552) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 8191093033839028895752) (lf 1204357)) (node (lf 55528894341157) (lf 622603) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 8412580083304722071596) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029942616103) (lf 1026937269984591948) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 7010456379322219577356) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 16644137080) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132727140365) (lf 109956263641140) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407411765419) (lf 1117019159478976598) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013756563) (lf 954848892238331932) (lf 999900282413105174) (lf 12013756563)) (node (lf 105564995944592) (lf 954848888681562140) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098999269653364884) (lf 1008922871206674486) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 1103478675661520916) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230797) (lf 123154362794036) (lf 909828290939273254) (lf 121506572230797)) (node (lf 864796144299262110) (lf 1116994970222805032) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034775) (lf 954868679890862144) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 134704134553680) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 7231916385199915925512) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 14227767307) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 954857684774584364) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608413863) (lf 1026943867054456908) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385031) (lf 3359079) (lf 7674638245168773726220) (lf 385031)) (node (lf 130304007577765) (lf 8043555121041219354652) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 136347495530548) (lf 7449731143) (lf 7449731143)) (node (lf 130307833233580) (lf 8486529217773582450784) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14295474325) (lf 9328558120) (lf 7674611231267590848538) (lf 14295474325)) (node (lf 34638307581975) (lf 8412724189696705167388) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120885321) (lf 1035951066443415606) (lf 8120885321) (lf 8120885321)) (node (lf 1153058410180968632) (lf 792723702625468452) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1564831) (lf 5771804683) (lf 855785095679164458) (lf 1564831)) (node (lf 4765294659) (lf 136347495530536) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457348688) (lf 9150593972437638709312) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211535) (lf 1044949471014486096) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 8560172030501967134728) (lf 13221666949)) (node (lf 57727649128485) (lf 1008926169741606923) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 119858310889516) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273498697) (lf 14227783764) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 3424627) (lf 6494001592850987663380) (lf 1695903)) (node (lf 3154468903) (lf 837755296490635292) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 1026943867054456884) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958547) (lf 134699302215688) (lf 958547) (lf 958547))) (node (node (lf 1515669) (lf 327687) (lf 7674593222366639472676) (lf 1515669)) (node (lf 103916399583387) (lf 954857684640038952) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 9150485882748046737466) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1941693) (lf 101166210834470) (lf 1941693) (lf 1941693))) (node (node (lf 12953297041) (lf 102259682131979) (lf 999903583229689918) (lf 12953297041)) (node (lf 55530505150531) (lf 1008926169741606952) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789635) (lf 8043735289215570313288) (lf 15369789635) (lf 15369789635)) (node (lf 3162395) (lf 5534689829625983565832) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205152083120300038) (lf 3178833) (lf 7231790286609372577804) (lf 9740205152083120300038)) (node (lf 129204227498147) (lf 1117015862219309152) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 442420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 128657088397396) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14026940553) (lf 3506557) (lf 6272586621870053474326) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 8633941003393546321948) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 12885426230) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 666609718516678668) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 3624304651) (lf 999900283352629284) (lf 6862900449933387776138)) (node (lf 864795044787617948) (lf 105557411676200) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241869901) (lf 8634103149472806371386) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 134702523875376) (lf 2105593) (lf 2105593))) (node (node (lf 11476967587) (lf 1008916276754251848) (lf 7674737355146901635140) (lf 11476967587)) (node (lf 125908377182341) (lf 864785690750517292) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 119860189937736) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227943) (lf 7231799291609604079624) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 7305604282303086018568) (lf 286725)) (node (lf 15235080355) (lf 116557561364556) (lf 8781587035567761784900) (lf 15235080355)) (node (lf 1026937276495052932) (lf 11543150636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474179749) (lf 8486529204579442917448) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 106507) (lf 3490133) (lf 8559955859918876213260) (lf 106507)) (node (lf 129205167022243) (lf 15301959780) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314768067) (lf 1008908577555300404) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084363) (lf 1117012562409111638) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1543675923) (lf 85771235426332) (lf 6494001593950499291158) (lf 1543675923)) (node (lf 26941055115281) (lf 8265042150715703230492) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 1026930672914726966) (lf 1744981) (lf 1744981)) (node (lf 1108019663920054450) (lf 1103473177566429196) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1286173) (lf 105562444922932) (lf 8191246171619522560036) (lf 1286173)) (node (lf 34638576148527) (lf 126450682740776) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 900825484362317888) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 1103492971191943216) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597575) (lf 3375413) (lf 7305658325498614562824) (lf 1597575)) (node (lf 94569074278532) (lf 116554004594699) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 900814489246040108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798886) (lf 123151745466444) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293049477) (lf 3277151) (lf 7674584201973245181964) (lf 95118293049477)) (node (lf 11068532857727317475340) (lf 864776894657396764) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939107644646129676) (lf 1053952271081603124) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071985919098699946) (lf 8486511200076538052698) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801122323) (lf 1008892084880637963) (lf 7453223280784909303834) (lf 46732801122323)) (node (lf 3557187603) (lf 9150539909450900865052) (lf 3557187603) (lf 3557187603)) (node (lf 6376054855) (lf 119852807929910) (lf 6376054855) (lf 6376054855)) (node (lf 16712130791) (lf 134702523662358) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832345229) (lf 1105972) (lf 7305766428382346068006) (lf 14832345229)) (node (lf 12953575613) (lf 954873077803057192) (lf 12953575613) (lf 12953575613)) (node (lf 12913153249393488019486) (lf 1008911876090413120) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211529) (lf 1044939575409836094) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3277119) (lf 8560081958509419560968) (lf 2483200005)) (node (lf 1035923583015338118) (lf 123154362794070) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899512329) (lf 8634031084182186917932) (lf 4899512329) (lf 4899512329)) (node (lf 135805726941351) (lf 1053967664244621388) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 3391851) (lf 1044936278015803404) (lf 1187975)) (node (lf 6936768500368374268044) (lf 864776894657495068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 14227767348) (lf 16040730831) (lf 16040730831)) (node (lf 1648378493358686254) (lf 9150621011627589025888) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 47832447049751) (lf 5100601355) (lf 855785094605422618) (lf 47832447049751)) (node (lf 16644571321) (lf 125354795368476) (lf 16644571321) (lf 16644571321)) (node (lf 12691900407449786155080) (lf 15301640246) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1007709) (lf 1103490771363348516) (lf 1007709) (lf 1007709))) (node (node (lf 12819095703) (lf 123151745204235) (lf 8560172049193664806954) (lf 12819095703)) (node (lf 13356277955) (lf 1035944469373550632) (lf 13356277955) (lf 13356277955)) (node (lf 17248821457) (lf 128655746220096) (lf 17248821457) (lf 17248821457)) (node (lf 3178773) (lf 5534653800828964536328) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3211591) (lf 8560181037701221892104) (lf 319495)) (node (lf 10920940892388331913224) (lf 1053962168901124186) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1044949476249747652) (lf 125355869110316) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500738633) (lf 119860995244116) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 3424633) (lf 828759098391920660) (lf 3288473613)) (node (lf 7449600047) (lf 1008892084880850972) (lf 7449600047) (lf 7449600047)) (node (lf 114912791167120) (lf 1117018059967332404) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007699) (lf 1103473177297993736) (lf 1007699) (lf 1007699))) (node (node (lf 32437673631771) (lf 94561624227851) (lf 7674611236765148987428) (lf 32437673631771)) (node (lf 855787295844221098) (lf 1053936877918584872) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066955) (lf 8265096210403906191418) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248936127) (lf 1103509463195516966) (lf 17248936127) (lf 17248936127))) (node (node (lf 1843393) (lf 1053944576715079738) (lf 1044942878038360132) (lf 1843393)) (node (lf 55531042021381) (lf 1053965465221333032) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442819) (lf 116561655005256) (lf 15772442819) (lf 15772442819)) (node (lf 3375389) (lf 6493920521460625080328) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 6272631650169745866760) (lf 548875)) (node (lf 1351717) (lf 119856096297036) (lf 8560226107782356140102) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1026915279751790636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 126457259802696) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155211) (lf 3227993) (lf 6272568601973985820684) (lf 1155211)) (node (lf 8633913990596238000266) (lf 15704580202) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053962173196812426) (lf 105558217064500) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 109412288167125515646877738) (lf 15033172054) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10134659219) (lf 85765531074571) (lf 8560036930209727168534) (lf 10134659219)) (node (lf 106114751783085) (lf 85767678951452) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820693) (lf 119852807847990) (lf 6241820693) (lf 6241820693)) (node (lf 958517) (lf 101164466003980) (lf 958517) (lf 958517))) (node (node (lf 1279072873654468620) (lf 116557292929076) (lf 828759099599880230) (lf 1279072873654468620)) (node (lf 11732417495893667069982) (lf 864793387331960872) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853205) (lf 9150485886046581620800) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 1103509463866605616) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3506485) (lf 8560036922513145774088) (lf 1335443)) (node (lf 1026915284114751620) (lf 1008922873824018516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 109962706092076) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 136347495612492) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 774704907479523466) (lf 3490145) (lf 7453232280287582666764) (lf 774704907479523466)) (node (lf 130304007577771) (lf 1008892084880736284) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 5771984948) (lf 5436465223) (lf 5436465223)) (node (lf 7315742765) (lf 8634103167064992415834) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182836931262867980292) (lf 1053928084040663068) (lf 7674593216869081333786) (lf 10182836931262867980292)) (node (lf 102266595197074) (lf 1053928081825906716) (lf 102266595197074) (lf 102266595197074)) (node (lf 47834326425623) (lf 128649974693942) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693419988264583272) (lf 909811795379175450) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 4228112411) (lf 102263909990454) (lf 8191246172719034187814) (lf 4228112411)) (node (lf 17248559295) (lf 1053952271081603112) (lf 17248559295) (lf 17248559295)) (node (lf 15101321423) (lf 8412697187890150195264) (lf 15101321423) (lf 15101321423)) (node (lf 3326217) (lf 1103509465343000646) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 936849886690279432) (lf 10000343173)) (node (lf 26940786663461) (lf 126452897726550) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 1008900880974135340) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 15435874380) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302667) (lf 3244399) (lf 8191264172823892541452) (lf 1302667)) (node (lf 8707709974640019669132) (lf 85767678754844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 126450683002932) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 126459138850916) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279781031942) (lf 9060401192) (lf 7453376403172240179226) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 136349911810076) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549304248956256328) (lf 15704342582) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 2105581) (lf 1103509463061299236) (lf 2105581) (lf 2105581))) (node (node (lf 12953313437) (lf 125353654517814) (lf 7305793455477668479024) (lf 12953313437)) (node (lf 13624729795) (lf 119852807929896) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 981894675969966152) (lf 7181475939) (lf 7181475939)) (node (lf 3326229) (lf 6272523563778688778248) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3342663) (lf 5682263784414951669772) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1026943867054456843) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249747592) (lf 9150638997438796218412) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282128667113555558440) (lf 123159530176596) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5436219409) (lf 3187075) (lf 8560081965106489327636) (lf 5436219409)) (node (lf 16040468655) (lf 8633913981795782049820) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 954865381221548086) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 1103489669972656136) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 981879282806915083) (lf 7231916400593078714404) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 105557411659816) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 12482953274) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16577716415) (lf 134702523826218) (lf 16577716415) (lf 16577716415))) (node (node (lf 2617548835) (lf 981890277923356683) (lf 1071965575314260038) (lf 2617548835)) (node (lf 97926681115943859833552900) (lf 15301640232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 59930162520101) (lf 1035937872303800392) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522845) (lf 8191020976244990836744) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 7305649318299359805448) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 125353654517836) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 102266124582956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273482311) (lf 116554004594764) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1155085) (lf 3391835) (lf 6272586616372495335436) (lf 1155085)) (node (lf 26941055131661) (lf 16643981319) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1008911876090232884) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900137643) (lf 15301640278) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10403111059) (lf 85767007469579) (lf 8191147084731138834454) (lf 10403111059)) (node (lf 97318457409680) (lf 1053928081825824796) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 622646) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1103509461450686476) (lf 2023543) (lf 2023543))) (node (node (lf 10537361549) (lf 119855827861556) (lf 855785095410728998) (lf 10537361549)) (node (lf 12953575583) (lf 1026922976333217832) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 1026926274868248640) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 134703463465030) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3424567) (lf 8191120055436793167880) (lf 1089541)) (node (lf 56628540203047) (lf 1053958868151468043) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 1026915279751970860) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777095) (lf 1053962166686400588) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385041) (lf 3424613) (lf 7453250294686092181516) (lf 385041)) (node (lf 130303739125901) (lf 1116978477548240924) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 126450682921012) (lf 6375989323) (lf 6375989323)) (node (lf 15906726117) (lf 128657491050586) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295408787) (lf 94567328481320) (lf 7231889373497756303386) (lf 14295408787)) (node (lf 1387172460461703188) (lf 8412697168098940895260) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120885333) (lf 14630469686) (lf 8120885333) (lf 8120885333)) (node (lf 9445854497302812360888) (lf 747687706351681572) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375858207) (lf 116553870131211) (lf 8781587019075087368230) (lf 6375858207)) (node (lf 17248559281) (lf 123151745384488) (lf 17248559281) (lf 17248559281)) (node (lf 1008928926708908190) (lf 8486511185782886891584) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293453) (lf 1044946172479602762) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 7305793433487435923464) (lf 11074117765)) (node (lf 57727649128487) (lf 1138774) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 11543429164) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 1026937269984608340) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 3482023) (lf 6125057704176870785044) (lf 1433735)) (node (lf 3288719399) (lf 1035913683047710748) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 1026940568519524404) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 128658296356966) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237129) (lf 125353654517800) (lf 828753601907441700) (lf 1237129)) (node (lf 105016045559987) (lf 864785690750451752) (lf 105016045559987) (lf 105016045559987)) (node (lf 50033349713947) (lf 900822185827434554) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007261) (lf 1103478676869480486) (lf 2007261) (lf 2007261))) (node (node (lf 1286289) (lf 1138742) (lf 8560181059691454447664) (lf 1286289)) (node (lf 15235375299) (lf 128649974693928) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 13422395464) (lf 7181459523) (lf 7181459523)) (node (lf 3277079) (lf 7674476113383164837896) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205138888510980100) (lf 3391821) (lf 6493920523659648335884) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 15033171979) (lf 102816082665643) (lf 102816082665643)) (node (lf 50032947060803) (lf 116553870131252) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835915977) (lf 125358553464916) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940557) (lf 3416479) (lf 7674755343157132083220) (lf 14026940557)) (node (lf 12819226791) (lf 864776896133988380) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 105558217064502) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 1103503963624030216) (lf 2007251) (lf 2007251))) (node (node (lf 120409073885339) (lf 11543085067) (lf 8191147092427720228900) (lf 120409073885339)) (node (lf 12953559213) (lf 123151745187880) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 8412724206189379584058) (lf 1810525) (lf 1810525)) (node (lf 140753998954686) (lf 1103509463463952426) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 2886000675) (lf 12886040640) (lf 1044957171689521246) (lf 2886000675)) (node (lf 125908377215173) (lf 1117021358502264872) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 8265123239698251857992) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 6124994647185017716744) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 8560027915313891016712) (lf 1335429)) (node (lf 55528894275589) (lf 1138764) (lf 55528894275589) (lf 55528894275589)) (node (lf 927851487757353094) (lf 8633941012189639344172) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 65427989127239) (lf 1053958868151468108) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 7453178237092054122508) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 774704900767809564) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 954873077803057204) (lf 59928820162573) (lf 59928820162573)) (node (lf 1071986469458690250) (lf 15704342614) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14161240211) (lf 85767678558219) (lf 1044936278686892054) (lf 14161240211)) (node (lf 1466419) (lf 8043735265026314502172) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 1026937269984591926) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798679) (lf 134702523645972) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312397) (lf 125353386082356) (lf 936849888703545382) (lf 10537312397)) (node (lf 1581121) (lf 954868679756480552) (lf 1581121) (lf 1581121)) (node (lf 53332690034719) (lf 8265096213702441074752) (lf 53332690034719) (lf 53332690034719)) (node (lf 3449251) (lf 114361558327376) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 7305703361494888349704) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 14228217940) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 8043735273822407524396) (lf 5436416069) (lf 5436416069)) (node (lf 131407143526599) (lf 1035951066443415628) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 3408231) (lf 8191147079233580695564) (lf 647199)) (node (lf 103915728511117) (lf 8412490002516081475612) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 116554004594740) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8634103170363527299168) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 3624206347) (lf 8781415875692177211418) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 8634085118581622439964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510256201) (lf 1053965465221333046) (lf 6510256201) (lf 6510256201)) (node (lf 1007723) (lf 134702523777060) (lf 1007723) (lf 1007723))) (node (node (lf 1826975) (lf 9328836662) (lf 909828291207708714) (lf 1826975)) (node (lf 5033730115) (lf 116554004594728) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 8486529200181396406336) (lf 15101321437) (lf 15101321437)) (node (lf 3244303) (lf 1103509466953613406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 8781532959386884407304) (lf 13221798021)) (node (lf 57727112224777) (lf 1008926172627337306) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 8412724198492798189612) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498665) (lf 1117009263874195540) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695919) (lf 3539315) (lf 828753600833699860) (lf 1695919)) (node (lf 4228243499) (lf 85767007682588) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 1035951066443415604) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007735) (lf 16443179131) (lf 1007735) (lf 1007735))) (node (node (lf 12416360585) (lf 1105960) (lf 8560036937906308562980) (lf 12416360585)) (node (lf 105015911276715) (lf 94563771711528) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 981886979388571706) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1810621) (lf 1103489671985922086) (lf 1810621) (lf 1810621))) (node (node (lf 15100780689) (lf 954865381221548043) (lf 1044939579503476798) (lf 15100780689)) (node (lf 46734412161093) (lf 1053962166686400552) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 8265096218100487585864) (lf 15369789603) (lf 15369789603)) (node (lf 3195163) (lf 5682263782215928414216) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13490004101) (lf 3211601) (lf 7305577262904345001996) (lf 13490004101)) (node (lf 129205167038635) (lf 1035953267681312868) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 136347495350324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108541542600) (lf 136353669906516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1450129) (lf 3539325) (lf 828747003898052630) (lf 1450129)) (node (lf 1450033) (lf 105563585773596) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 109956263641142) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 1103463281961631756) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 9328574516) (lf 1044936279626416164) (lf 8043492070650799079562)) (node (lf 1564735) (lf 5100716072) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 125356808634426) (lf 6241869853) (lf 6241869853)) (node (lf 2105569) (lf 101166881923120) (lf 2105569) (lf 2105569))) (node (node (lf 12013838499) (lf 1035937874518523976) (lf 8560181070686570725444) (lf 12013838499)) (node (lf 1026937276696404162) (lf 94563100688428) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474425541) (lf 8486511190180933402696) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260711) (lf 7305586267904576503816) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p37758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3829b7c44309b14db606680df062d4b4619e92d0a6d70cf498453698e4648ba246c4c109194d9e01c80a08f87030c3e193659152234c3635363819a0c6a9b0c7a9101d4d5607584b526a94d76256806307864d729afc06326bb10dc208535b81861efc3d480788f8b1f1406153598d1211fa9abc7a911014d56130843d0f23018c3c853538f76030a963d2c704754d369a680c291b723dc46d86f0a6a3018c128803d00e94d3e3d48822a5834b0403e52ed80c600fc2248076a5a3018c97688a9100208e4008800725a14bb603187ad0fb24bb29a6c7c1108f2344423534b85260c4a9a4d2e70fc14b5600b80c325aa1e32408c8a910214b5e04992d6a68f21f426e485f91c2217a9a2c1fd059921be425886ea6870ea418d534180ae0acc99fc1fd044d1ef63de80c2a61f016c987533d80c6039404e807726771ea43da5339821a0522137c34d04dd4cde2bc84f90b3a156a957c06f255d4cd606d932ca667022c1375331860a0e92997c0ff076a4c9a41ec8f710794cb6064831aa65703fc18d53299106212c3dc441f80e2130c1e3841e8f6f204445487b6a64f0bac18d52ff811e03d415d92fea64b239c428532391521e5a990c2eb04894c7e397931d8e96239447b88f4a63720b4403c8d7100d4abe17592bc912f23dc44b483ba55e20ea473c8e911cd4c663e180c2a62f1c3c19183368f470e843d1883aa62b0c8c19a53138cb6489a3e4c7c911e21e9a988c4c701c14c3e0fd8226a61b09c4406c0c325aa2032405c8ef10154c2e0fb862504811ff647087fc8f5323843d4530180ce0954980530980ca030c972814ea60f240441d5305812a1232981c70f066a4adc3974821901a20841855301807601d23d9c8f10f654b0e961830aa45f1bc43a5922f11b14b2e37892cb11654bfe02b80a8a5e3022c03381f725e209c497ec7fb25f723c440652e380ce4bc23fcc0e7053e0c2a3cec04d009e06a23ccc86f01861e743e2478b8ff220043c587990f4a21b497152f98f7e030a3c8c0c30f761efc3c587910f4a21a4971d2e300f14bde06184110f7e4bd64708868a5e72004454886ca5e307dc11d52ef878614c420b52ed80ea00140a4525780a2495a410c8f110414bae04a92e9898203823cac79501854b9e47087d4a5cb1f5447087be8f2b1e543e048258f322092971c00908211f4647787d0a5c3086c60352df80ea4b0606192c10f494b7617b87e380de09123ebc8d10fc51e563ca87d7029102ae04780aaa59f4b3c3fc52db8cea08b296cc8ef0ff11f7e47887dea5af07f4148486591de219296ac8f10f7906060488180a5a71f5c46887fea5a3052403a87d1259f23bc3d252cd91e21f22965c90111b108c60498230a5931e6440048c791ee231a963c80101861e643e1423185e60a32114c229003e08c2962c1f704714b0e061881f258323bc3dd52bf80de0bdc95ec1fb04894aee03883c7084548fe0108033044d23ce029923e907323cc3a54185812206123d0c7a11071081e10282070e0d4ae638886770e690cce091820f06654ade472882991ee20a23cfc8e70f3e21441d052b585fe0e82959c78b10fa136a456c74b0b7a22b447a484da4ca00d23d1c7a310994ac602b822aa55f1e8c42683a2a55b0e8c1a092ab909a20ce4808832915b23dc456482b90560e8c3cf8850a5530cdc933c74b24ce20aa953c321046a0cfa46ec8dd0de1225644a89010fcd4a963928774a547016c11552a1913a22c4420529f9202225294ec55b0de2226447488dca5370da41b5832b05154a663f5929791d220aa94ac20b05ea0a2a949c3790ec14a46179828889db0bc414544e389c60334276528f8e26182c3ad851aa51b07fc0fe836ca5170da41b6809303fa0bcc145528983fa0ac41445287899e496a942c39306d1490e1e79242a507025426483cf09214a06939906b0872418a93fc30b0ff223bc40f527d86e60db293dc0c9019a16da39dc7250e7549e626781c90b6d49de3c0927586ee1d82939c44b0866419a938c071083d00060048005000212bc219852d081e052c937c86b24db23443eb463b884218c431d8706a4d7034c06c8034a4d31d2c45b926791d223e2932c1ff04021c1a931c0710992107a930c0710e6a1c9c213525f89a6038292ec4c524b706fc2db473d8f0a1cf2450c8ef1141496606380d503d5495e03584650105495638887250e71494e2e09251898a13aa927c31b01b607aa926c6830cfe1c9c383524b80d603ec041524980d6118c041524781fe0ed418d52458e4a1ca433d5243812a132424445c78b8e17143b0523b812a0f2491d5241898601c422983c7084148fe03580fd08c2020a91ec06b0986116c210523b8982122291cc4c308b6107a91bc74b074223d447b884ea46b15f43a084790d5a48ce2ac92318e962254917c90111e548b6349922b85ea0a32914c2030511489e384872f0bee489647288b591ee22d2152c2a524471d2c40c88d711f548863a0857d08f2157a90fc6490499487626f84e101c1486e08f817ea4331c0437e86530c9a0be41224dbd9b7a39bc29b8e8e9b7b14ec2a08e5c9b5b13fc28080349b131d0c194838106a1093610182f10499361e2bc87410b3a13e42ac4d059a0a14ec29e8d889a0b361c2a28da69a07341468185451a51341629d853d1a09363e6d68dbd0a72363a90bc23504c5) (ReplayFast.packedGroup 6 0xe829fac637084d4fce0a592d304814fc60a593efa4da1e4a9f6c4c309c94fae07984e685870b141618760a7d30f1c93853e78066100a9f1c8b10f8a1e9443793e2a7cb113403e53e380f2002420753e1a4fe08ea9efc14b0fa21f1a9eec531029d4f6e2888130a7b3072c2db53c1a7820e723e6c7cd0f254f5e1e38426a7ab07dc405827327a70d241ce53d1904a0c329e7c34f245d4f3630a8426a797499411753c98f5201e29e3c4d1078e1082963c19f258d4f16075844d25014f0e3cd8826a49f493c40753c185f61dca9dfc3bd08214ef62618426a777037c1ce53b9809a02aa9dbc8570e950b2e26880e0858f0b2c3ae82c6a76b015c07982c3034a02a29d9c05701594ec602693af81e602b29d6d29f0ab14eae07b80aaa7170d241cf839ca6df02743da87a900e94d9e3038228a6c303dc056535f878e10129acc6b905994d5604e87b704e14d4e9b08078a67b1d2c42b83a287970f341e58706a61706c445852f180ae0b1405652ef80ae4b1e07980aaa50312cc26d52558efa4952939c33f24c320cc413482185aa0a540f8882104e1493e3fe92c49b1f4bcc20845a3836e168a480c067258d18ee038863a91ff02349aa4799896a1e623c5c0690f1509be045826e91fb03b49b748fb811a4d6247cc069261523de25b92ee91eb021c99e48f18e22498239dc7110e7523be32c928091d303fc92748e19a0a363a46ec07127152366257935e91af021c9b348d585ba4bc2469c44d24e501e6031807880eb018c03a407b80c601ea03bc06300ed01f6031807c8d1f1cfc347468d8e7e1a32345c73f0d1515763a0855c8ab31d042ac45f98e1617e22fdc70b0bf505ae044816a8473019c11c40a1810e0282051c087014509c6045827082db02240b6416f811205ba209c069082510460348410813b021c04e447d811a11f2207c069081d105e0348416882b01a420a423d80ce08f2120c067048108ee033823a847f019c11f414f80ca053a0a5c06502950536032814c829301940a4447b811a11ea04fc087013d0ce63878338866f1c3c19b433b8e1e0cea289c70d0a250cd6387833484e7022c139447f811a11fa397c7090e5d0d463a183508abf1d042af455b8e82156a1aac74306a90d4e3a183528bfb1c2c2fe45f58e1617d22fbc70b0bed234647488dc906f23a441b48b791d222da466c8f711b121de47b8876902f23dc40b47e991ee1fa23c7c8e10f1d230e47088c2911f238444747f591c21fd23e5c8e10f9522c647793528f1323bc3c4487191de233242cc8ef10e1215e42c885690872164421483190b220c240ec8591039202642c88088fdf21643f748af916222ba44ec8b11139221e458888690f722c443d47ed91621fb2465c8d71195230646b88c090f3235c43c48b991ae22e23cdc9010f3507e648081f8918b240446248bd920222f2425c84b11a922ae42588aa9127212c44948839096220a431c84b10c522a645488d28fef22a43fb44fb91a213ea453c8d1114d224646888908f1b23c43c6485d91e221723f9c8f10fe51d2e47f874a91bf23f43a548d991ea1d2a442c8fb0e951fc647c874a8de3237c378479b91b21bc227dc88509f507e63f881f8802f1e6c00b47978f2e005a3c9c793002d1e3e3c780168f1b1e3400b47898f12005a1c5c34d035e0b7c1c552c580ce4b129bec4c326f94c860379320a62b1c3c98a53378e824cda9d4c72725714a56049929489db024c276529181264a42944c09325111cf6388873ca47301c491c53a78202494a244c095091102c604780b0815b023c056460d8e26183290fc06f243d122e04a848a891f0254247424980de0922123c06f048d092e037824a8523024c148428981260a22145c09305150a36049828ca453024c914428f81260a3a39ac7110e69147638a851ca45b024c916442180e210820a8c06d02a102a604780a8815f023c057460b8e26182a309c7130c25183e389860e8c231c4c30845238e2a148a28fc7150a3d146e38a851a8a431c54290408380d6020a39bc7110e6d1ce63888738a437024490d417f812205fa0bec09102f9060e0488182884701c4211442580e21092931c3cf24c5492e028924aa4af03f492b424d80de09329d2c77f0ec14e8e17d9310a743179c01a539f8da60bf29cec82d1033235c40c530181d64c029a6c24f06151f5640788e10faa4ce60d78067067a4ce292ec5c124b9168e2d1814f0fb221241c845a38b464d341c8442780e2109a9cdc37306d54e6608084e6909322a442447dd91de1f72991c08701ce0a7c021809c9003005c9918800848b01bc0178244a72f00c420352bd80de4af29cac1fb05f21f8a9c9c1bb01c14e460198406a71f07ec116538d83f608aa406c80d04e548ae049922a8aaf01ac02880828aa7155c2a9922e8f83133c32b40c38f82030a9c5c103098603829c4c103270f1314070538585de0c6a3e6c8d10f994e0e149830aa567022c98447bb81864acc3dd538190ca1e923ccc063011a1e649ae537f8fbe219a246c09509194df603784590c7a10929bdc45f09cd4d661e19358a58b0b7496253798b7213a29bbc86710e723c4439537581260ba4070537380c6030c3dd88ef0f4a01e400392c6a5cb018c9b9486981864b940a547bf81861eec3df88ef11c21e94434937380ee00242074491812a12429b8c06f05d6)) (q (ReplayFast.packedGroup 6 0x24c04890fd225244c489a9005067a2502483c1d903ce241a4a0c255128124f604a801b012600ac11594071525241e1d583b501a200ac3f18293012a023c00d8093044e241c4bf8949069a2634a03893d12ad25fe3a18709128227244e7897f0b0a085c51cd26726292526149801b0056089c04780932206252404d90ab211e0cf485a49a3aada29aa4c6c26d14ce55b451c4911811e024414c82952131241e149801b0056089c06887e3011e024c4888907121a085c8499103069a255e851829722d924f649e8217043a255a49ec93d0432268a4a4c949042e2632ab8c5cf0bed458604a80910b5615ca533ca67125d285e04a80930d5e1acc50b515388f21a2a881d16122060cf48a9556f88f21562ab6c0950122163cab5512590622222849c08f012602448499123052e4492ab5c4fd0ae955a600d802b044d559e067802902a118be3178706aacb51bc1675563910a22e42fa5561859a557e06880c5063551de25a9476aabb006c015822c9433527c3464a179432501c50b4a6782d2299aaadc7431199556654986af12f10d463a18350aaa72a1c3558a9293a320c4aa947a18f4223b24e7c09501261abc35989cf13a1555e19192a894e700e403b933b11ad273ea0389ce947328e42a08a72a55b1c7419483812559555606880c5062d554e476872eaaa3016405643518d5e09b441c930706a1553e104820b0e0d5536383820b06d9552e04582d5263155260fd8246a6ef0324274447f896a0f0c20b937708fd551e08184e8a8730f1ca1c554581fe0ed4189554389720f0c3128416aa830434434553f811a12dc458553d84c2468aa9dc5bb0b4d54e607a82ad015954de0e1836302f954d607f9533837a0382a98c3b5062954be07f952d837e0382a95c4d1084954a61748316aa4f130c273552585d20aaca91c1fd051154863a1834f11b5547e3338e0eaa3b198432d8e0aa44b4894397551b8b9e17eaa07c05f281d546624a849320f9519ea33840eaa2f12243535515820203cc84155138d122082a88c495013d1ede14b87b6aa1f0b5416b90aa8f6f02743db9332aa1b06b4086816aaa170bb41ce5509a6ae136aa83c5c109c94f6e02493daaa0b1a24362550381260bcc07047c9888e14443e48076aa03041c086906e8f931f2409854ff8b7e069c0f554fd823a0612434c06510d14d260838189035a05ac9a4814aa9f7017c303822ca9f3017c01a54f783e20a6499954f58efe1dcaa79c2d503e20a5413854f1897a186c20854ef838253b608b8150a99f1324a6754eb83860d8c179839c863b0d8c9484315863a032c18a54e9a52e2142a73cced29cb2de43348ce4a9c717342fb54e1917a22caa6fc5930a355376088817ca9b7146ca6cc7010c15535e27e851aa9ab0bd494454d381ee13a2a68c785068a1ce2a67c3cf0841102645b88c887ff0ffc0108408a99b0164a65c3c90801532619088310669531e44388dea98b163c27e851ca9871aaca4754c18b0e0f9425354bf89fa1482a5ec177035152ee1fb8522a9732214465868ea96f20fc94b9316a96b09fc93e54b38bb61a7aa58c591295f05dc2b854ad87ee4a3aa55c5df0bba00d2a46c585291952a627e856ea94f1bf42b754a586e61d82a44c57b2911077e99283a283a3077c0e880e0a94704f428e54a182560642a4fc8cb1109527698387e6a93709fc350549990720c8c9838354a92f09fc1b3549590f2226aa49c32306a952460fe828aa91f0234045948aa91b0224043818ea917173c347548989e6157aa43c06710da4bd496492f9001a08eaa42c08f01e60382a41c01d044d520602c80aaa8ff016c116542182025082a3ec7b310cd51ee07680e501d642f2a3cc26128ef0f0c21e947588224e0403c5473899e06e4a31856903be16da9c3c1bf02024e1aa38c0650a6223dc937814ea8df1c4c116546d807e03ac130844900f151ae2f0869ea8d300fc218841128cf4e0403b51cf8876111c8e750d1a1a218948645465803a02aaa31c5692435518630d86c2a8bf03ec924c053249151760d9833d0291516e30384070b1e1472a2cc111037206540be545781d2011424d80a0a80f1adca03545582fa060408f856ea49f0b740fb834d067a493aa29c103062d514601e8078a74317a49d0544f8aa216daa26c03102260454213863f8c7e1914383544b8b2e1d821e9c3d307a21c1a406c08b05be0d344065449a59e08ea963c055258d511e17683a928750ede0d3944707670edc1d98760a88f06942e3831b288b037c274544389861082160c2c10159510646888990ab1493e9278272a87f0bb407f83ad062550f62798558a76703d49d9543b82060c6aa1cc455084150de064839ca86b01b40e380e0a86700e4221849b286301dca17d33b013d50b644184dca7670aec9d9542b8da21dcaa14c5db0c15509e2bc87f0a84b0d341c6539380da4e4aa11c2e125f150862e081eaa83f072c1ce541d869a0b7c3ee880b28360044139541b869a06bc0b5541987520bb418d541785da072c9c4525f8396497aa0ac5e10d49504e1de840ea823043c0a853a3838e01b49d1540f87961012a06c015081d502e2678426a4bf0bec92f5409899e1092a03c5db0d4950163e587b4a8070f1ca00c4cf24e14ffe3ee816ca6ab00e40729354a7fb0c8c1a853fb8936027a9fcc4c324e14fde19a8829109e) (q (ReplayFast.packedGroup 6 0x1c40378027003227e428395a9133a466c392877d0e6a56540ae90e10a2246a4202860714fd565606b80c70032009433c822d14ff0c6c8ac499d89aa01c4035959508de19e453f899d0a66264a53fc019004a08b406380d7063601bc03695ab220e45542968a7eab5701bc036825b14a644062969100a8d30ef4a3455a98e4a1df439a95a90cf25652ad4c06b00de0064012822d201a269c10d8a8293f3269426a872b01ae031c038806f00da01ac00c802513f211bc33c822d06364564ad495a11fed56a68ac84af146a01bc03680ed2b524404296854b11224b92ad4c06f00da096c01e910700ee14b43d588910a954566038806f00d6409c886d15904b646424fcc9a5146a036406a807100de27e4886919b2b5246ba886c0d901aa01bc03689fb0a5a442488695a98b6e45760ae94c4946b01c4037806b0866113481349a58e4a56943be873512be2694392877d0e6a28d400c8025045a4572ad1c21b22a9457606c80c700de269c541821b09d24572acaca010a7e29d253fc21b149528d6038806f00d628d433c902b235a10ec50049c5a7860cd24d2ca7f138a19cc4d249c5938a14e4ad14a7f94fe269600c8025045a035c063807100da0c6c4d2825104aa45c488291750a5a56a4ad14a7f8ce619e4aca49a5818e035c18d806b0032009411689a5203656a44e5c9d3046a2a224d2c06b049e410cad489a50436272c11a8a7e934b25ec11a89a494e325fc19a4a3581b2031cad549b5946a08d44da49c5938a08d453855ab8cf213aaad4c0d9018e19dc27555a790ba0fa2ad2c34524a9568e52789bb046a253aad0c52d14a5411e1279046ab3f035c063831a86270aac189559d88f21292acdc5b70eed56662c88760a1df43bc7f3825921b9565e12a825122d556564d8823513fd564e038806f2b231764329558f8032009411655658eb25592972c7ab10d610dc972558d85ae24023c5c78b0475562e3808705041956261b98368ab0f0ef4216840eab0b2cb429d8b3cab0707bcac0c2e5047555fe2cb851aaafb1044060823aaaf713649e4d3c9110155e6256849308f60fa4abbc85f10e955d69358420aae7134421055678bc21a9aa6ac6cd0bc21932a65c3c909115126084818902d9505616d80e725f115a62b48184a77b081c3f153978aaa05ba96ac1b705ce0e423dbc2d50f6d4a760d6810d029d49d603281b5263146fe1eb8706a2db15ac921516185ba090289ac11b02a144ce0d9814e928303c40414307811a1a240fb8307047625044014307860e09c4409c8131283212c3614307860e25043614699899a1a641eb848aa2631c6c38e8d309137232c44d5111918a209a881c06f048e00ac07050ff91ca22d42fa50fd8afe1d041948169253942d62ad90b3912a063a855c3710ec1428e3948772a1271ac4849509d8f0e49d284dc46d277a11c284cc51d0a4613fc20150958b9e17d2849c3e10cce17d2543c1bd2a05299e2ed940729aa1a7a48ec5d912392946306860b00be532a526c5db04f21a82524c6b5013629164428879095128a61f983fb0069282e00e939693af1acc10c83050551273e02c80b08e6f02540499414870f241c1c38736938713bc91749bf8e1e28e24dcd023233210c48cd49a391762024131473781a200ac3f1890701a6025404987370cfa501c36c89d712c62a3454982350e7b462c8ce868923491cde39b80d100561f8c48389d712c62a3411a91a28e6f1cdc32c890712c62a34331873d15391cde39486590132241c39b8a9d12c619b43348a03150e1aec2ec860b07ee28fc29b8a56925f1c9c39bc7850e6d24ae0918338924b0fdc2364921a89201e204cc09913d5247633a860a921b1c842e8922e813302644868a9c8347068c1d943878e4a0e1a48cc095012216442b9491185ba22c2486c7250f0a241c39c45bd80561f8a1c3c7850e710a7619787068133275cab3890712f202641c385bd126a268c38480d1011e024c01580910afe05a419487432266426c87f829d0e96210c1a9833d0fc644aa2dec099147e079c29b8a48870f078453c409983b225e404c83872ada1c243a189250af216f43a58831122224ac486821d26292446ab689250af21c243a185bd10724a7c04a8093280e24bc48c8921115f11e46c345bd812a024c35786b3125e501c495438783b2150448e409992f21c243a185850a8202644e789b9107255b494f89c302d24cdc4df40998a82026429d8a288133559c48389790e1216143a180990d661d2c42183292ada0e1c1a981690a7629121c3d56d070e05a45354387aada29ac1bf956d2ace241c4bc85850e121d0c04c86b310724a7c2dc80d301a2033c047802b01224cdc2db87810eee1ca412389110136282a1a8c5b70ef102662c287090e86025404780850126024450b88df115e14ec04c8a51280e293204cc3290b0a09b41a89133222242cc8df8389070e0264aa084ad096e16f250bc6b5142d25d62c69160920f241c533897892e7025404986b10d5a25cca03897494cf0ed4533508b947e40162a08a7894cf0ddc4e4c08f01260b3416386bb2ab926362fb897f917220b24abc321066d241e48389ea9293048c0d4494191524c6223bc47508ee4b5249ec9630cd22a1a488d08b212a0cf484e4907aace0d1454e8293076a0eac0b08907128209b4488893d21252506068802b0fc6) (ReplayFast.packedGroup 6 0x527ea4f901904aa45caa4fc24f04a24102a47c70f291e1cfc3548977110a021c0458819054e085c4b0548f8e7e1aa435d8a85293e523aafac6ff06cd57ce10e82a6abe3239c39755eb82ee4ed2af2d29f0abd576e3398734abaf0e4c3ba55d38cbe086435994e2ab8b0bac1255467805e007411647bf8f7e000c0079466ab8707ec12455bf8bb61adc30655bd81d61e2a209c3bd082556ee07b80aea3c3133417a869d0db11e2e8f0878aa2c307dc8b055ad8efe1ddaad0c05b02852c462bd8b10ab1b0f94a8d5581ab023b443588e50ab031ab43558e48962316242c38b10aa3b164c28e54ed886e4bc2477d4ed11dd541e07d831aa5170db4155928a91a753b4469906aa9db10ecae14e079c1a54747034abf80722afa2b4c11f0ad108f621c8621047a1ffc401926d10de053405f8414a7d707bc1718238a77303c49dc53df83fa08aa9dac4fd0ae14dbe2f28034a6030efc249847aa21b18dcab944ed840613b255fc0e526dd2ae60e194ec856b443412a82b495632ac49808ab904362afa980c21704322b52558ca9f15620874550528984fe0b22054c059015143fe35885f4948f1c642e690ff0e5d28be5238a25945e14ec5124a478a8214dc5235213864248ba906c4e908d1253e312958080c3253c030843b00da01ac21484332bd5475e0cb80aaa2b307bcac647fb8ff608ea890d2c9047542662b5817ea0cb0d649445061a6662044aa54a35a4de105a482c94b120a04ac49c494fab420182272c06d02c506660da853102950186ade806d00c201ac091816280c3066421480d9018e01c40368027003242648ac80612226113422891d323ae139420185c10c0e4754830894e80c310a48ac95bd033200ec890810700c24ed451a93010f4e4b340638027003202ac200818720c9018689080eb024610a406c80c700e201bc03093eb2b8656b422891b1241a0b5c98087a52a0e4f7c90955ad804e0064aa2c35b24754fae01d842900e256fc51a825526021e9c3f995ad2b8a4fac22690caa7d707bc0138019053e576a9efc1b52a7d4486038842900da1134adf9120a76b03649f55159833201c4ae99158a5e34bc42218449241d4bc68fe844f23fd4566226844723f942661da959e834b06943b04fa988923ea2832c50702614186aeb807122b20ad61289170833301c403595bd209a066415a49f9811607dc3c642b580d601c4214802700320ad428385110802415a15ac06b00e2048c06a8023056a27e47ea9061200e065c0bf506180d601c409182b513f23f540638019015601ac038806d1ffe041c0d6814b0fa64b343ef89f91faa03640c3813102da01240239057202e532c830855520ca031c978806b00e23bc406c80d5034e06943b085c30b6d27e6035807100da3ffc08389f9200e06b49ef950c93f30104035807100da3ffc083806f204e035c06a802302fe06140c381310f8e1f2c3e887b528ba052c82a80b506c6027481a8293052e551481f42b5a98a28920ccd5bd00d601c40368fff209a048c2148027003227e4af8906311a614a429a843f20ca415c2e190990332415415a90072bca0d6ea628400856b01ac038806d1ffe041c037902728ba1f4c966835b25f60b8c06380192a1a3f549da80a9056a405c149903503de09baa86c041031204c21adc06b00e201b47ff8107030e069409880411fa906661d8806b00e2035c06a8199200e0e74035807100da3ffc08380c700320d241b980ad1faa01040c4950d02621f2c3f0419981aa008c0cc835b02f94266af9807100d63bc409180190ec256ec3019098abe7009c00c8593080157c64fc806b00e201b47ff85c10a5241924fcc42901b2031c27589f8abdf1c0429049f980d601c44fc9062abdb0b5caf655b7886a56daaf6c2dd206157aeadf9000abd30a7c0504ff39fc618947f955e784da3622af2c0d500460614af1c37502fd5786418833aa56f1cbc95b8336abab03ac12a82d7116221a43d2800500e9253e294894eab8310e42229056ab7b5754ae980712b7a10ecae055bd80e201acade8fe8abab10a40ae95bf00e2575421d844d23d1577e223845123fd57760fb8900abb708842f58402abb325fc2fe52e385ba4b8aaebc2ff04aa4562aeac07100d64134219904eaba710a4adf55d1a0ce10b482e55cf8ffa08eaac6c24f2b1957363928734ab9727444ab55c981ae031c18b55c78dc60cda51ac07100de28d48d655c5889a4612ae1c44d08a2483aae0c44d21e956fe06c80c709cd56f62198fecab77009c00c8400ab7321ac97a926d25f2002c0a54265905a201c13255b7885e416aadac5cf0d5617da823c5d90c1940be823902eab6717342fa55b185c64b4232ac8290675194632a86fb0ca156be21d91eca3c710c48f155ad8c0e563aad5c3c308f555060d69540ab5320a419a559584364c52ac9c21d0d6617f2a3ec58512615016a028130a7ef272c82651e1802a001ca3a49f993f229d2870c03f00ee29fe1f589ff90ba1e9a4fcc4d7143526d64da894a939710dc22191e0934b51f404f499d8d761d8211bd3510f4a08dc458440592be56944d284d500e201ac202899d08de19dc4e549b186424fda4cec405134a035c063807100d60064012899d045a2804219844d202e093c18d903e933b01c4035899d11a626c411a89ff0e4e564a4cec673139510164d280d7018e)))) (q (q (ReplayFast.packedGroup 6 0x5b5e1b6836905e60a2ab6ace3d0afa3a92b69c70306cd59b610c966cada3163c27e851b298a0f24b67c05d08055b360918956985330a429e8c4e9d1314f474456cb842e2f92b4fd69f28415b2629e8ccaad8f5b1c2c1858516292be6b648d950b162be2b64c5830b0a2bca557c58b155d5b1e71e858b16792b4eb638cb30b162b4ab63c5830b0a2b2ab62c58f09fa017c02d85209ce71c3ca644c458e1e39ccb038c44ad874a5cb4956af98862d7435596aead8313e461e479f8f3e1cba912c6ab244a4252b5fc4f91cbd5af627996bb89e23a1ab5cc21d04362d5a719c57b0b0e38cab5bd26921295ad62bd858719615ace454886c9bab0f941f18dd4ad5320c4b5456b18e1a48c2b57c5cf043617dab56c6af11bd5aae0b2826906d95aa637183349c6315ec2c385811c615a9e32c9607843a59b2affc6f30dea1932a57c75b2bfe52bc2669606ad4b0e4cafa56a382f20e6c2b886fd0eed22f645e88e2a627173438c9312ad430c84390879aa56b0dfc95a4e579cae39aab4fc97f067515b62b68706ad1f0dd40bb968ead3b025c0c9569b8e4a1dcab4cca710bf559de38c9676ad2f015c0585695843a5a4e1908334abfb16441ba95fca37f0f548df55e1abc21d2ab48c5370a823a2261bc6ab186d5a3e2b886f70ec15a3610e809b054d5326a64874a9c8f13340704c6598ca1acc3588c3898cb319435a8e46986f1abc3568c36ad17237c43d84a69b23015c0554af59b22162c57a4b1d8a762c7270bc53b1c2d5a2617f82c8ad0f13042e456858dde144ab41c6ad0d5638f2888c6ad0d56392a347d1110d1d5a061078334acff086ca71567d8a6e2cb2b3dc6ff250959e6260848aacef196c39746e7905e20c4443874b0dce144ab3ac6b1148d376e3568ddaace70f3cb38c4c9091557d6afa8776965714dc595566fa4fa0d9c0e1817e93fb01844fe566d8e7e173c355966ba4d217dab34c7270cad599e754853b1d05599646488b72129598e384870b19cd598629e8e8cacbf1df4b07565d8352596e0918336acb313c4468565786fe0cfab2ac3210671594e38887830ec1594617f83a49caf14ec72b548b8d56522ab27c1cd01c159361ed86592129592e3c08772ac831cfc2e8871911b658cab01c4f11d09555e39485d90cad52e63a1870f2aad1b7626682f52c811b6ea5c86db0dba1a3c44d855ea97320e4a5c929f2c0559269189488ac8f1ca432b564587ae0f243055643841607f43065641852200cc248563f8a8258f629b8e8cac7714dc2a18df2ac73150c701563786424f0c4ab56358a6e334a0e0c1c1022e05fab09c3932c2558ce472872eab8f23343f888e5252e571c39756318dd652e2b17c8270669376e2e894b891df14ec2a28dda91a723bc469562d92ae53a41d25325874a4c94397562b804208b2b09c7812c2558a6190890cac4f195c327867724e158961128610ac472d3c0958e7eac431c243868cc8ac3f06e4070561da52e255aa5cc73f2971586e174831aa5334a6419d55eb8e1657aab0cce570a723782b0bc53f0a663282b0ac20305e20a42b09c7790eee1ca48f0561188b2195c33e560f8e4a1ddab06c111028537d629f85410a6637d2b05c1b903d558063558e76abd71cfc35595eaa9331d0ca4c55eb8b9e52e2547ca8f0d562a0a644c7430e7e3222af4c5410a663352aefc53f0a8232aa85ac57f216955ee076957a9493162c5245479896a51e2a2dc05f28b520360d7880c948f196c52355658eaa5592972c0ed25c955e61df95788f6f039c3db5415810e5052a9dc4b12a7551c60da9470a8c312f4a30544d89a251323ccc0ed0f315636355958ca9db1354a7652898d724a22a86c1092a19010e02195e893f3019c4fc55b7887a56daae6c43b2bbd299e3ae8a66a72f06c49cb551f8cb6547a9fdc0e927f554d60819526a9ff06fca7f551b85da54d2a19c0e9286509be16f826e91f712d447d48f985c223e247bc06911ed23d601c88f4a9671644b00548f8b1e57aa980c4ad260142660e29098a8c70bbc9234a4d8d722932a10c6ab2a354ac60df9420858303dc16048d781ca235a942c37125094a9635b94b28ad307142b4506585e6419294ac77d2b9925ce35a8972928301344a05229838a518a891c69b25293d2e3be92a49e2b0bc49144f098af2160c506481b8b16284240ac9a90e1e1aa404680870116523c35c86b712ee2a1410e82a7103a3c2440a8f150e952056784948f0d6e2a144d48087011a1aa404586b912ee08741538815260e57e44f4929f01123d2c89d91651036015c2cd80b10aba05dc5344f4b9e12523c35b8a851352021c04686a901161ae44bb821d054e205498395f913d22074387828725623d2c3a54f09a91e1adc54289a9010e1aa404586b912ee0874153881d0e1e1a5c8918f090e95448ea4786970d6e2a144d48087011a1aa404586b912ee08741538815260e57e44f4929f0eba022440d859b0aba29a42b59123251a4ac240dc0870d52022c4bb82a71036205498395f913d21fb440e870f2c1657fc53487410e95582e0448087031e24cab04d305091613f41e48520a95f4c14245803307aa52bc14756078eb61d3c3b987790dfa0d8c2b856058c4a1e2ab01c6eb0abd58060bb8572abff1d743ad95fd82ee57ee2b8870506d957e6044808b2925523e548948f135157de26982f501c1) (q (ReplayFast.packedGroup 6 0x300e6848c2d2992329a5dccc2319fe5a5464e46bd86ea577c388877d05020dd494a86590cee1af43b085770b2e164460c8eb71772330461f8c651cc52ee63868c370e7e300c5dc8eb10e7e5d42601ccd7180659b45ba4c198efa1c4435e87610aee4a5432c8c6d1cfa1d0461b8c19198e1c3c6228bb90fe2376c45b96ae98db1d0461b870d19f631b46754cfb89e61c343a0877d252a196461b9753177233ec4669235109e166cb07837f074533ee386960719f658a46df56078e1a581c6104bb9986e30ecb0387f11a262ee494b96faaea71d0465d8ce52ea31c341f296b6a6d31af43b04c91864213e49b44c199b42324460c8c658e16581a61bcc3718c95d3e1e98426ae670be49de4e658c16017c1134281ae660a04732573385023384b9982812c2e5d3633c9294a95f16440bb94af0ae55ab639f96acae971afc2cd969aae93037c17a8350ae8f134c2db43518f020d42ba2c7290ee95cfe9668866978f4a7c2ad4281ae664a541408bc72e6619e4b9f97438a7e5d062998df2ae7f397429c8de6ae7b0dfcb2f573180b206a26edc4790e1e1cfc41c88c511be22743a588310ba2376c34586bf2d363d2c2cd837f0ab248dc3778295066931b63a5883118da2fd4b7d8d4eae0f28a43055681863e5a02aefd29b02ee5c1a5e3cbc70e1e0a04764873f2e621d2c4188c631a820c84aef573b8a8214ec65f57378b061604656529b87264a6ab99c2812e665cdcb9cce7f0a663a8ab9bd7331d995cd6265848aae670a046de57319cde5c2e2c38e42ac731cfc46656318b063882aefc335042e2fa29d7c32125513a462ec860e9c6314dc713416b821205aa702ce311c0939c623c84a3094e16ec14c96310ab105ae0b587d70f2539961408cc69cc34ebc0d44e5f803e00cc2004e558e821cfc7544e059c0a160c2bc8e189c0b386c2be8e60978f5c2c72086b518c12e9e5e386610cc62e9a5e3cde30cda2f1a6fac7410e7e399266ac3210e3a0cfa477c8ef1956338c29f8cc891df23bcaef8545193d23be65185431985139603584e48dc733546fa88ef0dc5377eb95836699ab377cb1c8cd49bbf3954738853d1bbd335670285351d211b8e72f85391bd10a061ba859705025bb438986e293fb27f4b2188ac85035bb41fb828119aa3382b97c4cb2e255cb62cb813d2e4f075caa881a899ab5c9c2a2853919a95c9e65597258a763282b83c72507265c5c7a584d30b6e033cb835711a60a5c0626584cd2d35590e3a0873f19b14ede38e871b18f13b2e66c859d19a137ae6f58b789d5b2de43368ca89bd7198c67449fd8b0615e465842818b2e5bb414084fd291e05dc2d997130ae90a06b7683750b2e1c4c371828091c30da41b580932e55232e048809306d50a0614096ed07ee07644704281adda165c1ba871305021b8e3be87610c064a52140c3750b2e5bb4b7c83f70e1e04f4140859b0dc6075caa881a902ca147427788cb1d5a5c8c41c929f0ab63aea465d7112dca14ec2a292351bd51b8e14083750b2e04f4b3096ed2df20ff41fb83f50e1e27f4765972b2e4e05c40b985b7006a134c26788cb06ce13b4aab8ecd1a06147419084ef0dfa1dd43a796430cb25cb4762428186ea165c09e96612dda0fd41fb96f907fa1c3cb808a012e565c9c0b2817102e600d42ef851d03ae13bc37e93b706fe0d9c3bb877b04d207f4140874f0d7e183407086590daa5c9438796e51a0614ec2a286e32e5a37ba9dbc70f276e3ab4b91933ca76f1c3cb8896e50746160c39f93b694030184500570186ea165c09e96612dda5be41fe83f707ea1c3c4fe8ecb11965cac1b4836702ca05c40b98035050214740eb84ef0dfa0384b8087770ef60c843a786d52c861964b968ec71d1614f46ff572d8e7e5904756890cae570cac1968034acc3024404781a891975bb41fb859713fa04f41fe837f1d9a5c746a083210a3a1c14b93809106c636b41d1884f10a220a441b9693067e08cc107958a8dc71cfc37686e30d1a232446588e7110a1cbc7564ecbacc23b2a94dc36b06d2024c37f929aae53165c29152a98e1e4aa2b3dd67b2e2d5c9e09e859706ea06a4b6b81d7003e02b2b92cead2e4620e494f8edb1d76488499b8e2eae471d0439f8eb89a1f160c2bc8d0eae430ba41455707838a5c1a94dc78107264a6c1b5971f85ea1dd2b8ec71b0e3a34a2b8dc74f0ee95c661b391230e0d5c5e3c083930eed5c0639f8d352e023444b8ac839253e4882b30d6611c015c4e1e4848aadf35be435686af18755c4629d85451b995c3eb7c86ad1c715bb62cb96eca3e347c48f2849721895c1627786ef2e095c3610b8334ae171abc63157098ca6193c2689270ae0f036c0e5929aae0b596c2905703ad021842b80cd350afa3442b7fc20f26055bf6932822692931c3c3f88885252e206419c82a7012e2522b7dc2172d253c1604d8f04adf3394435a8c6cad4b16142c18b16ad371df4b4d561386e2584c3c096a4adef14ec74f56f58792123aad4d22711ca1bb4ad456f38dc629c2b78c6b111bd532610e94c8addf160c2bc8e36addb04f429156eb82465312b74c70f0fd61fbc94b874b0dd20cdab73c97f29c506362c2818cadcb14ec2a28df0adc71accb6e56e189f21562b6fc21d04362d8a756cead0afa15e47224ead9d5a160c71d56dd843a39cab6dc5e50e0d5b6610e821b16d5) (ReplayFast.packedGroup 6 0x5dc2c895fb0ee20daab36c5db0d7209fc35086a5099a1224013809506f659b405280ff0599585eb0b8cc6ad4f0decb4fc59527495a6627c855eacdb1b4c070839b2ccf05c41b556658032009c0358071080e11a2b2cd4b12966140c245564d85de1dd2b1eccd30a7a32a2b14ce7d0a6e3a7ab0cc4cf08dd581e3348b68ac07580c2a18537184d580e61e853d1849577e279857b178d5636aec8334aae3196c6744abf853e2afaab5c6fd0a3555362e485af03a152be2e7868a8cbb197476c54a38cce19a45d8542188f238ba9b7c4f32c054ae62bd8d36a443399c2be8e209e8b19a45d24e7198e208746764bc7978e20e240ec81d055138ee439887e9c131c9c3c192b89aa335442bd857d1c45354673485871c7534be1ba839b02e20da268ac3e507c6373a668c4f32d81324627996be91370e64b8f83668a1f165c28e42818a1e0a04ab846bd91364882140c2810d7a143c637c53b1d2d2ee61908bb88d7b0a04aa6850f8d7a1c142878c598b2e528a5dccbb90a393136345889b0ab925262be8e408d7b1af44a48ec8988b1cfc2be97149773048c95449c5ade617da4a4c5cf0e7e143cb0c86bd1e89178e2f1936e8d7b2ee44a4853b0d7a27142bc874118aa1accb6e8d2e97731aac4a4853b0d7a27142bc87410e16143c2cb8bb90b2e1d041ba96ed027a5cb428e8c3302ca13bcb8a4bb98d561c2c10e87f1252e22dc19d942102462ee235ec9490a7630046688949138a1af42e786ab0a7615e43a0870b2dda0f6cb5687f1195e21ec44e88b71ce217ea35ec9490d7a14ecaf48cbe94e314ec2a08c3c938b311428789492c325c3c626874718ba581c2cb821d027a599c2e789c509de1bbc29083db14e250824e2c70b138a34da626cc590a76313262cc53b2cce349c39f96dc988b143cb0c8cda97730f6c29149499a2a1af4ac68bb902ca25225dcc5790e821544ab5870b188a2ee410e8c5909f23822622d56b0dd6173c6228ea0977315e43a085512ad61c2c3f896c31771252635e8d152b1a15e43a0850f0b2e55ac385837506da09a44a485cf295e08746098c9118b12526ab58c6f12923542a57d58d0af21d0435e956b0e161fc494b94af2d26304aa57c70b0fe24a5ca574d159a2a05dcaef4d158a1e1af468a8ebaac3305dc68ac37506d21c5427e948f0ede3452b03c71b0e3a349aaefc6bd1d75563635e8cecaad71acc3558c6e8a1f143cab5957185023b02ab5d56b0502143c2a08e76aad7143c140954d8d7a3b52a64c0ef09b552be67696951aa552563348b80a0c359946ea4eb985aa4182622d7230e1638242e78c451d7138263f888df11a2227499b8d388a1f38247379495295e58f439f86ab2992143c10e8537189d143e286850f2d3d532638587f10a6e4a5c62796951a5152be7048e6f199614dca4ac6bd1d9938261408c37292a150435e8edb0d7a5254af485810e161cfc2e787f1252e22dca57821d18b2382460954af8d7a5254ac696931a31525635e8dbd1cfd4f0eb559220977335446098d33177234e2892d1250a254eb61f283e31bad3d167a28c62894752542514c3fa75a22ca35ec6bd05023b0435e8c3f1d914da606188a70b49271619089c4987f1af461f8c630b9e1cfc7a2c70b1a823aac6708e8f043a0c8427c872327865a4a765c77d2c1e2eb42db4eb7899e5a6a4a4c21d064225226fdc5971bf52346190872311a1382619087232cb137eea6886fd2945379632c95929bb70f6c2fd4dd58b9e1a326dfc21b1a113456aa696d69a1f1cfcb5b481d903a22ea684d69312fe55c2683c7410e7e316a66cca712ae132e63a0873f1d6d329e3a0873f1d5d329617a8f4a988b48c499b4c03846a189a5dcd337113a5ab25d6c77d1e96134cb074a45899616da4fec89b0d150b2e03882ca8d7b27f45d686bd05020dd4388877d177258624fecbad0d7a0a044fe85830af2336414089fd0aee160c5d686bd186e173c6018a4502ee329c1408c371a1a30c4190821d18574a5419a8659131929162bc85831c0a343c61a8321043a291419a4c038aee15e42c186bd050232c465c9736948b20b445c8c2a93fb2eb435e8281186e1c443be8375188a300c4fe8a45194a1b943748cd907c2341c61fc2810efa1c441ba8c3e9a0f316c10e969899b3387c71b8597197305dc653c4fd2da215d2652c70b11be1fc443d9297116e329426b83e1094611cc65c8c5b19f6311a522c77d0e220a0465349fd8e1615443a089fd10721fc494f9297116e329426b83e1148a025c65c8c470b2e04f462a81a902ca4cda65ccc192b25329661c96951a2927f665c84d71d9627f2601c70b06ea379460185970e821d846fd94af02ee13f42d98575027a5822622cbad050230dc66c8ca507c21cfc38587f1116e311267dc59702ee55aa66cc2810d7a2eb439f870b186e1fc445b8cd918564a54b538c2499b31cfc38587f1116e30ac64f4ca58e7e1c2c3f89297116e30ac6568d0d18db5a546184c2badda593494a4bb98b2e4da25d6c6bd05022ee45d6853f1c112eb65dc85810e1a1cfc29f8c37194a30ac68387f1252e5a4c10b8bac9773141c1ff85810e1a30dc5dc8dd50a7e31b2653c375187e3362636cc2d194e300c10e82291e892ee62c0853f1771319610e8c5c97731cfc38687f1252e22dc5dc83e5188b306484a4c3f8b224da260cc6592529))) (q (ReplayFast.packedGroup 6 0x30fe2bd84f30b9e0f9487f8479187d613e02e851aaadf13e4ab7456d8ada0db2c26c6b904fe0dac1b38703023a4264352527f853e039c93f584b90460c2ac24c5970a41611e04982f52f116116171823eac0b12f4b024a7f807e0efc24b8a7f3087039403c58418db2134c3bb583f85ea0a42c1ec721046a5e723d1cd8907021e8a8e6d83d22fe473412791a2b07b60f412e8253231d60f68b5825722ad60ee3c097850eed60e608085c8b06f1c342c488ccb06b10b41de81f7097a363ac18cc0f30622fe2c19cbf116f608745b54c7b842e08646734c0fb06660d45f74bfb97f631ec10b8c0e97f7086c10c8bfab06b196c5f958338cc619a476758319daa197c76c582f8cd63b522dec5bd01c1605601e9814b05b098403e582b807a01dac14c2bd0451609e0168402b04b00e404e5823821a052ac10d26528fd607eaa78288b03b132ca65581b8aa205fac0cd54f25214d3e9a78308b02f1304273581584b601d2c09c52d0a916046229841eb01f0f0c25a8410b01b00e403b41c9839244d2c05c4c12e25601600e980486a70ca41a95809838a05f2bf3c05f006a0fd4bf358078116022484b47fb85ba1feac02c0310805493e83d906d20de41cc9279074ade700cc01896f2b0070b541865801a3360cf48ed57ff90c61ee2bfec051045a089cbfdc6bb0c155fe61bd86b92db95fde2ec86730c195fd610182f10fc55fce26483cf084d5fc6007801512015aceb5986c2af6f1adcbdb49f980ca019c1a147fb93f21feabf7c65b0c514fbe1a197e300ca4fbabf6c58d0b5615c2b43c2f9049556a62d496870add2716ad486e1138956a6ad4872eafd7017c9c8822eafd312b426d57e780be08babf2c7010ae215d41eb9734afc70cfc1a181b302955f862658488914716940b687df11455f7e6d6851aafbb0ca42c2818f07021f9c9838352ad57017cb5557db8f061cd2950d2a10ab55cf62cd973d07455f662aa912aafaf189430e91ecab7b0b5cade57d597ea5f4e3568bbaafa30a1413b8280a5d306e4048810125d15f3e0dc817c834b069c0d2535b80c64d6a103c20704915f36049808f058e24dabe5c63d28715f260da85292ed55f1e25d9586af8b12bc2969586af871f4c9668132af83024c17880e0a86312d41e1840e851b111c24b943084170a34144820b0d3d5efe08b90988f9300ec3e457bd875e0e9c3b053dd836a4f72bddc3bd085a14441f457b981ee1304055802109115ede2ed86a0a76b163c9da57b581d601e2bd9c3f70d762472bd8c5e129355ebe435926d02955eb63828368af5712f40f78d8eaf531a7424557a382d24cdab66c0d901ae1ae436c49fb94ea5e8c29d89fa949f04ac4ab4a4bac2615ba4fdc72913f6293a504d6cd0a3d27ee03089fb01b2031c038806b145e2824906806113f60f6c1fb967514955e9e194833eaf4b10c490257a38e4a2a62bd0c59725255e7e06c80c700e201ac274846ea4d349a487f579d86520e0419f549786e6525aaf7c6bb2bde1842bcdd49b04fe5b4aa4dc6b929355e661fb94d6af2f0fdc48e4a7b945e29042998a7a900307bc40093eaa5cb12bc97254af8d5652ba6eac6ab1ba91b7634e86dca12b1aac84a528986e64a22021c0e7008554d622c9534a9ff03cca7f560f8efa583a0bac59102e95ad635d96b4a9af163ca6b56638e1e598a909c70f242508de0338236921b1cfc4864477811a11da2d1c0650b4508f6296823c8f2b01943ca43b781ee0eda9eac2dd27a956e603295b8abb71c9caed4d8f8c4a363c4a75795888600fc03b554181125502bc9c311061e0382bc8c57d0fe1583e392877305f6583abc7c7290dae1dd2bc6c12b262d5e2e02e8400af130404988489b8eea0bd444d836b023a05fa0efc1df0e5d5e1e177952eaf0b0e5c1ca80e0af073b6c3568e52af030aac1d4836aaeff1a8478a8656aefb5dbc18b577b8dfa1bfc09045dd8bba0fd430557798af6161c50746478c8e1c1abbbc4fd0a020612bbac597027a5982b5ac5df04461832470c03502e62382660d6b5198215f46565773827a5312bb8c295074135861fa84ff0a41357e6af8d710afa35826afc5790b06357abb6c6b50d5e36628b2c09101260db2852d0a522e60a5c8b256ab812a5db20bac1752d555dbe17482ef0d415d4e2ed860d2ea6520e02f860aa7f701149fd4e658e0607fc732542183860612750c02f29053a1e74394211d415db61e48034aed7041c0a5576985e60a42bb3c68904e15d961ea8488aec71c04308576186fe5d7e4158334ac431c3cb10575d85ee091abadc4cf08415aee29895409cd3164428281751cd25adeb9a85749cd31644b5b8571091605d49354c9199225aec73444a989ae12a2bacc6fd2e11565e01d8076a07740ec809959722ad5d5e18282a2aeab085c13157538bb61a9499f860cae5b0c8cb20c7092c8140eeb96903aaea30be4123430785ca0c1aaeac0672ba95cde0ba8574ae5b096c1279022ae3f41448e6825523455c562cb8dad006a04e428e570f835207340c254998e1e526281dd18f2b2e40eab79c32f07951efe03487beadbb1654b2956c182260454383564f83ae593ab36d66d231e096481d56bf9762383c3318e14ad6f16442b751f18b3a47c2b57c3c92d5b13342444ec797d608d476356ab8a0a15c2b36c25704c2408aafdc37b0bb61ae413f86a12cda) (q (ReplayFast.packedGroup 6 0x21c443e853b09b9207e30d82db095e207c43886c6ad0b10ec7e2566da9de41baaacc625077a12f420b463586b20dec948462f8c6a18baa6cc455221922f6b3b88bd0b9a5fba51fc373147d50b627c89fca7934f2487b849721054f2624d849321014e4607693c91d854e3e389938ea373067c87251559f823ebc3128f66a1df017c2034a7381ca29ca872c0550285430e02c90058e261c54802501f89263b0c344901390fe21cc23e500d80ba050a802c3c9080d3b0e24997e899871c4c38a801f27212fae076844d28592e86388871517d62e84299853b19912e865f587111742330a5f5c7130e22401466185371d86086c5f550058e261c4438a85330a765b7a7f8cbc517e214dc5e94fb389a2109a622cc450c3a18847d94c459ed6186c7b14ba18a6e338a26dd32909b52dbe1709504952721a4adc8a8d8026103a53cca5722fe468c128905094af295c12c82532025295e8ab825f204528fe93e81c306cd28e6b36971e945b1c1c1af86a4940f43bc5038ff104aa439250fc11d02f9281ec5d82571fc527de80f8a0722aa27dc80f8a0722aa404250bcb6f2d722e82503d01f04ba097c129902093ef095c80649eb8d6a0a9a4bcc6b12d1925ce21b842b20b924f60298082923b1584c0e48f782565a1495444678d5a311218cc4530c15068ec56893d14ae62b406880c5012a023c049989f08ce068c50f8a3f152625e423c88f729b262ac49a90b71356247414f91b906320784802491d8346627c2338a1f14ae2a4c23c88f713d615f4aac8741315a1c2451c48f792f228fc04a808f0052006c47b89ab028624d404d98b891ef076c14041a3b15a068c233989f14ae1d042a8870901a20314047809306360b1c47b820f140e287c54986ad0fe24a5c4d5931513d5068e53c84670cb225cc35d808f01260ddc16682cf13ee24742ec871301a2033c014801b00561f8cbd7845702a2058c0d1814293ef0ddc0489781120d25cec5689630cc62a32233c46712e627dc50b989f14ae034400d802b0cb225e450183f7145a5bb449a94d9218662c40af83a90fc6089cc608962a1872a4c50f847912f20254047809b218525ce4b984678cb21aec53c8a5f08cd25cebbc813d024662b41cf989f14ae1d0438480d1018a0254047809312e60c644d58a1f152625e449a857d08f2026c3f890bb216e4a5c14a833aaef319645168a799406285e50b98ac945b284c51694ba94af29acc56897514f214ec52b5553825661c2a6cc9793156287c04a808f0126024404d90b7212e11e40b489e694bf0fdca6c94de8e6f1aa439b9552945b1d6c233c3f701a6031401684e9123a109c2334a178cda258a509c5932975283e50b8a130af2283a50bc57d0b06297a4b9ca1712e630ea503d779145a15f450358c1a2aa403ac5fc08f01264d624fec4790d5a27f42ac58bd811e024c3a78753059d62ee12c826121b962e60959080aacf02540499566b16f1bfc381864cb16b161499e52f18cb210f4978515584b2098412f915491ef023c04986bb11ed403e04780931f97403cc5a8fcb052a3f42c5ac29705324042c59d2bd208d5ebe394865291ef0dcc166409981a2033c04c839c821b06b408685312f5e23dac58c093012262ba9cdc09301224e6ac57c37106d562b660c8a9ca6ff23dc9bf9396b15725e4549826d13d5403e7e7900f053e40c28c2c7290bc24612c54c31b058d09961328338b14f00cc018832eb0d71764c3558a58d5a1cfc38784f908f22344464868ab1471cfc356858b119936fe3558dbeadb71ca4b6d58a18e926176334985caddf176c018827f065a526ca03927d099a05ec2444949adde2524754589f81260254a0356258d760ff4b12589d84fe0dcc944989b859e03d40554327864e049419b588f9df23eec21b8faeaae355c46725877b11e61dc3888ea2b0ef1504c3b58998c2a19f2c4bc56b24b5625635889c4b12703b40758f8aadbf39e410d8bccad971c744e89692a85b01dc602d42d0f5d2dde5bb8cdd0432301262fd6df2d96317ac48c6ed0669623e38a8e5cb11b1c4c38886829cd721944454cc38e261c547358bc30436330ac45d38128614c7698e9676b0cb1accc325889a59617d2890c86d03de0b5c890588783de621616b823ab1074e0403d587588da61d4a404ce788a611647d549a581d250c424a89a496931c4c3888ce702562d22c40c1b32ed561fe2e69562b0fb03b4bca4d0f8d56343a0efc71d03bd61ee5178a58a6bf014c9af4145828a058ac3cce770cb639eac3bce8f19a6076c0958b30b0eb03dc078846eaf770124bdd4c4d8d5a11e42be8c4caeab1ae42f086a098071c8460151dfa346447c19e91dea6374c6cbaa567b837e06e4b3d58738bc21b2c3505689870236241d082692d1161c62c492a8b0df1cfc2e79212b0db1c541bd944ab0d75fd432b586987aa159c248586787260ee2c32c21d1389618ec2f8656b0c309ec93e51858d96193280dd01b087646129f3c01f27cd617e17b93bcb0bb086c4e2585b8d761832c2cc77d2bb55e1e2699786b0af1b2cb4d57a789a6132ca3551958e521b2c327515f846a5e9a817c713034a1aecaa8501fa2be40bc80f515fa2be09541289178a2bf457c12d9194b0ab018c03280691ffd4d3ec0a825b269d614e38a858f0ec161463ad875f05995f7e2cb97deaaef0efc23e957707d5) (ReplayFast.packedGroup 6 0x631c2598f010c2a00cc0329909048241cc101907501160b8498c88a90d861a14344967121010906c848f0103da00ac0a682e50482022c046907521020ba40fe84c920e263447e2825104764b643d2935084830b9403284b31e0207b40a692f926321ff44088241067a41e483d82ed07520e741a48315052609ec9999074b21300ac01281b50366421483d84cf2a35641e25984bd0972420c83f9081012a2372c82c4b305ce4be2c81d079306b41ec0d9815920d9514e1749452a65f0954bda531185de4c4246ad32f20e6235492b9076a65f00fc1de84bd085a1854208886f0f5e4cbc83b92f381d601da46ac61508161afc40f8fc502063bfc839865105ca2354128907920e2511c9239531057a0aac15c907b01be41d42e381f709d6056422f906d20fa0cf4296824125e6556246ac6bf20e6185483c92472a620ba4149975520ea2354c1a868920fa602c840590190064b6443787a50822002403d58fd8d121b22bb3c2e12ecd63deae29072a587022c14a92c2ab7356e42075501a5924582102d79520f905360a69083040a12c40df9084a6734be41c7c7a92f2908160a690831e02081483981ab037606e40de838f20d93c0607688c2871f41ec837950105c60cf4c7b414d91863c04c7e820520e60cf40d5838f2672053483781c527d714a4842438f840a41cc19e82e30356036c3ec884925924fac12a907728760e7c1c753eb840a41cc19e81ab01b656c49f592c501d641c483a907728a70aaca2958fbaa9e0a42c0ac5e10d3a193ab28c7a500f93c060de907a8537113c14d4efd81d6230a5cac2db06192d560759814954b18f4123429b89624d6a102c0db0fc606f483d81b920de63ec06e80db01aa033c77e8f01040a07ec101907120ea0dbc1a681d52c9e074c5ca8aa5171e16140c987ef0fda1d2c42a829b16aa594416358fb903e63eac7fc7290c9963f60dd906cb1f73f1406480db0fc607ec838825b20ee0c6c7e2907904b60ed483b48a7882641f22d3c5272f8e169c453886ab1f314c420a58f781121e52c7ad7f5011641d2c79c2ab062d63c617284ab0d8d63be01781c6b107186c21e9883082961a62b3951730d163b6296906cb1d719247d941c7838e0542c74c0ff2725639e25683bf08f94fce17c84d10db128d651a814ca6cb10a42248421078e41f2984c2fb221a134401680e08f871854178907505d641dc17c908900ca0b4c9b2954a80230bc483a808b05d641dc17c908900ca0b4c07784b30f85002e0d98065067a002c97c93090ffa0044120400b801600349f958e585ee62ac839529d85a60bac176907320f607dc19e824125a64a72183c4b9060d2d66163829504b62d62c71c2d5052a0c2ac70c53131bf1dc4842538b8ee242229a7c2d5052a4d3c9c59332b1bb14c4c63553f836a41b40ab953f1f89636e432921f049a41fc30a8639082a10f484358d98852038c84180fd08b23f14c169086b1af4afc83858d5802600540a592d30475634e435886d24da4b240a580110475634603580fb01c1633e04582df25f1632e05c80bf095e12b425884b320fe42048429089012a5fccbc3968d20ed53e605c80bf2a2a03fc25784ad096212cc83b907f21024214844968d2fe54b3e967807c87970f2ca7c553f886601a483b80ef04b600f403c87a5319641cc16b97ef2112134c2669085210254fcb36c1b5036259b2c65c43320ee03bc12d803d00f21ebc44187ad104a1e9443298cb0c2a633484484d3099a421484085272861633683b825b01de0b6c126830b052a41d2c65c4ab01de4d7484084cd211216862d084dcb19303e4a8a8fc50866096c01e98c2b18f054483658c5876a41e2c61c0ed00f15a2e07784dca69b0a549a647bbb15641cc0fd80ef10e221f446792f5097a10dc26e85a10c2a09222d0c437097a23649ae84150f7642042d0968b2109630603d825904be41ccc5dd2bd20e162e622b893c862703341798312abbb022caee58ada0ea61c6a75906eacdb59b4836467181fa19c421485568ce30b9425e862524ae61c4338525784ae093c12a908720e23f14c559257210562aebf788c2b0e3189425e92f50ffa104400a894eafdf03bc1728255086e5812b6bc2d700ce240498c9159258607b40fb88a920e20a4c83a86c320ca0c74948868506be5b5abd7c1b7035e42142b5906eaf0336f45fc57799006212c363492180060034490568d8c2a06fc26780710c9218dc839908705ae095c0d186d7270e038484180f91f8a113cb6f968d21015b7e04684ad26e55a3631b908701f23f14324907304ae18540df8eff0ee241ecb46906d2dbe0cf483e9845259e51b2b8fc07d1f895b7e1e3864920e618dc843807103465e1c83b82572e6a45b4342869d0ee2493ab46c151226a046431f52d1a5a241b2b45c4af2d1a233c97a8411077a5a2c83e568d85b612bc363568bb03a15ac83781ad28c341b49c6c15920f11eee00782db01de12bc03487c50f76220c42584dd0d8a160c1e183bd1dfa3c04356968a8cdf19bc13088c39f8a207e0b090788cdf186c21a82db095e19bc40f84108cdf0b6c30d8435095e19bc20a881fa6ca21b2337c2db0c3612bc3378671919e1b1a337c3bd20fa005400482db01de207c18582930c3610d425787a90ffa230c03c823b0cde19c47e290730bd6014c9c69071052a41d4276868528c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4e3406181650cb2047417c8244823b5decc5b864d0e020482061c81f1f8a081430a811d271a41b405e8031004600a40619073067a41ec83c8307016a06d40d6908520de133c1d594eb2a3641d483b81f704aa08ec96c87a531e10c1e9c6906d023a030c8399079067a41ec40f8fc5060e081430a8065017a00c400e80230052053477f87e5101a41dc46e83a921060e7478087292e560c4c12c8251210e41c431886370e0e422408f906f01124c6445486c90d0a0c541b9928a862700c4014938d20da047419e907b017a081430a8307103e3f143f2814d20f2203483b83a911ba420c78095dd20ea53ac837808912024dcc0f7842920e20c4c938480d903e3f1418382050c2a02f40188efd04aa20342689271085224849b9480d817a3bf418382050c2a207c7e282552bba41d49c6906d023a0cf483d90892dae2034044839f30e1203677e96d7061a0034ae788228fcb0bb4179907720ea3bf412a95dc8187207c7e28307040a04749c6906d00ca00bc31e93212fea1f8c843907720ea0bdc77e826120f606cc061954b07022094c01463f819a49c2183c8c3060e12ac102811d271a41b4014802f029a18fc06587e5210e098412c907726e241ca3f2c63d0c6e41cc844833d04aa12cc83d9077288e420a31fc14d0fc641cc12c8255210e41dc31b990721110c1e18380b9095600c4c784307823a4e34836863f210612cc2589089210a0c1c8398647867a190e3b8907a8c7f00c42558105017e4e3483687a50fa2052c938811d08b2421c29490850b4641dc13094f90f5a20943d292d9017212ac102811d004600a40a680e10c7e41cc32482f72f82422483d9075172a0e04061463f840a185408e938d20da008c0a6833d25c641eca8190748b474e348368023005205342d142058062081421345a3a82e040c83d9371067a41ca11fc03f272245b48404205a71a41b405e81050956133c26484c3210a420484181b5011a3c04434938d20da133c9f5411d823a133c842938d20da12ac0da84c321063c0408280bd099242040468794823b00c49388429023a49b43d5881f1f8a0814839823f20ee3bf421090831dfa5e54c16907d2f96421a210c45908a6421c976907c860f12cc3239088847f00bc0a6842105d6168a102c81f1f8a047493687ab0fb24b2421480bd060e081483b80b90841081621480bd047e0964843845908aa0814841423f847e01e2183c255265e08fe0038238823b4e34836864320f61f9405f81ad084241bc83b881f023a047c7e2830720e6095405e80311dfe109c30a863f047e5de4844430785ee0c1a3f2d38d20da04140a44643a71a41b408281b3029110869c6906d00ca02f408280310c860bbc17582ed05d24224839907b20ea06cc045842125f23c04841927108b2421c30e916125921f64a2e47e1a5a64582321c0230052053407f80e0860f00a4011814d01c24e34836802f1dfe06d40d6908520de51cc08e8643048d030e183907701860e4483945a3b20e4224324824687230bac12240c3a71a41b40d9808b00ca02f419e85a30956133c26880c3210a422442392d4860f4e3483681b300ca02f4018830720e60cf41c884ab099e1344aa590850fca4222183c30720de047c08e802f1dfe190c3f080df048d1f9642492d48fc33bfc183906f023a047c32191588b474e3483681b3017a00c419e8391884221141c844218ffa4f348b04307a71a41b40d9837f04d20194082803102ca10840b78551247a1f9483981f7060e42049418685249e203412a82570fc23f14843845d22190c1e082938d20da06cc210816f017a022c2a8923d0fca41cc19e85a3210a019401884270c2a0c1cb469088a47b133c26490850aaa42023f2c0bd271a41b40d98065247a552c45480310fca42248ac861524866366c7e9080a47b00c425587e10fcb192421347e1a11212e4921908088434e3483681b30116019405e80310fc21f5c3d480c309560e2c83987e505f24224259908331b21084920923d08b241f47e2946d210d636617c90890966420c25580310c7a421c91c92711f8a10a4c1647e5895600c40118029029a03842138649211212ccc6c927087171f9442488110fc21ff40fb833d04de08e4182838aa2b300c421346719dfa18948ac9071315619c484158f180fa10a493858ef88765812c75d0810c2a5fcaa23d44720f1634612c807caa33053412b825920ee63447e253978ed61c1a325c023005205340718f0101c2131c84146438c86192c38340bd85a600bc3f180bc8c8f00c4c7546418c82191a276d58909da0dba05ed07305c641ec16b9077005202f4011951a817b41cc1729089099a4204268907f0786134c84282dd20ea0b5c83b82e320f602f405d82d3020a00bc368828b05220aac1a4836320e241bc0f793970fc21e3c01e88c28d371db434d8706a7f31dcc37d869ea673018c2588f012671404e01984272fe63ecc21184ab099e42048449085011a4fe4839820320ea1a24c77845d08aa3f1483e95190b760efc80988fcb1df080c83a82e103f641c48428f01210e207c7e2825f007a0a6c0da81b720da63bc83d53f9899e421425581ed27f2421c46196718c3a0b9412c823b1006212cc7853f98852117422a8fc520fa54642dd83bf007e23f4abd887f04a221cc838847d03fa1a2483a535188b24fe2120c02f029a) (ReplayFast.packedGroup 6 0x581403c90730f4a01bc405814d05b653ccb0290752f8241ca0a7d08720f2053c83b84c7029a207c0808fc5048a095483982f90c72440a122c1011dfa131c183838b20ea1e94405831320e60be4122438b903e3f14263807d088e10ec83e907f0c6e50e2189c14d25b24b8c962861502b241b419e907b05f60eac36c868527a90c1e40f8fc50202131c0a6809305ea611c9c9807100c241b483f852d00fa4e04a18908123c21a7430a980b114d09160a6806f0c725f04aa486d920ea41c434294f2840b0f1ca6c414fa8c641e205bc1a31dfa41dc7809083029a01cc0a488dd20fe41b4296906d03463bf483b8f0121060534039814911ba41fc21e80b9016a02dc0a790852712131403790732a321884c6a98d30821053e83681a31dfa41dc7809083029a01cc0a488dd20fe10f405c8205029e63e4037862120e5081621e886b10de49b43d78199000a63020a4cfc51dfa41dc05c82ef05d60ba4844907320ea187412c92e3029241fc21e990082933f149c6906d1dfa41dc175907305da41ec19e825905de422430e82e920ea4b8c96c87a50ffe49b47809083016a0524002807b0852112420f907c829f05340718f012106068c77e90772622422446e80e120fe130408183c321010476bfa907510161a2408e94f331ad047625c868910e241dcae286150d85040e21e94f08187053403797c120ea1e9443881a301c20be484484b916dd02f608193108053002c015801b005a02540d19081210e12d483f863708b255d2005c031018641fc08e906f001612ac25d84b5210a42042b584888017008c014814d060e4214005814f2112134c0709515018641fc219814f21120c1c8428205103e3f149c6906d017a0194122800b07160c4c9f181b30c8508160a79089040a41cc1839085004600a440f97871f8a095483b414f80160c1c842814f20ee09149c6906d040a41cc1c580bd018641fc3128490829f030c83f820520e60c1c842800b004600a440f93871f8a5fbc841400b848a081483980c320fe4e3483680bd08fe053c31990890c4a002c83d82ed05e641dc83a925731ca4b8c841880310de550caac9081247641f20a7c0df048a08148398307210a030c83f938d20da041405a8f011dfa420c83b85a305de0ba40a7908920ea1f6431295008c6709141029073271a41b405e810505f60bd483d907503660cf4959447f848a08148398307210a0474837938d20da02f4082856b21020234319847f21120bec83d81b326d511fe319811d20de0c1c842856b21021544122820520e6030c83f938d20da02f4312800b08fe41ec34482f320e918ce06f8245060e42149c6906d020a02d47808efd210641dc2d182ef05d2053c84490750fa621cc3194245818641fc9c698ec840b091410282eb20ee3bf49c6906d05ee41ec0d987c28c67047483780c320fe15442b588fb21010e4626598968717008c014814d01c63c0407084c521050c1e1839073072241dc77e938d20da06d401782490f861f8a183c30720ee030c83f838b2112189431980c320fe4e34836810505d20bb483a907b067a1f849ee4633a71a41b43238f010c66420c19e944720f5191e061907f07164224312830720ee4e348368531017a1246005907b20f20ea4995438b860e41dc9c6906d036a030c83f8531017a0414177864b10d20c4e08e906f006200bc045808d20ea0e2c840430791863bf49c6906d036a030c83f8531023a41bc05e8031005e0954183862521120c4c045808d20ea420417a838b899a1a74148817b09210c4e9c6906d017a06d4061907f0a6204144344307a90e5fc420b411d818641fc9c6906d017a02241c590771dfa047484284bb2d75047608e907b06264e2a08ec38b20ee0474839938d20da0cf4183438b8626422408e9073271a41b40d68089018641fc05e8105004600a40a682ef0c960e2c0708103210612bcb5d87950c8e42121c5c31321124e3483681ad0112030c83f8065017a12ac26684d3098e1f148409085210621bc1e185310866103a183c38b1dfa0c1c061907f004600a40a684ab095e5454070438b9dfa0c4c844811d20e64e3483681ad018641fc05e81050062037c17d82f520f641d419e834d07160c1c0b784b50aa24204369849086270474839938d20da06b404480c320fe02f431284bd0d92203483b8efd0ce20c4c7e2833d0fca41ea406c6c9018641fc08e90730c4a4e3483682e920ea14b494e46c9818641fc08e90730c4a4e348368105004600a40a686c901c63c0477e863301c2420c83b833d098a130483d9079210a42041d493d326fd1b26061907f097a0474839938d20da06b40448065017a4c6496486c920ee495c338894f1f8a1ef600392de8d934e34836811d20e60c4c83c833d20f6030c83f84bd035a02f404480650f8a21bc98c88a90f7a1f7c3128105006205341d4839d06921b240b786850aa2541c7e2831b28760334841849126ba4202189c0c3062641fa319c0c320fe4e348368105004600a40a680e31e02038484184c509824214a389080823b0474102c02f0491047601792dd0c2a41ec08e90870c6618e41024313897a0c1e9c6906d011206b408280bd0f290816061907f211212f49c6906d035a022403280bd020a00c4017839120ee3bf43f197f50f7a4c6406f90750fbe22a41a6816f0aa2545c24898d8823b)) (q (ReplayFast.packedGroup 6 0x91483895492ace256a15cc81f1f8a10ec4a2411d903e3f1421d84b5011a0524841806f016e3bf440f8fc50572053c84482db023a1e449ad8615007a5524838411d903e3f140db907b023a594215cc0b7103e3f140a681a301c2131c844861b05b659b447f414980de02dc17f881f1f8a05340a490870346098407082b90b4641fc3378633048d0ae640f8fc5210e113c05b8261057241fc20d8bb08573185440f8fc5089e02dc77e866f21121334840935d10de1ebcc164149816e207c7e2814920fe0ae430a863921120b6c15e800905cb096cc5d40099dfa207c7e287c3006e002401f803d11b241f4838886d0c0e07ec412938304550af6257881f1f8a10dc77e87a50f5e219444185a08573052483f80b705fe207c7e2814d2a9241c401e825b0f861eb441298cd048e18cc88141498c7a124205bd077016e421c15c814920e618f4ae24149857a420c83b82b900e205341758149096612b4844908105de0254070414985d641e483b82b900e205340a4908905de4e140708907075262c20a4d07702920b9483a82dd057a420c780881f1f8a018c2de808b25f21ff48b082eb057201c4005814d0c62420404a80e105da211483d4631a0ee0524172907505ba0af48418f01103e3f1403185bd01161f1442598fc8b7b41e483b941930690bae172907503ee0b7440f8fc520f20af48418f0120ee0ae403180df0956133c26484d1210a420484482eb02b206d483642eb81164c64408867085cb207c7e282e504a21b22172c2bd21063c0483b82b900e205240a690790b7a4dd417584ab099e13242689071210a4204844808d2b060b9496487988b7b41e415e90831e0241dc15c8071029202dc843814d20ea022c16e92e30ffa4b2431885bd01c212ac26790850f33056493a906c8b7b41d404a89590b7a4202318d07501163c0440f8fc500c60bbc176908920f660d4c8245bd8c6218dc35390890d12256a175c6c320ed0af683b80b7210e54d415cd8c5118602dc84382eb0fca41fc40f8fc526f641f4218907f016e421c3f282eb26f641f41de814f211216f483f80b705d6053c84484bd210e1f940a4881f1f8a3bfc1289447062a41c483c907b057a0ae42e384eb08be056483e906d0a5a0ef419e81b3146916f625e8d8f2f5607dc838945320e90e3e40f968485d71f9483f8149029a420c423908105d641d4049937526e241cc406806d20da207c7e285bd0f320b8c1c745bd83660e3a175d07f0292420c45382eb20e61fdca3042eb8fca053403782eb0b79229e423908120fe420c45388c3a64e41ca453c149103e3f149ae886725f607dc16e8799270a41e484498352ece0bb49a54847a0fe420c257881f1f8a3c043f280630016053404a937120e66314406907506364e1483c82ed211241ecc1a98cf0ffa23e4422c33d318d20360a6959f26e91fde257881f1f8a3c040319079075241ecc1a833d319e1ff48b047e581be491c83c47c3886e630a1c7c3ad20f505260a49073016e421cc6293852112189483f87c3318a586c05b9087318a4e14844814920e6189483f8615071e533c840881f1f8a41d43f092bb20f91f8634484d5097200fc22193c92aee17ac33f438f829241cc05b9087318a4e1484482e508b21154841907d0fc20534038937520ea1854bf9908309663c0440f8fc521024f241df868908fa0e3c43a47e1899e13248429081011a10723e1d5352105107622a907d103e3f14b3693388597181c234424184a207bc01e98c304421fdc3d641498c2a571205bc0b70c2a63dc05b81a3029a1874310908920fe0bbc16540b7a0f2052405b80d7268502de40f8fc500de41cc12c806d016e41ec171838a8293207c7e2814904b2097c3f0907282931f0c84481a3103e3f140a6824120e61f949ba80e120ea052497192d90f4a01f440f84511f89090640687c32112068c40f8fc5029a4dc4120907f087a107484184c121020f0c081886f0f5e4abc838803d00f5107678088450fc1090625582eb0346002c0a688dd099e10748419085108e00dc120926a908f207c7e282eb0346053446e9083089e3c04c6187af110616ec26e480d901a63da422c81f1f8a10f401e84ab00160534a3b807921021e942658865210a637420a480d8f8642240d1881f1f8a053417287e526ea038483a814925c64b643d2880d20fe12f4401480d903e3f149b2881f2e3d1f9617281a3103e3f140a680df09561f94401907f11ba133c2649083210a420422796df2ce206c40db81f720de41ec83a83632a4a07bc8384803887a1e2a3f2c81f1f8a4e3405b47c38346053417780e1029a068c05e9083103e3f14266908109a241fc9ae886f0f5e113c78087c320e601dc40f8fc5007a1f8695790708f87207cc688fc48f2b00d41e383cf20fa42042208ec28d9341dc83886c385d263ca338c31705265d9a325c4af08564efa323d07f20e63c04c559089099a134c84090850866207c2938fc5286221bc3d7807c8c670bfc84484d3210a01a478084ab03f6080c838907505aa54fc96145a3a0ee3bf426884c92112420412381fb040641c483a825d2a2512468098aa488ff133c213844d1e0200cc1dd83c7079e41f484084ad049a5d4483a901f2111107e12a8efd0f5201f21c5d06d03664b42189c2db1dfa10ecae1907324ae5812183c5db0c21091601e82db1dfa) (q (ReplayFast.packedGroup 6 0x10a49f440118052420c008800520fe02dc004907305ae207c7e282551dfa047483e803f08864d6c490808d31d50476136907501260044002907f00e202dc004907305ae207c7e282551dfa018c0a683c7023a4be404690810992038417a908904861854490829b8852498a121c00520fe023484084c9001241cca1c8a8b0c3a421a08ec00520fe090c9388243000a41fc2649081011a108c30a811c84db00a48418011000a41fc05b800920e60b5c40f8fc504aa3bf4031808b2bba552c97c861511521ea40a7907d078e090ca679573210254148444243903e3f1405b800920e610a420f414f807e110cc6140298022001483f8071016e002483982d7103e3f1412a8efd00c605342618029029e068c07082f520ea022c12192f92bba1ea430a946d248241f2121c029000a41fc03884c3029a053c0d180e105f6640a014c00520fe130c01484e6823b004405b800920e60b5c40f8fc504aa3bf4031811c80534224002907f002202dc004907305ae207c7e2842908b2107c84388cf0c3a1b1a008c00520fe01c405b800920e60b5c40f8fc504aa3bf40a684ab271a0e2c83d950320ea004484180290486422492084b920fa420401f94cf00ea11643d2908725b2187497140118022421405b800920e60b5c77e881f1f8a09549c6838b20f6001483f8071096612b48449081012a497a121c14d000a41fc0388029211212e484084ab016e002483982d71dfa207c7e28255271a0e2c83d950320ea1854971926325b21e9421040298022421405b800920e60b5c77e881f1f8a09549c6838b20f6001483f80710052497a008c0b7001241cc16b8efd103e3f1412a938d071641ec002907f00e2053425884bf096e420c844908105f64baa002c00b029a004405f8004818713049bd4011801241cc00890830186207c7e280b704aa0b5c77e843b0f1500160a8800481871894310814f211100160089083016e002483982d7103e3f1412a8efd20da030c30a82432112053c21e880309764214296864304aa0cf4c2287ff25b249b43d29133000a4cba121c81f1f8a02dc004907305ae095477e98ee818702dc004907305ae207c7e282551dfa018c06190890c4a12f4545811d8f7a2402061c011210602dc004907305ae207c7e282551dfa053c310843d11fe42048f09075259e4b8a008c40b016e002483982d7103e3f1412a8efd029a5fbc3238437095e4224008907501260bd4070806d20da047448180c2823b06cc121907a80230024839881f1f8a02dc12a97ef2112102c323801120f60bec08e824320da50d4048906f0362637a121c1b531bd04760049073011612bc40f8fc5086e02dc16b82551dfa030e03192c080230024839808b095e207c7e28437016e0b5c12a8efd00c64b040d99460801302dc77e881f1f8a047416982f905e2422483a80c3210612cc004907f086e090c83887bb002218543634011903e3f1405b8efd023a0bc483a80c32106002483f84370486570c83840098012030c841811d05e241d417c908901be207c7e280112f9618f483e94cf0fc24202008c009016e030c841881f1f8a421c130844f1761002608e82f9211202dc061908309660bc483a808b05ee41ec16980d100de3bf440f8fc500160534214824320e207ec136800920fe0bac843829b210a11fc30a815120da06cc008429b903e3f14031800b036e0a6c458803710fa1e52004c0090c2a570a004c66f210e0af4004426d903e3f1405b811d05a60bc483a80c32106022c130908705d641fc15c826c85d7207c7e2863d083a11fc842426d903e030c122c40b08d1030e08e82f120ea0be484480b71dfa207c7e280c30852090c838824504c2421c83c845908be41fc83e88d50625091616982f921120bc483a82f720f609142148efd103e3f14136965105cb21c4362426d85a60be484482f120ea0bdc83d8245103e3f1477e84bd097212fc83f9081210a1164229908720fa51b43d287ad104a0c341cf85c12562061ca0e839120dd091640f8fc51dfa10a404580630d0a1a24840980b20fa00fc03c87a50f5a2094185830d052609b483c839f02b241b40d988b1097e42142e092b105022e6a121c03d04b601e43d68149904a638a061c11d05e241d417c9089016e3bf440f8fc50292421c13080c320e22084c7186850d12208c84087a9301651b483e40c3816e0524843881f1f8a0984037800b03f6030cb55907d08922ec2061c1fb016e207c7e28261023a0bc483a82f92112037c068806f0016420434480c328da41f402f8035078e0f3483f86a7087a2eba0a4c14926fa41fa0a4c11d05e241d404582f720f60be484482d3016e3bf440f8fc500c612f40a482432102602c1e4923b0d0a5edc20197af00be4c64838881129e5090e08e82f120ea0be484486890292037c05b881f1f8a0ae41219071071e091215cc81f1f8a096c838824383f653ea0a4c81f1f8a41f42188149023a0bc483a80b705fe570c5ac90708293047417c9089097a037c05b8efd103e3f1430a824326f641f401f83bd086251d440f8fc504b641c483c94fb11aa41f208ec06f016e207c7e2814d0292420c9759081057241fc172811c85730524841806f029a130c070802d0346421c31e8459288504760a4908300de02dc40f8fc5029a047484284c52f82038483a81a3029e422434482b90852) (ReplayFast.packedGroup 6 0x16140c7508584aa54f2841c4b52b55420624998e68cbb01ac32e46498c924fca83fc5e1232941f6072980ca0f700e4c2150798982534a83bc5272f8d1e563bf879488ff163ca544195832a11fa83ac6b7285141ce0439806a0e303dca40506f8b26148a836d6110d05226e1cc889a8db71d0436d48e186ea238266cc6ab19b11b9e38686e6a0c31c9cb134e69803a39a2684c6ab1a11234638788d0a03f1accaf95013872a5d227e2c0eb28f13c0635590609dff0dc494d4efd8b6a5a8a723c5912d1d381e114822d03fa61426cec0f32901363e22993ec975f03cc8eb484d80b621325cac1ad30452dbe14b982496b301641e48402954b070ca814a3585ea1a74a4849ff93fe10ec219842d20b527fe4ff8447087e418a4ffd1fd089a415a4ced3f723d1256e2c987830b91256617b824a929f17ac33e478b8f021e2a4a2c72122bd248623893d708dd240e2c98901a26a504428e48ff87e2146a47dc57f02d22f1a47cc39906d52376a6b980b295123662e68c0291ab1c4c4ce48cf898e00a2332c665046a46c2461d83909ce1722275c4c709d5229e127927e90e31d443a786a50d461c043b2856e908f16d442385730ade070c37e877a909703842d986d1108b2114423c75b0ea24fe2422c5730ade515437e87012e2e1deca7586a68553026c2c592230551208e10b821919c92086365946b0d4e1ae478a481f8e161c346f045e58bc21794148481d81164c32408cea12b411feec5383d28d7b07dc3fd468b88f21af4345478b8f161dda406d2ab067d200e38e87ff8e124c7a3fec3930f165c5a183c6b7060d1fde10d85f68fcb1e041b898668fc301141f497ff013d17de38788850e9622e441885f68fab1acc10e88b5105217dec4885f68f8747648c4824f23651ef69d68de707c23882378c5cd0e3e1bc23ddc3232b191e6631c96868f2b1ca42d786d50ee51e4632d871926051e2e3c083b92f0e1dd20c1c17d030607142b746c987a649c2362c2f7283d19c664e83e5193d19be07980ae8cbb03e454346478e521dda321d3c10eed02e643387a7081e02e403b4631a48618c4234463384be17cc03d89ff07d918c626084888bfb04243e445f981ba4dda137c1f70faa09ba2dec0c5019e07aa2d1c7f10dca17d22d0c37304fe5bbcafd966e894704440bf449180aa4eaa23fc111089f06e40bf442180aa02aa20fd6af0d49001e003841f0cce1984767441f8cba3b5220ec3630ad108ae017801d04550f3640e85f687971ae413f8373059d0ea63879236871f0f9487f438b8dca489a189c97f0bf10c36af183668617025403782f91c8d0bc604a84cb2a59002e00590c121520a5485c42eb9c721ac475842bdaea21a8215cc37906e205f2136c57d0d5a11e4251956e802301bc008424385464e7419a423f8d76184211dc6fb0dfa52b211cd2672df508de3348bd083bb199c2fe414d8d7209fc352411d86ea1c54a2540c18e821c34aef407d896206dc458402985f654ca005c00b23760a648bc400b853e0a5c8b440079c0e547c70a4005800e001407f907705b241ec16a907505b6422416b907301824e34836881f1f8a002c83f80290f4a6384c6d4029800a03fc83b800b20fe001c16c907b05ae41ccc6498d68017001c16a907505b6422416b921f20e5001e00280c7000e632ca8a40078052001c839800b000a207c7e292bf20e2096c08e400b800a08dc03e87a510164e3483681ad20de00a40039073057a41dc07180cb103e3f14005814d03ba41d411c98d683bb54dc0ee94ea847307c49a742378052001c8398237000a038c40f8fc500c6090c96f4237800a032c005814d1dfe022c046808920ea4204837820306c60c74b0a81850d721594bde839c800f00a483c83ab103e3f140a6800720e207bc00280e3019600a415c823f0f4a4b6411c880b057a41dc9a7907504764e34836826d29d608dc0d6906e800f0ae400280e3057a41dc003839f047e4f443d6423f857201f2003c2bd20ee0ae4014938d20da001440f8fc504da001c0da90852a2a01f43d292d9047e41fcbf7938a847f00149c6906d2a2a06d484281ad20de0ae406680c7018a207c7e2800b05d60bc411f907c85e3017c1e3803503da08ec30a93d685d70014a8a881f089a3f1203ec0052a2a038c40f93e51f89001e15e907705724e34836800501c6033440f8fc500c622c497c92df2baa1e943fe800700fa08ec214840d0c2a109483f42bd81fe001215cc005103e3f1412a811c84db022c04498ac80530014014811d81fe41da014c81f1f8a00a412d8255023a41c40fd907280530014071881f1f8a4e34836907b036600a4ad890728053207c7e28029048700f483881fb000a02de06587e280534e34836907b0366207c7e28063000a038c96f907b271a41b400280cb0116000c0069075005241c40fe811d016e1e9496c8243257a41ca121c33d0471047600280cb103e3f1412a87e320e502de00280e3103e01d47e24029a71a41b483d881f1f8a096cc7a9073067a24fa008c1fb0795002629d85411b390016002907f00220024267966d21090026002907f103e3f1405b800920e60954008938d20da06cc83d814d00e2540c83a82d71dfa00a43d287ad25b22094971830b269a18541499071247e109a014c0292106001483f881f1f8a02dc004907304aa3bf40a7807d20fa)))) (q (q (ReplayFast.packedGroup 6 0x281c7f1867904b608b486b40618032008c0a180d7018e0c6c03089f300de241486e82352c5a24e2482ca2500de01b40358905046a441c81081070076153444588910fa21eac0a58cef816a01da512c0190046050c038806f00da33bc512890499df01c403690d30a5a43a2512c235220e14b48c8499f8efe5d124cbca8924b2382454c4989868e077a4bdccef03bd242635885cd24d1077e9ea93dd03be289406a80c709ca04f40f541dfa7ba077c9e8899303b61394091939127a5077e0ed93dd236624244bd8a0113e601c4035918106fe077c29685290cb247ac958846e921324249f2871b140201c4036806b1e52446c95885ab08d211bc4cb83f70cb215fc4cf89890d621ffa9f2d3d5131d46ce9ee871b00da076c272812327a646ca88dc07100da446c293911ca7a7274c3bf89f3140201c4035832112ae4adc4148659109e11bc23683a325624f4a9f1c38107454f7692a8a98a7ab141c9ea854114ea4f4603693d0a7ab4954283806d14b246cc0ed8a7aa7a70fdc1bf8647181d4f460ed91b2a30301c4037852d300145ee8c0917aa79b01bc035903aa30318948c053c980e201bc9e0c5e1277f1b2cb2353ad850e0db29d5c05d2e614e7635c827f296a0dac37c87030ec21d9ca4d521b89fa486a9cac70706ca607a3fec3710726232c3fe53918e361c744dd538d8b664ed23c5d7850f1525ce4b9906b2f4a483a9c5c7190e3a2e1a9c4c7030dfe1c143299733316d443634f86a505ea607a833c2f3221925cea76897320cd4e0e33c83f70e6a1d3c3a894daa4c3197c90b515f8e2a5b0428b884c989f49841a14c418bbe07ec30647a18702457c3d0923c94e329c4627853718814dfe92f82f10d3d102684a8409295d317e027808296ef317c5bb537d82d252629bdc0912c3d4dde7d08b1b96364dcea518e0b0cda2fba58dce15305e2fe2549c05308ae020c31fc3c708ae18fa05bc1fb00a22c6c05b400f9526003cadc509f810e023484f53718ace132cbb246c789660b6c363536b8a6e3a6a9b2c37306cd4d6e1828c70a65312b424a84d926520282990c08b010e023485b4f458e563d128eac52d0a52475258dd5c316364c8297bc069097a4bda88ac5bb22294d6609b851e96372c6cae14b0f961e16da9a7c51100920fb258dc05116354d363bf978ea69714142818034a687354c6e483811b054c8699081fb25b7014411685d92ff92c6e0fd92da961f1dfc3ba4b0d961a2c6c29b8b0ea67314dc2a08bd0a643118c9904f459b863d146e45321a72a4c82993c04103125442990c1fb2b86115c028822d0c0263fa98fc4b309b94c66028822ca6231dfcad688cf0b914c360a684cd29354c2e02b822c955f160c55752ed9b7a5ce476652df8d62526296ac1f705ba09c2969c6b90bd209f435052d186e609fc9ac52cf8e1e162409595e0861b0c341b75195a32a2c642c28e42a5931334bd452c5811e0b1c4b652c3812657da8bac0892615459e2948b94943f070c1b08a1ea14f459c853829722e947e62f385e9026d443e1c98e6186e20d9a425c06500ce443a05bc0b701051e762c5858716051a5602984068cbb47e4beb91a28243059434a81210e025fb2090c1650242197417982fb0d2a5edc0ad81610d421d3c35c92550f3a16ac851479da7720bdc17982ed298a0584114867d306247340058b5f16d614dc5ae469582ca048432e80f9037a0e540f5465d82c203e40de806b0cba07ac1d683a70fca1a5407098bf01311a5603580d3090a212a32ec0f9037a01ac32e897501c1197624292c283431c0434a8574824303e403581650b22197473092c5012a00a409085710e021e72090c1650cba4b1404a84870ace4b2438186f50df61a542f4859100d605943b485ab0ec2055c0d081610242147439c803500fe1b8a964c16500d603e432e92c50b22398404a80290f3b1e7435052c58b2215cc2ba87010ee21a9a730c0d3090a15cc2ba925f0e021a9a32ec59101f201ac049865d090a15cc2ba925f0e021a7c3cec75d0d721e740ad8e60a58716342d48572a58312f4a3452bd8eea5e1c3bb52b38a5a50c28e4c31523914abe04582d525f11b9e3738336879b1acc182821907994aae35986b118754a8610d95950cbe5b9a94ec37b169d4a6e13e820ca5171b2432b528381ce21a2406c80d074532163a08743190949fe3858d0ea4eb07140c0483b870220ec8c452678e3a4ada92bc7092b8d493e365946aa483006cc13523d8e32198c39750478cea411a91bce7d0d5a3882913c5db0e0d488e2e88c0290570e04194882b066d487e0de8642a3fb023c16351e98d5a32ea6b1c6ad1ac5476601880210285475e6b186b11afd46ce00c802300d646ca8ddd6b52e0d0c6622c831886a74a841a94cef8e560d1a56ecc7315ba04ac67751b38286058a8d8c74307024cf245ec719117946562c1858b168146261c0835299b3086c66c51798ebe1d7430883072fc92bbe5778cea9ad3184422a860c95df2bbc0958d68a2d3196495b5159ac3a1faa171c2e305be462a461d0b9118544ce34c856ea21b1bfc37c870531f5440e36595168307060c2ba426d8b3a135c1364137826e04fc01a48218bc2208246ec58f11b9233e08088ce92e710d44b950ff86e66132860c0eb305942e62c695a8a15312cca644e69805e39a2809c0db202542262c494a0a10f) (q (ReplayFast.packedGroup 6 0xd2e1a58dd91b9614dc6e6434b8c6a37f41a587290d965c6c927434b8afa230c1ff881f01b2001c33d8e0b069628866f48de30e321ffa1a5c4f307ca47ec8a680d91ab63854707834b0e321734c44499381b21ffa31ac2690c6a375c6fe88c31325269e6aa937d193d264e2c58d5b26fa32a231ac2f30c6a1d5435c981f0e521c94922876f01b2264c6e78dcb1846374c64e8cff0af65b8a4c9cdfd000e0ffc06c857d132628044d38de1184a5b8c68049a787ca269a500d209240615548a649a79bda14dc70649939956257e64f8537194118d617983ff0c6a0a2410582090ee21b2c34d8711132518d613e895f0e221df431a495f87fe257c37a869f0ee21b2c4c9c0070cf63ed47998fbf1f5615546fc8d151bb9257e13e837f04d218d43bf8e051bae207c06c8ca9118620e498393fd1aaa35642a08d5c91871ac470546358ec218d4584487186e64e72425c27f2da6053234bc0b1139e015c18340d9934e1a5c06c8e032e82379a40ec3752b311f9637186978b1a1dfc212c5ab13f61bf4461435da966391c34b95fc82f30dd4a5e40d9934e53144d380d902f2264c00c87250efa163c27e851b0e6a04fcab6871523f20d7438385752e560d841fa895f1e950d7600c858f09fa146cab6871507925cac91396d0850f1c942c789fa847b00649d04179934e05e4117c58f09fa16ac3bf88c282f3269c2c784fd140208bc51081790ae908be00c89a72ada28048fc858f09fa03643ae822f0aea0d74352422f803203644d3858f0ea63bf41b9875d2ada1f9450091f9027e13f438a9263090e04dcb9596db050e1c1c350876d282208bc34081ed18820d1c18a8f5d1f323e4c7948fa31efe0cf412b823c845f5b444d341798032269cab68a0123f204fc06c817902ee13f438a873f144211fc0a685b3084a1c1c195836106ca504443886a7280e138c4da86cb016208bc003867b01c2091c7968fbd1ea23de478c8fa71f6e038c42581b3095a07c416f82991039109600c89a7144211fc2d9956d23f204fc06c817902f61d1c37f87290ede1daca08842506ce1a7c9528285050e093440a9245000e038401a8fc31ed23e9c7968fb101c60eec17381b30c4a4bda510c019134e55b48fc813f09fa1c5406c8487026e5cac143870706ce1db4bdb96d094031cfc7098e010a7637c24fdc0190b5625d498889ba93a71b2cbd849bb8b5653d24dac3990da61dd24afc6cb0cfd1f964af87e50b56269a3f2c7411bfa257c06c85b313261f941a289b48fcb00641c998b10ffa1f9437f952f050a443a4dad15d0dc5264e39f8e1092bf03644d3899301b20e4cb2f895f0dc5269e3a08dfc93275c5c37e858d1495257eb09847e8f0b1b2c85144e58d721d8206cc7431ab5035e00c95fd296209ec9a540d58bc21b2c350874f2145031e33f929480e31d04919406f86c60602035c0ff2c3501862f086b90d4e3c54b34401980c200641a2806100321e144da89fb0e71009e1908123256d006600c895e804b1ac4036401980322802011c6ad22a500664da801913f6008c4e980d9018e01c40358a7b0a32483200cc023136a29d403080d901aa031c0138019004a29640ec8a4109ca14642c780ab144216dc24491f114d900969c88a7500e201ac517853b09ca14644c989bb024611b41909168804726d453a806101b20354037806b003200944e987150046035c4fd822d279a29e432c81d90f0213941d683b32b92048c3bb87750d521ae42db96cd28fa13f44d34a89895e51a206bc02301ae0184541c3770f02235253dc0610f02036406a8a94804726d44fd8a8314f6274c03080d901aa1e0454483f70cfa4f245478023152b53141d5959a8047009c06c93c9091601843c089fb0e2a29d406a8023024604f428b947d153216dc0c183930eea269e317831f134e4aa436f873f256e2a5254cc06100460094b8b964b065e18ba544c9b501b2031c038806b24192a0e4da979e94f726d432c979e94a7093c7734a4194f661ea51dc6b90d41035e06b80c700de01ac00c8025062e089c81d4a31a1ba3f9c12890d8944b527c50dd15b2326096c8144a078e2a27ce2c993a493a72a6451d853714a526d60f380608ac7158cafa49978b1e52fa4c7c251220d2626257840e92f71544244494b8d7661b2492c7130d76171a0efc3812ee23622030c061140101b63a0979080c3018451d806d03be252c492406dab1e01b2492c07100d624924a5c679068d24c61909266880b0c843a092a880db077c4cb8a8900da077c0ae80d5018e07ac20289d314260d1c4af8a1b1506269c10d86b10b9a0c84615440580c228ea036c931129657244c48a5301b2031c03681db14ea13a420285292229252e4bd893100c2035c063806f13e6263c520974d12720c6c4a58a31136a568a4f9ca9901aa0364bb981db0b6e24e4b4d877d2d9a61b2498c1df068e018451d8597027a52ec49c89311505265e1a389398cee4a52498c2ff00c2274c037806b1272196449849398e1601bc51d895f134e2a2450d96ed18b2086c11a83210e42173435883db09de3cdcc44406180c2141c0ef81db068e036406392950cf213a4b32493193ee257a486c37b0d765b72482c6ad121901864bd850713a603540638997153207ac2dc8061120a24c409589a6920b141c00c80230286035c063831b00de01ac012895f046a) (ReplayFast.packedGroup 6 0x14ec6b34b2b9b4e14dc6cf4b2196562c825d4cba90a762eaa8a6cd910599446e32c85dd0346182c38085df1a1d44560d186590c2618341fe8c3e9ccb1c0c732860ca20f033406e81eaa1fb273c9d884709f2753147c994d6a1d30fc453650dd8afa173ca164f518e863d4286cd3b50996434a105c20b0d45434e27e858f030604442ba4b1f8afa2c7a859c7150e0d40a638a84fd0e0d395e2b787570e0d08de11b8bbf0cd2395a5dfcbbf0a762f0a11bd6910a6e150411b4fc385924c2c1664fbdb09e14727dbc84d0a413ec626186c89f4f072c07042a98d6a0aa27ccc1d51a2927ee2c689fa9f270fc409b4e0d8efe38327bcc79d03aa1a9a7b4c6d70daa03827a8c73f1af93cdeb488e769e5b0dccbcd4f298eb6146a78cc3212dfd2c16091984896072c1458146cd8d9a1b3c0704e478d9a5354264946a884b1094a354e0b8b6a597c0e193b49bab167427c90fc918b1c54bd0481fa166157a201cb090b16375a143d8410ee908be45988c51ba901862018061045e207c58485850afe380c1438dfc903f08bc94a865901b2382c6548bb1103e1fda117c40300c22c2472385850afe380c1178dfc9c8f38547058b1b01b244c440f87fe9a2b079407044ed8f2a164c394871517721c0438284ff2e121b2411991850c9a335468a837f245213b2709c38f0a39383668a87729c0b13f4a6294592fd92c06580858b0b0a3742580cb070b062c02700c18911e92a660b88a989bff165ca62851d0a025c3a6fcc781075a340204cc099152937c6a1081850b6256b2201c1d9080530a6bbb8c58880701842018c290efa076c08e86a901b2382c7018dd70e16160c6f88c2f1a161fc494b9695195137c60ed8e0300c2100c614877d1bae160c705870b1be6047435480d90d72384465485cf0fe2316468584ef11a137beb3081d09bdb1c3c9184de99c2a378e29d8df2985338546f981db0a76380a613c59702ee33ec9c688712c11100e0308597184e3164b76929509fe0f6c32c8403185e356c7058ca90d6608743dd440386f630a42b484029bbf1c9468a969a98531c943be921f2cbd309e58d8ddf00c2382c62c85691c2a076c0308597027a13fcb948c2706f6100e9d58402984f3784c328c290a76309a6f0d7251945377e0308597027a378c37e84fd0a02377c27f8de12e51377eb8781cd1bbd379613e86a49bc731640304de180b2100a6efc7530c8537766ff853b1bdd3766c5386c89ba71c04382928a9b9f0e4c3c097172e8e1dd2582cb0b0a6e2c126d6d22902fe0cb4b8c479d8b2a1e72404c2192ba60c1445d880924c1006600c937e9abb00648af4d5980324b0a6abc01926f51e2e00c878a9aab00649a547fd80321ff268ac0192621343e00c9358909b00644264d0180324af209bc019026d33fe00c91ba919f00644674aa580322a92178c01905e1178e00c85e2995700649844ca180324baa64fc0192d5502f600c80bc805300640144c3f803252aa612c0192fcd308e00c97de983300646ef4a9980325e4a54ac0192f092a3e00c9788950f00649744a7b80325e1a470c01911c129d600c964e94db0064b8a4a5980325caa514c0191451292e00c8a86948300649ba4a2f803254ba510c0192a05280600c951a934f0064a4241d1803207424c9c019270d222600c925e81c3006407046a78032487201ac01900690e3e00c8dac869f006490c40619bce018470587bd1be62c24654812b0b1213c428988891062255c68540618d4e01841a78e0b0f7a32a41c797f9185e342cb4a882d252a22e46f2438f9bae38441c78dfd0b5652ccb809658918708f4a4d481f8d62375a3cec0190efe5532212d2630cad018634980611bce1094353d7411c0510963be858d08491a4e1a78de68c6b006439487953075119e10d85cd06425a84b174409852260fc179877486971784bbf40619bae37f4705834b00c2379c1c7cc19071d01860308e10871f0f9423c8c3f2e9610221a5cdd71bce0184ac0881f01b2356c7058dfd1c2238542e7847909e60f942c38d0f08ce57ac39693ce80c3375c6f38dfd09e6382c6ad80610c6a0d2c40f838e86971c9438898570bc215a40e294fd0e0d01861a586f70dfa1c0438286350efa0f5c34998570d96493c410806107a6133c8304693818e18d631a86830cf7461483f9243104118d631a8dd687af1bf4bb2937128550d2e1a5875b07ae19ec2f0924f2486269a33dcdd71bce1a9c1ebc34b0eae1d443ad83d70e521784365924f0eea490cc3143d79bae001c1a588c307ae378c6f487190aee264a1ebc67b000e0ffc70583e5229a37f46ad8e1502d22c242a085951c050d2e1a592430d265c0424483d7134e1e746eb49a78e221c94365966930be3d2a3cecde70d4f37f440f84f31ab60e3c70546939bae0d2c92186350d06461231acdfd0afa001c46180d914420d3e70a85371be50d2e1a5834f08ea031a1c7ce0f0b9a036494a86591a160e3c194872125950d3e1a58dd708ea0ffc1a78dfc88eb178436586a6869f15f4461881f01b2001c33d8e0b14421a1406c84f307ca471c500914d240611d431a834d069e47ec3b886a72416172c2f382e131125d6c8ff86232d66603a31acd5d0a6e355a1a5c2690c6a0d2c388877d0e4a3d2cb2f954f0da61a4c2cd82890ec20dec6eb8dfd0f3a230c40f8b09134e036427988fb1ab5))) (q (ReplayFast.packedGroup 6 0x4b0c2f6c5ed1bd60c6411b84d509da196452f83f729ae21ee65c87092df2183c46f8c1115d6345c6a78d3710f6026cace4a5fa5ee17b688a82372df20c642768659149217b45618aeb169a45345a34a4987ee535c65c860f25b517b639682372df21ca418c81a30bda1cfc6c08ed114be39ea2f6c23713861cb4b7c872906321c240d187f1275e4a5c0919693298a19048e696e30bda297c6318c5718ba375460b43199a360c6247bcb11161a162c2bf8e1887db4b3c90c88f6863308dc2768429063217ac25283ed26f5129639f962887db44c4b7c84d50e1220e446f874b106621ec9b9883106425a4c9d789f9008e2c9452783271c42312451e809b1492084c25283bf002e218c1f6431996020c6231acd470cb6352a18cc2372df2135431a873f06312b369be8acd0b0e2b2a9bec5890b1632b258fcb1f1646161c58b4b1f8b12162c70f4b0d96222c7c586460f8e121d2c19088310c1e0cd29bdd635198d2c9659293758a6e2cc29b9cd23269b14dc6984ae99a7616145744ae79a26162c57446359a361c24573934d180e32ec6728635198d4d36384874b1062237c44383212d264dd410e85f3158623dc6244ae79a8e1c24608913315d62b9c68b49258d4e4d34724463595ce2b6211bc23706ee4dcc4928634a61f4c3c5c553759cee554c5a3463589da4dcc11b872b034618d2353c3210e1219a45fa8ab51776173c2c586a6a69b162c5a349c39a8e19a45c546a793862ee231ad83109be138454a86350b624d34353537389da4dbc35d8d9f1b794dbe320866926d72fa429d8bd8a5b7489c6a04a5fa2be264cb8b423789da196411b92db25861aec52f52c389da303c36bc77f0b26068c32c87291c1a16c435386d72f1e0bdc96186510e026044a6f5309997256042c987091c923a5c6728ed11a8e3ac427c847900e22ee42cd86fd1c1923762d588dca5b708dc276930925b64bde97b865b0c814b6eac08237232a1cb48e6c641222a39ee73d873f2dee3b2288acce10a76334a73dce7b1a823b2474793af30de048c27c94c51d5539ee26a87090a7636ac5988d311d3e62d49d7986f115a0dfc09184ef0b3614743a886468c8331bc7604319ac7e39f211bc4ed0cb208dc58096b50d760c641a7d1690cc64dac73d43198e261ca42ec83190c9a4454ac8834f0c812c06395936f306108de39583470cb2457ca1d82372d6a1f8c2768659177e198c8e68a3908c24b6c580536f8e52346cac0913113f64d649b791331cba331c73e8e6709f261ba9b7c53726de334c698986f1d3d4d6673b934b8a6e3a5a99cd73b19c14c4638d871d1a554c3e3318d4aa6131aec6cf52f79d364bc629d8ec4a5d738b43568e9ea5d3486c93e52cb864233ca68dcd1b1c42162c59252c38ca2193cc08956aa57b0fe402d8522a5270e3c47fc51d11fe04da947c71d0e323512934d6831d7d445637c93889c671d0c39f8b989a4338cc70e857d1cc52ede38c911495eb59ccc05846c95e734f42a08d2095bf2b7c2c2858b1a212abe57a85890b0e2bca554caaf176e16145544ae787ca292256fcadf0b062b9a933d6a5167d3ca620d85b697672ecc2c48f28a43b331429b8ccca38f0c8409583e50dcd453639f96e2a1fb56ec87e5133a92a347a88ac71b0e3a34b2276c4ed0cc13ede2be85831d4d2ea62c68ba89d5b45341644ba98df644ca580ce7b0a823b12276c4ed246648740d186591602165c03086bb2d6a3edc2ee8a6c9603487432c84ed26e65ad40d185d92c4a0e3c35d85dd24664454580923309da4dcc32c85d930b6083c06c87091d5a2ea468551bb81e60b325d4d693106246ec3a544eda526076c9198403238e499c91981a3243a19645d4920d01b21c2441c883309da3ab28e3d2330346487432c8061251e2ea42c992690e521e5470691c70b621b149a68d14a51f4a4c0f0928ea52748cc6f18e02a51f2ea490e85932466196403085d903461ca43ca92691c1a0fd42d892710c9a1b5c945c1e901c149a62c985d90cb23a44291928f261e48fcbac4ba9a466499c6179233241a2c0465480d90e121d2c41896fb1751499e9198d0aa4c3434ca6252338cda48ca92fc57f1d61496692c8b190afa2cea92cc58b0afe38e2914c5ab2451491668b858b15d548ce29e8bd8a453287cad64dad838a36b2913c53b1a61415e97895b720ae11048314b15966e15f458a521dac76379cb1d866d1795486610792189b031d0c39f8d80a4330f6c748520d9c221abc6174d1b8b12161c58c4d0d9a3615f468645e38bc6193a905c3f514d948263a1873f182944ce38085ab226626ea901c37b11a947fe7d9940b0ee547eebdb94070da212228fccbcb0cc639ea8f8cf990b5e38328e3c5d92b220f1cb8451b3a366198cbea51bb9c221ab46eb51b39dae1ab4727460f841e183a8c9cd9b0d6a30823c3c5950f0e4a4a2c0c5812c6239ba2c0c5812e1546461c79114a30b161c71c51818b1a23528b4cbcb0a6e2f625d9cbb30b162aaa794c5871551184e3318c6a8c1f183c30987011e5133fe35d8cfea2bf032ca2246618cc22ec43318e0e8cc319b43308bf2977f4ce45df515b83b216628a9c28103d5446e08084e8a22b04dca8e4fb7803a0ff488a86590bba1c4c0d1860b0e021bec7db4e318a8238c215ec24d0579369e1fb96ec9b3f0fdc88d4d65848e5d445264bab9aca) (q (ReplayFast.packedGroup 6 0x1cbc472882915a22b543569237149e2c6256ac2370e7e346c4014ad1846e042c0048ad10e3a1cbc472882912ae048c39f94c514262b5492c880295ab1ab4975853d1bad2b4638e872f11ca20a44ab81232d96083c3848ad1163a628c5278e171c352b46a628ad109da0fdca5d851f0eb65d8a568c71d0e5e239c472873f0e121ab4c51806d10062b2e2c18b3489db13b435ec5450a7a389a276cdcd0a763742004c0090216076c27645d79cba14f46f344ed8e3a08dc39788e5107a1cfc56596f90502200c27685d714e2579c5d545d78e3a1cbc472882912ae048cb6580470642238c419883d0e7e1c2462c94c509de357cb2088db070246246c4979d0bae335408486bc959708dc6de871d0e5e239441e96cb041e1aec476885706f65a24414895702460c8447188330e7e3164b9494c52eea0ff459b8d5f1ac61ffa563c5450a7a3a2a557d1e91005261e8f487fe91bb2504a2f82d0918f231c565857d15a1231ec518b208d5f13e4658410b846e1abc085921d0e3a1cfc3559225198e14343ff410b8e3a1cbc472882902163cdc0ed88c7149e59f2463c71d0e5e239439f960115d51abe38e82370e5e239438486af03b6231c56a871d046e1cbc47288290e7e255c09194c511ba56043ff48c7846e1abc0ed871d0e7e1aac912810b07b6535c46346af846e1abc38e8237027a165c29183db244a1902463c80306832b642bf8cda828f0e140a383408d5f1c7439788e5118e042c56986ae918f1c24ac28ad5123238f429d8e288d5f1cfc3558802827f0f6c4cb4009801208dc09f8af887831ca45868706827f0f044638009046e04fc38e872f11ca2abc29e8c9315ee24646c9413f8b260fdca5d94d729be048c09f87010e7e1c7439788e51052261c35787ff12ae2cac563498787ee08fc10782232caa261c9494aaf991a2bc448c8d8487830f0400482370e3a1cbc4728829155e326457d8a4f1b412abe355873f155e200a1e0c8c700120f0264ac73f0b9e62221e0c2370e3a164c1e081230a460f6c9128dc287831c7439788e510521cfc38483c112ae1aac9128ac7119a0f6c2bf94d719292cae2bf8c9495f3326c38e872f11ca20a457f8a4f1b49231e00482370e3a1cfc57c8d9b0ffd1f36389837b0d765a7a004c1db0f9a2cac00487cd8e3a08dc68287cd2c6522be27e96b727691f36b7683db2ee622d444b90951b4e365c6da8da9115e36ba27dc71d0e7e1ffa1e0c9571931042e38e872f11ca20a44ab96cb008e238c419832113f2231c39f87090d56173ca619225042a042cc1b880311b60c9c48c857f07821e4c00b84fb10c614f41f4410b808e1cbc47288c70e7e1c242e794c3244a085446d810b07821f349ed4b998d5a01b259bc38f0e0a108c13d82332cae4d920efd693046e077c66a96fb166d077e5b381df173146ce73a8bc9230b086cb494cd58e3a5a4c3cf824f19a945a61828c56a29b050409c8c3e97fb5ae450b821917f92ee6b4a8bb88d5f1abc610511595a6200a6cdc6ad1b352b5656a98a319691fce3f98220a1b31ab468b50d3814a038284fc5831005419e29d8cdc88470e3c13d958a87a3108c1e8851a851b039414649198e1e628a04cc3930131035e48c80d6a05f024c9624f9381d24c9a73dc0ef263d1e8638c87a096df03945b7438b8dbe0e2a6e9c4cb1ba52c3637f8b0c9cd355b47c9406f838601ba0bcc59102f1212e1b9884a9c6f19e411d41a18eb60682718c0311cd13866044909e9bd70d7c83348a78e1e4c7216bc2d7114d23ee3a188fa94331cfc50c441f883e1a822d1c70b0b45200603388008c6700f43194dd5897a620a44dc0db11350a36022828c914706c4451468b8d5a1a2a378c70b0de10e2e3a2838a9ba70f54c3445a78976169a4fec57d13f9360635c989c9afb03cc8174cb18e1e5a8260cc2552b7926fe3a189be982f1adcba94c15919630625dcc1df1af92cde1c08c14964315fc6584b1d9642150458e4b258dfa374a58ad0d309160374a6e90d8961b1c1491497ec960308dc3ff4aeb9cee60dc5a34ac38af2161459b4a5fa43e56b2524c925167215f458b49258afe162c71b48b7ad4a499c2c58e408beb1c243f887ff116e1b8438d871d0bea34aa36bc393050d13b62c38e30846f08dc36b936e846f1b5c27682371b4e36f23a9c74f0ea60b223a3c57b23091b5e0ed82368d4f3b242c18e508c27184c5b445ed9cee19a45e5434f8e3a2e0a11bc34f0bda08dc276872b0cb2539c36b937b069f1a9c1a785ed0b2613b489892592f32270c3a387491249237692f8b148d4f17b41a784ed046e1cac32c86a70dae60c2353c2370bda13b41a785930cb21b5c4e188dd2262068cac086a7177213f498446d794260fdc1f6c15b08e10d3e1a78d1b0bda1b5c2ec865907da0c8446e8a5f0a6e29245984a5f8e122f2c91b874b10625a4cb7d820f30b63122524c53725d6554a46ec64719710fb636b87090cb2348c5758d4f1a2e1cfc35694c707d921ee095873f0b124eba36bd3590cd245a2323c72913f5183e3c083930c8d17b688a919526de13b46de83f70bda46cc32c86d70c1e535c65c46d7a61e17b6276919526de36f4bd996f909da196452443199a8215046914237863208dc2f688dd24b117b68ca8237863213b42f686d71bd613b418c85ed11ba08dc26a865914be0fdc43d4a5f8632) (ReplayFast.packedGroup 6 0x327676086b11c85324e3b597e10d3d175eb1d85d6991b0f6cad94c618dc22ee262dc5e10d961ca478a80d50d421b14b8d4af38e321c745794c558e1661fa623c36d0946310e1b381c306d930e6a6793c70d3d140e0bb85910a06121c2ba43d98dfa1bec1ec4c3598723b52618cc350d621acc6184c398d62394a613d89b0591307e60f8c271cf130d662186b51c3930b6c3c8e7e984f0f7c1f18e4a983f0f841f18e2297731c2cb354a7d8062163c243818294b71d043a18d729487422c5218a7d0a66296a5d5c3e51cfd2e8e9558c670d6a39225a2c2c705a21ae4c7d4b37892a1894726444b966e1144222844b20b52bbeae695c115dd2cfea67957325492cf608397c32ed52ce67f0824f1fc52cde59b8447087e41aa59bd05d089a481259ad2632a564a92597d7f50f325eda58fcb1f20452cae2c9909c9647409c216902496432c8430e862123dd2c868cd861b23492c7e8cd8437233d2c5e931863725492c4e07f977c847b1a84351809504790a668ab90ad0532462a586cb0d205610cc8134b0d887611348d64afda3ba447419e91a095f349c44ff410d9fea400c80b9019021a407257bc03b007200124b9d05712e52bc6819905f0d124162577d5cd2ba12bae223843b239e096c8c149cbab5e41424cec99d1396478c8274ad58e0a147a560d4092a565a6a497c673125d2af626b8e529397272c215904a95770bbc36c4267900a099a3a3c74724412ace7db8e350af238fa524cda10a6e36a2353c6a70b1615f455e46a7957615fc61a45f5806205f2254cb4702d23ac2252c4fd115e0f242ba41df8afe15f4589413f827e168a004c0091a9e00240ef81db248a002411b91310e7e43643ff42a1a57234320efd2db001300246758321046e0a8438e92b70246077c0ed8b1f298a2922150c4a52df2002467582372d9612a410b871d06424adc15088030bea2acc0958bc88beb00246758321046e1c7495b8123298a32e2254c00919d60c8411b871d094a4adc09182a103be17d4560812b188e164ca5d8c550a7a30b2150c1db03bf0a8400484a519d61c7411b872f11ca20a4476885711c620cc41e81df183e5bec5d142a18012129414088b7001212942fa8ceb0e3a08dc39788e706424adc09188e510ee20a4b49820f050212a43538ad5054208dc9924ad58d5231842a08c4715f2151490646a7801212942fa8ceb0e3a08dc3978321256e048c47288290502200c35396fb15aa2bac00484a50bea33ac38e82370e5e23944148321256e048c40186a72df62aca575ca4f17912b5638e8009046e1cbc472882919d612942fa8321256e048c40186a72df61d045ef800919d60c8411b871d094a4adc09185f50e5e239441496930502239c43b84a910061a9c3f4858f1ac222bc0b28af71d924c9414f90868d4f31846838541188e163ca5d96e489531c2460f8db915fa15042c28da31b325db4036809b1b62163c4cb94bb07b612a46c545f58e3a08dc39788e5105212940048ceb06425b2c95b81230d4e076c56a8b45149e39d42c994c50a46329c75783db0afe30dc2fa4ad5864208dc38e92b702461cbc47288290e1261945608a4f188e164ca62951d0a46316c68384ef07b615fc46d85ef0be91a9e00484a519d61a9c61b8aeb05022b52575cc37046e5b2c38e872f11da215c472883d10522ee411b8c611872482484f46a780121a9a509c72f0b47239447388b50b452496049808f2ac11a9e6758dc10e3a08dc39788e5105246145d144a58e3a08dc39788e510521a9c0048ceb094a249458f8a1315d6293c91b871d046e1cbc472882919d6293c4ab87092ab6200c5778df506e61dfc8c04aeb80121a9c5a64a138e3a08dc39788e5105233ac5868957116a239c5098a4f2365284e58f8237168a2c8c28886b10b452496252871d046e1cbc4728829001233ac4ab81230d4e164ca62852307b624945098e9f0a7a3842492c71d046e1cbc47288b511ce1c2457589252b0208dc57885f495d72c5c5a280251671129611b800919d61c7439788e5105212945758b21149e48da590c0090d4e2bac59f8541164512963538009046e2bac58f84a510052c3658b8a4f1c3d2bae11b800919d65b2c107871d0e5e2394414895702462bac35d8af915f75b947644af987ee1844380851e95ef2cbc29d8b3e95e3168c6534aeb8d4e0024ac08ad58e3a08dc39788e5105233ac5758b1d149e2b52575caeb1c8214ec7154aeb95d6162c9334aeb8e3a08dc39788e5105233ac4ab8123298a1c7411b872f1006239c384806d15a33a0c29d8e548d4f076c35380092c7d1a9e56880090d4e39f435d871d046e1cbc476885711ca20f4473837b027a369c67596cb041e5a247288aeb25d614ec7644aeb8e1201b4b728d79184e3aa2353c0090d4e2b56736853b1cb51a9e00486a72b0204f438e82370e5e239445a88e710062bac56a85a295d73d446138ca695ab0f6cb764ad18012371a567c093011e0b3a557cd9d05a1283e107968892bf55b450748c79d4a15fc59e410b92be150c29e8cbe80130024085871d046e2abc463823715931cfc6638537195e1ab42c38802918f1cbc472870903b6231c56898a3159e14f45644ad1995e14f464e48c78e5e239439f870907ee535c8f488c70ffd2abe11b873f26722b446f08da715a62aba568c5452d910026004871d046e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x535c1e48b148b0f165c00e81412e1d04669388656804f009c08c88ef0b0e369c68145878b0e009c18c45878232161c53843fb87f60fcc4704acb8bb62c5a2c3c02706321c4c7f18119004e1adc2c386b702321c4c3d0c3752d3d161e6918d17226233cc2c387430ffe5a9c5d44027804e23bc3d08acb0e3a3f8c65c8bbe95972b2c08c87a1173200225dfcac92faa1ffa5ccc59115052b2e08c87a111de009c7f1871d2df20a0471987ff15932fa42c18bba8f430c1cadf872b159223bc0138bbe86ab5894905432986520d523c3ca2919b601b465d402782321e843c38acb11de320c7f18027129662f464383f70e3a1cbc4738de31731009e2cb871d192e009ca5d4c978e3a36848254c878b2e08fc8a695ee97331c247648eab1732390a641c7870f421c747f18b7f804e531258bd019277d2b2e39587872b7e0c1c564c3f7162d1e1e3c38dbd0f9a04623c3cdbd02321e1c538c1e100111e1e39581190f0e1e8438e8fe31b4229c23c3d5bf165e0c1c35b87130f0e0d1c18a8fe11dda40ea3d0c7a1023223bc6d387e491df076c08c47a18f423f8c5648cea8f431e8418383f70e56332a3d0c72b15960d1cadf8b2f0d6e04645bf8cc70a8223bc64b90471fc2337cafd87a1190d2dfe35b81190e265a9c39583472b7e2cbc7f0810a9597046435b8acb198e1e044624acb82321adc3898787159528a660386b51975282641a8d4c930f4edc3ff44ed82564494527411989da04646de4919aab6320a353c7950d961ca492789bb299513b67f1811909da0fdc18386a71d22535c9138a288d4f1c7448c84ed07ee535c18381191fc61cbc4728829130e282438e872f11ca20a4b7d96f90d4e341c3ff49878e3a0fdca6b83071fc62b4c6759643130d246627683f71d220c1c08c8fe327161cbc4728b79123220a41fb83071fc63444504c23f0e02282248ccb7f154624645c44e918cea3a4269fd8a319d53446414871d2df22aa45bc89570ffe048c3a0873f17bd28a63848d111efe34fc514872e89db0464681811909da3f8c38e872f11ca1cac7cc81191f3e378e2a28de29f3f2d0448c8ccb1d913e6608c87e494531ab45144adf8e5e239441496fb2e1a2b7c37487fe9eff1c6438e8d3c9b432744b7d4ccbab7e2c5e58b868097bf265c5ef411983ce0462565c54119c123de39588f69453239c03688e50e7e628c56588cc8fcb332c2a297248baf074c0f18e82883f09fc20f411b8b62038208cc009060e175cc4f872b1b421f941fd811902365edc36986d11f324bb208dc0090e5609e413e8d5525da1dfc85c8f988233368439592ed0e56175c00487e50d6e176c183989f1ac609f451495bf068e0fcc231845f0e261dfc7bf8c932d82046c383811902c5046e08d81629eff17246ce806b1c4f1d7c16847e59b421cac3f28009060e175c7138dcd9b0201641e54ccb999614f46514da18bae00242ed96251b02368462d8dcc9c4f56fc39586810d6e176c71345d78012175cadf8b2f1b993c3e0b181bb02a13bb607c893c8baf36842eb8009060e273cadf8fe30bd61cac214845f08c60d1c59783151fc22ecc6d1938b0ffe3dfc7a08f0f1eba3bb48138f9ea09f1b7caf8504b98c615146175027853e09026d0c0092b7e0c1c3958da0a03b2cbc94d50198c6e490c952500384f6309a7f1c6592b7e08da7f0d5bf060e118c18a903a9f6f16342b84f2987ca3142757c27d083d392e7258bf88017024c0d1808f00153aa606280d1063662fa106c20d0e0d3a960ad846e99ab178406a8706851f335414749f78126023c06280d13151002e00589f72f990836106838e81ab03549b884749d3b1b2cbdb4e83b13e38d257ccaf900c139d68af943a9cdb4bf496a4e5b898e13143bc4e558722584a5decab7177a026c5b54e51856a409c127903e9c9b0e641b344258bc21092725d35b1b9138fe32c907f181d38f61cc8285273d37362ed86b70e521b2c6e68424845f08bcada4a3f947e05fa4b9c97308d60182716ce2d0d6a315a71ac6d30da203826e0c7290d961e143ba8dc127b138ae39490a30eea19340e58f289c43388435a8c489c53178435c8e278e521b2c62d924f2486195a6d8cdb117dd387e41b806c9c37553c2044e178f020e54bc74af395e61ffa62dc6cb2fea5d5462d4df584d2378623994069753304435a8d16872f1e0439486b90d96493c3c2877509960e5c2db43c189fa2ea41e04b178d962c5c5979556869f1c6c1a74dcdaf6e4a9433a97f53029370636585e11b812c5e58b86829b8f19d458b4dc18836132c41096469b731ac4710490987ca24226dac6b11a2d36c63588bba9a9b14a41a1471f9b6234cc38f8d4c9b631c843918e9c9ac3164c6b04daf8d661ad47144c418d6e09245978c409b472da435a8bba9b430fdc3404b4396862c9c2998b329b370e3ca8e4d9981ba05f265fc65920ea08da561ccbf18e1231e56188c69b2f404ca914d0d8efe1b2cbaa8785133e09e46864c4784fe311a6c9d1111db5362eb5e85129b0b58644904d79ac1e1b6261fc75d22f218440488c3e97572eac7294d738d4a1a7c36995229ac747ec1e494069abf312c711809b164d353e1ed94de9a1b16c41ce4231a45608c43ba4d05afc21dca66ac2892522036c06f86d3161e1dea65fc6b51ca5120e2418caf8da21a7a423cd8100aa0f2a422c8471089) (ReplayFast.packedGroup 6 0x94e129858b0d62005c1078c6084a7094c06a8afe84a72b6400b820f3129059e38a8017041e4c4c6308ad707820d0200bc027002e3924094c253004e005c094853b1d8104a60948017027e009c1c1858b069e094c1938167070a0f743a08eb087bb068c00493af0a7a048c03093590b26547429186fd0e0213fc1fc8e0d071e16bc8f886d30506545a1c2c77f00121cac2d587853061059e1c18027002e04a42c5832710061d047588129069e059c09194c507090d3e013801719c90c9e01380171a8d094e00b80271d2d04a6129813f00121ad4013838507ba0c9c013801707ca5614254834f0be204a429d8c9c8be334ac29d8d3a895335dc29d8d6c87cb009c00b93110e5e23b442b8d4727c6475a1eec385027e009c1298009064e009c00b8d4723ae3814254883a87430fe42914385804e005c9ac4253827e009c00b8dc282cf005c013893115ce2e5a094c82b02520c8438e838110764ab4406975f02ce5dac0f782530fe61f4a1c1c017004e2d1a198c709109e214482788cc864f211c5d1416fa92e4ad494441258136275a00bc01702de62840928cba82df05bc09280170cd204fc00483270e3a1cbc47288ed1052215c8c28331070a0f2c94480f505fe4e141c183a0870b19a45ff8bc91b410cc6013870916c63202193cc751b6a61720b7c125002e04fc67b871d0cd2323c4e89184824b005c358985d024a325c56983410e2a0f0427e8bdf1a9e59d2092c6b1002e19a437083e507b63184c2e813f0012009c395834702de1c74401872f1f4619f40928787043f274c686416f827e00240138bfb18ee211c6398743130d005e5dd813f0012009c00b86590cb6199c688816f156a2e2c0308bf3064e1b2c71f8cf32fea5d520b7c02729c9005e1c280171766162c2be8aa3155a1c745bf4017870a1ac43c989c5042a087cc32813f0e560d1c00486e1172e0f6c1f283e107ba17c409183310f2e005c38e88030e5e1d043a18edf11c620cc4fc816f0fae265c8378bdc8faf2e445e18bc116ba1dfc2c686b92949005e091821f30ca04fc0048b8116a6265c83788471c52005c5c3479795562a8c4cb88030e822ab23c9c13f070a00245be813f154e162c3589865100632245ab8743173e211c5c74385870a162c55043858d621b841ed83e516da2dc4401874129ae2dd21c1c37f1e590c9e14996e321fa31ba0b7c71d0e5e23b442b88e510521fa41939325291a0e8c3cb8793070a0e0c41287d702de1fe484341258e824ce4a6b8cda802f048c10a9865027e002438c9677114e239447588ed0e821fa44608857181a2b84092948d0746200445e862700d212f400b886f0a76103a570cae1132e2b92606c7430e82303468e884719091bb619d833502461bb46ed906e996744c432c86b100121c249bd8cb322660c843658d810e5241fc4dd837f0466399c70f833e99674dd4644934c94271c541e08b3a8dc31c2450986e10dbe558a202d06f29ae048c2028eb29913162c35891c68f0f239c3848787198d32166b889971acd21162d984851089051619089570686048c0a24c6f843a3c125b1cb6319c92fb69dc948108d12f7e65b858b15ad2f2635986b117fd2e5e92b86df0dd24ada5c4c72919a9236632f88d894fb13f453e44a58b1e1292457c58f115d120e2f3848283bf15e40ef4b858e02374a554ce372705296e2ca8dee92431c3cb1b49198e82510240fc57f103d119e38784668c6717848814449889218ca2fac5f52cf1168e11a8ec483af075c070438b92421b8a09fc02701aa076409f434fa0ce333206ac7810e5608dcc188e3f0e521b2c2f097f50eea0354350875530bd04fe09f802703ce0e2c5548db11232168c1a787431735168e6d88b7915520ddc3c0839316c2168c5c4873f069f0d3c3ff45a39b622aa438e872f11ca296c38e95cb1006168c09187410e7e0f6c5ef4a5b95521c24b1c8bc892332aa40138be5170a15044018bc50e861cfc5cb884717d90e2e09f81e714b6246410d838b314231bc6da85f698df04fc0f38a5b1232086cb65491998fa04fc0f38a5b123231bc6448b6322292466637813f03ce296c1bb8781276e1ae45b18ad30e121cbc4728cb31232614c64287fe996715045698cb307ca168a637c0270f0204fc1bb839316c256040f38a5b30ba009c09f81e70f020ddc1c98b6119d61cfc5699581130d296e01396c71bc6296cac08f511c65296e01383771bc63cdcb6387810d72614c52d8c6f1c674c443ff4c6f804e31bc64e4de386ee1e041c98b612b025b1c6a384fb1da13206aad8c8096c71ac465d4b6184fe43fcafa4adfb0ca2da209fcadf004e079c5d18de330ba2aa4c328b6316a61c74ae585410e5e2d84091813f16b9378e5bc8ad3180e368610c8c6096c361943ff874116c12b7e01381e726222fbc6728ba315be319a6c0c6cb133d211e13f8d811b9a211c00e8021132e35343818a3f296935360a6930d091134462c58ab496571c545954bc997ce15045e44a9984fe212cc578f2d099a2a62683c6831f412cae35c8b2a98c30e2c63087fe8f0f535c3c34cf3ac0e319a66fc97f2b25332e1f28cba992f62845664c8782be148a641d8a7237d2efe1bc95989733085c8b54b1781d24ca22d4c5a9090a11fa568c7410e7e2b4258ac58f02f61292538c2b51ca2405a477c61108c61832470d261298a)) (q (ReplayFast.packedGroup 6 0x36606c8ca888071d2cb5487fe81b3046470a8187002e083c3708693023238540c38017041e100c6eb87091406036432c82371a16018435b96930bba4a5c3f886b5185e5ad464081372d7e5bbca62867a8dc35b2c685469382321a4a364d5fb1b9a0c1a16bc321046a313cb7d411999520b5c6ad8725023236341a287fc8233342c0308119185e4a5432c86731c1e2ec411a830c82334a5438882d71ab61df403086bb294a15dc1b986c91bce342c190870f0e4a19643398e0f176204645278b092b3257ec6eb8dfd1c2213cc48241198e4208d41b98061105a209c4608833067e0dfc3ba81190d7e488c70846c99a160c8416b8d5b0e4a1df40309295176219643398e0f046a1c841868c2f0d7609b41b99853113616f41bf880c8b7b0dcc08c8286861b5bec182931a85af342c392830d07020b5a186c061252a19cc5d88e0f0e4a251441b885107460b5ea688d8c84db1df44a54119abf62d82086c3e51a99034e11b96ca81a3043406884ff09fa1c0437e877d16963b2c9d4839d05ee0462068c10d01a60344136426f95ca370a136c4ff0a0213f438287010e2a1df45a5929524aa3b2c9d481510cb205841bf839900c22e5c995826f0d7e1b5431c8a8f0d9629d457c921b07b60b5c93e8bfd2b02077c13482b504da0c3429c898f17ca3c045f3430d861a3c04675821b17ad0c36653933d1b5109b6385870f19ae33746758cb504da333216bc06104520ad45bb853913f23a5a15ad01b089a10cc80b426f96963b2cb23969b2fea4afc93d82c71712454a086c0d10e0a1c0437e87151c125f6c0ea81e5172e1e547b480e12c8e267c1cc8b8681a7034427f86fd0e022aa433997090a021c1438a873516ea1d3c00897f681a3616406980cf09fa1bf43be80d10b7a496cbba83750c85034637e97db003600ac11689f70b26148c1ed8c850e6e49540689247019e240c3be93a900c2034c38287150d92024c5c4861509fe140427e870109de1f8c0ed906104de297c1a4810d05ae0c3415a8962861b403c63b896c85af149c21d900f205d043604a809117820c3421d8fd9205a0b5c086430da35e433416b918684df006c015822d01a21f8c06780930122166c92e8771161a0c343dd86e1086611347ff9035200e4154807826e8dc3006c015822d13ee1b8449a47bb834626bc4c189e713ca36fc4a146e181221b8447d81691e611b860d1899b14c61b843dd4c89b03a48ec2e44c8581f24922640c225044600d25a1caf700ed2c7658e8b4298ef14a47ff4c7580d2023425a92f8983b126c50bc42b129f1ed442f92f5077a192c1f58615129d0b5e0f782d7049e6212400c801142e326410b8c1c98e71d7c3ad82cf05a20ba4a834c6f8ce6616a632c799170d31862028008978342fc876911717824d248a24be39d6a34e411a8be289530dcc3c0839309522d824fdd4a713f5312e1fb8306984737649384c0d8e1e5782314c65f0b9a18a25ffcbc31c764c025fed3e729f52fee065943697db18dca954bdf81ce4aba5e1c4ad092623f21b0c36129f924460458910951b1f44432853109762a340cc4bc1a3aa445c2939112931f263c5e08bc3049e39442968ff69787405c2968ff497830ad412d825522012d2e0de81bf2cbd0f4e1e991fe931f2d2c2969105131e3fea5d9d50b05da4cb25cfd65f1e9616c471a4aef88963ec45774b978e4e18dc75b86c897232f645c7d1691b5510963658424970f3d2c362969a97032bac5a5842d20792dfe06f936296fb46fc2444b758a3e148c37e87510e692dc61768f4a96db10ec5abc43320852d2e728917096532564b438f4a8f83134c3e04ae7a33612ec8d04ae597de0c146334ae1959a2b1ca6f4ad79af25a6a557c8e9155d2b4e28d83f5026d2b3635d85df04461842563c7012c4a0e3a562d1bb1d592af62688bec826b04d40f54aad8b2646441c783f50a352aae90d84a32a392a9e8ec909a93fb17444fe45678ace16da551c5d114312a8623996e0857b07ec15e470d8e1a1c3c6624a99989604ac5624a13860a301a4fcc9f925c22da24fcc219043a2de24e2d1bf091d23ae2cb814127566122471cecd0b06394a1f1c3e3195922f667195e91991229e7668abd1c2920ee2c285790a762ca2400c5eb17f91fe6049808f05991fce5638ddc8faf164c94947978d725bb4bb98c5907f21c04757838e8b0f029c2c3411981be0bec08c4793812647f23c3d0e918451bb633398648dc3319466d45fb899e13443bc45f18b661b5485144a995324b42202c1d901a90f96019962a87bb38d479643c1845204fa1c2d8732fea41fa197c113065d0e0e36585e11c55077e0ef8eab0b0a2cea06ac5eb01a90d3e23c8bf48683083c4e296cb1b69059e38e8f19002d03560b3866901aa2eea0b3c167002e083cb658017041e36d44e24167997603560b380d5232a005c10786b1138a1cac38489c32d2620b4418929711721d2c03686e50bf60f6c97694d704a73a1429d8eaa81ab005c10780d502ce094c1a0858b0afa284c68d4341841e094c35889c530ba0e7c3848cb306821d0437286e9066a20b445c85fb07b6535c5f04341910a1d2c45c88310dd9094e35889c526261c245a58d4b0b165a4c644882d106261e445c874b080a1b946ed4167a9ca1ac400b820f18c2162c5698167159903561298f4501aa094a193c3232595) (q (ReplayFast.packedGroup 6 0xfaa180d07d0f5622443d287d109b615248ce85bb2342054c406830122110fb642f8ea510be0fb409e91a30852217c8cf807d07e2520422b90ad204603a483e87af1106106cbf98fb3233a469424a92808837408c01c81a300fa106c46b91a115cb12c451ac5bb17d5235e0df80e11c2e07aa458c5bb250e468243ed2632339218ec3e8493077e569c3d3485f80fa1f148cc885f27da49448d0919b085a149c6f9485f8f8a46643f0919d077e141c03e8429027a10848568045092e0fa442d886310ca1ebc83e902308b605548cd92b322111f8603e87e08f8b01f43e287e1898213a23e2c4e308c2408c03e8d8f233646743e291a1098a13a23e2c52709b618fe96390ac8a0b39ac2a544db88760b62180cb9522550bd621d82e58a5a0b66c45907c85135504884422f85ea462a078c0e909b6027a062c4b30962469453d91a08143126c3f0407d80fa08bc8cc80c5019a032c517918f0192269c85680f92046028437f870516ea04048cf8f5b20fa1e9440580f1092a46741e4880d2e6a44ac342828911ea062486f811300ba00d4426820922ae53cc8c542898142032c0628293053e0a5c8ab918b03fe017c52c828881e32dd483e87a70f6600e405086ff0e0a038c06580c51eb629cc021809f05260a5c0789157030e462c89581ff00be4f2c144818914b20fd48ec90de845f031406680cb145e463c06489a7215a03e481180a10dfe1c145ba8101233e038c7ad849b045e44aca198a7303120a4c14f90df22ae044c02d884d27960eec2f590e0845f032406580cd134e42b4080919f09360314517918f01f2408c5ba8a7301e3028438186ff0e0a032c7ad8293052e4e548c540a1814203c48cc822f018a033403e80cb145e463c07c902316ea04048cf907d14e61e943d78293053e0a5c42c888322ae462c9e29491234a1a1434e9081233903c611780c5019a01f40658a2f231e03e48118b750202467c83e8a730f5e0a4c14f82971106455c8c593c500be4f7ca4891a50c0e1a7407884ad233908be06280cd00fa032c517918f01f2408c5ba8101233e125424d919d23325cbc342822f234a12cc16d907d05ca1e92117c07d0202467c24a919d26e23d6c34c9396829f14b40aa910880fb04048cf91a10b7601f2078cb750202467c0719509029d01f6080919f234212c45ba807d233603cc85680f901fe408c8c7803901e2467424a8b87162e0c04abd40f181f2408c01c80ff231e03c4080919f09622dd4071822f09b255ec43f903b0f66235c1498297146908be07f918f01f2408c080919f09622dd4066849b05b246648c583c92996122c3428505045e203a282c29705aa0f24034827129e607b400a9157193e141431f8bdf036206d48958117221118fe97a87a9081e053c298945b07d7054c88442d989364b241e4919881e3469407880ff231d08be3d4907c81f71544a6540f18202467c5ba8e7b11021ea407c8ae480fb468403e80f1233a0f3c07d90ad01ea0b6207dd1a100fa03c48ce83cf045e408c07d82d9a31e0b6c16a91a52592462a117c101233e12c45ba80e3180a2dd483e40f18202467c2588b750f8a220443f87a910be21cc3d980f1231e03d407d8ae5215903c65ba8101233e0b6416d82d5232e46948c580f1215a08bc8cc8205029e18fc811422fa6024fec2a88555030e01bc895414fa10a41ea078cb7501e2408c0a790c12345053e8d28b750202467c32c8205233200fc249814f077e42041f5825b045d1f165ba8101233e038c26c8495215a03d4b45918e80fb01f4050c0f3215901f6080919f234212c45ba80e3010e01f48848065036a22c43e2887d1156136424a919d2486154429485a480fb021c080919f234212c45ba80e3019a032c06280f931d2408c8c7806300722e5c8ba807d2256465c05080790f5e220cb4540a1822e408c01c918f16ea04048cf80e3210a41f43d387af0f66220c0508e7b17112e5e01c8b750202467c07187a510fa01e426c8e7b210a2e2624d91a5040a46625c3d0230072018c8c780870202467c2588b7501c6032c24a8b1709b255ec149829710fa40ec8c5917500fa548c8958363232d2dd6080919f019a10a421f843323324fa48cd4b6da13244aa587ca7300860a4c14b9157146b28d48c54b098ee2465a572d07d20452b361b1918a8143028404f8297030e54dc8c54a998efa1c94b4d941f0ee92a3e79187609347268cae94a6382ee21c2501cd552e6e00d24f3cacd2d6a19e472f49e5841e3f8a4d7ca211ab22c3a4cfd62319d9248674186d8878b5e34413929f260e52246fa949283eb13cc095892082d70c843a0870f24261d2c41c92a900e20f14418929f066a156c0fa804702d5266e42590ff2c25260e27c88d092db1ad438787f0928b09a46f0855e8233256c3c185c9252a2fb42ca965f24aa05841d5858d0aee1d7c3ad925502b225144ff8118928b4a543cc925528c60f6c6ce83ff0c0e0b444a2896d17b20ad47288b8f16d925b64c7894b97162de45f08bcb156a13e427649459be6263c5d849438c720be4aa4493595da04ac69248fb8a4e23ea482c68326ed23ee216907710d622442a6480d8ad65f823f1c4c51f4d1c36385870c8f77022ca11473795323022349d8330d2631ecb6c8c088dc327fc06c469397e231ec634467ba93a422206cc0d91612076c70181191bd1) (ReplayFast.packedGroup 6 0x5561e4805308c2551208bc551247502f625d84c10b72025406290df00fa025c02081b91aae0b4c29380bd016a06dc0da919722120bcc0148a01022e462c8c7829702aa02740c3817d0692055c811843b16861e944058865281a4cca0aad18b018a1ed43d892f5101641dc8cc83c92476602ca6286852f6e53cc8779156817b021c2608095018a01f40aa80e501ce408c8c780bd1482169c8cc83c92476602ca6297b70d29055629384bb00d24be49b492f50aa241dc91d9198829f031486f85b9031204d606290df021212ec29388a30aa248ec8cc8115a0ee5cfc9ed41139f6e109c9a886fd0c9d0446c3e93571785031606283ea821f53bc89540c5829e466c087919907da04d47ad80c50062044c08a8111225605540ad9023007e06548cf822f0f8a1e943e8916705c908be26184590c7506560ad9023018a053c8cd810f23323d6c3f084b3289a46920aac115022600c40a7919b021e46647ad8429087e111445240c5821e466403e80c50852111c28b40c5821e46641f6813500fa05548d085c1233e2c1c0ad9023018a21f20aac155225604d42dc852922ce1f6c93688930f56152428388d707da41f487290ac82ab0194087919902aa468429481b502b6408c0ca919f09621f820cac3ed28b2043c0ca94d702b6408c1a48551029e466c03e84c31aae050c16981350b72015402d90ad22ae021c83e80e50f4a4da440584bf29ee08bc8d2415587da071484c84a3233a15440879199026a16e42e0815b233e2ffc811414f821e46641f681350b7210b40a785070b26146c08a8153221214b4c09888b10ca1f445469431172a46845b6919c829f01f41f68421215a053c8cf840b026a054c88481550b822b9a0aac3ed021e466421681350b7214b4a09886b24da22445ca854d2256005c08895a0829f043c8cc842d07da04d42dc84af160e03a43f084d9204622040aa92f52f8a4422087c14f233e11fc8cd88f3204610ec0a7919f11e6408c1f69071215a11fc8cd805d20fa1e943d587d111220c042838143021e0444884912b0a5a2e52180c1350b72604c1f5414f88fe466c180814f0866135402e83ed026a16e40ad902310be42b483e978b080e1eac23788910c0e005c20d854c829f10cc25783c9233a053c44088d7026a16e4076885f081e13620a7c43307da4bd43d49431029e408c83e8b8686030fb403e830107924674a4090ad092a031446b43018a0e466c0ad90230866217c18090ac88ff0f1c2d6902308ae05548848b89117a467c23f8df2917b16b481183c7247116b62d69811233d16b642f90ad00720f1c09a85b9018a12548ce80950992490cb398beb00fa12c425991a1234a16b43668426818b113483e87af11061e9c3d980e5026a16e426c84b3095a46948ce8095161e03148c748a5a33e468c261863a90bf01f41f684208fc30fb409a85b9160e61f49ab88fc8c7f462c5b7918e87db076c09a42e58b8246820e0d07d01ca50ba0c5d339117904d609a87e102a6467409a83ed085201f4884818b08b211948cd90230a5a18fc16c887c83174674172919907da10a48d1818b00aa013c02d90ad2046455c53c85f314fd062e8d181a322120b9409a83ed03160704294852d2342466c22d885f13264ac470b8aa690bf408c31f919c8383056c884919d05ca46641f684290316408c01f863f0f8a1e943e88b9503811f16811807b20fa28e453c92ff215918fe1729199030e0a340cf90ac85cb1f1409ac15310be46641f68429221204d40478095034642b48ce91a308c6115481182e5233504d6884919f114a468442f919907da10a409a919b0a5a290c231902316ea4b949368b95225615ac8ce82d90c7d290e09a8ea507d9178e26980e0826b0fb442f9199114a46840df805d00fa115426780e127ae1ca47b48e17026a178a207c4952159052e43287d1081e004c0a548a5a33e12c42dd83ed02a6442452188d708522292521c529036a1f4445091670b4a44ac2a88194914b03b425885bb268d217e8cf885f234212c42dd8153221214a452181b5225606542a885a502b6229481187a930f9290e42f91a1233e054c884916724da1eacc3e88d782b6408a42fc15b00fa062c1f683db233e408c234885f099e495452191d911ae502a5c3d0ad00fa1082583c07d093621f621090ac90bf061c0cf94332159145e62f902287db062c92a86e283835834895418b8246141c42f919f07da145c8cd81c1221211fc5c3902301da21f41e38b97027a328c5838b890a92222c44887d10f562e5483e982b2532062a5c4c52917112e5e28b919b10fa0f1c42f919f07da16ec5c4d401234121f65c3902310be467c1f6851723364664a6b88b130fa1ebc4418bc310f92e1e1f6807d18bd11fe03e843f089a4664811805d0105070642f919f038211340aa90228383217c8cf83ed0a2e466c23f91a10b7604f493181c088ff500ca6b9278838346748d0847f1bee0704bec4b75a5ca49b45ca81952255145e42f919f086603641f6c85f233e0fb428b919929ae2e1c8cd8469029e2dd25c3c45d204661f43d7888311622f0c921919c96eb145ca6b919907da10a442f919f0a0e2dd48cd845d204661f43d58891116215225bac51710be102c0ad84688a2f0fb4214885f233e141c03e851707e2118c22a902323360c048568c5908410c06180841b8a5a)))) (q (q (ReplayFast.packedGroup 6 0x4c8568075009a043c05a919908ae048205ac113030e043c1e784c9017e44ac05a91a10362031486f810927b61f1c3ee897b02d9044e00990ad00ea013403e80aa821f004c8568075009a01f405580b52342466c2938ae700ea031486f80bf225604240c38115233205548cf83ed0b7637cc45184630aa2468cb578b210ca2076c7454075816a468405f912b002642b4239807d204601d408980eb233e463c260810f2766466c21d8195030e4de409a41958a4e031486f9071002e4664288850520ed02d626580c521be02fc8958109002642b403e82992332065405780ad2762061c010902327b617f424487c7016a15449ff4195818a437c14c9199009202fc89581090112004c856807d05260654010804d00ae5cd481191570d0a018c22382f105a609e48c581f104e2203c3d4878f30fa01dc1de919f021e466a0cac2992332132c06290df017e44ac0848013215a01f4055818727b61f1c3ee81a705364c142a8816d016a06b43e4819485371a141bd8187225601f47ad84e505e209e48c5941d0ed2465a14cd371002642b404a80c500fa554402c83c9123a5cbc28e840705e206fc71a8a4c845f17042744195a212045e0ab9022817f004c856807d022e468405f818728ca426205fc0bf233e045c8d084cb0ad6532c8cc80c521be08bc884810727b61f1c43297c5032908be08b91a1002642b40cb97be835f38d44614117802642b40cb8013215a11cc05f919f2772044e81180ed00e902fe00990ad08e601f47ad84c1017e46840898565022e061c9dc80ab2b76408c03a802101d6122c8c786b907660afc2e3960a822f06e40898565018a531403e8013215a02fc8d084c108e6437c08b93b9015656ec8388d91204601d400e80212332005c075817d09161444593918f06e61ae4b299546822f004c0cb90ac8227004c85681972f7102fe04a856b038a203424680310042179c0c280ad1c6a526a009c095018a437c05f902301ca0a648cd843b20fa044c89581890bfa08bc00981172331044e05f8473022646842b5925d08e602fc08991a10ad6408c14c919b0876132c072919f0026061cbdf925b035e442214cc473017e044c8d09023079e0a6c1f540bf817e0f3c91c80bf0992031486f919f00260624895815722120a648b691a0853303a4258852905c9053e03e98b8817f03148cd80bf233205548cf8433029d02fe8cd80bf02ae442406290df085a06dc0a781c1a74e468205fc0c50852053c26a815508ca46648d1827323360ef406290df0a2201a4020808700fa3d647ae81070a5a06dc8d081bf0382561c20980bf16425dac59e93f11ab21f4c3ed83252316217444981f1269e1e442a541c18a220104433886b10ba22441f485490b06128445641b7af9249bc83b414fa336031486f919f002603a40c381892256055c88481af072246842dd814e835f16e40a791a10ad6426401897e0829f12bc54693468227408c0728074821f031486f967324865314931845308b2116c8cc91a320ea408c28880eb231e4ecc8ab8a570be62f1203ad19d018a437c811803b00ea2b948cf40c3a046467c06290df00762b9203ac07d098201d427440bd888e036203ac4c10b36025406290df204600ec03e80bd00ea1e9443287d111425f2488480c3233241dc8cd967324860f3cbf985e129de044c0ea86cc818716e4811923b0aa2166c04a80c521be00ec03e80c3302e468c229919b15ce149c6ea85a5234a06dc9d19196817b408c03e810f0186605c51c8a7908a64ecc8cd90ad017a053c895410f8b72031486f803b233241bc223851100ee1e943d58865112241dc2a7919b2ce60f3c9a891a320ea17b2078d88b00ed004e06290df0026041c8848109021d004e009919f018a437c02081c107920fb4078902320fa23d43d38293259a04c42838299035e017cbf584010c0e11ba14cc0c521be01048cf801303820fb4078902320fa1e9c96681310a0e23d41499673035e017cbf586010532463c14b933f23150a6635b807d2ef906be149809700fa0c04a94829881e3004c03e98b901e104861e4835b248503c68cf801303820fb406290df0082466c07881310f8e1f3c3ee88930242468429385bb0a9104861e480c521be2034c0e973522561544a2481af0242465a078d19b01e214b4139c157221103c68cf80e90382004c1e4919b095e03c402985070802118c20591a3018a437c284849d093e467c8cd84af03820fb404a80e9018a437c020807d1eb23d7426e888110fe4bd43e5888f25f610544c4812f0a9a185459086170c3e005411b84cd23c200a491786852316465c19182e304e5102e03e85bb0a664684178880d05a644ac0ab828881e3467c8cd84af03820fb406290df008203c21f6c4330536466a0e0c013233e03a406290df008201f48ce8495013e1ed43e581310382408c1f6842912790fb600980c521be01048cf919d092a070481180e9013e1ee444184ad00fa136429989a53172466a0e0c44d0381028626b80d88027467c8cc843f233e466406290df27f61ed43e580e90a224f6c00980a087d7025483e9243101a1544117912a8603408c8ab918f20762afa172c087018a437c03e8107036a21a41698d56845f031486f818902121e943d387dd0f6605b406290df031201f40d881af2342465c2658a4b140218fa0cad2432335) (q (ReplayFast.packedGroup 6 0x31486f803b000201948cc8453233e03b403b87af1106004cbf4919c80cb015c21480c521be0134811803b0002004c8ce83bf0a22218c8cf8459234611248ab80650f4e41f403d90ad276628e2032c0c521be14440269023002646741df800100ae00ec2148863233e11648d1844922ae01f442e92cd07d2125c8568d91030e065c08993da80af015c8cf81210001015e009919d00ae46641df804d204603b42218493017e438202bc0c521be0134811803b00020f1cc089271233e12ac2678a3523410136000814f009a467c0008013233a031486f919900920efc21f84930a220fa4abc885b10c2154442c889121021a1402b845d234608dc2a785b91161015e06290df2332004c8ce804d233e124c288843f1b964664009919d009a467c21f80c521be012428895790aa2124c000906f11623742026c8f304e64664000845b00fa155c8ab810f018a437c0838065002646741df8049011a015c3c687d30099015e009919d077e125c06290df0a22012403483ef020e085409980570f8d01a606290df10b6015e3e8804daf920702000c00102ae466c811843b018a437c01d809100ea061c0268013233a466c1e18069011a3d6c16c9431017242b443792cd032e1ebc895807b2b2e0424075878d025e463c10883b722ae015c1604091812200040ab8b1e8123467c000809101da045a048c013233a01348cd943110de1ebc00080c521be565c08b4075809a00048cd8013233a031486f8075233e055c8118b1f007603b40784075809a0004009919d23360f0c06290df00fa055c811803b09b610ec8569431017241c4435885d23322244bdd85110a963644094404d8002466c06280750a4e468404f804d233e4974a629255163a06ec06290df00fa0544a77801d2256062405590ac809b466c000807502ae408c21d80c521be00ec009919d009a03b48cc80770f4e1ecca77912b1f26024204fd19b0a4e468403a80010026467425a85b90b82467c21981170026467406290df007603b4088807723321ebc44184d9092a02466ce90ac80eb01d48cd81db030e00040dd8013018a44d40a894ef0a1e041404885910ae9024629391a10a4a14ac811843b018a437c01d8013233a0f0c034808d1eb23d7492e9255233e062c07680770f4a1e9c4328789259a603c2ea832502621e6c46d85330a6e209c41a81451a8501d60ab8001a336442429680750002031486f9109020e004c8ce919b078612d4034808d026a50c405a87d310e61ecc841847d0aa21a1404891a10aaa44ac08a8187032e42b4020809f01ce028c3c6918f052607b41359721231504560dc81b5018a437c0838013233a12d40468181036e10cc21c9199233e468ca2f9071022a463c94190ac8123466c009919d2212000409a80b50fa621cc84185510fb221243d987df286201f40df81551ab2462c04881950ee2465c0b6912b02fe49d400e803106e230520b6c2df073e06b4a124091830e02440b6912a8123061c06290df0122065c53d90ad231e0104073809e82db06fc03e8d592316031486f810728362c220aad19b002646741e184b52212000409a8417016a1f4c439847d0ba2420c3ec8849286210a403a80c521be041c034808d00fa3d647ae91a50e7a1b0431186870aae455c023878d03e605542a9912a82ab01a4009919d011a031486f81070786011c3c681ed037e12d4439847d0d0a420c2a8814b232e06cc0aa816d032b4ac4219919e82db031486f8047259a1ecc0c38197025e42b410980a282ab0e7c1c6834903b206020a5c3632ed102d6009919d233644240008135286210a41e184b500ea031486f810700d2023403e8f5b2ed606645ca98810356468489591970aae455c02380b508fa21d43c781ed03e2462c20e94eb14960bcc1b1831d075a0e9c1d785b30ede06045a282b7034902d603e80911112004c7ad8685016904d606290df020e004c8ce83c3096a01f47ad886710d621cc936847d03322e54c408685234244ac8cb8091111202d639e841d29d60d8c1d7876f1c3501d6884919b0026467406290df204600ec03a80b5029650c205ad0230876466a03ad1090a5a466a026c013233a61f407680b48003031486f9109020e004c8ce919b096a01f4000919f026a466424b90ad009a26e403a91a1098a08ba0a5c86b10de49b43d78cef2ed5013606290df020e004c8ce84b5009a4ee45d78187225606b4216852d27b6052c3e34135a21200048cf919b00fa04d485681552046118492991a1036a0554811852d08c2031486f8013233a12d4034807d2ed61f6c973886f286210e48d1945f231e139ca0a84c72349055600982f5233904d68848001233e004c8ce919b096a031486f8f5b20e2065c89581ad026a463c4799023007603ac21d852d00ee052c3d24135a0e2016416083b68003031486f8107002646748cd83c300d2023403e8495092642b48cc80591b3a55445d78187225606b409a80ef231e0ab415d918b22ae14b400081f127e104d60d680c521be041c8cd8013233a04d43e992e70fbe31d40b682d30aaa46840df89a709a6469416d82e1231e0ab48c54135835a031486f919b0a5a5daa090c07d2a4d0456048807d05a6038426391a505ce0b84566919682270424895410f928242b205fc5eb00c102d63d788831d8501d60cc85310fb621bca094013818a) (ReplayFast.packedGroup 6 0x1674201816b119a20d40a343c986ea165c27e8cfb296205dc1e4973510e25c9a201c3cf03d60c94354811d07d61df45fc440183d65ca41e743ef841e0b6a0f5c13503d62fe45bc83cf17d22e2c06a801717de083cb65854507db084406c41ebab4a2de45c58321156a04d45f483cf0e1e2e94a628be10e822f6439184f903d6597c1bf98b507465d7c42788db0bde2fbc1a7c539155203620f5c3cf026a531493d8b4b03d50c961f680d907d62fe41e78aa91b622fbca628be1026a2b245dd8b9b0e862de43878963137e22144fc887907de2ad41db837b0a1e5ca46ff87870e020f6c04b8325069e129a1f7c3eb17f20f3c5548db1026a2b245cd874316f21c3c5f48839253e5e8c5ec43ed826a2fa429c8bd887d704d49b543df8a662f621e7cbcb17b204d42998be8826b2de45ec81e7026a2fe400481db01aa2fbc35b8b8b0a6e2f2c013820f2d96367c29e80d886031c2c180426bb13e09aa084c25b0211019e0338910878b0fdc57043b786f6161a1d9c0691be1012601d8048875f15eca1e43ad8bb231ba1c6cbb70e3d0dbe0878cec86c3070c1b0436392be16021adcdad24e90d4e2ef901c86971c2c48443258d723aba18ec46311b90c2e37d8c9286031aac64a42f5959641fa173c58909d907d635c841e828f1c8c0a3413597b21c945bc82e7173601a45f08b8b12c60c040b281351796164c0ea8ddf0b5e0bd44b185931bbe166c5c5872300d22f8427c929506421c3c0ed8ab50afe1d040f3882d104e20c440c929f0f365b8423981f50ce62fbc2e78bf5043e11d45b4826912f22eea0fac06917c213e43a08bf30de217445f78bf5044e4a9209acb8b0e462de43a081db156a07d409a853517de03642e68e0917e50c060348be109f22de41738b9b03b62ad42bf8b8b12c60c045e5894b149e209c417929f0fda157c844849717750c0627c87250b2607546ef8aab0b3616bc2ad8899252e0bd64ab81232a3a1c140f280e1135e0e641b742e783b62ad40348be10afe2e2c0f38ba512c605a41c09189107e4a5c5bc978d17962f642c984f906a6166c6ef42e587be0362171c4732bca209a170d3af17150b7e18a91ca85b71c2420142d9841e009a160c32b1f850afea33817e8577176c0a696ef193d0a6e7638d428047174401142998d9661cc4e982791531044e365872900ae044a144d1852df63b545418c7084e70bc441087c084d704cc364426784360c143ea826684970f84358866b043657648c240698c8e01a211ccef903833ebc2188faa809301040248fd280d301a40f389750b561dfc2c681c12cbe56b43bc86fd0ade5fb4a7781b903ca38d418582393062092c33e91de849700246a94239acbe0d1a0e0c1e512ea16ac3bf858d0382233c2e441c1837a079c4dd86fd2fda53ac0e080df073226ec37e97ed0b1a16ac2b786fb2d3601a40f381db2f9e00c403e8a3b091507064dd86fd12ea1dfc85c80e080d316ac2c689fb03ce16ac3bf858d00d226ec3bc86fd2fda53acbdb81db037a1dfc2e48a8707320702034c4cd00d21b64113c1e503aa3a0a034d1e1099a1dfc2c680690da60bec37e86ff2fda089c90193652f9e00c42454227899a01a437e97ed0b561b4c17d91e10efe122cb898031044e57d40ed97ce844f0084018923f187d08561bb84e484230fdc65f41f391b25384ad941c18bea51520d8c02b0036272411341aba90618320d3c12b21cd066649a8c7e832b1ad43f8418182d20f120b6cb210cb9055602087b6829f1a4c8bf414598fa08d45bc41358a6a5d3406c41138f021c4c3658e170f0a1ca408941338bb6053411182252dde121c01a410fa6f6334c087853b19c1043e0878ce5025f076c06a4129846e4892087c10f226258f4bcb8da707ee5e6435486b724b232fcb2187fe821f33a40948ce90e3232ec66d87410afa043c4d5963d07ee2b8465f8a290ffd043e65d857d0e821cac674871916c6043c3ff41299976535c1ed963d2cea0fdc67241218d6e1a9c83a411794262de208ac2350001044e2ec86b71d3a0d2cbd38f15303e548c6b48b2482232ccc2068b0a821f55c4676410981d653cc01e935281e31ae465740ed8e1e08e2062c59114c5030ea7188bb10620cd437485f68173115495d409f96e608646004091a2e214b4882407d812201f404f8c6717de339410b96cb1a8d027e048807d13f2027c60380b5ad96304204fc07d0122027c05a8c9b01724edc39740b991da215c99840b580fa0244c3240a38b2a005a04fcadf16f1024603e9663045233cca7383471386024435996950cd2087406a88311e821d2c0ed8ac881230c541378b9917dd01f618a8e4b04521a4c1a3916a80eb1ba461540698b5626ec17d95ac80cb092c39493bc80af1e04aeb404da36a4854312920e802746dc3109210800301f406290df00264674000804d204600ec02b842900ca466422983c708aa467c8d180ed034601dc3d392cd00d2125485695511b3a061c0d38059175e44ac08481310a0e101c04896b52342280c03a409180ca4664000805708a60134061407580d201948cc800100ae114c8cf8013233a12548568d9d078e016402690230852031486f803b01da01dc3d392cd030e2ebc89581090262141c2038d7d0f5e220c22a91a3034612b403e81bf099e170c07084dd24f20b4c299828880d3013481180570852))) (q (ReplayFast.packedGroup 6 0x65c1bd82930112023413686bb13ce035cc2c85db1aca088415983072b7e19e418e84e3299a30e4804812922a244b412091268443279c06b85db0d76022404594071ac641e4921860b226e44f489c86790856036206bc77d0e4a0224046808b2e22102489d40038efa065c05280a706f60a4c38880b3001a000c05d80850112023404585ad01ae5c4489d82b3055a16ac89383ad228217ac126912d049e08843fa984a8b57021438881970efa035c1bd80a7014a16b4044808d011656042d58a6f14c22a0478486da81af0294053837b0b223bf440e80d7056e16cc1b5839901c116ae042837b014e02942d6877d0e220224046808b2e2244ec15b876130da15dc2d545ada96a09fc196836b073606ba2d5c70b0112023404595812e223cbc41c95eb253e28dca448a648b4f276cafc89848b4b0224046808b152229a435686da8b1b46244be4589ad6252222c3d489112a42222abd4b72bf11516044808d2912361c51343418b0a160c48b429dab4a2a6a0eec9ef00d227c205fc5eb068201842a285eb0682101463080bf0ade1c5406a859707be0decbba83b72afe4f9cc02858700c2199c2c486b107b6291c35c971d1af61cbc47288ed116a20f442b81dd041e0a746db96891a790a762c485eb0682318405f856f0e2a03542cb83df06f65dd41db957f27ce60142c380610cce5c7439788e5116a424c2e58729053902fe2ab80bf18c516261a085eb0d7a01822c3c58716b2327c1e5458784fe1ae442587670d450ede380850109fa13fc2848d4d076e00d22b7c0bf1cde0d042f5854300c102fe2a280bf068303546de8c61068210142f5856b8e5601f21a0c37b2eea1e5a07acc6101aa0d0413f86b906ea4a241e5816f159e0bfc07a80a7065a1e7c0d7837f2ccd159650796928ab723ac52c4557880a1cac14985eb00f9155605b80008aa7142411644ed803613b22a4c2b5161a093c1288b5714e1151e7628535846a3502295d34505a11426019850889db00acc4f84ec8a4b1d2c3ff88310c6a5a4cab845098d7217a428445178126139a284c27d09cd141601a8a5930c112ee8b284bb006913ee19a836e89db1d6c1168ace89cf1a84b5686a489bb27e4633419383262d3a028c05f00a211a226ccf1f0ec1135e0df85e289ab3074a2b44bf83f64c2a237c46f01b112ee0ff81fd147e4a32258c44901b112be27186e0893f17fc859449d88d22be2246c48d28011256bfa95c50591124e388872507a51236267940b0cee23c2245c7410d5d0b1616281a488ff337cb4a447d8afa4eba23ac37f07d505160a28ce888971ac46a343ef8bc218dc921869e813f0fbc04f8ccc87df086c1f7444991a64aec22544379196241a218c3e521de426a210c2d100a2381a20fc11517a5106e29a80d8882f0ddc1dc82ab1cc110565918447087646a20c1c48b0305103e000823502d50d8e4ac95c5077108de5008d00825340248a88437229d034e00881e7001100466de8c61025214ec0698ebf0e7e1c6c1b180111601034e013820f025214ec6a080d319c104a61b18011046e04a469484fb1d1904a61b18011046e15146f9840f2f322b440948986881f0d8c6308011046e34ac27d8e9486c70d8c29d92ea86c708dc6708d412d96083c013836287df085c6284363a4d25a0c3588e4083bf140427f8c81004d04a61f78026802300440ed925900d2004600881df0a8a14ec41d81291be5077e00881df0022160411b94c5024604a467089311a0504a62c094d707b613f4a62956d0e2a0fc41fb88e1116e005c58a96c7109a1c5c09440118b025dcc2c0840f0e2a15dc11b841515f6316409e84ef0dfa1c0438284ff0a02148c67083db06c644c40948417004e3204303801105025c246bd972d1565105e74480d8882b160420785811b4e5bb44a4913107b604a4b6a440f8b0615e429d97731c49102e538898f0a8e222c43294311449100e5188b3904b6095486b44018c6e5004b4d43ed85de2dc2077c24f2029039ea3d80ef01ce3f5a1f5c32124e6255a1efc37b09c90f3e38e83c9a52e239cb4989e50e5d0d762e691850436197c4c642198cbe0c1410c89a285c31ac42c187f683d70ff433f41d78b2a480a0c6c3eb17f105ae0c68bd8826b2de40b5813517d2051c0918541179624c406a854507da2fba0c6c13517d2025c29d95a517f1025e04b97d5012e368c0c68097026a2fa40b58ab5174a2de42c2814702460dcc0eb8c47063e2e2c19b962d105e0bfc3f6969d25a1075e1358db0831b2de45d2814702462e6c98b8829109e0e8c1c08b8a812f04d45f48b7902d62ad42c281470246025ca5c8b9a812f04d45f4816b156a051c0918b790b0a025c5fa873f05c1025e5bc816b156a051c091813517d22e942c296e90326025c0c6816503ae2da41b9827f296a0f2c1b5831f041e5d820ebc16b156a026c5dd416b82d607ac5cd8db11b465f4cafd8bf482d72e2c5bc81470246255c94b813502d61df439281eb17362b245dd870f12c64ebc036873f17c22fd42c88efd06ba26d42d981d682d705ac5fc41eb82d62fe409a8ac9028e048c5bc83230e862fa49548da31b6209b41ef8bca82d7051c09a8be90a8204f45e54147828e0f3c0f583eb1bf62fe20a3cbd9026a2fa41e7832503d62e9420083c917c215e43a08b7917160c840c383490e1e25844ae872309f2) (q (ReplayFast.packedGroup 6 0x239441480d682530224043890f211226da06bc9a913aa035c00140ad81120234056410d907a0224045810d12fa0ca44c0410d907a57e44148003135a035e16c9692815b2644a44899880070a744fa80ad000625da056c0ad053a025a056c0ad042e26a2056c305010e022c151881910a64cc2014c321010e022c18282170485000e001808d0052035c056810d1246249c485891f0e1e16746c384f91132227c94b88432bf2244c48789172d2648d410788471259043654d80d700520a740868a5d13de52343f6885507460dfcb2f8bad24b5043614e89f501ae2a6c53b857f01120234a4687e70fda4a7c42a973d0ab902b601480030112023404380ad1332242c4c884f3103d02b605680d7005204345158e6f0a8a2254a46410d8112021c844810d0fd6270494b8a4e821b022404680870b0d02b606b80030159035e06b80290006496206bca9b0efa1c94014871100060214044808d010e205406b8593294a38342cd810d113e1574491899913c257e442087ed031d043640a80d715361df43888593294a000c14e80890fde210c2d3810d023f57e42c6410d8112021c0c7891281af022404680d70fd61f9c94b929f021a00a40018923133228ac09589571381035e00180d712650436a44855f09f2289a06bca3d0112021c84489a88053035c0148a9b000601a43be898119c20dcc08f810d1321035e0148a9b00060a74044808701ae04a43be813b0296276c1b9811f13da422409591588297035c09d8585102a2a6c3be812900521c4414e948d0fd61fb494b885512ae5a4c52783a50746048c10782ff06fe597ca6289df06e65294a7f82d0827701a409480d70112021c09d882f0fda422473796eb1036064209dc06912ae293cb758e6e825301a44e38a9b0efa035c01487110b0a2054094858f294a26b2094c9b70a6626f206bc0291536000c48980690efa0dcc49380d7023f614c1a0881481af000c03480ad924e035c48d4029815a00a206bc533123d02b606b80ad00d23384b758556815b035c044808700d233840568e6e81af035c0448087291a5f743f393072bf225f2086c5331329035e2a88003053a022404381dd122a16144c295f910821fb484481912dd627b2056c67b2bf100a6499800395360a740ed80ad14d200a43be8003011202343a0810d0af2205408e81290e1e047c4b389b301ae26da094c741011202344b2898b13221ad42c4411f80521df4001810d0af2205408e8741023e25ac50286b501da253208fc70f0efa04342bc874101120234a448899113a4a5c46f89772df61ad44a3410d811202344b889c719c228442be8815023a39bca448899252e5bec4a940d78d6a5922056c02902ee000c140850306ea1c4404287250efa56640d088150b0213f42ad90288053021406b9701015a597cb4d8bfb005102b608680d700061df43928711023e02b47a5812920e61a440d2412999065cd2056c10d0006035c08f80ad0ee2072cb8087250b6e1644bf28b850e221c1c0458089227e629c362912920c22a2cbf98625227102b606b8003021a047c3b88b850116022489f907302521a843ae88150b0223ac5fd80ac8253022404585e10bd22a2cbf991390c4a5d74894411fae021df4392871104621a747a581cb0ace6062086c0d70722597cb0781c30739035e3be80030e22035c086811f033606740e18761102a30a42c0411f821a000c06b877d0e4a1c44044808d011644ec118929130320bcc00f811f2d36082c40a8581015a13f493d411f811a0224045913b00061df406b8711023d043600180d70efa1c44044808d01163d2c086913b023f48b40d2410dacbe000c06b877d0e22066c0ce85690ec2205462c858081af1df43928711011a021c04590b71c3208c406b965f1e9615a491691232219035e3be8725010e023404590b70462386438892913032082420e90cf30ae0f4c55c90c9062a424429890bb171e2542001c711011a021c045800301ae0434094813b216e3864b2f969b2c1e50841b0802f023e1a6c148413bae0204a406b80030e2204ec83987252cbe0d845be413b821a035c36e969b0253043406b80030112021c0458129038a072c70c90970dba3d2a094c0d7021a000c52287250e2238640c294fd0ad200bc38385b7010e023404590b701be134c26785e502522a2a086c003010e0234086808b216e09ec13f8e19029605c406b8eca821b035c086827f2dea5bb42c080d702f1043606b800320e604ec08696f52dda16040bcc5a5143904ee1b097010e221c945be410d879657ec7968699021904a68688247215d035e00180850112021c04580d702ee05e40628e19212e09ec13b8e3114ea04ec240926a81af0dec38880d70b021df440a959881af1644001837b09fa1c44392877d1c16139470d907326420e44321400386f61c44044808d0116065c3be800301ae1644acc84e5056e20544d4913b0b0241e4b8084a5227a582489b81230932155c4ee40d780061df40cb837b0e220224046808b01ae04a42cb986d09ca0adcb88913a82531604044808b044204a450689e125be2662094c089011a1d040949488844302240458a0513be4b7c4c841298e16227409496f1131504a644f8843113a1c2cafc96f113b9035e001877d0112023406b89e314de29844d08f092bf22054420986d113a522451940d78006) (ReplayFast.packedGroup 6 0x496c3b584cb02ca2e749528efe823f1c945bd8b8d064213e43a086fb104e20c465886f10ba22fc45fb86b71625035e39487250f020d8c00080b305360ee40228717011202b411a8c7f1826085c08680d7045245f492d876b0bf645ea086c5331a49035e39280b30f020ee43948363008a304c38b808900022f8c27c80ff1a32031457680af0136431485a925b0ed6132c0b28169254a3bfc67a40c58f0223140e786b726da2aec1a840b38f020ee43948363008a1c5c39280890a761e041dc872906c6011438b8725011202b40b58535000102b6394872525e23b62044c3630166022476c8bd518a6333c6968e8b080a085c2a08e932d96396410887f281131d04000808b0e12101404480ad17a22d7c5b98b830af20f240ca8bb4815b1d0411a8663181634a463c82170af22ea416d408b9a6604545ed4089883e34aa022c7810e520114202808b015a022474940ad8e523a6c35d80010f021c5c37f80ad0cb21cbc01388e5041e105c41480bb18f208d45b940bba62a33c408a8b9281673a046938115179d022e0228729011614ec69a8bdd022a3a9a045c045080a1e04394853b0116022475e408b808a14ec67087810dfe2a0c2bb8027041e105c1558d7b262a209c069929f1542501a022c1d90e4a1ca43c08ed901121aec056868115060c3c14980ff010a022c046822305564bfc30380451aae4e4c92d8afd23ba47048a4834d19e901162148729010a1e0439286fd1cb617ec02282f107b2343c2cc4045a3ca43148f591f528ae011424d894e815b000439486fb0c1602cc2fd816d0ed602b2059d25b27ae02b68fb862123d502263928729306219f404491f70bf6496a046c7250e521bec54186bb0c22616c34083f70b31022e18780ff0f021bec37f9589082e3984b3d94ef0946355c15785fb01121844c2d8c8502c502263928729306219f48fb876b02d9021e3c08e170be20382042d8b1070d00a61c983790f0212a413f95f51e5a02941b581c51c69009632f967e801b32f456d809b1811000e006893f000604d4006c19101ae000c01288e5247a2a2c00689d3021e25dc01489d4801b27a44d4808b01ae27546c4883f252e000c3d1802511ca1c7439788352f3a095c059800d01760214b3b969527c10216045800301ae27546c4883f079e0094472871d0e5e1e8c41a979d04ae2552012c191010e083c09c808907961b240bd802500061cac0428017018a029c0a585090e5e274c00387871859022641e80d7011202342c68980811b021c107817b0272009441e88290322000c04295f913be26b438e89570e5e048c7f1817901aa0edc2874087811a021c0c881390d7220a41b981a50e2a02b44be824113e60502056c829010e06940c881390d720094001871d2d261cbc32c80ad01aa26842ed826b0bba3532056c139112e04a2046c83d1052035c044811f02dd021e0bd813910ee1fa40c880850112021c04680ad018a04cc086818f13424224494410d8112021c4c59089122d02b643b883d021a05e40c78208811b023404488972912141c41480ad2d2627020bdc08d0112225ca44813910ee20f40c88003002e07740c7820a827304e40bd897713520874542417b8272205c043808b02f60a9c3598a848273205c0018027041e04e20bdc829038505be4c096931359050600180bf030904e606b8087011625dcbab816a82530644044808d018a262c4ca89990afa5a62012c9a9107a57e44f48129112e20a440b8089011a021c045816f02f60094107833b066a048c3778997027206841538221141904e6044808d12d2066c4b7402582f605bc001812911ce225c41488170e12021c0458027002e165cb8281390486407c4b4802512dd04e61ba8191010a265c0bb8503028204e452c93ad006905ee0b7800311ce21dc40b8709011a021c04583db02f6009c542901f12d21ac403684a712de160c034897082f720a440b820f2d2626cc0d0896682df0644414812900060dcc35c808502de0314c298017041e5b1419a831f296a525c0bd8767118505be06b8003025223b442b88290322091c107816f002e1c1418f8703066e07d45824247832220a412088e7112e0cd4b4986ef0486287400187090d6201b44e042438112023450a819b14c10906364820f066a08c618f819d84d61682094c129033a2812110c7490abd0676094819d011a022444b9489107a1fa40c88087141a262cafc908913ba031448b420b941a0314104c9dd2bf2262a0cec209033a25a4107881701ae000c395808701160a8c182818c84132a1440b80d7010e022c4b4901f13ae24ea0cec027000504a6001819d025208240138a84841320a440b820f0342070e4b2969312cd04a60468089112e070ca44883d03ba083c09441dd8322000c013801714c203140bc4129907a20a43f4819103ba5a4cafc8129139a57ec4d641dd912e20f40c880d7010a022c4d0897d015a36240998980838720a40018a33004e083c0d2c9912d2626da0d0c087011627aa0cec8e710ee000c358818f0ade000c384806900da28aa0cdc57d0abd064600180d7073e002209dc21b0319035e00189f50276000c06b816b22621cbc3368cbf01b20fdc51e853714a9052e001871d0e3626f206bc9f501ae052a0c7c08d010e1ac4a604185939a5a4c4d04179934257e44f1414b800604ee2028a8481af))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc123c659197e06ac99f8d6284870ed402241e98eee134c3ba411b86161de203fc1d9002e083c3c080af03d2046c069807f1b821014463842901ea1d043958709251e60c42928b632d96044a03fc0d303d202bc00b822916561ae428483e5045a43bc03f8631249e0614218411b878202bc1218729023659ec6e742438f020dc41c98b61015e090c37f9285002e59ec15f42438f02226c36b4225898e4e620f4c40502fb018429e8e9682371e5470b83930c1e62c40f4811a8227112c68940af815e01a42028640815b02b408740c9965e1a043948424815f01a46de8027019202bc30394d68193163c389878121561824a6b40af8b1e2a0c3c08027044a03242c784fd247e3a840578d99115d03263c08027044a5e642c78a832d8a01a427184fd0e2641d40898a7d167e5bf4750933f2f6e1dac9da817d019224f446980d8844b13f43898bbf0c1255fa009c0130c3a186c8d64221943e0d942b1420b98fe08d45bd42098d76176cb77827f280e33fc52841f59cda45820eed6fb29d24cc20e7c741284d071663c8235199d070e21d80d883771c1418f892b0a4106de1128026836308a400b41a585b61b7c37493028007000c9f741a180061e320cdc0030f1106662d789ae832b15fc983929f02d22514a494191ab8612520c7cac715a614720c2d5a50cf9060e33883e107c505e60c18eb117c234dc0c28db3068a24bc0bc8eb2830b06147338cdb1a6e060c758877d0e4a1c4494a95db0cb23acc5f08721046a0c3462e818f0ebe06446ba81951676226c09584750b7906560c18eb101ea243429f8eaa83231aecc1e8835106e20a441e88510ac9063e35d9203294a2cec6ba812b07020faa0c2cd3703063ac45358cdb0efa1c9438880f5085253446d992952bb62f8432c8eb316521c8411a830d18ba1aec7428ac1081a14e47558593294a35d41c083eb234e048c5fd8bb32a3a3584837893d14e21404640418399b603d469b8be1049638e207ac0f519b63aec06c81831c125d347598eb10b9a2f8410d8d3706420bac615418383065d3475841839d56336c0c18cb9252a19640c28be083073aac66d81831d66173494a865917c2086c03a818585c238e203ac74500e9060e3be8677070503d607a81e704a503d607a8cdb1aea36cc06c825322621dfc0c2818f1d62060c66d418f804e083c98a89bf10621d1c47682110e5d06165358e391aea0bac35a8c5d078a075c7338b3b025620ac69b4183b0ba025a07ac0f501b215ac004989f004e083c66d8c5d1a6e38e419096cb0d6a084465f8e670e8e0f6c6b185410dce04ac1428eab1ef22cea07ac18301ea02fc75840f583060dcc8988009043e1ae47598a0719b63ac46d982eb0cb61d1c19880f48307009c111820f00120aec65f8cdb2d9634da046c139011900a61c98029133505ee1b98b6082f32ca408a416f990612220b6d8771e41058e14b829f22c5052ec3b8f1e803b03e4041893d009e479c878816323ee00748f681b702ae447a00ec16323ee020c027801d127a25040a591e721e214448638157223e5f243e98873259a54348a581b902fe498c2a891f3092e0efc25b847a82c7020c0108163280247b20b1c93d23ce054621680d88297020c027893d03b65ca439d86e2828314ac98c400b8362002a09dc17f0572043209cc67d05961a02032c70f0e521c9476c87170df61bcc37f86fd02d6354c7518235064204e41a3811512b25fd4ae295c300ca5a1c124936514761d4c06d80df0ef200bc01993431b063b6cc048151084e0cfc8a391bd0ba244648ed88350a5e548209cc725169e354c19087291db205ac11a871702760dfc1c9833f07d6360c41a81e72c4620a476682890b1e04e209dc3770e4a1ca476c8d5302d63a8c0868ebb0e8213e42338ed503ce3b34046813b041e3b6cb4985d10916209a09dc72513362d3c6c181398e4a16e409c820f011a04ec76a4139a62a209c94f8ebb2f463a8a09acbdb0a662f32099cb8d16f62fdc55b887b179904a64ff846901b1047e33e838a821b01a4392804522ba4bb206bc0b30ef103165798ba92d9628a2059c6b7254a15843b0408b86de354c7518c711db608d4b7d82d70e7e17444168827118232c4297862c810b5a4c0cc833a808b021402287810e520d8c00083b901fe1c9437986ff0dfa022c5418761062e4db41748e6103b21adc00080af027e3b640c682351aa502be91f8ea10305022e03487250b1e022c18c8d52815b0c9c27d408b8b1e01a439287292f0208d46de8ed8810b011403487810e520d8c3928085015a614cc1887250e5219f437191df02ae10c404540ad810a011403487810e520d8c392875b0cfa60c48ef8157037605444809467011729e4bc040899db235245c68c7f254233d2042c04500d21e04394836300020ee439280851db20a6c6a48b8d18fe34cc32f821b021a614c33e982922fd02160348729080a021429d8d2a808b079c02240859d7a2f9411a8d3a808b1ca4392878106c6000402280890b361de41dc80ff010a074c71a801081133b645f1829b0b3a022a022c7810e520d8c00083b90e4a1c5c0228089015a02cc5f180d7171a2dec08f80af179a293c0ec8ab6815f1c9405980d716f62e343c083b90e520d8c0228b6b0e2e0224056800117c6047cb4a8bf109f203fc0628bbd015e2adc86290b502d2) (ReplayFast.packedGroup 6 0x484c1908803275e20e42e985d50c3204b409388330005019600980610a6e021403f8065009a1dfc379808b013203545968a491a5635b4095882a810b004c026877f010a075c37980650d6e1e8401386fb1ae61654107806100d2150c64480f5197e15ecb65808d97520692042c013004e083c026807f00ca018403487252c421ca438b86ff162258ec21480f50e8214dc74d80830a1206741248347017620c4476923d17b1020e013820f00de0f2471687f080df2ea49678ae280271c9402680691aa2019404186b70e523b64030877f0df631040098b350d0241d4adf81ab07b6358c107933f03ae021441788871b1604ac49a8b030222199455b401380ca020c3948c410d6e01343928069192201843bf86fb00de0c1cadf88ef07b60fcc6b1845f061617240098595068e01ac81d8b8d05ce2ada037c04d00d210a407a806501061adc37986ff011a5a7c037876d014606741b48ea1089d028e026806501061c940308d830de61adcb4f872503022d3a037c04d0de6019404186b72d3e083c3bf80692f6e4a9413480a30ef20dfc037820f0e4a1ca476c8717016602bc4138084815f20cc98393fd015d02ce041872500ca018437f819d250a20445a78347062a392c0d340af973a4a9c67a40a388e60134379806501061adcb4f80610e4a166c1d78899252e0212046c6b70efe01a411397b70562419491f811a80cb1c941b7804d01a61c940348d510e523b64032808d2e463244b1087171db63b546a98ea31d76394c5d5832108f2629418088db123218745044065809a01a439287291db25c8c76d85d10e4a0134034836f0e523b646488d531962209c0328c712df62fe2032c72506de1dfc0eb806480c31c9473f8061004e083c03f80090d6e028c026872500d21bec123836f015b5b2c69140a380c21ca438b80a300fe00240458027041e47e405640a38e4a39fa030c04d00d21c9439480611db232446648d251cf202245e640998b2a0f7a030c07f001201343bf86f3014603542ca83df0132580c03086ed02150266026877f00fe002406a85950de60f7c618872500d2588438b8429013203d4397874111ca239c3ff882900da330463682a0814701fc004804d0efe01a43798d211a3e3314731874101325b2c401820f1862028c1ef801681331ca43928c2c81171bec37f808a811b17342e88ed28117525c3b6949a8107020c3928ed48107020c3928bf90e4a1ca476c8089011613c41ae86b11c45022e3928ea28113119c3a2835c81071c946a9404d8e4a4bb2022d5a5002601fc3c08371072659ecc5881e703b2078c02280871db20e3402687fd2e2e1dd40f4816102ba1afc6ac84e9298a0dac88797830266047c1108a83011501361c9804506e20432022c39331620dc40f181d903ce59ecad280130f02013437f910f250a404c0bf80e1005e17ec72d828b008a058404188d308dd020e394808d030901361c998b106e21e04b8b87751136135a009c01303c61ca43c086cb0eea0eac1d383932ace1e142f08e1704e61e2a00cc741178d004e00995a500320134c1880830726256403f8c351db2103c0444083813201fc3c083b91f42020c121821509da37e204cc07f06ee020e114814e809b5694009867c80335694009867d07620eac009878100321dd43bc810d02c249746c2844900c100661d883ab03a6078c21b8e3480271e0438980130e4a175c9528f4b2d365c041c983a7016605ba009c1e70032138c2ed86b700fe3b6445386812b7e182c15e92bb0bae004c026401983c6175c0f3989f0bb61adc04c80831e965a6c1ca801881334a94c4f86b70f022a0c52692d305e21dcc3bc86fd152a121424181d90b320fdc687408380fe3b6462092a52f6e079c35b87130f02020c5df884501321de406b82f107620a0c0008e690536354c08a813481074a94bdb86b70e261e0480982f10ef2584cbde8d971896456a03fc1e70106032403f80c5015e034c2ed989f027e083c1118397027236f438981df07ee1c1c197851e8273340c3f286612d9503c636884831a0a03c2041c07f010632fc013820f0e2e0324056408380fe0314013808306221b0c0578d6301a5020e062837700fe1aec04182cd004e0764977408383b202bc03f80c501921ca4013901325ae1aec041860704460e1c0db86fd150606e401a84830b32147c0ae80830e5201fc06286bb01921bec01380af20264b5c1bb813b0d3e5fcc1c3872b008a446c54a80f9027106e603f80c50e52009c04186070192088c1c386fd0062343c03f80c5015e1664541408380fe031435d80c90df61ca401380af20264b5c09d869f036e2a0cbfd96452476122406681d90b3208ec04184b0819303141c998b10052034a056c9d101590316062807f0e2602bc3c080270192034c35b85db1ae60f5c6419265051e47ea064c1d900fe009c06480c50f020e4c3ba971731621c4c1b880af06b64a1477f928d0e0a0cb435b90ab0b32309491f8d0e819303143c0839303d25c5cc588371015e07842d8889b251503160f380c4815b1cac05640c5818a032209dc5d700fd0316062807f0dfe0e4c94280271d4206e409d40c5818a032603f802701a602bc6cb923f23f50316125807f004e083c3c080d30d6e23142c087290dfe02bc39592851caa305c064842901ea1d04062424b80fe009c06986b70df6)) (q (ReplayFast.packedGroup 6 0x430c8028079014f2a1c9d5407b8cb21bd437982f90c9a029a008c00b0056114c00881a30cb201ec07b9875015f0744274407b8056114c77880871dca006c774842900161c4c3888ee100f2061c99187b525ea0354c0740799dca006c7748ee1053e1d543ac82d10e261c545058711201a005c39b8ee2805700ac0054073afea0b22025cee50be63bba021c00b0cb21c4c37a86f30e2202ea005c6f30e9a002c26384c50ee5002e057804308520434043801b0016035c084845f009601e407880730f4a01ec79d932f1e6901ee214801b020a3d5c128807a80e7006c43292d9026a01cc12d80eb020a621c3d681491ea904d600d8f3b1e6a3ce412a92e280e73e147ab8f83077a09440394079810e010c08680af0016035c084845f009601e410192dc81e3040452540798852006c3ac8755059201e43d280f102171c4c3888693027e01f2082c25b2f6901e600d87590eaa0b2422f842910ca041403c8f711ee641dc1de8f75082212f43b88f7a820b10a47a38f43077a41dc2088f4d097a1dc47a9407990ca018c214801b03e201e47c28f83077a104c0cd852d020a071c792407988521c4c388825b01d60b5414a80790f5a2094184839f00f90426214801b1f1e3d3c2368faf04b603ac01e80790f4a21943e892d9301e621c7da8f673016042c09a40d7801602bc0218429021a021c00d845908a63e3c7a7804b04b603ac03c87a50fa24b64c438f6702163ddc08486850c92035c7e086891f69042e17b810101261f8ca1a8aa51f7e3cac8b38f3281af116457a400b815e010c214810d010e006c3ab87590e9a1d5430a800b08b2114c6738f8f1e9e012c12d80eb00f21e9c42e97f3084e3ed401083bb01ae2a3c28883e9092e3c5c07b9361037a288416440d780623ed438a91d9030e0a348dc8f168017010c06b846d010e3d3c30a810d00361d5c3798759018a330cbae800b02161dc470640d78c2a035a057c7110e263be4c4c80ae80233bc437a86f30df21c443aa86f70982131c26284df1de61a7c77b8e570022149c74340af80863be422c8ef108be3bbc0438ee500363ba408687130dea1bcc38880af1dce41b417d813b049e448209dc4290826603c83b8ba11de63bdc27081cb194102be0438ee500361c4c3ac87110eaa3bacbfa82c9015e0d1a09cc7130e2a0ffa078c01b25e63cea03dc42900f501ce0f7957c8087010c06c87130e2a01cc778842d07fe3bba021c08700861c4c38884590d05010e77c8f4f01e2339c0628f4f007a006c7c780eb04b610a403c87ab11221e9c3d987570eb21d343aa85b9008604e454785110a9e005c0c393230bfa3c5c0cb8f32827317040a98fbf0a523caa021c7570eb21d343aa9877151e4b1c7a7801b1f1e1c4c3ac87150eaa0b4478b829f00863ca461e40f1898603649f480f0826b3ddc34281088267006c07581131f0a4b1c29398771e3904363a686f3021a1dda089c01b01d60394785410d898a040411740d78e261c4433e404b81ae3bbc0258ee4810f0434043410b988a4552043c121010e068c32c810b0e261bd437987113062193c1a381010225045600d825904ae3ba2053c713014d035630a9830810f035408587570eb21d343aa811508b2021c0ae8a8e810f1c4c11480d5022a11640858713010e0f9484d40878eb2006c3aa87f908b261dc6738ef91f1e03ac09987c9030e0564795852902023efc95881bf010e4972099c10702b23caa08ac0d5022a11b2090c01b0e261d643aa811f83f65fd408dcfc30451045638987110cfa1c4c114955d0216006c3ac8755022a07ecbfa8fc2822b040437a86f30e22195c1a3811383a63da206ac0d9311a035438984c302230f94938410b82163e54086c05f0e261c541f284068217006c38986f50de61c441f28f7d1dd600fc0858fa10d0619f422c84290c2a3e5c08680010cae09549978c190f4a12d496c8f9b25c64b247b7410d80363df4075894325823e92085c01b1efa09840b540af87821a4a039c0d90e261c54c4683ff00e602bc0e040f188a2111c7d540d7807e00f47a140d5847202be0578fa91de102be217843d1ddd00ae38987111635006e057801b012600ac04795652aa902ce388818c815f02cc379874d015d03260ab845d02b63c9c7cb852d0295031638987110e2a062cbc08ba104363cdc74c40bb8ca660c2059c7570de647c4388871525d902be176964c815b08745a440a78e2260c2051c71106de086c0b540858d720a62041ce7d1d9214cc74f406fad96044c0d2406d86564eb2032c375011e029405385ad02e605c40d7404d9b7a076c026406180fe15aa026c10f00c2005c107804d00d21c24032806d0a6e150c07a874100de1c74041406d81aa4d2a032c0d5002e083c02680690e12019470e8d1f1cc630c4b61806c80cb034c0308017041e013403487091c4202b432c872d02422e9c21480f50e821fc41e48d2280c301a447b404d809a03549ac404d80c20134087406180c2009c10796cb021d018606986b90026176c03f877f004e627c38980690cb20824078816f14ce13942df8a5e809b01fc069821f004e083c026883111da352c395923d0319013698a833b066a08c456e40138e4a0dbc0098061009a01a439296210e521c5c04285430a6e03d474d87410af613cc03280a30cb661941a58c32814714dc6288d2b1b5e) (q (ReplayFast.packedGroup 6 0x182403c872b00fe002403d85a9068e49c401d4067800e01e4013804301b2019c2c9851b29ae1bf4380870509fe2bbc30280d300f7627c27381fd155901e6013804307fa016c837806789c601fc021872b01b200241a3806720e901ce03f834680cf2674025cdc71669009e0138042807b5bec0b5403b81b200f401d404382fa00fe09780be807b01fc01e872b068e007201ed23301b100ee4e5843908a2413201bc179007600dc75d80971a6e009c66d820f2d9619b407a403b806e3aec04b8eb105d6617466d403780fe3aea015c3472391006e1b984ba801700240058c0f03461964026907f00361d6c35c8017045607ec61292a30a45006e005865900120e14607400b82ce043a003c00b02c21d343aa802b000e002c3ab87130eb21c4438a801b1f2a076c064815b06de3e8426c96230a2217b2015c007006e002c389871108c6115caff983102c23e82003c00b000e23cc3898711311a2c6c015800b02be03643ab87130eb21d3438887150eaa3eac547803d183d001e06c87130e22001c01d988d16363eac21f8fba800f00dc06c87130e226234aff80071f5e10cc7dd40378016058401b403d8a7a61da01bc037007a006e01f8fa100363df400587110e2a5e0406282570aaa3cfa01fc0c9001500f601b800b007a3e8401f804317da3e5a021cf9d01b204e42158f94807f03f4275403d81b200f421c8f96807b036401d84451f2900ee00587130e2a4d7a01bc00b0e261c5401b8f9d0076036401e8441086a3e549af8f96807b00ec38987111a0d00ee005803b01923e8201dc01b1efa00dc0d1800b0eae1d3438885c901f2135c17c800104ae063201bc00b0e261bd437987110056119422d8fa10176002c01584651f4211847ca801b1efa02dc79f825d008500ae38987111209004626893f4801b06d4294953a80171c440c680370022003400587130dea1c4438a87550056083c01d803d1dba3b9c08a8ef90d0600fc0258ef10c6e1a84069836f1cfe364c288850d1819012e1ed8244807f1c4c1f2871521de3bba01ec75500361d6438982291f8607b41f2871104c209547b28f671eaa1a0c21482d51ece0a4c30a87110e2a00f47af987d0f4a1ebc4058865110609c432586851ec618dc7b58e7b01a65ce201ec7130e2a43ba01dc0370eaa006c3ac8713001a00ac1148fc303da0f94008800b0e221c547c58ee91eda3d5c7be9893022a3e3c341803b21de3e0a01dc615003600fc01d8a891f0900ee21482dd0e2608a4149861500361c4431b8f91096601dc3d2880b25b2019c999916107123e041d58346806f002c00d8713007608a40fe9341052651bc02f80371f163ba4785803d1f0500de059803b03fa51bc02f871304520a4c9a0800d001600dc12a8f651e0e3d7c01ec49b088629ca01bc00b00764d0405981fd28de017c01b871304520a4c008800d0e223bd47738ee11dde0454a2b849b1df21ee450b868311063bc421490a90c6e3bea01dc00d0e220634015c02b00763b9412a8f348077096c529402b80363ba479d82511ead0046006801b0e261c4433e98311df23e3c7b382550319003600d87130eb21c443aa800d0cfa60c41268ef91f1e00440158f4f0592096c5b4402b80361c4c3ac875503f6046a008c713052608a400d8f8f1e9e0a547bb400d801a0044388871300fa1c4438a81e725d90036015800d0c7a3be40b5825b02423d3a008c02b001a1854005801b0e261bd43ac87110eaa00ec77c86391df600f40088ee505a2028c8618ed50d3e034a01ecef51de23bbc325886d11521b1a01dc02b007605ac12d81211e8d00ee015800d0c2a002c00d87590eaa012c31c8fbb311e0364235801105a23d3c861803d020a00ec7da404b80161c4c37a86f30e221934341846900361d643aa801100e500ee9c0935c80570034005801b0eb21d547c78f8b0c7a3e1401580730036002c0068f8f0c7a3e147c5802b02163cea015c01b0e261c44008938f097e08a47c180371e160a4c26a400d80361c4c3ac8755023e006c0068ee90e223cec12f818c8023017c9c7400d8022006c38987590eaa05ac12e811f1dc9002e00d8087001600340158ee91dca012c12e803a8057002c0068087003600ac79d8f8304be010e2f9803b8e261c4438a8ff08057002c008c26101650036005802b08a6010c03d81a300360044006803b00f2264c0998f8c8077021c056800b0cb200ac2299875001a004401d803d014e067c0b681db174100ee2298f47014e00ec0cf8f1a815b00340088087001600ac229811300f202b47a38f030072029a056c75500361d6416887130e2a282c2148711007a04143d387b3014e3c4414f9323030e403400b87371e41029e389871101aa3f1203cc0870016006c38987111f0a3cec12f803d01aa51da006c011010e002c0158453008601ec21481a30cb2006c3898715001a03dcc3a90c300b23eb47a48f87080e00f408283bb0f4a21940818fb9098e02ba006c7130e2a282c0088087001600ac229804300f610a400d87590e221d541688079201a005c0538f3b1e163c746af800d015a1cda053c087002e1d5400d875905a21c4c38880a70d263c0a053c00b04c2021c00b8711177901e6089801b030e01e47a48f871e260974a28933b264501e63ab8759014e4012008c087001600ac229804300f61d5c3ac80111de6) (ReplayFast.packedGroup 6 0x3e01280730156040c3b8800f2b4a00540ed92551696036494a8799062a1afc00d83db002201a401b872502c207942a480a9019600c449b8b5116a62d7c54f8f69173e13e41738b6516ce2d740118b5a8157009411280738092569400a929508be2d2c23184290f32003c18a801b002201a439585b90a0e240c039895a804b006c00a8011252a569400780690f061cac2dc969b0b62009421493a908c60c5459480490a0e240c039d81d081605aa024c00f2b4a005494a81db0f064ea4594831508c619e400d83db00224954034803702b201246688c57131e2d445a98a9f05ce2d72024cb292b4a0c540b5898f1b563a6c69888091d2d0096b4d85af0b623d2c00d8015002249540078069006e03640128b2900920f6c0b081db03ca1704a1f8a21015215240188b5116a62a7c5ae8cd105cd012600a802516520364b4d8f4b0036004494a92552b4a003c39287830b26076c0b080490bfe180c1fe8315008619bc1be835706b203242e0854900625f32024c025018d00c67e5844d0876432c0b191d2804b036400a87832bb65b3c00a92550f060584b4d85b1001e5694aed85af1e96006c0088069006e076c0f285c1144202a415a86331562200461b857f004a0344a8e402586fe00dc3a0870d2679006e00a9295040a0f1c06a969a802b1c943c1801b275200940ed91ff006600b401880210fae050c0a3801b252a009422c81db0cf2003c03495a50e4a1e0c9d491ff006600b401087d701fa10645a580f30062050c0f280e107323d2c35f960f0b365fcc0588315165238f40558011006e16e42018049002a01cc4118fcb214e42942568bea80e7301c0958c48804b003c94a801b0f064ea407980690b72004433c803702d62ca4ad2831514e201ccad28025028a33a467282191935009641195a517460c5494a86590e56035c6a38d171a9633f42be85cd004a0c141e68c2b116645bc24b86ef253e23ec2ac40d7904656945d192950cb25bec416880701ae09bc90b8ece81af5bec413929f105a206445c8321252a1964ad2872b2b26574c61588fb1c9e3714375857d024a099c4eb828d0ab101ce5d18c0718d630441ae8c668037006c06c80f300224a5492a800f0e4a2d2c08095310b8256b4b4d8799195603ba00dc0f3252a1c945a58103025216bc06a80f117da00b47a583991a29004694a9255001e08a43038011003605840944011801e4a54114860500e6003cab480690ebe49746ef400f80225a6c034925d001d005658c8b47166243745a64011801e131c00a8783169617042e281012c1e377caae95db1241003e0078015252a006c1f280d500225a6a06ac7830919006e3c195db2e9a2b02007c0f3002a4a54ad287250f0604a402f86072aba0f941168079040207fc0078429020603542df8d5d010e034433f400f81e604a400a805f252a181c1f28725045a07ec0fe81ff0402519caae8b4b052601a43c184070aa6035c2c9895b1aba240c04385af046e042c0bf801b021a400483190692056402c821852d096a57b40d680e7001d0436a3d810d216242f4089c25502d5043608691511c0243da086c16b021a09548c6912f235a442c16a81ad096a14b43df410da1d638048a1410b86f61e747268dfe803703cc094801500be4a5430383e5045a07ec0fe81ff040207b4a33955d16960a4c03480370e4a1e0c39585b9080e154c06b85070b26256c6ae8903010e16bcc2a82370036061c0bf854f111a224497d87ab021651ec5a1410b821604347e88fc91f9e543c0b49332821b06240208b172011042e0028fdf1fd63f9c7f28fdd01d206b40b484ad1d7103fe7f98fe88037005494a80690aa608b40ff946707ca19640ed801b064a2d1c56c832719b22d32079c16124a9005600a80ff002a0fb4ad2831a802b1c943c98015058e04240f28e0d019701a42d88198802b00543ad875f059216543c985c5169603cc05585af2d362af408140ab81c22884652401583b61e4c03487251bbe16c42d789a701964a5492a95a50f061cac2dc810d18ca042c06c93a901560584a65907108aa05740ac816b14e2263c089854d002a222c432943113121f0a089d85514e2263c20584030a9a044c44588652862286a089d49f038a50c409681270786068443340ab8f064ea494a86790b5e01a43928783277202ac01091ff24ba1272086c3731135042e21489410f26377c2d792952b4a1c9463280f1021641c4082410b8f261c942148ddf0b5e03c494a95a518ca2504077c16b082a29c45c08aeb085a03ba084c75b1c4d04162a4816a82070464b4d40238b2601a46ef80370b36008c4fe88c909de1bbc94b965b2a3902660348036800f001c04c40fd800e1fea07bc007058903d600383de81e3001c61140d7800e271206ac007281d0326003820c818b001c8df40bf800e5a7a05dc0070c5d02de0038a2c8167001c9d240af800e15b2056c0073041029e00396f28147001c1034097800e5d3a043c007058501ee003927680f3001c9324073800e171a033c0072499010e00387608077001c3834027868e392c16f401d809a0026013800901a6010c06c923300761cac00e86810c0e02dca6b82f480771cac039400980fe010c004803b09c6009c033860707ea180430480d911a630e403c8e4727d101e6938864509924a9201dc043004e019c30383f50c02)))) (q (q (ReplayFast.packedGroup 6 0x237c44e8165266e02c2038c01100f901b6952800900460dbc0808e7280cb0dd405f80370b021d04b108178805700441ba80bf0502015c03e801106ea02fc14098732fa2015c01598b320fd00f6008801c806f004400e801101e6008c1ba80bf00220a0401b836f0e1e01a40e79297007901862e6870f0e8220e4011848b016100de1ba97750b2e0504005814f00da23ac0a48a6c802f07a4a27401180e201fc0308037073600441b7801700120194a278141014901960328142814b0dd4bba83991326165c3b7839b00221a141b780170012513c05280e1145e002c07c814f2e5e59ccb9a8973018a19641af82c7041e56d44bf81ba80e300dc1c9807f06fe005c0388010814b023c869407f806e01841cc801700120044355873f06de0dd42d7809903a2296c06980d5024611f2030c1db006e0e4c1bf8011002e0184038c009015e160439f870b0d564cf2030c017001200442e786ab06de1c2c030811480cb173c355870b00c302c403f873f09f2019423c87f100e223442ce806080cb02a43919212806f01141ba8065006e0abc05f939b04d209dc05580a500220dbc00b8009014e050c51740ab80ca09a413b8037055e0dd405f939b002e002400886ab0d0a0dbc37f872906d2040c0a0817d01bd02963bb80ab0ef500de032827704d24e6c008836f002e00241ba80c101be050409f83690e0a0c7c37f8037029e1dd40a1814708e61d3c070948b014a232416881a9252e0cca06fc2690012037c3bc877f014d037e0048269014e16bc0e840a780fe173c355873f0e161fc4af58479014d03060328269002e002400885cf0d561cfc1b786bf0d1a232406081650282029c0c2868a814f02a44c180a6818302ac00b800900221aac2e7806504d21afc34688c9252e09dc9cd836f06ea0da418f86ff03d2030409f8043056e5972060c6ab0b9e09a43858a1903a201fa055c0170012004435585cf00ca09a435f870b06ea1d443bf876501820da438280ab006d03063bf80170012004435585cf0e160504055c07f1431019600b80090022173c355837506d60d9c0b281410e0a1bfc03280ab0e9e0462055c7770eea166c35f8c4d01823164055406586ea0d9c37f836b0282059400b80090022173c032874f0eee1dd42cd86bf02fd01961ba80bf06ce1bfc1b5814102e24cac06f82ef289e1dea008c01705260dd40c3806f0d72274c008827f00ca60c40c8867d2aba4b440149335068e00048e190c705ba07dc9aa90510092541c04083990249061627c80b081fb2b1c07e417f989a02320bec6bf00fe1c3c551806e802f005cafd806f011a0dd435d80bf00fe0dbc01d8375017e05fa00bc36f2bf601bc01d8375028204fc46a80170286051c3b487650ec64e6c1b5836904d209dc382831f0e0603840a780a508e659ccb9781a930d608fc0918103041e0ce42e8868e802f04fc0a0837502a6005c01b80950e020f540be417f88f21cfc6f6817282fb1aec2828c81275618420a9c141027e054a0bcd23102e505de0ca882681b71df4b2f8bad050e036ca274175a53e05ce0348d87016105be005813b0a3901fe2bc857d00fd01de2148076816b10a405a40d9887203620b6c44501b1059e22680d882c7103406c415b8a7203620abc551091d00de2b8803682a715cc01b414f8aea00da0a5c485006d05262438036828f16d401b41438b6600da0a0c177006d04fe2c880368277163c01b41398cee1002096c223025904d639092a682670ddc276412f8efa124a073c2ff01cd04b61a995be824b4e6c1ee40fd86aa55fa02bc6cb0e52015a015c67509c603f4077802a824302342c58072823f03641f0847e8237197c0f9411986e60b0208ad48f006d00260048ed4804f0024013410f8012082a086c0090325042e00488e2820b00244cf410380123b62080c0091ce103f600488a681e7002456140f1801230d2077c0091c95035e004929c81ab002451140d380122762065c0091539031e0048a96816b00242a540b180123a8a057c0091b9102ae0048e228153002468c40a7801238ba046c0091ca501fe0048e4480e700245a7406f80123b6a034c0091d9901860048d42809b00246c1403f801239fa01dc0092f05008e0048d52803b0024638401782ea00da005c4fd006d002600b800b009a01fc069837b1d521e5c0044017803a002c026807f0e56369c03e400b803a034c01d800b313e005c1e2804c802f002c08780d30076008c0268211007e23944148241021e005c1078023007e239441493151ade14ec6bd403f976e1cba005c06900fe002c087802302d600fc6a28ae9002e198c0304069809a00ec069803f00d2164c0be8017257a154a030c20f00dd01264a0924b028100ee08781b102d600ec10b804d001208441fb94d72d964964046403b8046005c1078613016900b61828cfc8047008c01640318d72178413c976f0d9e0bf2011c0d30d72008c01f817d00fe01341c289d318b64f0422a94d707dd00b60118060804b00ec986814d2eca0dcc0a6827f015d008e00e80d30d6e5e5c026401b89fa13fc38086b90a2e0eda00ad55d13ed004603283ca801f0044007802d0b8217146ef4011801e00cc016802124aa05746cd801100920362008c015001e00b492a81e502c22d2c00d8725014e004494a87830852040c2d7823701c20e647a587990209) (q (ReplayFast.packedGroup 6 0x39ba011d27f19d50086ad280008037000494a800124aa00042cb95a5003600845548751275204ec2c987310046145405c8463139e028c883815901f605ac00082292b4a0c54538898f1722027c8b990a109b64042011c0010e6200843a893a90b2e164c0b0815d15aa008a00ec643002e4eeca27401b80021d440108aa92752165c2c9875f0eb6569400e873100361c1428a80232772020421083ed0635008e00095a5220e446c04b8128803b00043a880211552165c2c9875f0eb6569439c86fd003a14642318f0f28ce2aba010c0010042165c2c9875f0eb656942718029003613fc28a8023004900a600087510e721bf437f86fb0046019a012c02527720124639402580025694094910724e1008e000875b0ebe0084ad289250b2e164c0128023003900963ad87010a0213fc28a8c810c21008632c80250ea2164c014802119c200ae000816b1d82318c6a095db0b460c32010c0290056164c271813b0e8215dc010815b18ad0086000816b0142569418a83050d6a3e24010402b82d632ec68b81dd187500a600085932b4a36ac0ad8dba804b000432c813b0e82164c2bb95a5004a36ac0ad8c1b19c2365408f8cf8804b00042f58ba32b4a1c2c01085eb174633845bb85f680431d2c42b83a502b62e4200dc001003600742c9875f0eb656940108aaf000208b43928078804300043a8875b0ebe0074ad2859300421bfc39a80238c0e2aba010c001003a4a540008731093d0076000851b0ebe1d6ca6f851f2afe569400e8491004239d4295947f05a100860008aa909c5007600092550002008428f851b0ea2057c0948023003a1cc405695db1581008e000851f155211c439880ac8043147c96380010a361d6cabf801b0ebe309cad2806b0211006e00095a500423ef43ad87510ebe006c9d483f90a3e013c02d805502120b3c174943b16fe109c094401b80023ef42c9875f0eb60084ad280230a3e013c02d805500360424167927105d24d8a011cfbd0b26138c0008fbd0eb6017c3af8059059e0424029813b0b261d44ad2801d00464cd45bf944f00021d44b2f9857214637ac05d40239f7a1d4402981eb003b000439a87270961006e02e84ae8033003c00040138e0a310c90d836c802313fc1c7813707410026017800b00f1001e2c0857b0131000600485b925da004400485b906de000408580070e860c8c954812302dd004600485b906de000408580070e860c8c95481230e1e20e494f808d016205ccbd1847900e601bc02192ed0036143a004c0b100d2076c034809909f202342be800106de1c3c065800700e605a4a5c8123020a54742c986fd1c1a166c00c40018002013404680450012001c008803d005601941ba806f013205ac1b7857d0e7e1c3c4b6821711be4a5c19a82a5113a1bbc18f93c28023002418a801d06de05ac039870f042e0aa402396971e79002602280ee80030004026806f001200441b781210e7e001c02b4009802601bc091801106de0484387873f000e237c44e808d001205bc23c81728013048c008812106e6026450384790d760024af582692a3a075438292e8802701bc003801106de1cfc01140018026013435c800106de274c081870f0242022c3a0800700c21d2c00488310049004e04c86b9009a00041b9827f002623a456240138d7200a4099807a800f001c04c806900da01f2003c0370d52001c079837b017e4bb2003c007105e221c3f68037007e13cc0468749020a144c250810c800f00dc01f801301e600ec078836f00961dfc0038073004a0604026404ba5da00de01d80f101e60dbc354803700960134191816900e6035c05f807f066a083c038830680ff176c06586a9104e4a7c0b984730d4a09f407e404b8bb605341b9824108e6281c0ba8826806f02c427c803b01e2176c079836f0e92012c01b814d05c60902025c0f301e21aa42cb837b0166369c03f4037809a02c427c803b01e20dbc039817706de013419180b101e600ec07886a909f60cdc1078123060e56fc625804b00fe1a9c01b8163020501fe0ad806880fb00fc005813b0a3601c6058806901e20fdc0ad406d8a6602c2032c02b00220a02011c121004604149d74057a75e008a017c02f06564a340fe8c433035011e04d831501de011a021c0f3011a1c3c00e810b008601f40b5831501de1adc10b89bf009a000403986970136011e78682a8808705ac02180450099010e00e8217021603cc4df40378d7600dc1b98a06806f032c0468073009a02640b4951d0132164c35d86fd0e022b1c28083b31c1a4dc48a784791bca01ba015c02b0d6e0002012c5db004a5a04364402b80e200f41b7802b00220a0400486b3004605ac1ae8057020500ae00881e700f9009e266897a800300441ba80bf050200040a0813f0086009c0a5802b012a29d2015c3752fa223e2013c13f02820dd40a9814f0ed25eb2000c01101e601140388741006e58841ba80bf0b02019401380450e9620c40158011050211cc38186a5049a024c0098705016e0cac18f8103068e39940008681021e0fecb814027808a00441ba80bf050234bc8b2806508e600dc3a085812c421d2c418807f06d20dfc03687711c6a038c0118069004e167c00e80c7015e00fc1b7808d12ae5a4c1d48047024e084c181847680db1d04036407f86ea02fc0348375006e588405f85810e82) (ReplayFast.packedGroup 6 0x1428d400d80360034005c00100be003c901801e8003010c016800b001e006c029801900ba017c0b785230a3a007400083fd0e0a033c0968e12802f010c006c02b0cfd002e015800b0085000602e805f00e6006400e81cb0001002e33f805d00be01a4032801b0042003c00a8011006647fc002801b0032017402f851b0252002c2fc801c80130c4cb49400587ee0fc41fc801b005a1474280800f002a00d4002800904ea09ec041400987e200b40b7801b0a3a1bf400783f90a020fdc00a8035000a4b4c0ab81ed052600fc01b87050a0e00ac02f801900ce010c03d801d011e01e432c845f06920e642118373002601ac1078087030e013400480e7001a03fc02c8107002e009c7e686251fa9009e02094050139005e81c81551fb500366748d4b1d9e342476b4009a0624124820903f20423f448218689166d0016015968707e23ecc016816f004e0fe400d851d0a021bf41fb800f002a00d40f68293007e00dc380850700be0064021807b003a005c22f803d06920e642118373029a09ec3b8800901ee1b640c384ab009a00147f78fd9208a055481b4005b0aa141c006800500723f9c7ee8fe501d206d475c400d80b2041cbe487d30fb64b344558131008200347eb40599ff23fec0aa8fc6809b51ec57b80770f4a1e9c40587b3259a02740028131020e423484782dd266500f6a31803c807f056401e403782c200f2018c061007900ae01e815d0086013c029803127ce4904015801b0a3a00fc7094031807a00ac00d815d0a4500ae01e804d0086013c0b080530c2a0ffc01b81290c7a0164036802b00de012c923809701022804174829305a600c4b39807f20a640cc57881f5067a05647fe407f82ce481c8e2920103ee5d9c34484b9102501be81e816723a101b68d58167204900ae01e80590086013c0b0804d00a60ffc094811302d6093c80a802b007a010c027816100a60ffc0268111025101660218053009e1ef472482e51ced0136021804f0135011e09f80f4807f01640464037809e18dc112812880571b54267806e802f006402f8016804300f400d8463190d003e0b5800f18b2002c3a08019004201340238045005e15e403f80ec8043003c00c96ed07b600846318d4119c2017c021865908fe00aa010c00f02d601b462c84ff00161bf4b76804b0b72008401b8c56804316e4007816b00da316427f800b0dfa5bb4025802119a600de2ce805f008607349b3801d01220a0408e86b7013d0086007816b00da008462c800b0b721bf410b89b106fe017c0e680168043003c09e816b1a62008463e400f812602840b5805f0032010c32c800f008a3504015830d0642336423f82330a8e3b241ed93c1009e00da007c03d02ba02840b5800f15b20084598400f814205ac0078021007e07746984021842e010c00d852326ce147427f83db02de196402f804b0b3a0244010847f011502468bb81c9012a0242050c16b180e315c00c804318c61964050874118760b840518c668117022c051c07102b5028601e815d02dd01b603680a10032318a050cc5900161d0437e96ed00da045c2dc805f008619640e6801d023a30ec30182e1011501b6182816a802f005c036409f9046137204ccbb90fee1734674407d804a026472e407380e6037403e40258836009204dc01909c5024e0078ad8806f006c28d803709fe024a04cd7431d1d00b60ae803c80430084016401d80420072000c0db00010056010801480eb01d400040978042557a04ac48d0001024e09c8000811f04bc000408580020084042408d80020084068408b804209ba041c02115320002040c02116fd01fe010919280fb2b5c000407b9696000203ccb29000101ce010864280e35d34000406fad360002036d65f000101ae010932a80d34ea400040679e960002032c73500010186399800080bf1df4000405d8e4a000202dc0211b49015e0108afe80ab00846e140538ce60002027c677000101360108cfc8097008418a40498cf20002023c021184101160108dba80874a54000403980024a54021801b0a46147422a90f5007214b429380448073000401080430036147437e87010e0a148c1fc86770072001401e804721d6118c7f687330a0e02d444887ab17222d5404390da808f023ca9c95c52766032201cc0430036148c2318fed01ca00e422a90f50a0e00f40ac807721aa1eac29688910169011687c81c921a9010e02190fb008a011c87a81c3190a3fb2023c0452576008402190fb008a011c7f6863d21c64fa45bf811321d5011e92480cd27d1011601e90f3017a05847f64043808605b48794043808a010c875802116fe4fa2022c0d921e9010e0b690f302d609845498fec807f00846d5403da4aa000200fc02100360dcc35d8925031e007c1118373200500de00d92bb07a1003e00080370076003c670815b19a500ee49c8000806f33a401080371935004600888fe806f00040078ce1252a196401d85eb16c600dc1bf80010efa1c943ba86bf0bd62d8c2e6870b001e33842c2816b18fa32ec4048c032362301c45f8c8b02f634fa01dc001001e3384669834f19c900de385801b316a0e8c3a0884f001622d4646851a805f008464d40299a46331c0108001064200640148da5252a196433c8e7702d6077466c821b01065d7c1bf83812cbe35ac87f8c488053397400c802582b6))) (q (ReplayFast.packedGroup 4 0x1c021865900e2003403880010032061c01497431a8100360008187005204ac3908235149e0fac416837f1182019c35f86270c561bac0a882e6800f000402f80430cb2061c014800b025605ac00280031a8e1c8411a8a4f07d620b41bf83811182019c35f92231da205ec6bf4005800205ac001800b0086196400c8007001208d4186804500b6001402a4009800200640018d231a8e00146a04007800200640018c671892318c002c0712e85000e005800302d6000410d865f003216046dc80c2800700040b5865f00061734003800b043601d40024003801605ac2e6865f0436002404484f109ea13dc11a821b0cbe1c8419085cd07ce142cb2a82650caa209c0318805106a22fc13181352fc60d0c00188d90c5203ac97381b303f212f43dd400b82d6002c00c804319c2339400080492c2d002e000800d00162f2402585eb045200bc08b80430062196404f8f3d0032001c670809900d25d0a005c00100321604021800b009e01e400780310cb217ac93f8ceb0d72051463e8ce916c6315408d87410e863d8435f80471916115422f8a0b1b9a09fc028823c801f332c006c001198d002e0008183000217ac021867f0cb200640428581004500166da87f68003010c0068001000a5bb2000c00100360034005800f002a004413d83730026) (q (ReplayFast.packedGroup 2 0x14c00180011d350016372821b00e9000600080248007000c003805500020014004800700b601c43e6974300890026004800f02d6010c32c8071000e002c0068056800f00640008007001e004403880292e862d02008c001000a003c03887cd00f9003e00c80031d8200040018e770a663a5a003c00b02d6) (ReplayFast.packedGroup 1 0x401d80030016001c00c80430cb205ac0028ec505c2393a003cecf00e2000600c80170086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37758 : (runProg 6 (evenMask 217) (s37758,get4 s37758 0) p37758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h76 h80 h84 h90 h91 h102 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z6759,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R (R Z4502 u56 56) u120 120),Z7803,(R u65 Z847 65)⟩,⟨(R Z1760 u102 102),(R (R Z5199 u90 90) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2596,Z5689,Z2596,Z2596⟩⟩,⟨⟨(R u76 Z185 76),Z3691,Z6895,(R u76 Z185 76)⟩,⟨Z1060,Z4679,Z1060,Z1060⟩,⟨Z1908,(R (R Z5329 u90 90) u102 102),Z1908,Z1908⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5791 u107 107),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3881,Z7202,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1183,(R Z4991 u102 102),Z1183,Z1183⟩,⟨(R u121 Z2119 121),(R Z5444 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z6031,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z649,(R Z4259 u90 90),(R Z7530 u28 28),Z649⟩,⟨Z1554,(R (R Z5092 u84 84) u91 91),Z1554,Z1554⟩,⟨(R u62 Z2360 62),(R (R Z5581 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6498,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3546,Z6807,(R u65 Z23 65)⟩,⟨Z887,(R Z4546 u102 102),Z887,Z887⟩,⟨Z1814,(R (R Z5244 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2623,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2623,Z2623⟩⟩,⟨⟨Z270,Z3750,Z6948,Z270⟩,⟨Z1089,(R (R Z4905 u84 84) u90 90),Z1089,Z1089⟩,⟨Z1943,(R (R Z5354 u90 90) u107 107),Z1943,Z1943⟩,⟨(R Z2767 u125 125),(R Z5812 u107 107),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z436,(R Z4088 u107 107),Z7273,Z436⟩,⟨(R u57 Z1239 57),Z5014,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z5468 u91 91),Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z6142,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4291 u90 90),(R Z7594 u28 28),(R u80 Z690 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5121 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2408,Z5611,Z2408,Z2408⟩,⟨Z3339,(R Z6562 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,Z6833,(R u1 Z40 1)⟩,⟨Z943,Z4582,Z943,Z943⟩,⟨Z1830,Z5270,Z1830,Z1830⟩,⟨Z2652,(R Z5734 u102 102),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z3789,Z6990,(R u7 Z316 7)⟩,⟨Z1118,Z4933,Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R Z5374 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2838,(R (R Z5840 u56 56) u120 120),Z2838,Z2838⟩⟩,⟨⟨Z484,(R (R Z4132 u84 84) u91 91),Z7347,Z484⟩,⟨(R Z1364 u28 28),(R (R Z5039 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2254 44),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6363 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4339 u91 91),(R Z7649 u28 28),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),(R Z5149 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2489 80),Z5639,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3386,Z6710,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z6863,Z88⟩,⟨Z989,Z4627,Z989,Z989⟩,⟨Z1857,Z5294,Z1857,Z1857⟩,⟨Z2674,Z5761,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z333 71),Z3854,Z7100,(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z4956 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R (R (R Z5400 u56 56) u90 90) u120 120),Z2074,Z2074⟩,⟨(R u57 Z2939 57),Z5954,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7503,(R u80 (R u76 Z589 76) 80)⟩,⟨Z1485,(R Z5065 u84 84),Z1485,Z1485⟩,⟨Z2323,(R Z5535 u102 102),Z2323,Z2323⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6419,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u80 Z800 80),Z4391,(R Z7741 u28 28),(R u80 Z800 80)⟩,⟨Z1724,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2544 121),Z5666,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3445,Z6734,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3515,Z6773,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z4518 u102 102) u107 107),Z7815,(R u65 Z854 65)⟩,⟨(R Z1764 u102 102),(R Z5206 u90 90),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2605,Z5694,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3715,Z6900,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R (R Z4698 u56 56) u120 120),Z1070,Z1070⟩,⟨(R Z1919 u102 102),(R Z5336 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2735,(R Z5796 u107 107),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),(R Z4058 u90 90),(R Z7217 u28 28),(R u1 Z392 1)⟩,⟨Z1203,(R (R Z4999 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u44 Z2140 44),(R Z5450 u91 91),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6055,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z657,(R (R Z4270 u90 90) u102 102),Z7552,Z657⟩,⟨Z1565,(R (R Z5098 u84 84) u91 91),Z1565,Z1565⟩,⟨(R u62 Z2367 62),Z5591,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3317,Z6513,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,Z6812,(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4556 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,Z5251,Z1818,Z1818⟩,⟨Z2637,(R (R Z5719 u102 102) u107 107),Z2637,Z2637⟩⟩,⟨⟨Z294,Z3756,Z6957,Z294⟩,⟨(R Z1102 u30 30),(R (R Z4910 u84 84) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1950,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1950,Z1950⟩,⟨Z2772,Z5819,Z2772,Z2772⟩⟩,⟨⟨Z457,Z4099,Z7320,Z457⟩,⟨(R u57 Z1248 57),(R Z5021 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2196 44),(R (R Z5474 u91 91) u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6195 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z703,(R (R (R Z4303 u56 56) u90 90) u120 120),Z7605,Z703⟩,⟨Z1637,(R (R Z5129 u84 84) u107 107),Z1637,Z1637⟩,⟨Z2429,(R Z5619 u107 107),Z2429,Z2429⟩,⟨Z3353,Z6602,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3611,Z6838,(R u1 Z44 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4596 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1834,(R (R Z5274 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2658,(R (R (R Z5740 u56 56) u102 102) u120 120),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z3805,Z7016,(R u71 Z320 71)⟩,⟨Z1124,(R Z4940 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R Z5380 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2851 u63 63),(R (R Z5847 u56 56) u120 120),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4148 u84 84) u102 102),(R Z7359 u28 28),(R Z514 u12 12)⟩,⟨Z1447,Z5045,Z1447,Z1447⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5497 u91 91),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u62 Z3191 62),Z6378,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4344 u91 91),(R Z7692 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5153 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u108 108),(R (R Z5650 u56 56) u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3413,Z6715,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,Z6869,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z4639 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1866 u108 108),Z5301,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2681,Z5766,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z338 7),Z3861,Z7121,(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z4960 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z2944 57),Z5986,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z609,(R Z4211 u102 102),Z7510,Z609⟩,⟨(R Z1496 u125 125),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2334,Z5547,Z2334,Z2334⟩,⟨(R u127 Z3247 127),Z6443,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4411 u56 56) u120 120),(R Z7749 u28 28),(R u80 Z804 80)⟩,⟨Z1734,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1734,Z1734⟩,⟨(R u121 Z2551 121),Z5670,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3452,Z6741,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,Z6795,(R u1 Z15 1)⟩,⟨Z866,(R Z4527 u102 102),Z7826,Z866⟩,⟨Z1788,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1788,Z1788⟩,⟨Z2611,(R (R Z5702 u56 56) u120 120),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3729,Z6911,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R (R Z4711 u56 56) u120 120),Z1075,Z1075⟩,⟨Z1923,(R Z5342 u90 90),Z1923,Z1923⟩,⟨Z2748,(R Z5800 u107 107),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z418 65),(R Z4064 u91 91),(R Z7228 u28 28),(R u65 Z418 65)⟩,⟨Z1222,(R Z5004 u102 102),Z1222,Z1222⟩,⟨(R u44 Z2151 44),(R (R Z5457 u91 91) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6074,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4275 u90 90),Z7581,(R Z677 u30 30)⟩,⟨(R Z1579 u63 63),(R Z5105 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2384 126),(R Z5598 u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3322,Z6530,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z6818,(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4566,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1822,(R Z5258 u102 102),Z1822,Z1822⟩,⟨Z2642,(R Z5725 u102 102),Z2642,Z2642⟩⟩,⟨⟨(R Z298 u102 102),Z3763,Z6966,(R Z298 u102 102)⟩,⟨Z1107,(R Z4915 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R (R Z5365 u90 90) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2789 62),(R (R Z5825 u56 56) u120 120),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4110 u56 56) u120 120),Z7332,(R Z462 u12 12)⟩,⟨Z1296,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1296,Z1296⟩,⟨Z2207,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z2207,Z2207⟩,⟨Z3106,Z6273,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z720 7),(R Z4322 u91 91),Z7616,(R u7 Z720 7)⟩,⟨(R u80 Z1644 80),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u127 Z2437 127),Z5628,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3372,Z6647,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R Z6846 u28 28),(R u65 Z64 65)⟩,⟨Z973,(R Z4608 u107 107),Z973,Z973⟩,⟨(R u44 Z1838 44),(R Z5279 u107 107),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2662,(R (R (R Z5747 u56 56) u102 102) u120 120),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z325 71),Z3823,Z7026,(R u71 Z325 71)⟩,⟨Z1128,(R Z4944 u90 90),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R (R Z5386 u90 90) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2865 127),(R (R Z5857 u56 56) u120 120),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4155 u84 84) u107 107),Z7383,(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5057 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2295,(R Z5504 u91 91),Z2295,Z2295⟩,⟨(R u126 Z3202 126),Z6395,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4356 u91 91),Z7707,(R u80 Z788 80)⟩,⟨(R u65 Z1700 65),(R (R Z5158 u84 84) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),(R Z5656 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3422,Z6720,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,Z6887,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z4654,Z1046,Z1046⟩,⟨(R Z1870 u108 108),(R (R Z5310 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2691 u56 56),Z5772,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z3868,(R Z7135 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z4979,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R (R Z5422 u91 91) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),Z6002,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z628,Z4227,Z7515,Z628⟩,⟨(R u126 Z1530 126),(R (R Z5078 u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2344 u125 125),Z5559,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u127 Z3257 127),Z6462,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z817 1),Z4443,(R Z7756 u28 28),(R u1 Z817 1)⟩,⟨Z1740,(R Z5181 u84 84),Z1740,Z1740⟩,⟨Z2570,(R Z5676 u107 107),Z2570,Z2570⟩,⟨Z3477,Z6746,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z6800,(R u65 Z19 65)⟩,⟨Z877,(R Z4540 u102 102),Z877,Z877⟩,⟨Z1792,Z5237,Z1792,Z1792⟩,⟨Z2617,(R Z5709 u102 102),Z2617,Z2617⟩⟩,⟨⟨Z261,Z3737,Z6921,Z261⟩,⟨Z1082,(R (R Z4722 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1935,(R Z5346 u90 90),Z1935,Z1935⟩,⟨Z2757,(R Z5805 u107 107),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z427 65),(R Z4080 u102 102),(R Z7248 u28 28),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),(R (R (R Z5009 u56 56) u102 102) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2180,(R (R Z5462 u91 91) u102 102),Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6095,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z681 80),(R Z4283 u90 90),(R Z7589 u28 28),(R u80 Z681 80)⟩,⟨(R u127 Z1594 127),(R Z5111 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2396 u102 102),(R Z5604 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3326,(R Z6543 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z6828,(R u1 Z36 1)⟩,⟨Z938,Z4576,Z938,Z938⟩,⟨(R u44 Z1826 44),(R Z5264 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2646,(R (R (R Z5729 u56 56) u102 102) u120 120),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z306 7),Z3780,Z6980,(R u7 Z306 7)⟩,⟨Z1113,(R Z4921 u90 90),Z1113,Z1113⟩,⟨(R u7 Z1993 7),(R (R Z5369 u90 90) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2807 126),Z5833,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z473,(R (R Z4126 u84 84) u90 90),Z7336,Z473⟩,⟨(R Z1312 u28 28),Z5032,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2247 44),(R Z5486 u91 91),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3120 u108 108),Z6354,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4332 u91 91),Z7637,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1654,(R (R Z5142 u84 84) u102 102),Z1654,Z1654⟩,⟨Z2454,Z5634,Z2454,Z2454⟩,⟨Z3380,Z6670,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z6857,(R u65 Z68 65)⟩,⟨Z980,(R Z4614 u107 107),Z980,Z980⟩,⟨Z1850,(R Z5283 u107 107),Z1850,Z1850⟩,⟨Z2666,(R Z5756 u107 107),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z329 71),Z3833,Z7084,(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5393 u90 90),Z2052,Z2052⟩,⟨(R Z2874 u120 120),(R (R Z5866 u56 56) u120 120),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4172 u84 84),Z7494,(R u80 (R u76 Z578 76) 80)⟩,⟨Z1475,(R Z5061 u84 84),Z1475,Z1475⟩,⟨Z2316,Z5525,Z2316,Z2316⟩,⟨(R u126 Z3206 126),(R Z6409 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4364 u91 91),Z7718,(R u80 (R u76 Z796 76) 80)⟩,⟨Z1706,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R Z5661 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3428,Z6728,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z164,Z3675,(R Z6891 u28 28),Z164⟩,⟨Z1053,(R (R Z4664 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1879,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1879,Z1879⟩,⟨Z2706,Z5777,Z2706,Z2706⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3876,Z7164,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1174 71),Z4984,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z5436 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2953 121),Z6022,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z641,(R (R Z4244 u56 56) u120 120),Z7520,Z641⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2351 62),Z5568,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6487,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z833,Z4474,(R Z7768 u28 28),Z833⟩,⟨Z1753,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1753,Z1753⟩,⟨Z2584,Z5681,Z2584,Z2584⟩,⟨Z3498,Z6752,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z6765,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z4504 u56 56) u120 120),Z7806,(R u65 Z849 65)⟩,⟨(R Z1761 u102 102),(R Z5200 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2598,(R (R Z5690 u56 56) u120 120),Z2598,Z2598⟩⟩,⟨⟨(R Z190 u84 84),Z3696,Z6896,(R Z190 u84 84)⟩,⟨Z1062,(R (R Z4682 u56 56) u120 120),Z1062,Z1062⟩,⟨Z1909,(R Z5330 u90 90),Z1909,Z1909⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5792 u107 107),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3903 u84 84),Z7203,(R u71 Z370 71)⟩,⟨Z1184,Z4992,Z1184,Z1184⟩,⟨(R u121 Z2126 121),(R (R Z5445 u91 91) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6046,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z650,(R Z4260 u90 90),Z7539,Z650⟩,⟨Z1558,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1558,Z1558⟩,⟨(R u62 Z2362 62),(R (R Z5584 u56 56) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3302 126),Z6502,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R Z6808 u28 28),(R u65 Z25 65)⟩,⟨Z897,(R Z4548 u102 102),Z897,Z897⟩,⟨(R Z1815 u107 107),(R Z5247 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2630,(R Z5715 u102 102),Z2630,Z2630⟩⟩,⟨⟨Z272,Z3752,Z6950,Z272⟩,⟨(R Z1097 u30 30),(R (R Z4906 u84 84) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1945,(R Z5356 u90 90),Z1945,Z1945⟩,⟨(R Z2769 u125 125),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z440,Z4091,Z7308,Z440⟩,⟨(R u57 Z1242 57),Z5017,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u108 108),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3034 57),Z6162,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4292 u90 90),(R Z7595 u28 28),(R u80 Z691 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5123 u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2412,Z5613,Z2412,Z2412⟩,⟨Z3341,(R Z6563 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,Z6834,(R u1 Z41 1)⟩,⟨Z956,Z4584,Z956,Z956⟩,⟨Z1831,Z5271,Z1831,Z1831⟩,⟨Z2655,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z3795,(R Z6995 u28 28),(R u7 Z317 7)⟩,⟨Z1119,(R (R Z4934 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R Z5375 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2848 u56 56),Z5841,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4136 u84 84),Z7348,(R Z491 u90 90)⟩,⟨(R Z1365 u28 28),Z5040,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2256 44),(R Z5492 u91 91),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6370,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4340 u91 91),(R Z7650 u28 28),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5150 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2490 80),(R (R Z5640 u56 56) u120 120),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3388,Z6711,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,Z6864,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),Z4628,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1860,(R (R Z5295 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2675,Z5762,Z2675,Z2675⟩⟩,⟨⟨Z334,Z3858,Z7102,Z334⟩,⟨(R u7 Z1146 7),(R (R Z4957 u91 91) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5401 u90 90),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u57 Z2941 57),Z5958,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7505,(R (R u76 Z596 76) u108 108)⟩,⟨Z1487,(R Z5066 u84 84),Z1487,Z1487⟩,⟨Z2325,(R (R (R Z5539 u56 56) u102 102) u120 120),Z2325,Z2325⟩,⟨(R u127 Z3243 127),Z6422,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4399,(R Z7743 u28 28),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1726,(R Z5170 u84 84),Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z5667,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3446,Z6735,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z6774,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z4520 u102 102) u107 107),Z7817,(R u65 Z856 65)⟩,⟨Z1765,(R (R Z5213 u91 91) u107 107),Z1765,Z1765⟩,⟨Z2607,(R (R Z5695 u56 56) u120 120),Z2607,Z2607⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,Z6901,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R (R Z4699 u56 56) u120 120),Z1072,Z1072⟩,⟨(R Z1920 u102 102),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2740,(R Z5797 u107 107),Z2740,Z2740⟩⟩,⟨⟨(R u1 Z396 1),(R Z4059 u90 90),Z7222,(R u1 Z396 1)⟩,⟨(R Z1205 u56 56),Z5000,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2145,(R (R (R Z5451 u56 56) u91 91) u120 120),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6058,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4271 u90 90) u102 102),(R Z7568 u28 28),(R (R Z673 u16 16) u30 30)⟩,⟨Z1574,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1574,Z1574⟩,⟨(R u62 Z2368 62),Z5594,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3318,Z6514,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,Z6813,(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z4559,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,Z5252,Z1819,Z1819⟩,⟨Z2638,(R (R Z5721 u102 102) u107 107),Z2638,Z2638⟩⟩,⟨⟨(R Z295 u102 102),Z3757,Z6959,(R Z295 u102 102)⟩,⟨Z1103,(R Z4911 u84 84),Z1103,Z1103⟩,⟨Z1977,(R Z5361 u90 90),Z1977,Z1977⟩,⟨(R u62 Z2777 62),(R (R Z5820 u56 56) u120 120),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z459,Z4100,(R Z7322 u28 28),Z459⟩,⟨(R u121 Z1279 121),(R Z5022 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2197 44),(R (R Z5475 u91 91) u107 107),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3071,Z6226,Z3071,Z3071⟩⟩,⟨⟨Z705,(R (R (R Z4304 u56 56) u90 90) u120 120),Z7607,Z705⟩,⟨(R u80 Z1638 80),(R Z5131 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u127 Z2430 127),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3355,Z6622,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z6840 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4598 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u44 Z1835 44),Z5275,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2659,(R Z5741 u102 102),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z3806,Z7017,(R u71 Z321 71)⟩,⟨Z1125,(R (R Z4941 u90 90) u102 102),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R (R Z5383 u90 90) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2862 127),Z5848,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4150 u84 84),(R Z7360 u28 28),(R Z515 u12 12)⟩,⟨Z1459,(R (R Z5048 u56 56) u120 120),Z1459,Z1459⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6379,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4346 u91 91),(R Z7694 u28 28),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z5653 u102 102),Z2507,Z2507⟩,⟨Z3415,Z6717,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3647,Z6876,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,(R (R Z4640 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1867,(R (R Z5304 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2682,Z5768,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z340 7),Z3862,Z7123,(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u120 120),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2945 57),(R Z5990 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,Z4215,(R Z7512 u28 28),Z620⟩,⟨(R Z1497 u125 125),(R Z5071 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,(R (R Z5548 u56 56) u120 120),Z2336,Z2336⟩,⟨(R u127 Z3254 127),Z6446,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4412 u56 56) u120 120),(R Z7751 u28 28),(R u80 Z808 80)⟩,⟨Z1735,(R Z5176 u84 84),Z1735,Z1735⟩,⟨Z2560,(R Z5672 u107 107),Z2560,Z2560⟩,⟨Z3454,Z6742,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,(R Z6796 u28 28),(R u1 Z16 1)⟩,⟨Z869,(R Z4528 u102 102),Z7830,Z869⟩,⟨Z1789,(R Z5220 u91 91),Z1789,Z1789⟩,⟨Z2612,Z5703,Z2612,Z2612⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3732,Z6918,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R (R Z4712 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1925,(R (R Z5343 u90 90) u107 107),Z1925,Z1925⟩,⟨Z2749,(R Z5802 u107 107),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z421 65),Z4067,Z7241,(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R Z5005 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2161,(R (R Z5458 u91 91) u102 102),Z2161,Z2161⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6078,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4278 u90 90) u107 107),Z7582,(R (R Z678 u16 16) u30 30)⟩,⟨(R u127 Z1583 127),(R (R Z5106 u84 84) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2386 126),(R (R Z5599 u102 102) u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3323,(R Z6535 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,Z6821,(R u65 Z33 65)⟩,⟨Z917,Z4567,Z917,Z917⟩,⟨(R u44 Z1823 44),(R (R Z5259 u102 102) u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2643,(R Z5726 u102 102),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z302 7),Z3775,(R Z6972 u28 28),(R u7 Z302 7)⟩,⟨Z1108,(R Z4917 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R (R Z5366 u90 90) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),(R (R Z5829 u56 56) u120 120),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4111 u56 56) u120 120),(R Z7333 u28 28),(R Z464 u12 12)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5027 u107 107),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u44 Z2243 44),(R (R Z5479 u91 91) u107 107),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3115,Z6286,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4327 u91 91) u102 102),Z7618,(R u7 Z722 7)⟩,⟨(R u80 Z1646 80),(R (R Z5138 u84 84) u102 102),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u127 Z2441 127),(R (R Z5629 u56 56) u120 120),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3373,Z6650,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,Z6848,(R u65 Z65 65)⟩,⟨Z974,(R (R (R Z4610 u56 56) u107 107) u120 120),Z974,Z974⟩,⟨Z1845,(R Z5280 u107 107),Z1845,Z1845⟩,⟨Z2663,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z326 71),Z3824,Z7042,(R u71 Z326 71)⟩,⟨Z1129,(R Z4945 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2866 127),Z5858,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4163 u84 84),Z7489,(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1470 u30 30),(R (R Z5058 u84 84) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2304,(R (R (R Z5506 u56 56) u91 91) u120 120),Z2304,Z2304⟩,⟨(R u126 Z3203 126),Z6398,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R (R Z4358 u56 56) u91 91) u120 120),Z7713,(R u80 (R u76 Z790 76) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5159 u84 84) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),(R Z5657 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3424,Z6723,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z6888,Z141⟩,⟨Z1049,Z4660,Z1049,Z1049⟩,⟨Z1871,(R (R Z5313 u90 90) u91 91),Z1871,Z1871⟩,⟨Z2694,Z5774,Z2694,Z2694⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3873,Z7147,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1169 71),(R Z4980 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z6006,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z631,Z4232,Z7516,Z631⟩,⟨(R u126 Z1535 126),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2345 u125 125),Z5560,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6466,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4458 u56 56) u120 120),(R Z7757 u28 28),(R u1 Z819 1)⟩,⟨Z1741,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1741,Z1741⟩,⟨Z2576,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2576,Z2576⟩,⟨Z3489,Z6747,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,Z6801,(R u65 Z20 65)⟩,⟨Z879,(R (R (R Z4542 u56 56) u102 102) u120 120),Z879,Z879⟩,⟨Z1797,Z5240,Z1797,Z1797⟩,⟨Z2619,(R Z5710 u102 102),Z2619,Z2619⟩⟩,⟨⟨Z267,Z3738,(R Z6922 u28 28),Z267⟩,⟨Z1083,(R (R Z4723 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1937,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1937,Z1937⟩,⟨Z2758,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z428 65),Z4083,(R Z7250 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5010 u102 102),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2183 u108 108),(R Z5465 u91 91),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3021 57),Z6114,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z686,(R Z4284 u90 90),(R Z7590 u28 28),Z686⟩,⟨(R u127 Z1595 127),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2401,(R (R (R Z5605 u56 56) u102 102) u120 120),Z2401,Z2401⟩,⟨Z3327,(R Z6546 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z6829 u28 28),(R u1 Z37 1)⟩,⟨Z940,(R (R Z4578 u56 56) u120 120),Z940,Z940⟩,⟨(R u44 Z1827 44),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2647,(R Z5730 u102 102),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z309 7),Z3783,Z6986,(R u7 Z309 7)⟩,⟨Z1114,(R Z4926 u102 102),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),(R (R Z5835 u56 56) u120 120),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4127 u84 84) u90 90),Z7337,(R u76 Z477 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5033 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2248 44),(R Z5488 u91 91),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3121 u108 108),Z6358,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4334 u91 91) u107 107),Z7641,(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z1659,Z1659⟩,⟨(R u44 Z2459 44),(R (R Z5635 u56 56) u120 120),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3382,Z6682,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z6858,(R u65 Z69 65)⟩,⟨Z982,(R Z4616 u107 107),Z982,Z982⟩,⟨Z1851,Z5288,Z1851,Z1851⟩,⟨Z2668,(R Z5757 u107 107),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z3835,Z7090,(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z4950 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2935 57),(R (R Z5869 u56 56) u120 120),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4176 u84 84),Z7495,(R u80 (R u76 Z583 76) 80)⟩,⟨Z1476,(R (R Z5062 u84 84) u102 102),Z1476,Z1476⟩,⟨Z2318,(R (R Z5529 u56 56) u120 120),Z2318,Z2318⟩,⟨(R u126 Z3207 126),(R Z6410 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4371,(R Z7734 u28 28),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1712,(R (R Z5163 u84 84) u107 107),Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R Z5663 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3430,Z6730,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3677,Z6892,(R Z165 u12 12)⟩,⟨Z1054,Z4666,Z1054,Z1054⟩,⟨Z1893,(R (R Z5321 u90 90) u91 91),Z1893,Z1893⟩,⟨(R Z2713 u120 120),(R (R Z5780 u56 56) u120 120),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z3877,Z7165,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z4985,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2105,(R Z5437 u91 91),Z2105,Z2105⟩,⟨(R u121 Z2955 121),Z6026,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,(R (R Z4254 u90 90) u91 91),(R Z7524 u28 28),Z644⟩,⟨(R u126 Z1546 126),(R (R Z5086 u84 84) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2354 62),(R (R Z5569 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6490,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4478 u107 107),Z7774,(R u65 Z840 65)⟩,⟨Z1754,(R (R Z5193 u90 90) u91 91),Z1754,Z1754⟩,⟨Z2585,Z5683,Z2585,Z2585⟩,⟨Z3500,Z6753,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,Z6767,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4515 u102 102),Z7810,(R u65 Z851 65)⟩,⟨Z1762,(R Z5201 u90 90),Z1762,Z1762⟩,⟨Z2599,Z5691,Z2599,Z2599⟩⟩,⟨⟨Z194,Z3703,Z6898,Z194⟩,⟨Z1064,(R (R Z4683 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1911,(R Z5332 u90 90),Z1911,Z1911⟩,⟨Z2719,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2719,Z2719⟩⟩,⟨⟨Z387,(R Z4050 u84 84),Z7204,Z387⟩,⟨Z1193,(R Z4993 u107 107),Z1193,Z1193⟩,⟨(R u121 Z2128 121),(R Z5447 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6047,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z651,(R Z4263 u90 90),Z7547,Z651⟩,⟨Z1559,(R (R Z5096 u84 84) u91 91),Z1559,Z1559⟩,⟨(R u62 Z2364 62),(R Z5587 u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3303 126),Z6506,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,Z6810,(R u65 Z26 65)⟩,⟨Z909,(R Z4554 u107 107),Z909,Z909⟩,⟨(R Z1816 u107 107),Z5248,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2632,(R (R Z5717 u102 102) u107 107),Z2632,Z2632⟩⟩,⟨⟨Z287,Z3753,Z6953,Z287⟩,⟨(R Z1098 u30 30),(R Z4907 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1948,(R Z5357 u90 90),Z1948,Z1948⟩,⟨(R Z2770 u125 125),Z5817,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z446,Z4092,Z7309,Z446⟩,⟨(R u57 Z1244 57),(R (R Z5018 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2191 44),(R Z5471 u91 91),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6190,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4294 u90 90),(R Z7596 u28 28),(R u80 Z692 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2423,(R (R Z5614 u56 56) u120 120),Z2423,Z2423⟩,⟨Z3351,(R Z6566 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3609,Z6836,(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4592 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u44 Z1832 44),Z5272,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2656,(R Z5736 u102 102),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z3801,(R Z6998 u28 28),(R u71 Z318 71)⟩,⟨Z1121,Z4935,Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R Z5376 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z5844 u56 56) u120 120),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z493,(R Z4144 u84 84),Z7350,Z493⟩,⟨(R u76 Z1439 76),Z5043,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u44 Z2259 44),(R Z5494 u91 91),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u62 Z3181 62),Z6371,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4342 u91 91),Z7662,(R u71 Z746 71)⟩,⟨(R u1 Z1678 1),(R Z5151 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u80 Z2495 80),(R (R Z5644 u56 56) u120 120),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3390,Z6713,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,Z6866,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z994 u28 28),Z4635,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1863,Z5299,Z1863,Z1863⟩,⟨Z2676,Z5764,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z335 7),Z3859,Z7105,(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z4958 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u102 102),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2942 57),Z5974,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z599,(R Z4191 u90 90),Z7506,Z599⟩,⟨Z1490,(R Z5068 u84 84),Z1490,Z1490⟩,⟨Z2330,(R Z5542 u107 107),Z2330,Z2330⟩,⟨(R u127 Z3245 127),Z6430,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4400,(R Z7745 u28 28),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1729,(R Z5172 u84 84),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z5668,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3447,Z6736,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,Z6793,(R u1 Z13 1)⟩,⟨Z859,(R Z4523 u102 102),Z7821,Z859⟩,⟨Z1773,(R Z5215 u91 91),Z1773,Z1773⟩,⟨Z2608,Z5696,Z2608,Z2608⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3726,Z6904,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,(R (R Z4700 u56 56) u120 120),Z1073,Z1073⟩,⟨(R Z1921 u102 102),(R Z5340 u90 90),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2741,(R Z5798 u107 107),Z2741,Z2741⟩⟩,⟨⟨(R u1 Z398 1),(R Z4060 u90 90),Z7224,(R u1 Z398 1)⟩,⟨(R Z1207 u56 56),(R Z5002 u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u44 Z2147 44),(R (R Z5454 u91 91) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6059,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4272 u90 90) u102 102),Z7573,(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1577 u63 63),(R (R Z5100 u84 84) u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2377 126),(R (R Z5595 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3319,Z6522,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,Z6815,(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4560,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u44 Z1820 44),Z5254,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2639,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2639,Z2639⟩⟩,⟨⟨(R Z296 u102 102),Z3759,(R Z6961 u28 28),(R Z296 u102 102)⟩,⟨Z1105,(R Z4913 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R (R Z5363 u90 90) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2780 62),Z5821,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z460,Z4107,Z7326,Z460⟩,⟨(R u121 Z1280 121),(R Z5023 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2198 44),(R (R Z5476 u91 91) u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3079 44),Z6227,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4315 u91 91),Z7613,(R u7 Z716 7)⟩,⟨(R u80 Z1640 80),(R Z5132 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2431,(R Z5623 u107 107),Z2431,Z2431⟩,⟨Z3357,Z6630,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z6841 u28 28),(R u65 Z62 65)⟩,⟨(R Z969 u91 91),(R Z4600 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u44 Z1836 44),(R Z5277 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2660,(R Z5743 u102 102),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z322 71),Z3818,Z7019,(R u71 Z322 71)⟩,⟨Z1126,(R Z4942 u90 90),Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R (R Z5384 u90 90) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,(R (R Z5850 u56 56) u120 120),Z2863,Z2863⟩⟩,⟨⟨(R Z518 u12 12),(R Z4151 u84 84),Z7375,(R Z518 u12 12)⟩,⟨Z1461,(R (R Z5051 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5501 u91 91),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u126 Z3200 126),Z6390,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4347 u91 91),(R Z7695 u28 28),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5155 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R (R Z5654 u102 102) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3417,Z6718,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,Z6884,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4642,Z1032,Z1032⟩,⟨(R Z1868 u108 108),(R (R Z5307 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2686,Z5770,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z341 7),Z3864,Z7125,(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z4964 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u57 Z2946 57),(R Z5991 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z621,(R Z4220 u107 107),Z7513,Z621⟩,⟨(R Z1498 u125 125),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2339,(R Z5553 u107 107),Z2339,Z2339⟩,⟨(R u127 Z3255 127),Z6450,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z811,Z4431,(R Z7752 u28 28),Z811⟩,⟨Z1736,(R Z5179 u84 84),Z1736,Z1736⟩,⟨Z2564,(R Z5674 u107 107),Z2564,Z2564⟩,⟨Z3456,Z6743,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,Z6798,(R u1 Z17 1)⟩,⟨Z873,(R Z4531 u102 102),Z7848,Z873⟩,⟨Z1790,Z5231,Z1790,Z1790⟩,⟨Z2613,(R (R Z5705 u56 56) u120 120),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3733,Z6919,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z4714,Z1077,Z1077⟩,⟨Z1928,(R Z5344 u90 90),Z1928,Z1928⟩,⟨Z2751,(R Z5803 u107 107),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z422 65),Z4071,Z7243,(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5006 u102 102),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2167,(R (R Z5460 u91 91) u102 102),Z2167,Z2167⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6079,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4279 u90 90) u107 107),Z7586,(R u80 Z679 80)⟩,⟨(R u127 Z1588 127),(R Z5108 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2390 126),(R Z5601 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3324,(R Z6538 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z6822,(R u65 Z34 65)⟩,⟨Z926,Z4570,Z926,Z926⟩,⟨Z1824,(R Z5260 u102 102),Z1824,Z1824⟩,⟨Z2644,(R Z5727 u102 102),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z304 7),Z3776,Z6973,(R u7 Z304 7)⟩,⟨Z1110,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R (R Z5367 u90 90) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2792 62),Z5830,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4112 u56 56) u120 120),Z7334,(R u76 Z467 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5029,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2244 44),(R Z5481 u91 91),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3118 u108 108),Z6350,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4330 u91 91),Z7625,(R u7 Z723 7)⟩,⟨(R u80 Z1649 80),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u127 Z2443 127),Z5632,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3375,Z6666,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z6849,(R u65 Z66 65)⟩,⟨Z976,(R (R (R Z4611 u56 56) u107 107) u120 120),Z976,Z976⟩,⟨Z1847,(R Z5281 u107 107),Z1847,Z1847⟩,⟨Z2664,(R Z5754 u107 107),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z327 71),Z3825,Z7048,(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z4946 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R (R Z5388 u90 90) u107 107),Z2030,Z2030⟩,⟨(R u127 Z2868 127),(R (R Z5860 u56 56) u120 120),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4167 u84 84),Z7490,(R u76 Z574 76)⟩,⟨(R Z1472 u30 30),(R Z5059 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z5522,Z2310,Z2310⟩,⟨(R u126 Z3204 126),Z6402,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z4359 u56 56) u91 91) u120 120),Z7715,(R u80 (R u76 Z791 76) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5160 u84 84) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),(R Z5659 u102 102),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3425,Z6724,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3665,Z6889,(R Z162 u12 12)⟩,⟨Z1050,(R (R Z4662 u56 56) u120 120),Z1050,Z1050⟩,⟨Z1873,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1873,Z1873⟩,⟨Z2695,Z5775,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z363 71),Z3874,Z7153,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z4981,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R Z5429 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2951 121),Z6010,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z632,Z4240,Z7517,Z632⟩,⟨(R u126 Z1536 126),(R (R Z5080 u84 84) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2346 u125 125),(R (R Z5563 u56 56) u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6482,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4459 u56 56) u120 120),(R Z7760 u28 28),(R u1 Z821 1)⟩,⟨Z1746,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1746,Z1746⟩,⟨Z2581,(R Z5678 u107 107),Z2581,Z2581⟩,⟨Z3491,Z6750,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,Z6803,(R u65 Z21 65)⟩,⟨Z882,(R (R (R Z4543 u56 56) u102 102) u120 120),Z882,Z882⟩,⟨Z1803,Z5241,Z1803,Z1803⟩,⟨Z2620,(R Z5711 u102 102),Z2620,Z2620⟩⟩,⟨⟨Z268,Z3739,Z6923,Z268⟩,⟨Z1086,(R (R Z4724 u56 56) u120 120),Z1086,Z1086⟩,⟨Z1939,(R (R Z5352 u90 90) u102 102),Z1939,Z1939⟩,⟨Z2761,(R Z5809 u107 107),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z430 65),Z4084,(R Z7254 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5012 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2185 u108 108),(R Z5466 u91 91),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3022 57),Z6126,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z687,(R Z4286 u90 90),(R Z7591 u28 28),Z687⟩,⟨(R Z1600 u91 91),(R Z5113 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2402,(R Z5608 u107 107),Z2402,Z2402⟩,⟨Z3328,(R Z6550 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z6831,(R u1 Z38 1)⟩,⟨Z941,(R (R Z4579 u56 56) u120 120),Z941,Z941⟩,⟨Z1828,(R Z5268 u107 107),Z1828,Z1828⟩,⟨Z2649,(R Z5732 u102 102),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z312 7),Z3784,Z6987,(R u7 Z312 7)⟩,⟨Z1115,Z4929,Z1115,Z1115⟩,⟨(R u7 Z1996 7),(R (R Z5371 u90 90) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2821 u102 102) u120 120),Z5838,(R (R Z2821 u102 102) u120 120),(R (R Z2821 u102 102) u120 120)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4128 u84 84) u90 90),Z7338,(R u76 Z479 76)⟩,⟨Z1358,Z5036,Z1358,Z1358⟩,⟨(R u44 Z2250 44),(R Z5489 u91 91),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3123 u108 108),Z6359,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4335 u91 91) u107 107),(R Z7643 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5146 u84 84) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u16 16) u64 64),Z5636,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3384,Z6683,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z6861,(R u65 Z70 65)⟩,⟨Z983,Z4623,Z983,Z983⟩,⟨Z1854,(R (R Z5289 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2669,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),Z3837,Z7096,(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z4952 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u56 56),(R Z5397 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2936 57),Z5875,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7496,(R u80 (R u76 Z584 76) 80)⟩,⟨Z1481,(R Z5063 u84 84),Z1481,Z1481⟩,⟨Z2319,Z5530,Z2319,Z2319⟩,⟨(R u126 Z3208 126),(R Z6411 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4379 u102 102),(R Z7738 u28 28),(R u80 Z798 80)⟩,⟨Z1718,(R Z5165 u84 84),Z1718,Z1718⟩,⟨(R u121 Z2541 121),Z5664,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3441,Z6731,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3689,Z6893,(R Z166 u12 12)⟩,⟨Z1056,Z4668,Z1056,Z1056⟩,⟨Z1894,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1894,Z1894⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5783 u56 56) u120 120),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),Z3878,Z7176,(R u71 Z367 71)⟩,⟨Z1177,Z4987,Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),Z6029,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z646,(R (R Z4255 u90 90) u91 91),(R Z7528 u28 28),Z646⟩,⟨(R Z1547 u90 90),(R (R Z5089 u84 84) u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2356 62),Z5573,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6494 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u65 Z843 65),Z4486,Z7798,(R u65 Z843 65)⟩,⟨Z1758,(R Z5195 u90 90),Z1758,Z1758⟩,⟨Z2586,(R (R Z5684 u56 56) u120 120),Z2586,Z2586⟩,⟨Z3501,Z6756,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,Z6772,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4516 u102 102),Z7811,(R u65 Z853 65)⟩,⟨(R Z1763 u102 102),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2602,Z5693,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,Z6899,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,(R (R Z4684 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1914,(R Z5333 u90 90),Z1914,Z1914⟩,⟨Z2722,(R Z5794 u107 107),Z2722,Z2722⟩⟩,⟨⟨(R u1 Z389 1),(R Z4052 u84 84),Z7216,(R u1 Z389 1)⟩,⟨Z1194,Z4995,Z1194,Z1194⟩,⟨Z2136,(R Z5448 u91 91),Z2136,Z2136⟩,⟨(R (R u121 Z2964 121) u125 125),Z6050,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z652,(R Z4264 u90 90),Z7549,Z652⟩,⟨Z1564,(R (R Z5097 u84 84) u91 91),Z1564,Z1564⟩,⟨(R u62 Z2365 62),(R Z5589 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3306 126),Z6510,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z6811,(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4555 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z5249 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2635,(R (R Z5718 u102 102) u107 107),Z2635,Z2635⟩⟩,⟨⟨Z290,Z3754,Z6954,Z290⟩,⟨(R Z1101 u30 30),(R Z4908 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1949,(R Z5359 u90 90),Z1949,Z1949⟩,⟨(R Z2771 u125 125),Z5818,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z450,Z4095,Z7314,Z450⟩,⟨(R u57 Z1245 57),Z5019,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2194 44),(R (R Z5473 u91 91) u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3046 121),(R Z6194 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7598,(R u80 Z693 80)⟩,⟨(R u80 Z1635 80),(R Z5128 u84 84),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2426 u63 63),(R Z5618 u107 107),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3352,Z6595,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3610,Z6837,(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z4594 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z1833 44),Z5273,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2657,(R Z5739 u102 102),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z3803,(R Z6999 u28 28),(R u71 Z319 71)⟩,⟨Z1123,(R Z4939 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2850 u56 56) u63 63),Z5845,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z512,(R (R Z4147 u84 84) u102 102),(R Z7353 u28 28),Z512⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5044 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2263 44),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u62 Z3182 62),Z6374,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4343 u91 91),Z7665,(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z5152 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2500 80),(R (R Z5647 u56 56) u120 120),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3412,Z6714,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,Z6867,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),Z4636,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1865 u108 108),(R (R Z5300 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2680,(R (R Z5765 u56 56) u120 120),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z337 7),Z3860,(R Z7118 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z4959 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5406 u90 90),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z2943 57),Z5978,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z602,(R Z4195 u91 91),Z7507,Z602⟩,⟨(R Z1495 u125 125),(R Z5069 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2332,Z5544,Z2332,Z2332⟩,⟨(R u127 Z3246 127),Z6442,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4408,(R Z7746 u28 28),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1732,(R Z5174 u84 84),Z1732,Z1732⟩,⟨(R u121 Z2550 121),(R (R Z5669 u56 56) u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3451,Z6737,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z6794,(R u1 Z14 1)⟩,⟨Z864,(R Z4524 u102 102),Z7825,Z864⟩,⟨Z1787,(R Z5216 u91 91),Z1787,Z1787⟩,⟨Z2610,(R (R Z5699 u56 56) u120 120),Z2610,Z2610⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3727,Z6905,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R (R Z4710 u56 56) u120 120),Z1074,Z1074⟩,⟨(R Z1922 u102 102),(R (R Z5341 u90 90) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2744,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z415 65),(R Z4063 u91 91),Z7225,(R u65 Z415 65)⟩,⟨Z1210,(R (R Z5003 u102 102) u107 107),Z1210,Z1210⟩,⟨(R u44 Z2149 44),(R (R Z5456 u91 91) u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6063 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4274 u90 90),(R Z7578 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1578 u63 63),(R Z5102 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2380 126),Z5596,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3321,Z6526,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,Z6816,(R u65 Z31 65)⟩,⟨(R Z915 u90 90),Z4562,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1821,(R (R Z5255 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2640,(R (R Z5723 u102 102) u107 107),Z2640,Z2640⟩⟩,⟨⟨(R Z297 u102 102),Z3762,Z6965,(R Z297 u102 102)⟩,⟨Z1106,(R Z4914 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1984 7),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2781 62),Z5824,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z461 u12 12),Z4108,Z7327,(R Z461 u12 12)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5025 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2204,(R (R Z5477 u91 91) u107 107),Z2204,Z2204⟩,⟨(R (R Z3093 u28 28) u64 64),Z6271,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4316 u91 91),Z7615,(R u7 Z719 7)⟩,⟨(R u80 Z1642 80),(R Z5134 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u127 Z2435 127),Z5626,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3359,Z6646,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z6843 u28 28),(R u65 Z63 65)⟩,⟨Z971,(R Z4602 u107 107),Z971,Z971⟩,⟨Z1837,(R Z5278 u107 107),Z1837,Z1837⟩,⟨Z2661,(R (R (R Z5744 u56 56) u102 102) u120 120),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z324 71),Z3821,Z7024,(R u71 Z324 71)⟩,⟨Z1127,(R (R Z4943 u90 90) u107 107),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R (R Z5385 u90 90) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2864,(R (R Z5854 u56 56) u120 120),Z2864,Z2864⟩⟩,⟨⟨Z519,(R (R Z4154 u84 84) u107 107),Z7377,Z519⟩,⟨Z1464,(R (R Z5054 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u126 Z3201 126),Z6394,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z787 80),(R Z4348 u91 91),Z7705,(R u80 Z787 80)⟩,⟨(R u65 Z1698 65),(R (R Z5157 u84 84) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z5655 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3420,Z6719,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,Z6885,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z4651,Z1044,Z1044⟩,⟨(R Z1869 u108 108),Z5308,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2689 u56 56),(R (R Z5771 u56 56) u120 120),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z3866,Z7126,(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z4975,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5421 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z5998,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,Z4223,Z7514,Z625⟩,⟨(R Z1499 u125 125),(R (R Z5075 u84 84) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u127 Z3256 127),(R Z6454 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z814 1),Z4439,(R Z7753 u28 28),(R u1 Z814 1)⟩,⟨Z1737,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1737,Z1737⟩,⟨Z2567,(R Z5675 u107 107),Z2567,Z2567⟩,⟨Z3458,Z6745,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,Z6799,(R u1 Z18 1)⟩,⟨Z875,(R Z4532 u102 102),Z875,Z875⟩,⟨Z1791,(R (R Z5232 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2616,(R (R Z5708 u102 102) u107 107),Z2616,Z2616⟩⟩,⟨⟨Z247,Z3735,Z6920,Z247⟩,⟨Z1079,(R (R Z4721 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1931,(R Z5345 u90 90),Z1931,Z1931⟩,⟨Z2755,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z424 65),(R Z4079 u102 102),Z7245,(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5008 u102 102),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2171,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z2171,Z2171⟩,⟨Z3018,Z6094,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z680 80),(R Z4282 u90 90),(R Z7588 u28 28),(R u80 Z680 80)⟩,⟨(R u127 Z1589 127),(R Z5109 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2393 126),(R Z5602 u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3325,(R Z6542 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z6826,Z35⟩,⟨Z935,Z4575,Z935,Z935⟩,⟨Z1825,(R Z5262 u102 102),Z1825,Z1825⟩,⟨Z2645,(R Z5728 u102 102),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z305 7),Z3778,Z6976,(R u7 Z305 7)⟩,⟨Z1112,(R Z4919 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R (R Z5368 u90 90) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2803 126),(R (R Z5832 u56 56) u120 120),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4124 u84 84),Z7335,(R u76 Z470 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5030,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2245 44),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3119,Z6351,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z725 7),(R Z4331 u91 91),Z7626,(R u7 Z725 7)⟩,⟨(R u80 Z1652 80),(R (R Z5141 u84 84) u102 102),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2449 u107 107),Z5633,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3378,Z6667,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z6856,(R u65 Z67 65)⟩,⟨Z977,(R (R (R Z4612 u56 56) u107 107) u120 120),Z977,Z977⟩,⟨Z1848,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1848,Z1848⟩,⟨Z2665,(R Z5755 u107 107),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z3830,Z7082,(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z4947 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z5391 u90 90),Z2041,Z2041⟩,⟨(R u127 Z2869 127),(R (R Z5863 u56 56) u120 120),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4168 u84 84),(R Z7491 u28 28),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1474,(R Z5060 u84 84),Z1474,Z1474⟩,⟨Z2313,(R Z5523 u107 107),Z2313,Z2313⟩,⟨(R u126 Z3205 126),Z6406,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z4360 u56 56) u91 91) u120 120),Z7716,(R u80 (R u76 Z795 76) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5161 u84 84) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3427,Z6726,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3672,Z6890,(R Z163 u12 12)⟩,⟨Z1051,(R (R Z4663 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1876,(R (R Z5317 u90 90) u91 91),Z1876,Z1876⟩,⟨Z2700,(R (R Z5776 u56 56) u120 120),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z364 71),Z3875,Z7158,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z4982 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),(R (R Z5432 u91 91) u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2952 121),Z6018,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z635,(R (R Z4243 u56 56) u120 120),Z7519,Z635⟩,⟨(R u126 Z1541 126),(R (R Z5081 u84 84) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2348,Z5566,Z2348,Z2348⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6486,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4460 u56 56) u120 120),(R Z7766 u28 28),(R u1 Z823 1)⟩,⟨Z1752,(R Z5188 u84 84),Z1752,Z1752⟩,⟨Z2582,Z5680,Z2582,Z2582⟩,⟨Z3495,Z6751,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z6804,(R u65 Z22 65)⟩,⟨Z884,(R (R (R Z4544 u56 56) u102 102) u120 120),Z884,Z884⟩,⟨(R Z1813 u107 107),Z5243,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2621,(R Z5713 u102 102),Z2621,Z2621⟩⟩,⟨⟨Z269,Z3741,Z6926,Z269⟩,⟨Z1088,(R Z4904 u84 84),Z1088,Z1088⟩,⟨Z1940,(R Z5353 u90 90),Z1940,Z1940⟩,⟨(R Z2766 u125 125),(R (R (R Z5811 u56 56) u107 107) u120 120),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4087 u107 107),(R Z7255 u28 28),(R u65 Z431 65)⟩,⟨Z1235,Z5013,Z1235,Z1235⟩,⟨(R Z2186 u108 108),(R Z5467 u91 91),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3032 57),(R Z6130 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4290 u90 90),(R Z7592 u28 28),(R u80 Z689 80)⟩,⟨Z1606,(R Z5117 u84 84),Z1606,Z1606⟩,⟨Z2405,Z5610,Z2405,Z2405⟩,⟨Z3333,(R Z6551 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,Z6832,(R u1 Z39 1)⟩,⟨Z942,(R (R Z4580 u56 56) u120 120),Z942,Z942⟩,⟨(R u44 Z1829 44),Z5269,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2651,(R Z5733 u102 102),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),Z3786,Z6989,(R u7 Z315 7)⟩,⟨Z1116,Z4931,Z1116,Z1116⟩,⟨(R u7 Z1997 7),(R (R Z5373 u90 90) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z5839,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4131 u84 84) u91 91),Z7342,(R u76 Z481 76)⟩,⟨(R Z1363 u28 28),Z5038,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2253 44),(R Z5490 u91 91),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4336 u91 91) u107 107),(R Z7646 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5148 u84 84) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2484 80),Z5638,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3385,Z6702,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z6862,(R u65 Z71 65)⟩,⟨Z986,Z4624,Z986,Z986⟩,⟨Z1856,Z5292,Z1856,Z1856⟩,⟨Z2670,(R Z5759 u107 107),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z332 71),Z3841,(R Z7097 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z4955 u91 91) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R Z5398 u90 90),Z2061,Z2061⟩,⟨(R u57 Z2938 57),(R Z5915 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7499,(R u76 Z586 76)⟩,⟨Z1484,(R (R Z5064 u84 84) u107 107),Z1484,Z1484⟩,⟨Z2320,(R Z5534 u102 102),Z2320,Z2320⟩,⟨(R u126 Z3209 126),Z6418,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4383,(R Z7739 u28 28),(R u80 Z799 80)⟩,⟨Z1723,(R Z5168 u84 84),Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z5665,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3443,Z6732,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3690,Z6894,(R u76 Z182 76)⟩,⟨Z1058,Z4674,Z1058,Z1058⟩,⟨Z1897,(R (R Z5325 u90 90) u91 91),Z1897,Z1897⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z5786 u56 56) u120 120),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3879,(R Z7178 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1182,(R (R Z4988 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R (R Z5443 u91 91) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z6030,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z647,(R (R Z4256 u90 90) u91 91),(R Z7529 u28 28),Z647⟩,⟨Z1553,(R (R (R Z5091 u84 84) u91 91) u102 102),Z1553,Z1553⟩,⟨(R u62 Z2358 62),(R (R Z5574 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6495 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u65 Z845 65),Z4494,Z7801,(R u65 Z845 65)⟩,⟨(R Z1759 u102 102),(R (R Z5197 u90 90) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2589,Z5688,Z2589,Z2589⟩,⟨Z3503,Z6757,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37758 ok37758)
