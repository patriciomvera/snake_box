import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s42543 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 208915397509180) (lf 7231916400593078714404) (lf 90117)) (node (lf 123708011454621) (lf 94567328940076) (lf 123708011454621) (lf 123708011454621)) (node (lf 4094074925) (lf 7822194198753371848744) (lf 4094074925) (lf 4094074925)) (node (lf 53332287332425) (lf 1053959967663112264) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 92368641532038) (lf 3309861) (lf 8560262142076933308496) (lf 92368641532038)) (node (lf 2751782921) (lf 10469572636) (lf 2751782921) (lf 2751782921)) (node (lf 117111747289221) (lf 8264952087519248678956) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070879) (lf 1080990361923141732) (lf 14967070879) (lf 14967070879))) (node (node (lf 10805715085) (lf 3391829) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 12885491776) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 963869282075738164) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243941) (lf 8560027915313891016712) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 8043492070650799079562) (lf 3539325) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12148170899) (lf 6641584557038233780252) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1080966172667314234) (lf 1728595) (lf 1728595)) (node (lf 1892559) (lf 7674638245168773726220) (lf 1892559) (lf 1892559)))) (node (node (node (lf 1204359) (lf 3482023) (lf 8560081975002093977638) (lf 1204359)) (node (lf 12013854883) (lf 1053944576715079738) (lf 12013854883) (lf 12013854883)) (node (lf 12819325087) (lf 837761894499958824) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 131948912345160) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 95118293082253) (lf 3244337) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824393) (lf 116559507521576) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044291) (lf 7822284272944942678060) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961617) (lf 720657312494387220) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10403094675) (lf 3342687) (lf 10403094675) (lf 10403094675)) (node (lf 1450159) (lf 819272) (lf 1450159) (lf 1450159)) (node (lf 130305886822541) (lf 1008905279289163828) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642313) (lf 7305766411889671651336) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 88521223397525) (lf 1105992) (lf 88521223397525) (lf 88521223397525)) (node (lf 134152566751380) (lf 7527082315773431414812) (lf 134152566751380) (lf 134152566751380)) (node (lf 1744981) (lf 1080969471201968192) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 7969714097152671875092) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 8560262121186212380714) (lf 4630618117)) (node (lf 99517413499043) (lf 119856096297032) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953567408) (lf 1035920280117641256) (lf 12953567408) (lf 12953567408)) (node (lf 999919527894007962) (lf 8486511192379956658252) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 647179) (lf 3244351) (lf 647179) (lf 647179)) (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 1116987273641525292) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772442819) (lf 1103509465343000646) (lf 15772442819) (lf 15772442819))) (node (node (lf 117108525670533) (lf 3309929) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491191848) (lf 126458065109076) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14966989007) (lf 8486367067296275890234) (lf 14966989007) (lf 14966989007)) (node (lf 58830516477995) (lf 8560262102494514708488) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214846491) (lf 15436177510) (lf 2214846491) (lf 2214846491)) (node (lf 171528109326376) (lf 864776895194464284) (lf 171528109326376) (lf 171528109326376)) (node (lf 9003002018649834406036) (lf 981890278594658368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 679987) (lf 7969903249436533407766) (lf 679987) (lf 679987)))) (node (node (node (lf 319495) (lf 3277083) (lf 8560181070686570725444) (lf 319495)) (node (lf 10847144907794660253702) (lf 1080983766665396314) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15235342531) (lf 1008898682219397160) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 9150639019429028773972) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433759) (lf 3293511) (lf 1433759) (lf 1433759)) (node (lf 33538393350187) (lf 126455917625396) (lf 33538393350187) (lf 33538393350187)) (node (lf 99739700883462732043010058) (lf 837768493448773684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 65427854647335) (lf 5682263782215928414216) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 963857191810515078) (lf 3506547) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607913) (lf 15033204832) (lf 132504104607913) (lf 132504104607913)) (node (lf 101553901283135817486237712) (lf 918836585276473402) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177933) (lf 6051225687487578062860) (lf 16175177933) (lf 16175177933))) (node (node (lf 14966579355) (lf 918826692289069096) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276715) (lf 1035913683047874588) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441649815) (lf 1035940071326974024) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7969849211738563002400) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 155659) (lf 16376496348) (lf 8191147092427720228900) (lf 155659)) (node (lf 1008911880453079196) (lf 837768496066019380) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11732417495893935505438) (lf 8855211866882985787432) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12691900407449987498056) (lf 119853479051336) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 352267) (lf 3260711) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 123155772080156) (lf 26940786647049) (lf 26940786647049)) (node (lf 116561454579844) (lf 7084387488397454164012) (lf 116561454579844) (lf 116561454579844)) (node (lf 1843297) (lf 1117024657037197412) (lf 1843297) (lf 1843297))) (node (node (lf 11879456905) (lf 3539285) (lf 11879456905) (lf 11879456905)) (node (lf 1062944631225090188) (lf 119859653066816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1495239061920104516) (lf 1035926877187407924) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66528037642343) (lf 7674593206973476683784) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1286173) (lf 11275395112) (lf 1286173) (lf 1286173)) (node (lf 12550824099) (lf 6641602571436743295004) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 9150620990736868098106) (lf 6107586627) (lf 6107586627)) (node (lf 62129454063665) (lf 7674737324360576057356) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335435) (lf 3211529) (lf 7969885243834116915238) (lf 1335435)) (node (lf 8338730055520019054755) (lf 105562444988480) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564847) (lf 9150422822457658785832) (lf 1564847) (lf 1564847)) (node (lf 12765696389844702937114) (lf 1117019159478976584) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 112711552835717) (lf 3391797) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104984289445) (lf 11275108392) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035945575395639430) (lf 8633941012189639344172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 972865488697360416) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 16643981384) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 1035926877187637300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807456308923179341512744) (lf 7674728314962298044424) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 121506572230805) (lf 14228185172) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819259543) (lf 810733701544968220) (lf 12819259543) (lf 12819259543)) (node (lf 12544308436063486623764) (lf 8486421113790339317824) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974965) (lf 7453367392674450538516) (lf 974965) (lf 974965)))) (node (node (node (lf 10000343173) (lf 3522835) (lf 7674737344151785357360) (lf 10000343173)) (node (lf 99517413499013) (lf 128652189450312) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 7822338313941447966760) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 9150621000632472748108) (lf 14832853149) (lf 14832853149))) (node (node (lf 647215) (lf 3408193) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 128654404042796) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333745221) (lf 9150539918246993887276) (lf 57730333745221) (lf 57730333745221)) (node (lf 55531981545509) (lf 1103509466550960216) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 954848892909928580) (lf 3457387) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97318524526761) (lf 119861129461846) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695947) (lf 918836583665827898) (lf 1695947) (lf 1695947)) (node (lf 13355992207350703931434) (lf 6051198665889813790732) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (node (lf 1405189058732654632) (lf 8043645193033766928412) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1761367) (lf 9150593972437638709312) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 6272613645666841002010) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1368199) (lf 3391773) (lf 8560226106682844512324) (lf 1368199)) (node (lf 15503532199) (lf 1117015862219309152) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 1116985074618499112) (lf 1613893) (lf 1613893)) (node (lf 123710025195735) (lf 1035945568885309526) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (node (lf 33538393350181) (lf 105565599039546) (lf 33538393350181) (lf 33538393350181)) (node (lf 120410416455883) (lf 864790089333997620) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257891) (lf 7674512142180183867400) (lf 15638257891) (lf 15638257891))) (node (node (lf 50031738724379) (lf 3424633) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497320616) (lf 136354475212896) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 132505178595533) (lf 8043735281518988918842) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175161575) (lf 7969687071156861091852) (lf 16175161575) (lf 16175161575))) (node (node (lf 1318945) (lf 1035920282600914984) (lf 1318945) (lf 1318945)) (node (lf 104466155454634) (lf 8486421093999130017820) (lf 104466155454634) (lf 104466155454634)) (node (lf 122609976533143) (lf 963886874261880904) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440295513) (lf 8191237162221244547104) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 7969876235535350530084) (lf 548883)) (node (lf 2617548835) (lf 954862086109429812) (lf 2617548835) (lf 2617548835)) (node (lf 1432179320012783646) (lf 810740296735686696) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 136904298930389) (lf 1117012562409111624) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 1400971) (lf 3195179) (lf 1400971) (lf 1400971)) (node (lf 57727112224777) (lf 131951865233436) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630687899719) (lf 8264979109117012951084) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 134704670924888) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 14027202705) (lf 3359067) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 128655746220096) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323595) (lf 8855355988668131672116) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500754985) (lf 7453250292487068925960) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 15944730714125) (lf 12080701492) (lf 15944730714125) (lf 15944730714125)) (node (lf 3557187621) (lf 8264916049926136627228) (lf 3557187621) (lf 3557187621)) (node (lf 14295916739) (lf 918839882200711232) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792259289136) (lf 6272586620770541846548) (lf 1657386792259289136) (lf 1657386792259289136)))) (node (node (node (lf 1597603) (lf 3326217) (lf 8560081977201117233194) (lf 1597603)) (node (lf 55528357437477) (lf 1053947875249963072) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592289) (lf 8486367057400671240232) (lf 4362592289) (lf 4362592289)) (node (lf 122610245066955) (lf 954875277900152908) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7527046280383705464964) (lf 3211577) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044931881915957412) (lf 136350717116456) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 48933166964805) (lf 954857684640268332) (lf 48933166964805) (lf 48933166964805)) (node (lf 1013430876934635680) (lf 1103500667370799146) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 13691027532) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465227) (lf 9150620987438333214772) (lf 5436465227) (lf 5436465227)) (node (lf 136905372803241) (lf 7674737322161552801800) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 121506840682637) (lf 14630871130) (lf 121506840682637) (lf 121506840682637)) (node (lf 12752142486) (lf 837755297430192156) (lf 12752142486) (lf 12752142486)) (node (lf 119311307530437) (lf 954868680830386240) (lf 119311307530437) (lf 119311307530437)) (node (lf 974947) (lf 7674755343157132083220) (lf 974947) (lf 974947)))) (node (node (node (lf 11074117765) (lf 3211543) (lf 7305793463174249873470) (lf 11074117765)) (node (lf 810740302977712260) (lf 963886877818667092) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5570617411) (lf 8043735271623384268840) (lf 5570617411) (lf 5570617411)) (node (lf 14832804045) (lf 8634040113371674230868) (lf 14832804045) (lf 14832804045))) (node (node (lf 1302673) (lf 3178821) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 105565196386356) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852041) (lf 1116987273641754668) (lf 48933703852041) (lf 48933703852041)) (node (lf 107598678058756990325784612) (lf 5682227753418909384712) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 128657222615126) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 1008908577555415098) (lf 1712209) (lf 1712209)) (node (lf 15772442827) (lf 7010429357724455305228) (lf 15772442827) (lf 15772442827))) (node (node (lf 6375596055) (lf 864776899690758172) (lf 6375596055) (lf 6375596055)) (node (lf 33539064422427) (lf 8855301932278463594524) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232641470535) (lf 9150620994035402981440) (lf 52232641470535) (lf 52232641470535)) (node (lf 134155586912434) (lf 6272631660065350516762) (lf 134155586912434) (lf 134155586912434)))) (node (node (node (lf 9740205138888510980100) (lf 3178785) (lf 7969903275824812474438) (lf 9740205138888510980100)) (node (lf 1384489) (lf 1117019160754192486) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 9150666016837537234984) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162959) (lf 9150666042126304673878) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 5435957261) (lf 3457357) (lf 5435957261) (lf 5435957261)) (node (lf 11068316684945203691532) (lf 117660227125306) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 129207314784459) (lf 8043645206227906461748) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257831) (lf 7305631303900850290696) (lf 15638257831) (lf 15638257831))) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827363070096) (lf 16643981412) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178579089) (lf 8265123232001670463546) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974503) (lf 7305631306099873546252) (lf 1974503) (lf 1974503))) (node (node (lf 10625756950164884652048) (lf 837764098019508268) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 855786745484361882) (lf 9150620974244193681436) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999917328870719638) (lf 1035944469373550664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905574121688) (lf 8560226086891635212320) (lf 136905574121688) (lf 136905574121688))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 8191327236412815376420) (lf 1138821)) (node (lf 11476967587) (lf 98965375451188) (lf 11476967587) (lf 11476967587)) (node (lf 12953575583) (lf 8043591156435308150824) (lf 12953575583) (lf 12953575583)) (node (lf 136354006221012) (lf 1080987063388209224) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 80999653353768227677749252) (lf 3457325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766601) (lf 102265856147496) (lf 7046766601) (lf 7046766601)) (node (lf 98531217785703672605851654) (lf 8855274919476792344620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212121) (lf 720652914045222924) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1812111379) (lf 3490139) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 14227767368) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301381) (lf 9150539922645040398388) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454227497) (lf 7674638242969750470664) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10478020867438799962132) (lf 12885426183) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33538661720085) (lf 9150359765465805717532) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 1008911876090298432) (lf 14430134419) (lf 14430134419)) (node (lf 16175145169) (lf 6051252713483388846100) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 8560172049193664806954) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 116553870278663) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362477601) (lf 963862685005971496) (lf 4362477601) (lf 4362477601)) (node (lf 999920078253867210) (lf 8043744298613848326220) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (node (lf 1044931881915941000) (lf 11543314476) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874311) (lf 94564711465004) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181492323) (lf 1103500669115629636) (lf 7181492323) (lf 7181492323))) (node (node (lf 99516339626131) (lf 3359079) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 117661971955796) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 7822284280641524072506) (lf 6375989323) (lf 6375989323)) (node (lf 136355080093864) (lf 7674755336560062316552) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 990879889489084556) (lf 15033524320) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362510377) (lf 837755299309240348) (lf 4362510377) (lf 4362510377)) (node (lf 121510599237781) (lf 9150539929242110165056) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007699) (lf 7969759134248457289750) (lf 1007699) (lf 1007699)))) (node (node (node (lf 13221798021) (lf 3326231) (lf 7969885257028256448574) (lf 13221798021)) (node (lf 56628003282983) (lf 1117009265149542484) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161584323) (lf 8043744278822639026216) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 1117009263874310228) (lf 1826911) (lf 1826911))) (node (node (lf 1433739) (lf 3162439) (lf 1433739) (lf 1433739)) (node (lf 8633913990596238000266) (lf 117659824472116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 837768491569725492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 57731273482311) (lf 6493884492663606050824) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1252047977422446598) (lf 3482023) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 106114751766673) (lf 14630551642) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 1080966172667084858) (lf 62127843418185) (lf 62127843418185)) (node (lf 1062978719843958954) (lf 7674512144379207122956) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12819112095) (lf 774711497837576199) (lf 12819112095) (lf 12819112095)) (node (lf 32439015923739) (lf 963856087936204828) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441748167) (lf 963882476215304264) (lf 119311441748167) (lf 119311441748167)) (node (lf 958517) (lf 8560199061995336056858) (lf 958517) (lf 958517)))) (node (node (node (lf 756683911430455428) (lf 3293473) (lf 8560262136579375169606) (lf 756683911430455428)) (node (lf 57727112241189) (lf 94568469331996) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042021381) (lf 7527082324569524437036) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321375) (lf 1117015860944076896) (lf 15101321375) (lf 15101321375))) (node (node (lf 3288604689) (lf 3244369) (lf 3288604689) (lf 3288604689)) (node (lf 130303739125925) (lf 126456320278586) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058124478226456714) (lf 8633941016587685855284) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 127008828350631) (lf 6493992579054663139336) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840787) (lf 131957099724906) (lf 3959840787) (lf 3959840787)) (node (lf 1080978823360118928) (lf 1008908577824047162) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 15772475599) (lf 8560027917512914272268) (lf 15772475599) (lf 15772475599))) (node (node (lf 123705863954589) (lf 918828891312324652) (lf 123705863954589) (lf 123705863954589)) (node (lf 4094124061) (lf 6862963506918730334248) (lf 4094124061) (lf 4094124061)) (node (lf 66526426882133) (lf 981902372551442504) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007723) (lf 8560036937906308562980) (lf 1007723) (lf 1007723)))))) (node (node (node (node (node (lf 155653) (lf 2007277) (lf 7305703376888051138596) (lf 155653)) (node (lf 123708011454609) (lf 1053936880133685292) (lf 123708011454609) (lf 123708011454609)) (node (lf 4094074909) (lf 7895981175048344272936) (lf 4094074909) (lf 4094074909)) (node (lf 66526963769429) (lf 1080981565829988424) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 92368641532036) (lf 3162407) (lf 8560289168072744091736) (lf 92368641532036)) (node (lf 7046766631) (lf 116558702215196) (lf 7046766631) (lf 7046766631)) (node (lf 116561924366530) (lf 810742497637990444) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967038159) (lf 1117019159478976612) (lf 14967038159) (lf 14967038159))) (node (node (lf 11879456909) (lf 3424597) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 112163071557696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921869) (lf 981883680853655604) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 6494001586253917896712) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 8043618172539944263818) (lf 3383707) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532083) (lf 6862945485923151052828) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 1116994970223149114) (lf 5839167571) (lf 5839167571)) (node (lf 1892527) (lf 7969786150348663422988) (lf 1892527) (lf 1892527)))) (node (node (node (lf 1335431) (lf 3514795) (lf 7305793449980110340134) (lf 1335431)) (node (lf 15235080355) (lf 1080966174479351866) (lf 15235080355) (lf 15235080355)) (node (lf 1564859) (lf 7822257249148155150376) (lf 1564859) (lf 1564859)) (node (lf 50033349713947) (lf 136347495727176) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 112710479126669) (lf 3260721) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289447) (lf 117659019165736) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023109831) (lf 8265006130714777223212) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961569) (lf 1103509462390210586) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 15435874376) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132676) (lf 8486511179185817124916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642281) (lf 7674701293364533772296) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 88521223397517) (lf 1138760) (lf 88521223397517) (lf 88521223397517)) (node (lf 1098977826827436180) (lf 7822230220953321111580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972369477) (lf 1116998268757803072) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057660081) (lf 6272631656766815633428) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483200005) (lf 3260687) (lf 7969849220534656024624) (lf 2483200005)) (node (lf 99517413531813) (lf 123154631229512) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953567392) (lf 1053934678895558696) (lf 12953567392) (lf 12953567392)) (node (lf 15101305051) (lf 9150593979034708475980) (lf 15101305051) (lf 15101305051))) (node (node (lf 385031) (lf 3277119) (lf 385031) (lf 385031)) (node (lf 90068884478223274941366282) (lf 123156845821996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 9150503889449974857772) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772442787) (lf 1103509465611436106) (lf 15772442787) (lf 15772442787))) (node (node (lf 117110136348821) (lf 3359083) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494582086001678942224) (lf 128657088397396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712335) (lf 8633941019886220738618) (lf 1712335) (lf 1712335)) (node (lf 1630370142498865226) (lf 5534689831825006821388) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 2214846487) (lf 15704612970) (lf 2214846487) (lf 2214846487)) (node (lf 1405189058732654632) (lf 7527136358968959959068) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 9002984002601856041108) (lf 8634058116775067467840) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 111830139851395718072385586) (lf 8560226081394077073430) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 581639) (lf 3293467) (lf 7674755369545411149892) (lf 581639)) (node (lf 10847144907794593103878) (lf 1117012563684425818) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 8486511172588747358248) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393756454942) (lf 9150666041026793046100) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 128654940913716) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 8486340042399976734772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13208400238713586335814) (lf 5903624711100845686792) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (node (lf 132503030800529) (lf 126458870415456) (lf 132503030800529) (lf 132503030800529)) (node (lf 101553901350691461298487312) (lf 8486421110491804434490) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175177901) (lf 6272586616372495335436) (lf 16175177901) (lf 16175177901))) (node (node (lf 12819095703) (lf 954855489308098600) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 1053928081825792028) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631495) (lf 1053954470104891464) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 7305793446681575456800) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 286731) (lf 1827007) (lf 8560081973902582349860) (lf 286731)) (node (lf 1008911880453079184) (lf 98960878764039) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1432179870104240174) (lf 9150359772062875484200) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 123709622509781) (lf 1035947767908483144) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 614411) (lf 3309863) (lf 614411) (lf 614411)) (node (lf 57727649128485) (lf 10469802012) (lf 57727649128485) (lf 57727649128485)) (node (lf 116561924366468) (lf 837764093523214380) (lf 116561924366468) (lf 116561924366468)) (node (lf 53332690018385) (lf 9150639029324633423974) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 14026940553) (lf 3490135) (lf 14026940553) (lf 14026940553)) (node (lf 1062946280693858444) (lf 123158187999296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1495239061920104460) (lf 1080962874132201524) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454243913) (lf 7969741112153366380552) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 18143888236565) (lf 11274616843) (lf 18143888236565) (lf 18143888236565)) (node (lf 12550824083) (lf 6862963500321660567580) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 8855491099955487916090) (lf 6107586579) (lf 6107586579)) (node (lf 202317723664464) (lf 8560226075896518934540) (lf 202317723664464) (lf 202317723664464)))) (node (node (node (lf 1597579) (lf 3227913) (lf 7969903258232626429990) (lf 1597579)) (node (lf 1351717) (lf 918839886428602432) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 864783492264230952) (lf 1564831) (lf 1564831)) (node (lf 12765696388194831515674) (lf 1080992560946430024) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 112711552966797) (lf 3424565) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104447385737) (lf 126455112319016) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575865442438) (lf 8855301941074556616748) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1013431976714764448) (lf 792723702625468452) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 1433767) (lf 116561923440716) (lf 1433767) (lf 1433767)) (node (lf 8707854107422429315212) (lf 1116991671688265780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803303) (lf 7969876220142187741192) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 121506572230797) (lf 14228217940) (lf 121506572230797) (lf 121506572230797)) (node (lf 12013854871) (lf 8633886960198017777692) (lf 12013854871) (lf 12013854871)) (node (lf 102762974708232082422267924) (lf 9150503900445091135552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958563) (lf 7674728321559367811092) (lf 958563) (lf 958563)))) (node (node (node (lf 11074084997) (lf 3195157) (lf 7969885249331675054128) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 131950724382792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 918826689671823400) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 9150666036628746534988) (lf 15101305045) (lf 15101305045))) (node (node (lf 81605370723245044590002182) (lf 3473729) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 131952938975276) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166948361) (lf 1008900881242652716) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139018789) (lf 1044953869060997208) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 954862087519248530) (lf 3506539) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751783085) (lf 123159664394326) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 954865381221662778) (lf 14966972615) (lf 14966972615)) (node (lf 15906726115) (lf 6124985642184786214924) (lf 15906726115) (lf 15906726115))) (node (node (lf 4228112411) (lf 16644137080) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 8265006121918684200988) (lf 1531963) (lf 1531963)) (node (lf 52232775721031) (lf 1035933474257403968) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 7231844337501482516506) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1630343) (lf 3440925) (lf 8191327254005001420868) (lf 1630343)) (node (lf 15503515811) (lf 131950724382820) (lf 15503515811) (lf 15503515811)) (node (lf 55530505150531) (lf 8855473075661373751336) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025195727) (lf 1117010363385938006) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1140957193) (lf 3195211) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 12482838586) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206509478091) (lf 7527136372163099492404) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608643271) (lf 5903651732698609958920) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855234388183685070992) (lf 15435874404) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353743) (lf 8265096210403906191418) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974507) (lf 6051252709085342334988) (lf 1974507) (lf 1974507))) (node (node (lf 35736342749213) (lf 1053934681110429736) (lf 35736342749213) (lf 35736342749213)) (node (lf 104466155454618) (lf 954848889621086236) (lf 104466155454618) (lf 104466155454618)) (node (lf 999917878962176198) (lf 981901273039798344) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8121147497) (lf 7674737335355692335136) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 548899) (lf 3195139) (lf 7969885242734605287460) (lf 548899)) (node (lf 2885984291) (lf 963869285364187188) (lf 2885984291) (lf 2885984291)) (node (lf 12953575611) (lf 7527082322370501181480) (lf 12953575611) (lf 12953575611)) (node (lf 1117015867454570708) (lf 123152013983816) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 1663115) (lf 3244331) (lf 1663115) (lf 1663115)) (node (lf 3288670217) (lf 136349911810076) (lf 3288670217) (lf 3288670217)) (node (lf 56630687883331) (lf 837764095402262572) (lf 56630687883331) (lf 56630687883331)) (node (lf 1585320401457315920) (lf 666609718516678668) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7674638256168252833928) (lf 3391835) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 131954281152576) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 9150503893848021368884) (lf 130305886871749) (lf 130305886871749)) (node (lf 57731273269289) (lf 7674611221371986198536) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 33537051025429) (lf 12080734260) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074917) (lf 774704904525938716) (lf 4094074917) (lf 4094074917)) (node (lf 14295916691) (lf 954868679756546112) (lf 14295916691) (lf 14295916691)) (node (lf 16175177961) (lf 7231817312605183361044) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 7969849217236121141290) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 1116998270033264704) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 9150449844055423057960) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066907) (lf 8486457149184428113996) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7527046286980976582794) (lf 3227961) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8560081976655523119240) (lf 98967589650476) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259987013) (lf 963864884029227052) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859683) (lf 1103509463463952426) (lf 1859683) (lf 1859683))) (node (node (lf 46732801122323) (lf 3457381) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446959) (lf 126457528238156) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 9150666023434607001652) (lf 5436465223) (lf 5436465223)) (node (lf 136355549880550) (lf 7969885227341442498568) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 121506572181645) (lf 15033171975) (lf 121506572181645) (lf 121506572181645)) (node (lf 11946737814) (lf 7527109337371195686940) (lf 11946737814) (lf 11946737814)) (node (lf 119311307530389) (lf 8486457142587358347328) (lf 119311307530389) (lf 119311307530389)) (node (lf 974931) (lf 8560226080294565445652) (lf 974931) (lf 974931)))) (node (node (node (lf 13221601413) (lf 3227927) (lf 7674728344649111994430) (lf 13221601413)) (node (lf 810742502000967812) (lf 1008922874092453972) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6644359235) (lf 954855486690852904) (lf 6644359235) (lf 6644359235)) (node (lf 14832803997) (lf 9150566961834990714964) (lf 14832803997) (lf 14832803997))) (node (node (lf 1433745) (lf 3195205) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 12080185396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874249) (lf 9150620983040286703660) (lf 57729796874249) (lf 57729796874249)) (node (lf 13134604253569890156580) (lf 5903588682303826657288) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1252017190627065862) (lf 3408241) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106114751766697) (lf 131955757547606) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412361) (lf 102261292859450) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772442795) (lf 7231790286609372577804) (lf 15772442795) (lf 15772442795))) (node (node (lf 6375858207) (lf 85771235688476) (lf 6375858207) (lf 6375858207)) (node (lf 34638576115755) (lf 9150449837458353291292) (lf 34638576115755) (lf 34638576115755)) (node (lf 65427317907527) (lf 9150639008433912496192) (lf 65427317907527) (lf 65427317907527)) (node (lf 991349) (lf 6493992588950267789338) (lf 991349) (lf 991349)))) (node (node (node (lf 79791760605864921497911300) (lf 3211553) (lf 7969930297422576746566) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 1117021359777448042) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042054213) (lf 6862999537914772619308) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321431) (lf 1117012562409193562) (lf 15101321431) (lf 15101321431))) (node (node (lf 2214731785) (lf 3490125) (lf 2214731785) (lf 2214731785)) (node (lf 11068316686594672459788) (lf 119859250413626) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 129207314768067) (lf 8265006135112823734324) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108608413863) (lf 7674566185375712411656) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 981886980059775034) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974479) (lf 7969714092754625363980) (lf 1974479) (lf 1974479))) (node (node (lf 87046201075363972919820304) (lf 864785695783780396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362575931) (lf 9150638988642703196188) (lf 4362575931) (lf 4362575931)) (node (lf 1777753) (lf 1053958868151468104) (lf 1777753) (lf 1777753)) (node (lf 16712106216) (lf 8560262115688654241824) (lf 16712106216) (lf 16712106216))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8560262117887677497380) (lf 1204357)) (node (lf 12013838499) (lf 1080962875944468532) (lf 12013838499) (lf 12013838499)) (node (lf 1581247) (lf 8264952085320225423400) (lf 1581247) (lf 1581247)) (node (lf 136354476007638) (lf 1117015860944044104) (lf 136354476007638) (lf 136354476007638))) (node (node (lf 81000833945388945089052676) (lf 3522861) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824421) (lf 105564391079976) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217821732469624815622) (lf 9150422824656682041388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 720652914447876108) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1812127763) (lf 3162463) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 14362001480) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 963869283015376948) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738633) (lf 7969786148149640167432) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10478020867438799962124) (lf 12886007872) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 93091568025196665124454420) (lf 6862999529118679597084) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 105559827742784) (lf 14698569923) (lf 14698569923)) (node (lf 16175145137) (lf 6272613642368306118676) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 7674737340853250474026) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 116553870278667) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779502624) (lf 981877083783888936) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 999920078253867162) (lf 8486484170782192386124) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 647185) (lf 3473723) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1035922479140896812) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772475619) (lf 1103509465208782916) (lf 15772475619) (lf 15772475619))) (node (node (lf 117108525670547) (lf 3408231) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416572945) (lf 119860995244116) (lf 35737416572945) (lf 35737416572945)) (node (lf 6375989319) (lf 8043645209526441345082) (lf 6375989319) (lf 6375989319)) (node (lf 1117024664621465768) (lf 7969930263337716285448) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 990878240020267148) (lf 1106020) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8120705077) (lf 8633913981795782049820) (lf 8120705077) (lf 8120705077)) (node (lf 119311307415701) (lf 8265105220901695832128) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007667) (lf 7969876227838769135638) (lf 1007667) (lf 1007667)))) (node (node (node (lf 7231862348606289805445) (lf 3162395) (lf 7969903271426765963326) (lf 7231862348606289805445)) (node (lf 10846892702916925472774) (lf 1008923973604081750) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15235326147) (lf 8486466136592473571368) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034775) (lf 8634112170965712289876) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1695883) (lf 3211591) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 119858847760436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 7527109350565335220276) (lf 1663051) (lf 1663051)) (node (lf 65427989127239) (lf 7231754255613330292744) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10256777031044682629126) (lf 3506545) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607917) (lf 126458467762266) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 1116994970222919738) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177963) (lf 7969660049559096819724) (lf 16175177963) (lf 16175177963))) (node (node (lf 14966595743) (lf 774711504212951080) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550665770) (lf 981870486714122268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748119) (lf 981896874993221704) (lf 119311441748119) (lf 119311441748119)) (node (lf 2040053) (lf 8560226083593100328986) (lf 2040053) (lf 2040053)))) (node (node (node (lf 79174032212100) (lf 3326241) (lf 7969930299621600002122) (lf 79174032212100)) (node (lf 3288670247) (lf 98966515908636) (lf 3288670247) (lf 3288670247)) (node (lf 97926090784102505085681668) (lf 7822230229749414133804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 9150621011627589025888) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5436088337) (lf 3293521) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 128655343566906) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058123378647646346) (lf 9150449850652492824628) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959))) (node (node (lf 120409073901723) (lf 3441021) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482931) (lf 136355146301546) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966672) (lf 8855446063959214129210) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15772475567) (lf 7453250294686092181516) (lf 15772475567) (lf 15772475567))) (node (node (lf 123708011454623) (lf 954857688331354156) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362575925) (lf 7084324435803647606824) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348809) (lf 1008923970718318664) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 7453250307880231714852) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 286725) (lf 2007261) (lf 7453277329477995986980) (lf 286725)) (node (lf 864779649745649808) (lf 1116987274916986924) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4094009373) (lf 8264916056523206393896) (lf 4094009373) (lf 4094009373)) (node (lf 66526426865737) (lf 1117010363385823304) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 106507) (lf 3211559) (lf 106507) (lf 106507)) (node (lf 57727112241161) (lf 117658213859356) (lf 57727112241161) (lf 57727112241161)) (node (lf 954875284410613892) (lf 8486313016404165951532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967038111) (lf 1080992560946430052) (lf 14967038111) (lf 14967038111))) (node (node (lf 14026940557) (lf 3473749) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693907620) (lf 116561118134336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 42336231399437) (lf 1008905279020531764) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 7231871349203642138632) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 8043618171440365453450) (lf 9060286475) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466531) (lf 756690504137375772) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 8634112156672061128762) (lf 6107603027) (lf 6107603027)) (node (lf 1080992568866095278) (lf 8560081960708442816524) (lf 1080992568866095278) (lf 1080992568866095278)))) (node (node (node (lf 1597575) (lf 3383707) (lf 7674728331454972461094) (lf 1597575)) (node (lf 12013887651) (lf 1116994971498381370) (lf 12013887651) (lf 12013887651)) (node (lf 12819325103) (lf 8264979106917989695528) (lf 12819325103) (lf 12819325103)) (node (lf 12765696389844703002698) (lf 1053968763756265544) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 112711552868493) (lf 3309873) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447402121) (lf 119858042454056) (lf 128104447402121) (lf 128104447402121)) (node (lf 963883583311200390) (lf 864785693166534700) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123709890896033) (lf 891800695001890848) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14161191059) (lf 3408225) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 15704342600) (lf 12819226795) (lf 12819226795)) (node (lf 8117504253868195217548) (lf 8855446060660679245876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129453998121) (lf 7305793433487435923464) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 121506840682651) (lf 13691314252) (lf 121506840682651) (lf 121506840682651)) (node (lf 134152566636692) (lf 7896017197248293535772) (lf 134152566636692) (lf 134152566636692)) (node (lf 46734814781461) (lf 7822338327135587500096) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 6493992585651732906004) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 7305793455477668479024) (lf 4630814725)) (node (lf 95119098552453) (lf 9328951368) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624206496) (lf 1080956277062434856) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832853205) (lf 1035940071327170636) (lf 14832853205) (lf 14832853205))) (node (node (lf 385055) (lf 3309887) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 11543543852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 7896161321232462676012) (lf 57729796874309) (lf 57729796874309)) (node (lf 1053968771877191842) (lf 972891876976427088) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 117110136283269) (lf 3391851) (lf 117110136283269) (lf 117110136283269)) (node (lf 91882494649641645491159056) (lf 131955623329876) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 13893198023) (lf 8855301948771138011194) (lf 13893198023) (lf 13893198023)) (node (lf 1630370142498865194) (lf 5682263784414951669772) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 4228128799) (lf 16107233392) (lf 4228128799) (lf 4228128799)) (node (lf 171531867422760) (lf 7822284264148849655836) (lf 171531867422760) (lf 171531867422760)) (node (lf 9003002017000365523092) (lf 1008911876358930496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 8560262110191096102934) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1122439) (lf 3326235) (lf 8560199085085080240196) (lf 1122439)) (node (lf 11342766243) (lf 123154631262304) (lf 11342766243) (lf 11342766243)) (node (lf 15235375299) (lf 1035920280117870632) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393488019486) (lf 8486511197877514797142) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1695919) (lf 3408201) (lf 1695919) (lf 1695919)) (node (lf 33538124898341) (lf 131953475846196) (lf 33538124898341) (lf 33538124898341)) (node (lf 99740291233317385788735498) (lf 8633913994989921583156) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13208400238713586335782) (lf 7231790284410349322248) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 32437673631771) (lf 3252619) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607889) (lf 128657893703776) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298454544) (lf 8633995063081749282874) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906480301) (lf 7231817308207136849932) (lf 15906480301) (lf 15906480301))) (node (node (lf 14966579351) (lf 963862688562855976) (lf 14966579351) (lf 14966579351)) (node (lf 105015911211163) (lf 1080949679992668188) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631447) (lf 1080976068271767624) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 7674728328156437577760) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 548875) (lf 1818814) (lf 7305793448880598712356) (lf 548875)) (node (lf 1008911880453062800) (lf 98965375221812) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1432179870104240158) (lf 6862999535715749363752) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 136903762043093) (lf 1053962166686400584) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1155211) (lf 3326247) (lf 1155211) (lf 1155211)) (node (lf 2751766537) (lf 126454307012636) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 7527109346167288709164) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 9150666050922397696102) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11879587985) (lf 3277145) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 12885721152) (lf 1433647) (lf 1433647)) (node (lf 1495239061920055308) (lf 1116991671688036404) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129454243881) (lf 8560036922513145774088) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 18143888236557) (lf 11275427880) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482805) (lf 7084324429206577840156) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 9150639005135377612858) (lf 14430150867) (lf 14430150867)) (node (lf 202317723664432) (lf 8560262104693537964044) (lf 202317723664432) (lf 202317723664432)))) (node (node (node (lf 1335443) (lf 3260681) (lf 8560262118987189125158) (lf 1335443)) (node (lf 29140078338083) (lf 981890281211904064) (lf 29140078338083) (lf 29140078338083)) (node (lf 1581121) (lf 7822284270745919422504) (lf 1581121) (lf 1581121)) (node (lf 122610379350171) (lf 1117021358502264904) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 6346382602072256233604) (lf 3522869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128104984289417) (lf 128654135607336) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486466157489704943750) (lf 9150449846254446313516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714698912) (lf 1103500666968145956) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 12013756563) (lf 3375461) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 117661435084876) (lf 1564847) (lf 1564847)) (node (lf 8707854109071898083468) (lf 8634112153373526245428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404841) (lf 8191237149027105013768) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 88521223348365) (lf 14362402902) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819161239) (lf 9150395794262824747036) (lf 12819161239) (lf 12819161239)) (node (lf 12544308434414017740820) (lf 7896161332227578953792) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958547) (lf 7674737328758622568468) (lf 958547) (lf 958547)))) (node (node (node (lf 13221568645) (lf 3227925) (lf 8191264192615101841456) (lf 13221568645)) (node (lf 810742502202319010) (lf 136348770959432) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5033730115) (lf 8486421100596199784488) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 8265105231896812109908) (lf 15101305037) (lf 15101305037))) (node (node (lf 1187979) (lf 3522881) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 136350985551916) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259970569) (lf 9150593961442522431532) (lf 57729259970569) (lf 57729259970569)) (node (lf 13134604255219359170628) (lf 1103509466953613406) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 954862087049461892) (lf 3539307) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030849709) (lf 14362116182) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695943) (lf 963872580610621498) (lf 1695943) (lf 1695943)) (node (lf 15906726091) (lf 6272559594774731063308) (lf 15906726091) (lf 15906726091))) (node (node (lf 6375596059) (lf 774704907143184412) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399019) (lf 864776897073512476) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232775720983) (lf 1053947873035321408) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 7305631313796454940698) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1122313) (lf 3490077) (lf 8560262135479863541828) (lf 1122313)) (node (lf 15503581351) (lf 136348770959460) (lf 15503581351) (lf 15503581351)) (node (lf 55531042021443) (lf 9150620980841263448104) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321435) (lf 8634112172065223917654) (lf 15101321435) (lf 15101321435))) (node (node (lf 2214731789) (lf 3342667) (lf 2214731789) (lf 2214731789)) (node (lf 11068316686594672508964) (lf 112162668904506) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 120410282221763) (lf 7822284277342989189172) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608643239) (lf 6272586614173472079880) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 85231410240267290920763402) (lf 3473785) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8855301943827497320592) (lf 15704342628) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353741) (lf 8634031091878768312378) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175161551) (lf 6272613637970259607564) (lf 16175161551) (lf 16175161551))) (node (node (lf 53330676293661) (lf 1080956278874701864) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466155389082) (lf 8634085118581622439964) (lf 104466155389082) (lf 104466155389082)) (node (lf 999917878962176150) (lf 1008922871206674504) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8121032793) (lf 7969885240535582031904) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 7969930278730879074340) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 981883684142137396) (lf 2886000675) (lf 2886000675)) (node (lf 12953575611) (lf 7822230227550390878248) (lf 12953575611) (lf 12953575611)) (node (lf 123159866687700) (lf 1035951066443415624) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 1155085) (lf 3309867) (lf 1155085) (lf 1155085)) (node (lf 7046832169) (lf 94569274638376) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 8486340038001930223660) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401457315872) (lf 1103463281961631756) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 8265096207105371308084) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 7231916385199915925512) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 18143888187405) (lf 12483354682) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074901) (lf 8633850931400998748188) (lf 4094074901) (lf 4094074901)) (node (lf 14698602707) (lf 963875879145504832) (lf 14698602707) (lf 14698602707)) (node (lf 16175177937) (lf 7305604288900155785236) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1089541) (lf 3195149) (lf 7674728333653995716650) (lf 1089541)) (node (lf 29140078338053) (lf 112155286896647) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575921) (lf 918826688061177896) (lf 4362575921) (lf 4362575921)) (node (lf 122610245001371) (lf 8634031101774372962380) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7527046286980775231620) (lf 3277113) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044928033423917192) (lf 102266124582956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 40136939708425) (lf 981879282807144492) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913040483) (lf 1103509464806129726) (lf 6913040483) (lf 6913040483))) (node (node (lf 46732801187861) (lf 3506533) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 131955086458956) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 864793387868880954) (lf 6376005711) (lf 6376005711)) (node (lf 1117024664621465768) (lf 8191246156226359771144) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 720662262378037388) (lf 15033491552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12752044182) (lf 7822257242551085383708) (lf 12752044182) (lf 12752044182)) (node (lf 121510330785941) (lf 8634031095177303195712) (lf 121510330785941) (lf 121510330785941)) (node (lf 974899) (lf 8560262109091584475156) (lf 974899) (lf 974899)))) (node (node (node (lf 11074183301) (lf 3277079) (lf 8560172060188781084734) (lf 11074183301)) (node (lf 810742502202318980) (lf 116557561495636) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13356277955) (lf 8634031081983163662376) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 8486511196778003169364) (lf 14832738461) (lf 14832738461))) (node (node (lf 1695889) (lf 3227973) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 112162266251316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 9150666019036560490540) (lf 57730333745161) (lf 57730333745161)) (node (lf 13134604255219358924836) (lf 6051162634893771505672) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 10256777031044682629126) (lf 3441009) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97318390276241) (lf 136353804124246) (lf 97318390276241) (lf 97318390276241)) (node (lf 62128917192783) (lf 1035930175722291258) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 7305577262904345001996) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805829787) (lf 85771235917852) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115739) (lf 918820090991411228) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641372183) (lf 9150666030031676768320) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 8560172040397571784730) (lf 958565) (lf 958565)))) (node (node (node (lf 9740205152082650513412) (lf 3244321) (lf 8191291226307494019142) (lf 9740205152082650513412)) (node (lf 2751782949) (lf 1117024658312331376) (lf 2751782949) (lf 2751782949)) (node (lf 55531042086981) (lf 7084360466799689891884) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162911) (lf 9150621008329054142554) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 3288473609) (lf 3178833) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 123157785346106) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 864790091213045812) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504007367) (lf 6125057697579801018376) (lf 15504007367) (lf 15504007367))) (node (node (lf 102814874558611) (lf 3375485) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898670284) (lf 8634058113476532584506) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974447) (lf 7453223273088327909388) (lf 1974447) (lf 1974447))) (node (node (lf 10625756967207516225552) (lf 94562832187399) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4094124085) (lf 9150666010240467468316) (lf 4094124085) (lf 4094124085)) (node (lf 53332287348821) (lf 1080980466318344264) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712106200) (lf 6494001601647080685604) (lf 16712106200) (lf 16712106200))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 7969759143044550311974) (lf 1335429)) (node (lf 15235063971) (lf 864793392365174842) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 8486313014205142695976) (lf 12953575599) (lf 12953575599)) (node (lf 136354476007636) (lf 126450683117640) (lf 136354476007636) (lf 136354476007636))) (node (node (lf 81000834017446539126980612) (lf 3178801) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 11274879016) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768226848774) (lf 864785691287486508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 738667312957390860) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 82814444134824463330082835) (lf 3277151) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 14630469704) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 8486466143189543338036) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500738601) (lf 8560081958509419560968) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10478020865789331144716) (lf 12885426187) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 99517816152213) (lf 7084360458003596869660) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 1035933474257174592) (lf 14698569875) (lf 14698569875)) (node (lf 16174948529) (lf 7231844334202947633172) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1409392645) (lf 3162383) (lf 7969885246033140170794) (lf 1409392645)) (node (lf 95119098552483) (lf 116557561364552) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691323553) (lf 1008898681950765096) (lf 106115691323553) (lf 106115691323553)) (node (lf 999920078253801626) (lf 8855419052257054507084) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 253963) (lf 3522875) (lf 253963) (lf 253963)) (node (lf 58827831877675) (lf 116559775957036) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745223) (lf 1053936877918814252) (lf 57730333745223) (lf 57730333745223)) (node (lf 15504007363) (lf 1044942873944719428) (lf 15504007363) (lf 15504007363))) (node (node (lf 117110136283283) (lf 3424615) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446953) (lf 123159530176596) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448523) (lf 8265006138411358617658) (lf 14027448523) (lf 14027448523)) (node (lf 136355549880488) (lf 8191291192222633558024) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 990879889489035404) (lf 1138788) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8120606761) (lf 8855274910680699322396) (lf 8120606761) (lf 8120606761)) (node (lf 121510330671253) (lf 8486466149786613104704) (lf 121510330671253) (lf 121510330671253)) (node (lf 811091) (lf 8560172038198548529174) (lf 811091) (lf 811091)))) (node (node (node (lf 73735) (lf 3195163) (lf 7674737355146901635140) (lf 73735)) (node (lf 88859811084653856798556166) (lf 1080981567642140758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 9150548923247225389096) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034719) (lf 8855473099850629562452) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 7822257255745224917044) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731273252903) (lf 7453115184498247565320) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14429642899) (lf 3359091) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833297) (lf 131956025983066) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 7822338323837052616762) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726093) (lf 8191020978444014092300) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671579287) (lf 810740301231980584) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550665754) (lf 1008892084880998428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110881991) (lf 1008918473160097864) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007253) (lf 8560262112390119358490) (lf 2007253) (lf 2007253)))) (node (node (node (lf 756683911430455428) (lf 3195173) (lf 8560226109981379395658) (lf 756683911430455428)) (node (lf 26940786663433) (lf 102265050841116) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 7896017206044386557996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070935) (lf 9150666047623862812768) (lf 14967070935) (lf 14967070935))) (node (node (lf 5436219409) (lf 3342673) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577765) (lf 131953878499386) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058124478159274122) (lf 918833285130944564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1044962122311188646) (lf 7305649318299359805448) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 120409073868947) (lf 3473789) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550840499) (lf 136355548954736) (lf 12550840499) (lf 12550840499)) (node (lf 1080987069898670224) (lf 1035930175722520634) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1925327) (lf 7969759128750899150860) (lf 1925327) (lf 1925327))) (node (node (lf 106113677893777) (lf 963864887586111532) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362575917) (lf 774711499716657192) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769431) (lf 117654455763016) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 7969759141945038684196) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 548869) (lf 1941725) (lf 7969786163542802956324) (lf 548869)) (node (lf 1008894837821505680) (lf 837768495797583924) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1564735) (lf 8486276985408123666472) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 1008926169741606984) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 221195) (lf 3227943) (lf 221195) (lf 221195)) (node (lf 3288670245) (lf 119857237147676) (lf 3288670245) (lf 3288670245)) (node (lf 112163408068740) (lf 9150395803058917769260) (lf 112163408068740) (lf 112163408068740)) (node (lf 8265145767599913156766) (lf 1117021358502264932) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10805715081) (lf 3490133) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907596) (lf 117660629778496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388872717) (lf 98962757976116) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498665) (lf 7305658325498614562824) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 8043618172539877081226) (lf 10470121500) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466515) (lf 756690506016423964) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 8855473085556978401338) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 7674728317161321299980) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1204363) (lf 3178761) (lf 7674737338654227218470) (lf 1204363)) (node (lf 15235113123) (lf 105557948629003) (lf 15235113123) (lf 15235113123)) (node (lf 12819325087) (lf 8633913988392851816488) (lf 12819325087) (lf 12819325087)) (node (lf 12765696389844703002650) (lf 1080990361923141704) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 95118293049477) (lf 3326257) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318121808009) (lf 123156577386536) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035941177349128326) (lf 8486367059599694495788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709622460577) (lf 891800695404544032) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (node (lf 1433771) (lf 16107044936) (lf 1433771) (lf 1433771)) (node (lf 8707800064226900869260) (lf 9150593965840568942644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500509225) (lf 7453367386077380771848) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 86322065875085) (lf 13691347020) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819259559) (lf 8264952078723155656732) (lf 12819259559) (lf 12819259559)) (node (lf 12544308436063486623812) (lf 918839883811356736) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1085497268139327664) (lf 7305793440084505690132) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 7674728336952530599984) (lf 9463472261)) (node (lf 99517145063557) (lf 126452897726536) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953452704) (lf 1116985074618269736) (lf 12953452704) (lf 12953452704)) (node (lf 14832853197) (lf 1117004865827799116) (lf 14832853197) (lf 14832853197))) (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 126455380754476) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120437257) (lf 954857685714108460) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139264581) (lf 1044949471014486096) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 810733704834072708) (lf 3441003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 91882494649641645356941328) (lf 136353669906516) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14966972619) (lf 9150449853951027707962) (lf 14966972619) (lf 14966972619)) (node (lf 1630370142498668586) (lf 5903624713299868942348) (lf 1630370142498668586) (lf 1630370142498668586))) (node (node (lf 6375612447) (lf 16107266160) (lf 6375612447) (lf 6375612447)) (node (lf 171531867521064) (lf 7896071240443822080028) (lf 171531867521064) (lf 171531867521064)) (node (lf 9003002018649834291348) (lf 8634085138372831739968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007251) (lf 6051252716781923729434) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1237127) (lf 3375389) (lf 7969930296323065118788) (lf 1237127)) (node (lf 11745435815) (lf 1080987065200279648) (lf 11745435815) (lf 11745435815)) (node (lf 8338874188302428700867) (lf 1080956277062664232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913148743045081579550) (lf 9150593984532266614870) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7600842271574581133446) (lf 3490121) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 136351522422836) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 8855274923874838855732) (lf 113813212455107) (lf 113813212455107)) (node (lf 108203214755541699262988326) (lf 7305577260705321746440) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 32437539397651) (lf 3408249) (lf 32437539397651) (lf 32437539397651)) (node (lf 7084346957107568115856) (lf 131956428636256) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 123709085573325) (lf 8855355991966666555450) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080994218401956012) (lf 7305604284502109274124) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14966841503) (lf 92368305684520) (lf 14966841503) (lf 14966841503)) (node (lf 102816351084699) (lf 1116978477548503068) (lf 102816351084699) (lf 102816351084699)) (node (lf 118211661586583) (lf 1117004865827602504) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7969876233336327274528) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 286739) (lf 3162371) (lf 7674728330355460833316) (lf 286739)) (node (lf 1335331) (lf 918833289358835764) (lf 1335331) (lf 1335331)) (node (lf 1432179870104141854) (lf 7084360464600666636328) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 136904298930391) (lf 1080983764853276744) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1269899) (lf 3162411) (lf 1269899) (lf 1269899)) (node (lf 7046766629) (lf 128653330300956) (lf 7046766629) (lf 7046766629)) (node (lf 56630151028807) (lf 7822257251347178405932) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332689952801) (lf 9150666053121420951658) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14027071633) (lf 3342681) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 126456722931776) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 8265060178308352278580) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500755017) (lf 6494019600652427411464) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 33537319477275) (lf 11543863340) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094074931) (lf 774704902646890524) (lf 4094074931) (lf 4094074931)) (node (lf 14698586323) (lf 9150666026733141884986) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792259289136) (lf 6051225691885624573972) (lf 1657386792259289136) (lf 1657386792259289136)))) (node (node (node (lf 1597587) (lf 3293449) (lf 7969786166841337839658) (lf 1597587)) (node (lf 29140078370853) (lf 105562445217856) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592305) (lf 864783494143279144) (lf 4362592305) (lf 4362592305)) (node (lf 121510733373595) (lf 1117024657037197384) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 7526974222789667537028) (lf 3178809) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792726454291169416) (lf 131952670539816) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535120453701) (lf 918828887084433452) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976446263456) (lf 1044925281758674980) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 14161240211) (lf 3391845) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 123158993305676) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 8855473082258443518004) (lf 1695823) (lf 1695823)) (node (lf 136904835915945) (lf 8560172030501967134728) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 121506840682645) (lf 14362435670) (lf 121506840682645) (lf 121506840682645)) (node (lf 12752142502) (lf 7084387479601361141788) (lf 12752142502) (lf 12752142502)) (node (lf 12544308436063486509076) (lf 8265096213702441074752) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007735) (lf 7969885233938512265236) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000375941) (lf 3162391) (lf 8560262124484747264048) (lf 10000375941)) (node (lf 774711505958748292) (lf 1117004867103031372) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5033746499) (lf 9150503887250951602216) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 8486466160781729382484) (lf 15101304989) (lf 15101304989))) (node (node (lf 1187975) (lf 3547567) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 102266661453876) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333810761) (lf 1035922479141126188) (lf 57730333810761) (lf 57730333810761)) (node (lf 13134604255219359170596) (lf 5460866824533992112136) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 954862087519248516) (lf 3285391) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106114751783081) (lf 126458199326806) (lf 106114751783081) (lf 106114751783081)) (node (lf 1827023) (lf 981886979388538938) (lf 1827023) (lf 1827023)) (node (lf 15906726059) (lf 6493920523659648335884) (lf 15906726059) (lf 15906726059))) (node (node (lf 4228112407) (lf 810733704162213916) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399003) (lf 8633941003393546321948) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106488855) (lf 1116998268758032448) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 7969714100451206758426) (lf 1728691) (lf 1728691)))) (node (node (node (lf 9740061023700435124228) (lf 3522845) (lf 8560289157077627813956) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 1080990363735162982) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 9150638995239772962856) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195679) (lf 9150621006130030886998) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 3288473613) (lf 3391821) (lf 3288473613) (lf 3288473613)) (node (lf 11068316686594672508940) (lf 116560715481146) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 129206375243971) (lf 7896071253637961613364) (lf 129206375243971) (lf 129206375243971)) (node (lf 15638257863) (lf 7231844327605877866504) (lf 15638257863) (lf 15638257863))) (node (node (lf 85232590957989897410068490) (lf 3506553) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8855301943827497287824) (lf 16107044964) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123709085556881) (lf 8855392020763685584954) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175161519) (lf 7231844329804901122060) (lf 16175161519) (lf 16175161519))) (node (node (lf 10625612834976808796176) (lf 810742500255236140) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 102816283967642) (lf 1116978477548732444) (lf 102816283967642) (lf 102816283967642)) (node (lf 972895731106496662) (lf 116554944118856) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543863466164312) (lf 7969930276531855818784) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 8560226089090658467876) (lf 1106053)) (node (lf 11208532131) (lf 98965107015732) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 7896017203845363302440) (lf 12953575599) (lf 12953575599)) (node (lf 1117015867454570708) (lf 1053965465221333064) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 42334217805837) (lf 3375405) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128457) (lf 98967321215016) (lf 57727649128457) (lf 57727649128457)) (node (lf 98530627489893313900199942) (lf 8633913990591875072044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401054597152) (lf 666609718919331852) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1543675923) (lf 3473755) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 13690830920) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 954862083760619572) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454227529) (lf 7305703361494888349704) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 33537319477269) (lf 12483387450) (lf 33537319477269) (lf 33537319477269)) (node (lf 3557072917) (lf 8855211860285916020764) (lf 3557072917) (lf 3557072917)) (node (lf 14430134467) (lf 981890277923422272) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 7969687075554907602964) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 872488965) (lf 3244301) (lf 7969876238833885413418) (lf 872488965)) (node (lf 55528894341157) (lf 112159514787912) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575905) (lf 954855485617012776) (lf 4362575905) (lf 4362575905)) (node (lf 120410684874907) (lf 9150539935839179931724) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 253969) (lf 3309881) (lf 253969) (lf 253969)) (node (lf 1044931881915957384) (lf 105564659515436) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 48933703852103) (lf 1008900880974020652) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181475939) (lf 936856482887630916) (lf 7181475939) (lf 7181475939))) (node (node (lf 10182836931262867980292) (lf 3539301) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62125695672361) (lf 136353133035596) (lf 62125695672361) (lf 62125695672361)) (node (lf 5302214727) (lf 7527136375461634375738) (lf 5302214727) (lf 5302214727)) (node (lf 131957033582760) (lf 8560181037701221892104) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 990879889489084564) (lf 15033171979) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 104465551376534) (lf 8264979100320919928860) (lf 104465551376534) (lf 104465551376534)) (node (lf 117112149942421) (lf 8855392024062220468288) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007715) (lf 7969732112650693017622) (lf 1007715) (lf 1007715)))) (node (node (node (lf 13221666949) (lf 3293463) (lf 7674737351848366751806) (lf 13221666949)) (node (lf 1368103) (lf 1080980468130512980) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 9150539916047970631720) (lf 13624713411) (lf 13624713411)) (node (lf 8265136760400524181660) (lf 9150593983432754987092) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1302667) (lf 3342661) (lf 1302667) (lf 1302667)) (node (lf 8633913991695816810634) (lf 116560312827956) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99135754527527676485877828) (lf 7084387492795500675124) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455))) (node (node (lf 1252047976952643590) (lf 3457393) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 132503030833321) (lf 123159932829786) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395977) (lf 1053944574500208698) (lf 53331750395977) (lf 53331750395977)) (node (lf 129207851638955) (lf 7453151215494289850380) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805829783) (lf 1116978478823964700) (lf 10805829783) (lf 10805829783)) (node (lf 34638576050203) (lf 954848888547246108) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151174) (lf 954875276826345544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958549) (lf 8560181047596826542106) (lf 958549) (lf 958549)))) (node (node (node (lf 9740205152083120300038) (lf 3277089) (lf 8560226107782356140102) (lf 9740205152083120300038)) (node (lf 22542605918217) (lf 92369446043676) (lf 22542605918217) (lf 22542605918217)) (node (lf 55530505150469) (lf 810742495758942252) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321423) (lf 9150666044325327929434) (lf 15101321423) (lf 15101321423))) (node (node (lf 5435957257) (lf 3211601) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 12483067962) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 8486367063997741006900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15504007335) (lf 6272631650169745866760) (lf 15504007335) (lf 15504007335))) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840803) (lf 136354877866086) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322190992) (lf 9150566947541339553850) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1925351) (lf 7969732107153134878732) (lf 1925351) (lf 1925351))) (node (node (lf 106113677910173) (lf 94567328710700) (lf 106113677910173) (lf 106113677910173)) (node (lf 4094124077) (lf 6641602578033813061672) (lf 4094124077) (lf 4094124077)) (node (lf 48934106603593) (lf 1117009263874179144) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905574121688) (lf 7305658340891777351716) (lf 136905574121688) (lf 136905574121688))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 7969786164642314584102) (lf 1597573)) (node (lf 11476983971) (lf 981886982677020730) (lf 11476983971) (lf 11476983971)) (node (lf 12953575583) (lf 7084387486198430908456) (lf 12953575583) (lf 12953575583)) (node (lf 1794139) (lf 128649974808648) (lf 1794139) (lf 1794139))) (node (node (lf 112709673787525) (lf 3211569) (lf 112709673787525) (lf 112709673787525)) (node (lf 128104447402149) (lf 112161460944936) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821735768159698950) (lf 7527136367765052981292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025113761) (lf 1044912087619141644) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 15033172040) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323533) (lf 8634058110177997701172) (lf 130306155323533) (lf 130306155323533)) (node (lf 57731139051561) (lf 7231979435594699227144) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10478020867438799912972) (lf 12886040640) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 134152566751396) (lf 810733699665920028) (lf 134152566751396) (lf 134152566751396)) (node (lf 8043744303020015894674) (lf 1053947873035092032) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856721) (lf 7305631310497920057364) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2483134469) (lf 3211535) (lf 8560226092389193351210) (lf 2483134469)) (node (lf 99517145063587) (lf 117657073008712) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115624206496) (lf 92365688209448) (lf 106115624206496) (lf 106115624206496)) (node (lf 990912328639266970) (lf 1008918473428697164) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 385035) (lf 3162431) (lf 385035) (lf 385035)) (node (lf 58827831861283) (lf 117659287601196) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933166964745) (lf 1080958476085690412) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007331) (lf 1103500669249847366) (lf 15504007331) (lf 15504007331))) (node (node (lf 99516339626117) (lf 3457383) (lf 99516339626117) (lf 99516339626117)) (node (lf 91880723694654925561987088) (lf 14227898452) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027448519) (lf 864793389747929146) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 8560226073697495678984) (lf 1925227) (lf 1925227))) (node (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (node (lf 8120705065) (lf 9150422815860589019164) (lf 8120705065) (lf 8120705065)) (node (lf 9003002018649834406084) (lf 8634040102376557953088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 811059) (lf 7969885235038023893014) (lf 811059) (lf 811059)))) (node (node (node (lf 188423) (lf 3244315) (lf 7969885260326791331908) (lf 188423)) (node (lf 10847144904496058220550) (lf 1117010364661170262) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161600707) (lf 9150566937645734903848) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001951) (lf 9150621005030519259220) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1695879) (lf 3260743) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 12080414772) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 8043618184630142189620) (lf 58829979623499) (lf 58829979623499)) (node (lf 56631493189671) (lf 7674476113383164837896) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14429708439) (lf 3473779) (lf 14429708439) (lf 14429708439)) (node (lf 106114751733905) (lf 136354072559706) (lf 106114751733905) (lf 106114751733905)) (node (lf 101553310987325458780586000) (lf 8043699252721969889338) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906726061) (lf 8559955859918876213260) (lf 15906726061) (lf 15906726061))) (node (node (lf 12819095707) (lf 92363808899083) (lf 12819095707) (lf 12819095707)) (node (lf 94905178115550791936065562) (lf 85768618442780) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881943) (lf 112156897542216) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 7969786161343779700768) (lf 2007221) (lf 2007221)))) (node (node (node (lf 92368171745412) (lf 3227941) (lf 8560262138778398425162) (lf 92368171745412)) (node (lf 57727649128487) (lf 105563585773596) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289283) (lf 8043591158634331406380) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967070927) (lf 1053968763756265572) (lf 14967070927) (lf 14967070927))) (node (node (lf 9731940489) (lf 3375445) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577741) (lf 136351925076026) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 954862082686779444) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 7674584199774221926408) (lf 1908841) (lf 1908841))) (node (node (lf 6862900449933387776138) (lf 3506557) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12148170915) (lf 6346436651858344083484) (lf 12148170915) (lf 12148170915)) (node (lf 1080987069898653840) (lf 1053944574500438074) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1925295) (lf 8560054939110678544396) (lf 1925295) (lf 1925295))) (node (node (lf 123705863938193) (lf 981879286095626284) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362575901) (lf 7527046293573482151976) (lf 4362575901) (lf 4362575901)) (node (lf 66526426882121) (lf 1035945568885194824) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007677) (lf 8560054952304818077732) (lf 1007677) (lf 1007677)))))))
set_option maxRecDepth 524288 in
private def p42543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47b6420882b00e5211e42380caa3d701740aa51e987aa0f3c85051e78d1e42ea8f2c82b11f1478e1ec90a0a3c320f406551df819620f44b891dd913a10e41a251db8ba647662e890a0a3af0b5c12e51d581ea455a8e9c7a506dd474602e8277007201ba8e7c3d70811473641588a0a287450c03b51cb81e609f41889156a393017401d84cd00e1471e2198344a38b10c420751c38d1e15928e0c787085a0dba8abc05d230a247c445825b001e00148ab518580ba20bc42b9184a2eb45d413048c3929e230a8afc7a506d54566065915903e9204e00a80cb22be204a44ac91f112946fe03381e50bbe058246ac96511a9238e46388e2a37b247c431481b9036032a41fc83f019542ee0658565217620f28ddd17703dd054e08d815285830f5c16051b98b0e196c31351b781120b028dac05d01e6070c0f78153236745ec43a51b191fa231c41d51af826a36d28c9c08d02060bec8c950ed81a2037403c48239046241a489c979122525a64b58968908b2114065490192f22402447c88f21da0cfa8d6c267075d46ae13483aea35308042225141808e03fc86548b982024502412c8251171469e025807ea34b150c07351a3809201fa448c0cb22be22428d0c971111d43d602590f4a33f032c8ba9148a33b2594443517790ea20ae4b2882a82b7017c065917702b5466e07e80caa333260c45c5197821e1a9c105483592e620d28a2d145068542863e18801214225728a8c7c322a224b28cad0dd0d9d25ee4bd8800a3270144056518d92e622428bad175110d45c61008446910701848c6481b907a25c441948119106222c408881b104e23848b851919082032a8b8d17100e5463e4b288dca31b085412e518b889e175424f5189809243328c3c05f22f9214e02f80f50526205e065883d1082204440b882710a64616037800302a542fe02590be913f026419f883512e6227a03cc04900f1460e024810701054606049853d01cd45fe8bb80caa2fb45cc065517b92ca214a8bcc0f90872451a8bbc85322eb25944205173908643940a948a5903622928b8c0070931450604681ad2281213e4b8884ea2df017c01c80f322db01bc8a1c0cb2286209a430c94f10c1454e8a98882a2d707240a9516988720cfa8b3c97111054596032807890bb25cc42e51638202111a46cc97111b14586065885d22bf25cc41f515d902221c40f8514da29a21128adc1ef019645668a188708307023c0c1485590aa253c444515782a601bc8aac84f22a725c4413484b83de04dc4398973109545464c1895c84ab024412a50d9812643628a7c05f02a5453612d914b9036222a4a2c97912890b5e44580cb1036211212ac32505ad0936126801d04a9061e0478186a293085412d4187824e061a8a3c33f228b032c44e914392e220f28a0c04f015901fe032807ea27f01a4194821704dd255e3c688219042255a859c04d216544f613d86e4a277023c0c347f58fba18343fa51398442088c3e851078caa441a411c82312dd44de3ee8808a26b028c296513381461954234852ca2631f8438787eea25f05a40cc512d8fde1f4c40f8966915325e445451298fbe44a2412c82512eb25d4400512b92ee1a4a2ebc7e50922175a894c37b0741449e34a8977924a207e40f897710011fc63ed87f0a24b086c01951238d2a1f5c2c18927120616a2890c051049d447e3ed837d0741447648089791249446e2508466a233191c404490392d6240a88bc12d0fa144563ed872b0fe5444e47f8911930624423f8c72b0fe1444688687d0915725ac455510f888a0d461b2835101cd4436016802f0d89442e32a80a303fe06e2884c227064e0b52883c1fd014606e2882c32505a5440e19182d491a316142c5847b002a23444b8880ea2031d7432384f10a4543fe3f786930aff25a44b589268aeb15d406a857ea1fb1f5c2fb85830b4d43ee00d802f090943e61f583ef0122086419282d4a1ef10541f550f580ca0aac03f50b988ba42e2879c0930a8a117427e439f8fbe0e7a878d0f11e7612e479950f1a1d23cfc25e8f30a1df220c876c971113922fe4b888bea1d703540718206a1d3133c25b8f36a1cf237c872c94f10a91bae25386eb0fa1438e1be839ea1c3036c06f8032a1bf1f5436a90dd900224c44b5897a8437086c10e87d0a1b701ac2a284a4a1b3151c27e50d78a9e039a86ac1250b3d434e3268528a1a31f2c2f650cf83b61a1a866c1072197019403d491b92e2246a864c11f02910836326852c841308340688208a18f1d9440447f78fb61fda862c7db0fe91a7e34f90c38a8215f2860c06502120a9c03e50bf80ca0aac03e50bd91b242ee4b888f4a173024c2a284f48d4b1a9440450ad8126115c85650b78a7e42d60358455094d42ce032810b00f942c6032853f094d42be032810b00f542b6287853d09e942ae29f84a4a1531f1c853c6551011429631290a390022444850c98312e9427e3a7909d864e0b5a84dc21f05a51d1e3fd84df0e8d42664b3892f92f224ba84bc801113225644be50958eca424e3268808a1231fec26f862a97a304bc0c04bbd97a20fcc1ff8bbc97a32f441fc8d44a11f0ffc2028caa972f2f441fe8b96a11b16442c98032a1170ce43c850858bf6155c8424dbb9b7617f42ff8d989b7736543038dbaa1130ce417647ef8fa61fba843c5590aba390a842c49109ad) (q (ReplayFast.packedGroup 6 0x21ca931d1c30911209641283daa4c309740098498a4bf1154252525b87521f4286bc32d21ad21362a5925a826f026409b884d106d497642a8260a3cb47942af525b8bd212aa919d2332409496632885c0a4af11542ee84a4a4ab00c4243524f91d2211c41388e3249d494e2688076a4a3086c127524f80e6001c24b524d8fb62022925c5d502a94926365823aa48f04e411f8032a48b172434352438b761222920c6d7095948fe10d8252a47b20ac039523b8a9a42d291cc44b093148de28f80b0a46b23344005233911222d41e05221865a48462a680e6a40f00b409483a104a547de902885522d5242e485895ca3eb244431251f1905601da8f5c4550911478629988e8a3af1d7c183488f81120b7c109888ea397012c8b251c7821e081a8e1c45b08b21f42180c05106021484058489f86022022449c06f22aa45aa021c04304260e5c161823910fe224a01fc31104e603bc01f82eb113d462e4798960a2eb012c865516fa33a4812878c04f244143a63f683c6a11f01748fb488f861e223a44fc085113d206e042881aa11301848eb48d180c245d22c4c58911a11bae03586ea972f0124865498381e6481a408c063102126060e1916e85830224160497f8a6a470a4bec313238d25e618c91f492e714e48c549718dfe43c203ec06b00f925ae035921092cb070c8f549638386472a4acc53323e1253e26890e880e70174039406f80ba01ba03ac05d00e901c602e80708e931fe43a447458ff21d123a1c7f90e8518a63fd86288c4b1fec31246d18faa1b42369c7d50da505b6043816c84b7018412d409d810a0272161c089058505be043816e8937018c24d449980c6126204cc0850131138e04584e2892f018c24b449f80c6127a24ec0630939097e030825e84c70184131425d80c20972130c06104c1055602f815482af017c0ab415980be0562270c08b09c1026e042809a9293156c284439b8fb20e6a2d5c7d70b5516be3eb85ae8b5b1f5c2d645a98fae16a2162c0890589139604584e487b71ff41ed462b8ff618aa313c7fb0c4d0f7e3fe83de87bb1ff41ee45a78fae169a4a1d08f172d24f61fe90888dab1f5436a46cd8faa1b32367c7d50d9d01e60338078926325ac49e492b92d624c2477c97911dd21a64bc8868902b259440a48b392ca22ca43fc96510fd21364b2884c91d325c48f0480f92e2203a467c97111d10476467811c919b233c46648bd919e22f2456c8cf1159226e467889a90df233c4374929925624a248cc92b1231242e495890a920f24ac48348f3925623ca473c92b11cd21b6495886c928325644a4493f92b224fa478c95911e124ce4ac8932903b260c40e49399306250a490c9831271231e4638920921f231c48748fd918e23f246bc8c711ad247e48f8940916f247c45b4881923e220248ec94f123924364a7890c916b253c45a4877929e21da469c97311a521f64b9887c90032604400496192fe20024afc97d10011f0e4b187c292bb25843e1484992be1f0a40ec95d0f850476424811c802b207400a48199032005240ac8150029203e4078014a37703cc02e91baa4630f5c0e58317081148be192876b082a0b6a902c061240945ae08d805f22d548b607f804722c946e63fd91b8a213024488451038122440a882c091220942ae03590aa8d3f043c34f44f5812613d205ac08d016902c604680b087471f7c1d144f7812613da27dc09309f509be034826e85b7024416d42d381220b4a16ac09105a9426e048909a85b3024416c45c18fba170284fc091213d129e03584a68103019404040af811a02ba056c08d015902ce04680b282c3019c0b045c78fba171a2e1c7dd0b8516fe3ee85be8b8b1f742e243a18fbe0e821d2c7df07491fce3ed87f297a3023c5e84181811e06020bfc08f02fd06160478184895301ac25444ab80d612aa252c06b0949438e3ef90e2a1b7117486d522b821642fa914c04d219948860d69220a44f0cb48d2488f911e0b0a8ddd1bb00dd47de34884d123ed48963608032a4471d74404489992b22262910c101011a02bc0569095040d487e3b28304a43b0c4c07c8433067d475602590cca39f1d942914153839601840a951bd83b61a74103519b8d3a0822256c06b0959457613e91d4a29345ec46048c5923e2312443c31900c2072c8e788872291222e8de888a910f221c4b288c091db231c476485b92e2216a41ec0f90116466c348915d1079430602590c0a437075c07352198a9e47e290bc217049d48563d2810905420c74221836e91232244162509d81224272909c04d215d210e02590ae8197210c065519b8a62466a908c1110a7e039a907c111241b15040734e398baa38e240dc81b013901f6156807c81070134156808280f7039c00c807aa2e70174065805d22e5482e46c882688a3114485051b3a36607d2904c05d241101de02e8076a413209c03b520780ba0a04037800504b545d68ba80caa40b0c548a452038d1e07d2900c11123fd23ae4b988eaa3ff024418d80e689f3024c27c51fd850247ee02e80cb107a25c44138073000a475a1aec35d01cd237602e91fa9083032c41e884112e2259441388dd23f701c4003849689fb024c27e51f980d20c7407351f780ee45dc0fa51f58396021c8f9c11b02b547be298805d089e47ba8f8c05d23df12ec24c51eda3da032a8a6d14d0195) (ReplayFast.packedGroup 6 0x2862a06c093011a15b42944f9b8d6e1b3a7c8c093011e19b431e4f6d81223e447b6818d03223e6a7b6cf91011a02447a6818b1ed9502e32782010371502635b94078e321b3aa02c4df0c49500e2c285a8a803024c047864527f54ffe4c38993026a26aa9fec6b7057a137c3a4529d915a24227e9c08d004e0064047929d03693f460468091011e3d847e882e31fa54fee2c7863ea7f300dc03753f78dd21f429fac95f10421e2a9f9c75f0eb21f1440453f18ec60c1a9f7c2bd07be1d1445dc9411175255e4ab895ea7db257c49986cc9f9308c49bb4f91811a02440478f631f9206547c853eb92821d12974c53725d14fa635c82bd264f4c9c3a242278ffa0fdc11353e5a7ca0f029f3c093011e165433e864093db1b3c38e871513d94f9645b882ea7c7430422348bd917a0f729f0c6730d554f7e2be8528a7bb024c04785950c7d4f6e41185a8a6674ccc4bd53d9a6ae169a9ebc7d30fde259c9eac92f103e1edc3674f7383223dca9e9c323043e09ba9e8d155229d4f3e14d9216a79b0c7410b829b04dd4f2e02980b0904b314c6248471186d089e15e8824844b089411387d0a7931f4411383eea78f02241878844a78b085c14f826e901f0184108880ea78713dc27e864726d54f06045853911d14efe18c81d323214ef613b821104714eee34586649fd34eec34586911fd14eee835868f1fcd4ee60ef83e502fd4ede08693b583b2039a9d9c10d03b6039a9d8c54d09554ebe18d82f5275b086416953ab805e4e2c8468148a74f4e9c78e828120414ea608391caa74f0a5413d82931e194e9638d87151c4d4e8e384870f0e06388299ac59526694bf6327860b0b1a4bf29d0c6b70da54e7e9c980e7011e0fba9cec5030a023d4a96bd2d7092d4e6e08781011eb14b9629984bb25ca12729ccc4610dea129a9cbc62109c14e5602a814ca727024419280e6a723045c08d8f44a71f04b489d538d80b200ca9c5c6bd0fa14e26052830685870c3c10982df05854e1e137801d22c94e162ee854b09554d962a29364a2ff070c8bf8158a7070f94882538185fe0dc608180b086d30dc40698368a6ff110c0d78808a6fb104c1c183e8a6f7195405581bca4ef111c93b86b0a6f32ed41ff8d38a24717d489153778d6a1b3a9bac5830bea16a29b9c92112594dc638e87eea6df192c404536d8c9616fa9b5c5950c75053e090817e8297053c00d814a90d321a449253698b1e16fa9b3c75b10114d9622e84a6a6c7156483353618d9a4d7e4958946a6bb08ac1cf448b80ae121a241c483003e122a9adc95f10421e429acc10501614d5e4838960a6ab19142c785c0a6a708ac1d2535186fa0fba9a7c901125e1b343de85a6a69b163c2e2534b86fa0e8a9a4c37d07414d1e0bc81baa12f425c178534592be25043a453438b1a17029a0c7df10114cfe16783eea67b0804221533b8c8e13c431c53398c924cd299bc9250d254cd60bc863aa667240c2d4533186c2111a997c86f10014cb646988f6a657090c949532982821712993c93912e94c9630185a90b4e04c423481bd0a5a07a42a8869686bb163c31c434d869a0d72991c7750ee6039c98f85730d594c863ba80e6a63f07fc0fc80e6a63b07a4356531b82860e8a98cc33905dd4c5e1968784a62b0d6c223531386b61112988c3df2332219a987c2cf07d14c361be83e8a6170dd41ef53098116022497f530782860e92982c969128d4c0e1a98440a6030ffc0cdc1ed03354bfe35b8748a5fb050c2e052fb8ebe202297cc5490f094bde2c2862aa5eb0184470918f22964644005825ca5e7023408080e6a20f195488380e7011a06e2978c6470c7d4bbe3728873927e212204cc1ef10e60262976c3d708214bae27c84fd08ae083241ac83511b53e0607b80eb01ea3e02974c44f09824b9e24c92e5a41601ca971c1db021e48324b9c05f0baa25cc8738154a5c30c4c2198408a5bf00ec07a8297099a01ca96ec313086621144628408a5b7193c0de52d9807612d424c92d7a41601c2023c047015d4b56190879d25a7150c3c2467b8cf64b462ca8638a59f0774093817ea59b1d942954bd18c662f428afc2a922bd020e0848082a597073c8a746698b2a190c3348638a59304840ea81a102fd4b1e126824f06fe0e82962c0f10082141c04e52c382fe060c0978638a5830dac0728578a57f209c039524380ae490a95ec08700c20c640e5914ca44b1b0c91252bb8dea1f4295cc6c50fa14ade3289136a56b194c40452b38bd20582958c31f06d94abe33986a8a55b118422f87d0a557238c24b489181120c5c1eb8890a55304245cb52a782a6215412d52a5923a1992951c28124094a868e18484a53f14fc253529d829a194c0dc523785fe48da94dc36d06ce1e6c15a5299886246ea94bc21123a2454c12d52958a9a129a949c37b073d474e08891d2a52316f4404528f80ce078c073528d8ce620320d8c1b110114a2e3ae8758a51300648b2528786421e6c1b552858642039a90dc06724354a0e22a86ef094d4a063d18808a4ff0bf4404527d8ca2202293dc3d7039605b293cc763061149de18f81e7241d49d63b090a6a1af079c86b52738292053c091839ea4e31aec3ac526f8212432a936c44b092d1db63b680e6a4d717240b052698ec22022933c75f0611499602c8484a44f078c033922683e307c404d8873906a))) (q (ReplayFast.packedGroup 6 0x547e2ca867d0bd5547633e936aaa370fd41f98ad0a6f34de41f983f917893f3e1dd8ace9ee711d49d04f699ed23dcc7e755198c961702a8bcb6f2a2b2cd423a8b44aa131c5ca8455138e2e1c2c3908e82aa2312eca60470d8e1a1c243918c408e1b311c3868e2892e33fdc4b8550f87de0bd487c550d96020eec569494f9fee3cfc4a78f40a967341c6f7813517bd3fdea598ff6aa1754247118723187d5426392872118d1541e23a84731869541672f84751c91540e38087170e2a38a2a80ce2327463872a41c12f290553fe06480c704b653f642a815881ff084418c825a808f03fc02354fb85520bd410c824ea9f3163c31d54f783c2053aa7ac7d1238653ce35f8032a9e3113428084e0a9df1bbc94a5103843e440aa76c12f0c6e44eaa75c107010153a6079806ea9cf011426286cb08f92e1e5c394e7171208cc5c954e7845e08c45d44b8796fe2e1c11b8b80a9cb0434102820b06ce0dbca71c64f23e54a660e29298a9c30b3c18247c58f8a1f2c1519139063a09ba85dc31301fa1e2485d54df90fa2212a6ec0530159536e02690caa9b30424a4e54d7810201fc06a94d5803e1292a69c6550379534632885c49e7b12bc79e54cf8b0a169a0f8c03d03e13ce61088f3892ef25dc34b54cd83124ee2a65c63503011a863508808a78f46dc44a93c6813303b404c54c9a1ce127aa63c59f0fa13da60ca818b1ed153160e8924aa987143c856935509095306a6084c7099a41daa60d05d09a64182a5fc6470a514d0e329934283e306540f84ef38dba09fc18880f925ea127c006801329313bc630e861b0ca216342e24eef9dde3bcc2578ef09f4f12e47d3482390461fbaa5ec0f504fa0c44474815b104e000c03754bb897a132479254b9a972417c26a9060a973132c2669078a96f12d426084bf20d952ce25f84bb09824202a4ac2152111220e18a8882a52f09dc94b52e79e6e12c479751f38ec6202279cc27329313b7e79c85051dbd3f960bc94949fc73f8c25d8fe49fef3fdc26884d320f13fde83984d520ed3f3646f918f21ca464400481549f4f12cc7944f1d8f9617ba786cf1d1e193dc63ef90a69ecf0c648ab4eeb8ca24d0a771c1c31e853b867708fcd03223dc2770c19503163d9a769c84f229d3b463b280ab0a5926960e491f2931326247718ecf031a3b824c4c9891da606447754989832a062c76840df846e1b52012c013000a4b9a00bd0c501be01ac0348065002e008c012860d136a26842ab94ad1f4e269432887f329661cac4c494a913764d044c8825104663fdca5ac2811df9009601287f2a9631ad43664025a962037ca59898905020092a59c731295a2682012c0df00d601a40128017134212ec2638489204552c64d080df00d201940128017135252b43988989091226ec2398f0504f61e6c78a54af8c8e4d027d3c9b5295a155c3b089a49dcf12ec2638fa69dcb3b9c2578ee4a95b26d42ae89c4a957160c2d352d988964b6206fc0df21895296131885502a93c761398f1ca0eb1924404490b88460e0c1db40df921652943fa87f301be033c035806900ce1cbc398857d295241d440583b4a95326fc4d084911359242e2f9890aa66f528c99b490b92165292a53c06900ce0dec1d954a580d2019c1da841b07660dec99bc99113120ee44cd490b8fe61cc44d089c5136a26ec4d49449266d175e3f2890b0bad528e034806708360ed2a50c211293f23848a5825ea93b0ab404048dd905a237c25d88dca5c30714970549b8dee1f42a4cc31121112046408825ca92f0b6ca4ac38307d5524e2f08160a92319240de548f889612c424b548d8abe48f691e88f8a917013403f5489a1c2129aa43ca9314fe0eec53d548581c60354105515b838a10c48ad54838c6644eaa40c42f052a0d12a3fc62102dd51f60e4811b02a951ee02f81d1108951e62cb947788ca1f42a3ac31504c551ce0e781548cf7191c274867aa8e31f7c863546f840615bc356546d83724b6c090913aa8d715243a8846509ed5086339928d0c16508435483a90b1a1f742f585bf257642da45dc7b50f6218ec31c816309b60f7445d8742a8d34c7ca29546792be25043a149179282245aa32c16307b9518e56f8a8b026a2cfaa30c06702c2009c073545f80d209bc01480e6a8bb259c49786cca8b71f843f754598b1a1f42a2bc47328ab1adc36654538c9e1ab2a28c41b1019513e2ca863926ca17c2a26c4710e361b32a25c1d9272551263008717288f11cc9a745a58f7a1694369544589e214aaa21c7050d6a1b34a20c50911e624d2286c95f11e214329b0c6b726c21d0a8c5c6b7125a24e43a14949a3162522a1fc6b90e8550f63b280ab060d50ee1fe8231066a0bca938c093012249c2a1cc441065e1e32a1bc7370fe550d64958954a867090c181543184621b52a17c1310b511e7e323879ea85b15643c5542b8d6a1f5485054298f3215f2a13c55b22551e7e06d80cd01260234015801909121494295879f0af9509630a90c4a847183c862540d8c9a5032a10c58d0ce617b2a0ac093011a00ac00c875d2829507e23a86cca83b2574a0dc9070b4d506632a8528a82f1adc3a24f918c863e42a06c76128195056244852aa8270234048835b27e1502e046808f28155046325860b2685503e7cc818d1e912866400886f033927764ee822f046e279a4eec9dd0462) (q (ReplayFast.packedGroup 6 0xfec2008cacad031afc3e8567f87de0fac19282d4acfb155c349567ba1321fbab3cc38328b159de3ee96758ec249f2b39c4cf099212f482e567192f622ac495839b2cda1b4a245c6450b1e122a0cdc097033559be3038cfc891716fc9aa8457091559b623481310b8959ae3229136acd319142c7805900aa1712a33c7d528cd599e3ed83830fa159961c183f0acc70d5c1855661a8365152b2fc47328ae506ea0d8934acbb08dc1198bfaac3358645c483fd1739596e1fd840308022e3289ac6552269444e23a9112acb317cc9ec565788ea11cc6f155c7ab8e2b8ab2ac6c72141594e23a93d8aca3180423985a6ac9f115cacd564d8b0a4f62b25c475269d5926209964784d254e2b21c4012c8559161fe8960ac8708dcaf856298c9a58a2b20c5d51eb958fe48f88e0ac7b3ce47a55609ac1224d2b1dc38326fa104c88183aea8cf136ca33563992ce5832b1bc55112ed58d63038deeac67104cb18c361088158be3038cfea7b31f5c9ec562d8ada1ab2b15c351088d58a62b686a8ac4f440ca9c56258e36515ab11c1ed15b9584e37f9612ac431f54a33561f80a202d2aa4c6492a9151de2319476ac3b1fcc3958e1cac371cc43f95619880a0ffc63a56178be61fdab0ac92b1ee5584e19785510f4d43de1c190f6ac2304c4b045097812e425ab07c051015d582e49a8937115a241cb05839aac1b1c0ca2d48cd90de23340f683ff07de0fa40b18407033610ec04a832f060d582e3e085acac13241c2d7560788ca1b12b02c5510d51580e30e85eaac030ae4023830aabff16740be863aabfb17e43028e00a6af4d5c2d755fb8b064ccaafcc475295557de1c1938aabeb11742a284f6abe70fa40ef8180abe31fe435b9194a8cf1fe435b9466ab93034c06a95c8abdf1c9c3878c64abdb07b45b055eb87f22e7aaf4c093211a16fc2e08457027600caaf3c65b224d579638a871b1a15578e38a871b17c9578627e853d0a59577e5b08607164155d60f68a8e8aff1a542bf87ee975755d45d555dd8e2a1c5c71655d9abb233641f98ce8a65319442409328abb7251c49594549a571f4c3ea8d2aabb30fec1fa8d34abaf0c6c16d55d5840251b297fc94125fd574e1dd8b04aba30d4c18555cf8b2e00caae6c7b10fdd4c9632a896712de24044949324aaf315443c55553aaf2554aae5c40710194d162d687ad920e24d23d5d3450f561eb43a4954d922e18aa9a2c975268a2444aa655c985b600c427e55c787762c42ae2c60316c9570e384945aab83180c3028e18ab7f1f2c2f555bd876256ee0ee8127030156e6087857cab6f100c1fd8bd2ab6b1c543c64bad975a0ffc67d55b388462032ad8d32f033d56be35a870127d956b62ae8976ab57254c3c555a98d724d12ad3c11106dd569618c9510ab4743543e849718b321f424a7c971129d444e2c292f72226169aad0c59902ba17c2acfc473269e259aacec13514fd566e02c8488ab33109c406559783da449a491c911124556562398eb8ab270864ac7530b87ea4c2aac8c3bd155948d691a843aab1f0c9c16d558d89221b8aac5c13526e9562623990fcab0f17cc86255858c0217d47005583826a4ccaac0c3bb1b7d55fe0ea80e69797100c1fd8bcaaafb2c7c2fb8b4aa2ff017c8bf53458ff24d12abdc1ed12ed55e61fa840317754c16982945aa6bf4d7c36755778c02180c711557588060fec5e7557392ce1fbaab8d55519ae0fe45ce4ced99da100c1fd8bc499db2e8c1ff8cecaadf1f54aac4cf98e2e515a5d5cbab07fe33e2ab6c55d26b555ae30085f51b2955a61ad8440aacf087c19182daaacb034c06882db005a05faab1c1ed1ba9558630086030bea3812aafc6010bea2c6aaaecb470bfa2ce2aadc3f508062ed2aacc7f90d6e4d12aabc3f508060fec5d7531186ea4c440ce4ce58ffa1fe4672555587fe0fcc5cd555399ca0fe45d555518c062b9aa46c0f7291951b6327946ca48f091c923489183962242847c0f7211d481e08f9206aa5712d4a9541f181da07c246ec0f711b91e7ea00879eaa230a048ab548186265202a21c47128854fbe1fb93eea77f01849df53bb8a6a4eea972c0f725c945a607c916892e707444b952ed862e4bb2953c319254d4576188915c972f042c5cb54e18aa25442897c3f9225d52e63af94e09f4f13047d354b7a96e52e2a3fc1cd28fd51163239444a8b31f74a2c53bd80724ef29d2c70327494ede18f93b6a2bf04448af42c1862e0b024bfc0fb12fd25f607c897caa971924aa554fb80b253eaa78c53129e1532e0f094ca9da3195476854158c9a5052a41c1d702c14cd63809376a46f192499a5109820a48da03ec10900f9426e0f094828f8b1bb43e24bd183c22f4281dc753221140d6191909a9e2740ec81a84b51e25553e27c84f70b1e115c2e2554d8f7a18aaaa5c1790c7955260bc95478c761f3c1f75545864e039a92bc54b24ad550e2ad8692aa831f643fe83f512bd54fe11b82f0aa7b1054406553b8402514aa9cc383075d501e1199406aa6f184486255358e5e1fcaa99c6ff0fe53f263838fc890832104000800d25ad54c6474800d092d54be3e686fcaa5b03d4012552b889600ec1408075104e23648b3849901920982a94d15500e1549e3e783b2aa4b0df41f5552385be4872408c549064e1d543c24025804a2042a90c21104ea096aa3ac21528e9) (ReplayFast.packedGroup 6 0x5586573956116295fce1df8a96afe3057c2f853a7a74e0a6414a82831e055fbe327924c8247048c09287d0afdb0e1c1d752cd8caa4b32bf5c6490c715fa610581b4afcf085444857dd8aae5f72bf2c0a103715f8e98f80e7014251b2bf0c59d0c755f7e2ae96a31bb55f76237860120cd5f6e5828b010bee2c1a6d6cdad0bf22c1abecd3392a965f5e2cd84f6af9f5f3c5a144e7a1a64bac27390d8afab2af43028ab8afa72d0c3028b24af6f181459c55fd804e5eda662ccc50c0a17e46594cc5998a17fc6584e51abfa37cc2ff8e509b5b364c2ff8dacafa311ccbab57cf96a217dc59257cd968e2ca42fb8b54af97100464e57c98d6e5132be3c1790c7d5f163278808af871aa43588677263d5e7622a84a89a675e7469957c18d6e1d0abdfc7051d195ef638d871d0e2a311262cc58318b15eee3f1912caf735e2c1cf57ab88ea5eaabdbc019029a5acabdac66d2671585611b9614af671d9c40457558ce656cab7ed6fd12e90bcebaa82f2af630e7c67f57af88e61c5cb3057ada2a24cd20b8c42702e20faabd5c4731bcd5e9e23a97a6af535a5cb53572b8faa5caabd3c4731bb54c8e3279322af4b1964ad957a38e020b82212c425064e0fa22b3c56f0ace039a48bc91721215e862fe8b4ca243086489056358c0658d2bcfc743122e18a2bcec7171a1959c63ea9670af371e248a256a78ff25a9abccc7d129e71af4a795797ad0200cabcac17907d550be1158585285e0e8abc9c059090e5e46018824eaf1f181c2fe8cb290f723f443d578d8e064ddabc5c23f048e00cabc4c4752c123dcabc3c59727154c9e35b87d5264d5e1635e8032aeb31c54bac893caf0724e43a25781846e5a4c49e577f92225b929f5c7d50ff24faa172c939282d0b863ea82e1103e25d4af8895312721e3416f941685c30b844a9892f128a3e6c1729416abb7576ca0b53c7861e4f1abbec2bb0e895dee0bc9694ac2b1f543fc9614aef31dcc34357778fde42647cd577592ce5dce49789011f364d7c2d4543b812a50eabb8c77506a25a84073576f8be6241ca67576b88ea5daa8fad1f512595db623a858328363dcabb5c4731bb95aaeb55880caed31e4c3f956178dfe585aaaec4750bea5572bb3c8e712695d962fa95f8aec7195443557618fae2cfa641ccf507fa320abafc4c5162d4d7e098822b074525de02a921685d3156c4bb42e18d6e1e3417082e926be505ab85c33908765c2cb92893caebb1f54bab575b87f610046525759aeaa3e6ababc7f921ba5152baac89b126d5d4e1188a96aea30ce4a99935aae9f50d43c8574d88e65932ba5c7170e322ff2ba4c55d0e2e5124ad55747925e56aa9f5c95f0d6e4faaba2c54f10195d0e33f84e90c795d062a4947709f95cfe48b8742ae7b01ac908573b8062167ab7cc5852df15ce6212832726195cde2d687ad28a95cd63829376a7f7194c0bc93faae6718343fb573189be5882b97c401156d5cb637f87f6ae5754ccb215615ac2a25eab94c3fb07fa31dab93c61520cd5b260bc96c8ae4b08ac8715723a386121ab90c6012cbd5c7e488892cae3b4ab4256571b8faa57c2b8cc475299e5c5e3d686d4ae2b11d4b305713826217cc2d457118ab21422b7dd6fb163159163fc964491972084465543f89b650fab87c0e30aed5c362489078ae17101c15d930cae13165c3e8570792f65c1648196f8ae070ff489656f9adf216a2b80c33912ad5bfe0989128a147428cb7256fd9222189ab7dc5fb16715be609883a092b724a44ad55cb8cb2572ab7bd6e32deb014c0dd56f38cb217c2b78c4df21221ef43a156ef86721e324a8c92112a15bb611582f2add7151c27b48238fc6208c87e56e992da24fc37256e78b0a137c300846f0aae169c28488f112095b962c28626adc706dc0dd810101615a0e3d993d8a46f19f491b562f87fa25ea643d68319f60ff46434daf8c06181458f4d19adc636ba68acd151a1a349c3008d189a2b3454aa8962e9a2b34143028d14adc7181c6c956e1aa1a2ca2b6fc3bb077a2a6ab6ecb69165218045a3556187722ac29efc08d0126033406d93deaabb160c9ec4e67a1023fcc34790829c9b3934ab0955c9c9b3934b6e8e669c9b393472b85ff1bd95b762fc86051bf5399e70d85f71ccd5b6e0b083b4a0f7137c83d56d98c0e2b4ab6bc55b0aba33f2b6ac54909f15b4e35c87449a3f1fec3fc8d1eada30df40a183a0ad9f2b4c2fd8ad8ad9b303c1fe8bf6ad972b742fe8ad8ad935ab41f581d9036d5b1e9c08446ad8b040c1b556c38c3616fab60c3eb07da0244b5a56bf811e02441f656bd8a9e433ab5dc5fd0c0e2c6ab5cc0cd01ae082c7e956b7963e17fc5a556b587120e2c01956b3811e02340dd56b1841606e2b57c41508855ab60db81bb0202082a6e1c7fb0ff2370aaf0d5e10a555aae2a78686ad530fa481d87d0ad4f25d44889090ad4b108c1d856a38ab6155c707568b8ab65a2ab50c1fd08895a7e2a1857cad3b1bf4b4dc54d09495a660b1862aad2f058cb4ac38308460faab49c2bb2d230e0c21183e8ad1f08dc20090deac9b1fecb2656278706108cb13568d812e142ab45c5571c555a261c196269d0b3a1438a87211c3d3a16742871b1c5521ae3b0924c8f7721ac43788ab10021eec1cd5671880208dcb385687846e08cc60252b58fba4ad2b42c7bf0735589eb1383e8ad07)))) (q (q (ReplayFast.packedGroup 6 0x5d5a7b2cf650322062c7b74f659eca06547e547238e463d527cac2a1323931967ad8f97031a3e82391cf9f031a3e52386c70d0e4664fc633870918c964fe381871518d51c8e388871d0e463a02386c70d188e31a438b8c708e1b1c3471787258e3e3a22386c7250e1964ae01c992ab27b0a5c03b593b807201c2c9cc27d25ad64de0158486b26b0894169593383be0f949615177838245dac98c4bf09823ed2c97c6f104dd47368e6833eb25b1bb43e8592b851201bac93c8090a36649ac94c87703e9649e94081110af144de3259136b24b03440718578b247006cc8d5921805e006c3ae8486b23f07840bf591d875a10fa447cf4f1e92223c7a6591b805e121a8d9c1c32366453ac8cc089061e0b7c8a35917861e0d1246bc8d7107564563af97eeb227042418e836eb2235ab40eb81b6b093049cc24590f820e082ac86c54508ba12b2c85c24d242e64261bd805507414b7636e92dd0931641e97a8499320b00340099088b2072c1c0f68a84b203450415758ff8ec60c12c7ec4f125e163ee321866d0c7563e6322951cb1ef196c34a58f58a621582c79c37d0fa163c635e84a10df963be38a98ed8faa4f5c3d887af232963ae0a19128b1d308ac94958e78f9618ec31f84652dd56396324924cb1c7050c9aa58e19586180c55e58df998a2b329c5c7df271563763ae924cb1b7156423898d98f1650d436658d7820e081ac6ac269076921ce43986e2b1a7106421f58d189e618e2c4ec6b712662504c4e86ceb19f01647fe580b8cfa602ab60c0672d82049c019552d862254b2c66d093040d206622680451031632e0d38180a3db01748f649db8122023418189daa20b1bcc85a424b84964d2488258c98a02539ac1fc1d10b9a60fac63c53b291d4836085806503ce4832c62c0910646039ac61c537089e125ac60c127299562fe0e48154b007042c34d9802a9f30d5c12954ad8c8a53e2a54c90111c9271699b89ad1322528c4cd83bb13921fccb0d872f0dfe2714a5489bf137626843f286b5295a1e2c4a886e2b17b03d403958bb82c662bac5cc31908115b2632496c8b16f1d5427b58b5846e4cd2c59c169237162c68f99626b15f0dd41fa83dcb15b1cfc3c2517781e607bc8bb8070b15712d483458a98e9a2022c53c43d056d629609a85aeb1474cd420290dcb14301a403387cd07654afe01c880f257d4f6e9ed87eeb13f175446e589da82e08ac15d8304ae6f11ccb9b57c7864e0894a4b55b78df660025d6d5b7175943c640190f0a5db072c97652cd81564b32ba1c6492f8d596e3239742ac33596cb0c555587f65552a22c75d28895f8632497e0a6d319149b44d2b8fb234aaa50c11f290550863259420a75700c49d552dd851e528294dc1c525b93f36190929a8a4f017c7e645258a4e201c292589b862621144529480b05b605c1d9970930596266263803b00e14b5e444882d00de001412e48dd91ba12ec87289650022000c96b5897810e2692c4ac56d0ed213dac49c04b224962463ea881eb11f1ff43eb83f326ad4f563ea93d4b11b0d641a580e6b0db190cc3652a180ae4a82c45c905126650c2c44c05721f60522c43c32d10196216121839e890b015c2425883821e4692c40c20330e510ee1fe8339087561fe3fe83f9103d4c863b99320b0fb090c871587b8e1244b2c3cd873101a110cc3bc44130eb0c849d95873883e10740735871883a0c848d4586f84061112c36c66d0d5961ae0f68694b0d357145a1586795ae0ef45505007811e02348035865811a024c2955863811e024c31f581da96e3cacc0e8f40b0c3057478e585f82ba17bcc1185ecb0bb05741d9585bb00a25c2b4ec3bb1325410e134969c9fc308049984fdf9fbe410c21c8fe0b0b326e430389a2b0af1f341d8585584ca08a2c29c85d1051614610092dab08707f4223580786c2601c0fe9330b04b163c2c9913aafe7075489d5395837a06e40909394adbf406c7a0827720595586ab098252dbe5fca9c5c37b271540be15e82eca00b0fcc6394ffb811e02441f74f759eea40141718ffaa00f033406b96b09ffb024cc214f8383ce0faa7becf7d205e3e0c17390069efb3ff416f82eb1ef93ff67bb82e31ff9613ec02984cafc305dcbf0584d8b2a1f42c25c31b05a55c3e068970eb09307740b0584784320b62c22c1df2275610e22b8032b03360646a886051ad560663019818b083055400488e8b07f045c0aa583d86b60c2ac1dc35b060a1114c1cc32505b560de23184f4b06b1714c19c7cf074160c61d983af305f078c0b0582d80ce00cac15c2df193960a62b69358b04f0ca41375825adbe2b42c11c54b094d60862ea89a4b03f0dec1d7504986f61f42823c3d715313c6678c9047096a4122c0ec4b31e6505ce0b9863ab03717546fd5807b00e1e9ab5dd8050fa15adeb5d96b6b033181c6a558178766605609587d0b02731dc64e83bb1981604609c8032b01f0dfc1c08032b00b0e14c024ccd998233343008cc8b01b176c3e8580b8b2a5faac04d7d52db9601e2a18576b00b0e1c01958038a8215dac00c32b04dd5ffe58c8603163d52f603094bcaffb36b458a57fb8b320e1c3e857f98ca64234019813b0b8150660559418afef17acb7dc7cf075d372668c8da31b7218046e44d199a3218143018d989fbf10bc2188fdeaabf557cb7d484180c62102bfac75f20e9) (q (ReplayFast.packedGroup 6 0x4f8610086aaa2a34544366441da51a4abc9f0841d083e620acb4cded026a2f72cb3c82700dd659635a93ecb0ef03dcc4c582d8fb61f743ef8df71a1a5e7e09a8be6af0b0eec680574f820a1e9aba2c60316c55c9e608813517095536b5784df0e8e1ef4aa656af89be5e7aa03c375057a0f7aa02c2cf05a2093a93ec4152e8a49f440643e787ce2f44b54527db0ee5aba831c355061526d6050830a8b6b0cbcc4e4399936a2da486287f30e5e2a9c1cc8add07722c2ca28841b0de20ed4bf691be873326d45b487db07321ddc8318b65101216d43288645165e137c5ab45b596c21dc45b389b516d21f6c86285f30fe62c7c374877716ca0e6440485b506fa1f3c377927d167a1854bd7858516ae19f43248641259e17c22dac7d1074216042da97af167949f626d9062a357177486d5063936a2da43f98b1f0dfe1f6c1cc877116ce2d843bb8b650d6e5f044a3892b19f264fc59e927d165d18c6231863109f926d6a0291ab15ba418c5618b610d6e1dc45b389b5280e2a9cb21996aac8f1f741d783b303c6605ca2c8160ac87106c98149b5936a1fe45b087d521b958ee13494f788360eba8d5d06315860dec8d549b5937226d4a7b8af507e66592a7bd63b15ba0df4a7b563ba0c62b0c1fd83bd16162a9c1a995f1882a1102a7bd063158646aec42996ea0c71cfc16e91ab07ee418a8d5cb610d6e1fe43b88b670e2a1f54a7b96432be225d456e822b046246648718aa715ea0af4ab791ab225a58ec1b9839eac7717cc8cc8469103a0f7c2d18623167a4da45ab51ab8f6a0f6c203837b235553de5b0877116ce1f547b753b38846591a473d2f129ee18e21ccc3990eba1d944739063ac4e2bd2473c3990eca2b0c3ae8b65057a418c47384690ee22d9c5b090c516d21c54aed50638be64ecc56e963b16d263a4831563b87321d94561875d16ca1dc45b38b610fe61bfc3978aa704623e6c49b889b2c7540be1fb902eac7726e44da9963161624f415d82bd2d222bd29d9c5f307321d94561875d16ca1dc45b38b61046e10048318b690fe61bfc3978f9b154e0ee449b83371616226c176963b057a2bd2473cb61218a2da41cc87651586201c58f88e720c608ac11b929315b9418ecb38aa716c21dc45b3871507321d745b289b9136a5ddc3f18b4b20c62b741dd8b0b083651443c0878308824ecc221506384d2200c949837b225208fc12383b3023e5e14c1648e7ae9e1814cb443998ee20e64831958707322d845978b3d08ea1dc42ba848316ce2c7c2ac97270e2e4d3c47284d7091a239ca025727967a55f4b935363a69e55ca473c8e716c22cbc1cc8b3d08ea201c4019455125a24e4cba880d0be24d8c35e83a92e1165d632c867d23ea2d5a9b1c73f165e2d843c097c109ee137c5ab867d0c71418e5b48b61165e2cf423a8b67163e15d42418daf0c3a4d8a473cb610ee22d9c473859516ae165c5978399167a11d458f857509061564a02873f09be13ec83148e78b022d845978399167a11d43bb8b652afa59843b88b6716c21c5c58f478f848e0e7a1cccb2f073216342c7878f15ba239ca02c77716c9239e5ab8b4b16c2137cbe0894b12822464a0286592b66550457a478f8732163c5ab87cf0b022cbc3b88b61137226d4c19814502864234544877716ca1d9c26f97c112962464848816302d22bd416583ee87330e645b488e708d22cbc58f878f15ba1dc45b3855916c21c54cba8b610ee22d9c38a9747ae8e1b523c7c8e7252601649c584868733239c2348b2f0ee22d9c5b08b1f0aea1c5c2ac997700ae013402c8399074a2b721cccb610faa1e3c11b823315862a9c3af872f16ca3ecc1cc97568f1f1dc45b38b610daa3bfc80b892f0e5e254c3c78aa6b2ef239c92a8b2f0ee215d44018487238611a41bd877116ce2c7c2ac8b610e2e2b74cbb86d5125e254ccbc953504a165e63b88b6716c22c7c38b90170e5e2a9c03f8eff0f1f0a4c3c759778e2e65d611b8ac30ebe2d9435b98daa4ab007492a48e79006239ccb9c6bf070a1f42cb8c2371585239e40385bf0b8a1dc45b0997132ea1d7c5b286b70be62cbc5b38b1f0aea11c438b8559327e41a449a872f11ce2a9c8d184d709b21234146829332e60bf478c597596c21dc45b38b690e2a65c43af8b650d6e2cbcc6d8b1eb2e3201c2e28b61158665c40a1814115ba094c11b9973965e2d9c58f857508e21564807597195862cbc5b38a89012e2c7c2ba84710ab23e1c05ac04f016965becb38aa6b2db0dfc1cf596b87762c2acb4c5bf1679616ec2d8032b2cf26e44da83bf32cb2c2ccb1c41b32c35144221844130eb153cc3a574f8c0a5adc2c68b3cab1b0a341499021ae9e1b527fcc68510193e0e0f08f829e1b1654c1b4f018e165632696cd2d1e1a3c02696cd2d04fa09dc8054d2d9ff20a248104ce3990a338c15e8d2cb2bf1a3c0f9595d900e06e28e6d92b0512473287fc7e30cb643facadc807060d47d62c286b708ea1b3426f91f4ac4b5894302967ab2b35044325860b32af015c2df54058b0e5012caac75f059e0fb41f487cd025a532c3ac59538f362042ca8c6530b89653e04883273105653618c8260b2971b74c83594985ba0f2c1695947ae8a1e12ca2c53f0955650e13482b0b28361cc40647ab8ff21eaac9fc4710d993f2e354810f0d553e863eb881e9f2f18443fb4f6f8e2a) (ReplayFast.packedGroup 6 0x4cb43048f5ea9873d6425e80c70a7605647ae8857065667944628f51291f10bc20744bd8be6523c7a9804d21660a947af84bd3186125c7ab844929854e1e18882112a4253fc444888d22ce4394471882728fa66e40ab81591e8a3d1c0088003016e073c0e8808f092e01bc7a88f5d33da3b3c196920d1eb14cb6083832b0de20a949c3510383b25392867c73f05863d3248fd4d91e9d243e29b98c30b92243c8678f4303ae247a867c5c9020e173c2ea8f5b1eba48a434e91bd219e1854329934c923f041c0b0984928c2006c7a28321065a0c9c19590af22ca3d3c7a88f4d1e963d6413880fd042a4af2487c5c901c6153c7ae85d51e86058400d90cc8e53112ccf68533333624343658f4f01fa1e2448786dd1e960cac394849711b615247ab98f5265a632246dc10700ca486c0738f4303b65902394c6cb008a112c46d88d33192539c7ab84ff11c620c4470891f33da4b74767890d0a923d3c3c491030e514b7607b8072a2071b747a5832b00d2238c418918f333614cc03180fd25be440c767810701ce06fc0ec919121770c4c7a8490fac7e1262486d2291ea6112ccf6853321823d24cce828f25ba3d2c1508aa88c1318247a9844b33dd1826ccd810733da01942998063009a67bc0068013089e3d5c486854933ea1b742498f4b0656039c0df81db03b23d747a8868b21763d3ccf988590fda243c30459f5820e67b40328533093a17242e785cb1e863d740eb807f30925184c3a90d704e23d141958f4f1ea2072c7a580fd293167be08399ed0a66243424c84970dba17242e785cb1e963d0c7ae832b03ae153ca30490db336041ccf680650a66237c470918f21ca452c47c890d33e63d3ccf799f0b3e7041c032832130ea039c90d8f5d03aa3d0c9c894c4921b237c48699ed0a9e3d742e5868b0fda1822cf8c0fd0f121592cf7c68b1eba076c073830d064e0cac7a68f4b042a1b7413f825cb3db12ec2578ecf33d748a47a951038dae021c7a2808b1eae02247a68e950dba3d2c2a48755102213e4881862f23e558feb1f8728b3d3151c31859e7a2d63d12a76c419087a104c7a394ed03864e448a7549581125252cb3c26111a2459c0009966b3cb14dc2998f571eb2024c90659e38a1e3d4a8aed15d1e8567868ab8f42b18307a40e181c11e863d14a6998c0b3bf3a5440459dd868a10e47a359dba15e3b3acecc0a103795ffe211876b2d115b76b6e8f2b0976419ab6ec4af096a3cea6bac7f91ae936beb6e8a89affe36bc3038b3c95072a0c54486031525675e1cf912933ab01540a459d3857a4c9acc8c76306ae6642ce8d9c707ee0ff466b501b852e0a2480d59cf8bb21f422f1c5e32271673607981eeb3972af453c8135156505ce3248172b3931bec9d859c787f610041fa8c889aeb1fec3fe8d74b38b1954291551baa362ba41fd8aceb3872cdc56a83bb160567069ce8faa9f6367047d885051eb1670628385011ead66fe18991eca47b03dc91e98f4b37b0a3c61f59bb8a9a56dc37d803109595416a828e82b373070c2e78158b36f14cc34884b70ac966d61408076b1eb1404c7a59b3809a4592cd8d3d3279a0c22cd7c35706b61f6c3ef9560aaf70ffcabd59ad87de077c1f4565d954e2a6c0f68a769daf04b40bf4d2d9a5a66bc76b99ad1a5a66bc76b8ef8985f303cb2e8c2eb35f34b4145829104f23c0acd6c27f1de966ae1ff83f3176166a61fe83ff171d669e08494daa9f312ec2578f2ea65f13148394f9983da44ba7bdc36105713da60a18f6893df669c50483f713dd27464e889f29ed3194cb594a5ba4f253e47cc49cd94b6100c4e64a5b939e10144f74a2da65e28b2529c7d3224d28863fe87f91441294652885f90c06296a528ca510bfa294a518c55b0d2d28b62008097026a067a515c5830bf216a24e8c9d1146228b45158a1d1ec70af4049808d0122023c04b8f7b1ec6137c0b48a2098cb3da4632599bb33626f438d89a2939b10044e64a1f8ff61ff450f59a787ea10044f85279811a024493c54f9803200a4a7c8250ad3b5a744cf523587e648d2cd2d32f225d668e0b083b0b343106c1d8599f8cb25142bc1c08d0122475ab9fc4df2e7e18927b6c08d011e06d47b654c185ce0b8c7d2540f8ebe49c29f8c765214d3f1e15e95a8912f40bc15e9783112d0ade13482b69f33023404893f09f1f1bfc26094c09edb3db44c34f6ba81e3e3a770cf6b1f8e06447cc4ed981b6035ca0086110c1a1a1a76bc285052e0a447fa4167811a0064048802904a20c0a0b2c16502ce204a391cee10e453b5676b999f1daa0b7c76c599f85c60b9c77c599d9e921b2c7a95289819a4a229a8c3831ff53c3e8c784989def024404793509daf3b5c77b82eb1e1d666ea9989cab3331654320599784d20d5c39682b0b32b1d8c926591f8e361f8ccca52f1805e166c978991f0c716656b3d9454ac4b1c6cb1254b9859e52e4cc9c309020602bacc8c2430609636e38b98dab31f1f4c3848956b31b101440f598b8fc22b82cc4c7ef12da2084ada59878d1e071c0fa5099a1321b42cc2c39731dd660e3b58ae2b3032c341dd8adeb2ff106c220597d84d21ccacbdc54d24355a1e23996e09a430ef45514ccb842209dc12f4c61983634841188c80845f5a1c665822f18c165e691690c1060d65de1de8aa6b2eb0ef4554596f87322d8acb5c60515a5))) (q (ReplayFast.packedGroup 6 0x3d542598c3ea423019408381d933360ca4908525da4ba05628cbc06529b23d7cccd948f1ea207649db843d232e3d64486994f8a9a3d52a47c10902a2101c04082a1076951f69b28f56a36f073c189842f236e3b3c07a8293230a231420751b7839e041c9149175219602047a98f49003e46dc46088daa36f09c48bd919d11aa46dc07f85c91e96436c85582a51eae3d647af844d319146de0e7815891b70c4ca4743cd8a9a041c032809128960c9c7a880e724360c640df81d51e863d141e68857118a452ca908f492182523c7a743cda8fa1724866801f2d350d0608390bf1e9209c407f919d114222248728885231a0ab47a7842f063208441a08f4d01220c9c1e680e303aa075c46d9a031e890f361938091020e0194ca78f59121e039a1a0c107217e3d2437f8e931d2e0b7c8db8341067e0f3407e93f480f7041c03281d9065a01ea910d99b0dba48847aa5a17839e017ca52919102b646740078262a94b002400594a4b42b022410a8f3929323d24138827d23963b3ad07cf430dae172410a9a0f065a3d42d07c30d039e53f413159e5a1963b3acdbc1c3341d2606d068f428427022437d8f5500c61bc47af80e901aa034406980cd04263b3c085810733fa3d647a38f4f0a661e2418782df051645141a181c7114e3d7447e99e5336e3d6a109c21304561bec7aa86f11ebe1b5c07480d500721304148807325d2209c414882f1eae46844c0887d114a3d3c18782df058608ec1a1873f333a1e2422b8f590a1e13da4c0c1111eb22604d09c53325cb1bec7aa4981821a3d1c0888f5901d200e436b80890df63d549728981062e3d441d68f4334231754cdc5815825260524c0c05d130223a4d07cf43038a68361d68f50b417084c18a827704b968260888f590a6214cc29a8f571eaa3d7422e85e92d35454e8a98072b27704247678039021a3d1c0888f5901d2034c0e19a091e9664ec29885330bc63d5c7aa826f321a09c42e4806f22aa0562c9dc0e902123b3c0868f4734123d2c0e18039011203540698e9532763d54d05826f04e201bc4c08827062e213c7a88159074e1724b8e593b821a3d1c0848ecf038601740888f5901d212ec46e85d532763d74415980329fd682e01880d5094d178e74a85310a6614d47ab8f551eba178cc865a0983860c54a885a07909e0eb40ac8f42b40b13047af5a03a8fa3d0acffc5e91eb9479e29a91e6907b0f9484d806b03ce152c9c980e91d2a20f47a781091d9e67fcd00d5111e9567fe81a835527a60e9cae4c6f90fa120f61f2909b0a96079c9c98e95107a3d5c31a95c922761d5c88b483db3fe0f9484d854b03ce4e4c074832500be3a540458531108e23b441e8f5b24ae17747a9939d094a113427180312acb1cfc16d483d80be0f94048883d03124ee4ab2801b005e1aecb5d59ff80be4d94c1193851eae00bc7ad93b9031220f2c20c8f911ea45ecc2059fd80ca042407359fb875a45ac7a159f98796108c7a88431081967de25d84bf1eb21a6c7ad59f5879667ce0c4817eb3df071418988e8a417130414c8499241601dac01c089062e4642447c73f111d480618883151e9e48047a6538da3864e32b1ec0691d2a64ac0378f49006a085c01d803323863d4aa6bd2291ea61a74a6b8f55020e46f4b1e8f5900ca433404091750032006c1388f49237e1ca47af82a521ae0ed2b1ed80321865d8c77854d7a70a1774a6b95350c3549160318531011603ecb1e84af096e4a947a98f5b1eba020c7a794db33ca4644474883f231e46744759244b3cb06fc0e181c11e863d142ef812702c158f607d80630a62022ca6c8f4f29b658f48c899bf838a071c7a899b990163d72b20c1e502c158f6298918f3186172407d80630116536cb1e8f5d038e1a3c2ea80cb1e862474c248f450c42198ab1ed63d21ea3d22b1ec32f233a07a4b208439050e30ac405843ea48b14c404590f51e9258f47aa99b92c821a24a4580811ea6034406a84af29e2630c30f9244ac7b4e1436b86f32c7966e687a8f490a6223d4b20948b1ea64e74257855eac8309c41528f4b01fe53fe4058f50a9b70c3418783111e9a3d2c10f82a5325d4a96cf68f470d1e071c04584af1ea612e47af80831e9e013407d853300c601fc87a8271054a3d247a582110622526406584912549243e1398211062214cc03180fd01aa153c2a48f5d1eae022c4878f47038e1a3c47488f529fe12bca6d8f52ac7f10e40fa54ff8a66157ca6d939c921f67b448788e12296096aa72d9ed1e9e03f4144803900e6209c8b394e51e96539e188821104b55396cf68f4f01fa0a2401c8073104e2364297854f0a923d747ab808b318617242ea8f4330920eb47a28f51039666faa61ce95003a00c411182212986087c11580d5020e042c0848f4f0606087c7a682df1eb63d647a3869100623a5425284a70bc61bcc3578f5f05163012a61d9cf094a03548b25387a1ae5902304c217053a09ba05bc287016d12f629d99e51eb902de9c38f4b016e182405c80c501920c3c18981591e9a3d44872882d32563b3c25e8f59096e630c7ab87550846559a05bc06911be238c872883128fa66e40ab81591e8a3d1c00180b7039e0744047806f1ea23d74767810721ad18269c38f4b0c123b3c07a84bf3256209c427815702b2004406384968c13530c29984b701fa125c006917f1e8e) (q (ReplayFast.packedGroup 6 0x12ccce8aa8a08f0fc48234c2f9ebe30bc7a745cb8b96631c332891d11bd43367ae91ab1ead30be07180d101c21e6c37892870f0a4f4c9334a199d9e0a6476780f3037e28647a48039112601bc7a2882703c2213c7ae81590b921754ce48f5494333b3c0798f51185e3d542608a1900ee3d7441381e11f03213ccf34c2f9d9e03cc0f482171ea206fc37d95b7279a09c47a7843f230a10cc58788a5116e0f1c3849480943303cc0df80d101c213042ea853b1082237418983171eb23d3c7a6879d0536269617a836a921b497c7a94867a2ca3b3a109c21f1e9a085c7a480290046219c37d8213270e3d52433c5c9006212a4d088f5490b7087c7a682171e921724018802900461fac86b8f5d0baa3d5437d84a88fd70c3c7a7821332751b6eccd81110a8647e2147c109054245947af804d009666747a482a1051e2aa236cc28d1e91123e071803909a64b74413885b11b215242a78f571eba47bcc6185d50ba21b6c36c85c91e863a4c74b8161309204541d68f4528fe47a47a8440b81ee661a05bc2710aa20a94151829f0de23b3c7a78f811e9200e42478f55097614cc96e8827105a20bc8d088bf11b2213c4678877114a02dca72854f1e8e3d740e38439240502de7678f811e9e0cac3c2873f05863d344088f57089e630c272861f016e3d0c1d68f51085e0c4c205833f07960b7481a40b78b923d3c03480b70baa45ac7ad8f5d1e8a0784c6286870d3a044a247c0390de215442a690b5091e3d4c39f84c725ba209c8d088cf05863d344088f571f6214c422684e2891f0cac2a6878488a700741374451897267c21b3c07b1e8e03ec03283670dae1b747af92451eae11440848f4f062210e4a90890d111111462a48093065a435c0738f5d03be17547a2808723ee26947a6831132a63d3a1b3c21100f63d1c0e1806504be2224872890d02b2453c21c85d527223d3c7ae808f0212435a041c08301fa3d4403d8f4703860d9c7a5845111124394d08815888a3084408580652a42481412f830d06223d3436e85431e9e3d7c9c982ad083e474a1b3c07b1e8e070c7498e9706520d9c15082a51e9e3d7c21c999b241a3d742ea815910ae216445b88e3078e0f043f583910726114c36c870f08a2125a229c49f08a611421b3c329021601ec7a381c3251242cc8b2920d1ea600747ae844b04de175436b848e810703f47a8807b1e8e070c138828f04ea0a1c9448f5f1e963d3c0418329021245947a984bd003a112c13786d706ce3d649068f5d0baa123ea64815886cf1f1474a83a70fa2020c7a9844b065212f4084807b1e8e4a240e18065248a12bc7ab849911be43940ac914f29da17549c8991306ce3d740f08547069903f603d8f470386018c07e8f590a6603ec2478f4b064609c414782871ebe3d3c084831d22ca0074c97432380c601ec7a381c30a6603ec2478f4b0862101c48688df1432215c8bd88c5116e21d4c0183c103de3d341c9821f064610340b1808701960c4c7a782a13002525c36b86f10eaa3d7c7ab84b9089e1262206c19d10ce4664985840c943301ec7a381c300c605648a785d500124e447ae80cb011e07841898f4f02124862486c07b1e8e03ec0e18e931d2e439443b88b522d607bc1e084031431123e10882750632096c444919d21ca4644004914e81fb01ec7a38431038603f47a5821104ea0c6412d90cd111103f603d8f47080e03f47a990b304e20a847a7843f091e03e418984310456070c16e8303243a0aec450889d114645ec45988bf10ee45ac1e0840903de0e4c988448f81f209c4218840703860544134848f1e9a40d41c183b0891f018c16f9919193a123c65340fd80f63d1c218840704560e9407e82a5242a10fc7a78287045630bc18187298de24f4a07ec07b1e8e10c42038f5f051e12cc3658c3f1b360a8421f40b78b9e02da03dd229001e53ac13380fd1eaa243403d8f5f053a3d243948f59333601948cb8f4303ae620a8cbc00f29d60a747a48f5301fa3d54225807b1ebe12cc032890d0e523d64ccd826725c63d7429d92111ea2074c1508f4f085e0c4c2ea849711be4336461840e921b09c403d8f5f020e0a3c1e6d1cb1e9103f6083807b1ebe666c00780fd065665ea07ecf4301fa53aa1a0da19216103f600792111ea20a848db8f4e801f01ec7af81071e9653ac13883411eb648a40078f55079a43348ba8f4d003e00d47a4999d042a4a54b4d86d70bc2220c7a1888510fa08ec16f91971e9d003e1a08f5b29ae3d749148f5329d609c47a5807b1ebe666c08380650dba12cc225853b093223848c7914b11f2220c7a68327001e3d0c0eb921b310615247ac8f57121a3d3c07e878931e9003e7a594eb04e201ec7af86dd06823d6c9148f530966112ca6b8f5d0a761264470914b11be439412f800f29890d0603d8f5f24523d4c264810722ea6674590407bb3d63d5403d83411ea15fdebfb8160b433007c8b259eb820e53bc996c01f21950d069968f4b068253aa03dd2111e9653ac15582ad1e923d3c03d8543121e3d62a47d5211e914846083948f22ca0ca40ec810700ca09c414e82a51e923d7cccd921101ce3d542a18f590e531ca4cf5548f865207640328019009601347a48f53291e09c41528f5f24223d5439498831eb1523e00e832904de523cd01c6f11ebd523e0268f5300963d24908999d051e) (ReplayFast.packedGroup 6 0xc447a781531ea203747ac80f51e8e14cc07d88dd1d9e057c7a590c11e9209d41b3415381ba3d6407a8f470a6603ec46e8ecf02be3d2c0688319342e1b747af90bf01fb03f47a440f581ba3d64299815f1e96003c0ea81db03b23b3c7a28f5d1ea203dc2ea897881bb057c7a580f51ebe0a0c4cc81531e9e03d47af80dd1d9e057c7a580d121823d24108822104bd266606e8ecf00f63d1c0af8f4b037e222487288c313323d0c8b58f4503be3d4418c91c484434cb4110499982be3d2c0f18f51063207747a280dd1d9e054c7a790c11e92084444488c3110a21f407a8f5f00f63d1c0df80d101c2484c8658431110e667400e803508123d34ca4823a84431b5c36e90b11ea9054e0af80dd1d9e03d41108153065e0ac2110c0d122e9054e06e822081eb0374767807b1e8e057c7a58e9502a63d3c18880f901e9054e07180d101c20ab43d2836b0afa4254c9240f582a63d748448999010e00247a281dd1e86411c07a415382a607947a1415383c23d140f38f5102be3d2c0a9904790aa411a844c53b21123d52823c15f1e960374767922b291d266606e8ecf24563d240af8f4b00c206fc422914b02be54847a540f5837e453a06ec0f51ea2078c0ef8f431e8a0374872916a81bb03747af80f51ea2079c7ae81df03b23d1c07989991eaa42247a2808702be3d2c03081bf105a47447a490470195422629c8f679ece3d5a823c15f1e96038418a8311208d266607a8f5103be3d1404381d91e8e03cc0f38f5d03c63d0c9c880dd1ebe057c7a581bf01c214ec2ea94c5297a60848728f4f062a20b47a691d10dea3d2207ac0dd1ebe057c7a581bf01c6034418c80f51e8607740f281d71e8a3d747a3808701e626647a787a50862422443881f50d1215f2844c15f1e9601840df93c111d23d5c29d8f551ecf1174a77499981ea3d0c0eb8f4701e603747af815f1e9606fc07180d104fa10cc4cc81f50d1250a24ccc0f51e86075c7a380f303ba3d1404381e51eba057c7a5831900c206fc438887711d24b5c29d86d7236e3d5207ac15f1e960c640df80f513323d1c079951081eb057c7a5885722960a040af8f4b01ba3d7c0df80e11ece03fc90280f51e92411e7a68f4f0deb0bd48af40dd82be3d2c14280dd01e63d1c0eb81d503b23d0c7a28f5113324a9c42b90e5000a452c41690470dae6532109c79d0af903768e9815f1e960a140df80dd1eaa1b74260990706323d44109817ba2aa01da06ec17b1eae022c0af8f4b050a48447ae91d3037e038c06e80d71d2a48247ad9219239247440378f531e9200d4002925f08aa42dc2ec86d70dea1f4484494992d6a0c547a793af1e994866045815f1e96209c415884f277e26747a8520982be3d2c14292111eba135403b88271056213c9df8f5103c6077c7a18f450b9a4e44c5f417b88ba057c7a582852422038c0708e9526ca436c36b92091ea600ec2668073104e459c4418f4d0eaa43cc9e1859502f6485611282daa413436c287970f2822120a8e9c15f1e960a1407180d1017648447ae853b0a723d547ab845d23a613349b28f530a1e5c3cc4a8578a3a702ec9088f5d0a763d548e99208a423057c7a581bf03ca079c7a18f671ea1474e8b380c902be3d2c8e986d704c1474e42780bb02be3d2c0df91d31ea246dc7ae81e51ece3d0a8e9c1d903c6077c0f38f471e864e447ae89650a721724c868f56a36f14e4a3e5197899a13047a98f550df642da8bcc0e301a215f2617c0f901ea236e7a3807b1d9d08b63c3857c842706fc0f181df03ce3d0c9c8924b1eb9059618782df22d1057e109826902ca3b3c0af829b053e3d3c7af80f511b6209c96f993d1ea6134c260822d1eb1236e109815f05363d3c0df88bf109e267446d8f5082bf0594767821304d246dc7a48039185e3d3c1518f5f208e209c427899d02bd411e037807501ee13342608f5914333d4c116d0b71ea9057e7a8816504263d246178f4f05463d7c7678039236e06fc42789991e8e03cc2188a1929d23d0c416815f10ee22d40fa90e9078e1a24116499983ae07544cc4c2f82ca3b3c01c91b7037e03d40378827117e213c4ce82351ea126760f181df1333679c7a1423581ea10bc18991cd08120b7416f899882cb084c13491b700f60a9415081651e86634c11a49999e9a0f2c81a423580f63d1c7a784391ebe06fc11a85c902b2215c45b83c7161e1c3c580423580f63d1c7a7843901c608d47a281df03c210fc7ae8b070baa124e2558f54846b01ec7a3843901f2046c8b591b310ae1a2445b83c721d208b63f3861b1eb50596109829d074a09a403d8f4705423d3c21c80f91e9246dc0df80e31d2a078c0ee991d0756057c7a88f45036a26645688b0714fe5c744ce8b0f06263d5424a849322f24a6c116823502c908868e98ece8427084c0eb8f4703ca078c7a891b70862514454d4213a36e465c068801d22ca08841098f42844346dc8cb8f4703b23d440ea8f45236e088410f90471e99084e76791b701e6465c10b821f1e923d3401c806f104e20bc42788a504263d4450c9523185d084e0df81df04264e440aa520d80723d22901c0e301a253548b251f7923e3d7a8dbd1b704e2474e0688080a36f038476791b71ebe474c9e286d8a3a7680c8dbc2991d9d465e070826f0de23d7cadb8f5501a2465c76784c11539465e7af91652916))))) (q (q (q (ReplayFast.packedGroup 6 0xcac00782930872461446299f91332453c872882d00ee64ac8cb8f491ebe1bc49e2499983860454001939133e646ea147c03904e203ec00782a31ebe666c2698f3900e647e4413810d06aa22fc46c884f1e8e42bc7a181c3051e00444cc993b1e9a67e481a50af9e8e0eb47a881c5086267e42079035208f0c5c7a6428f9e8e070c8a7411b839e20ac02f80fb30063d34048882711b2003c00480110006046c474831906263d2c7a7828f1d9e26649e993cd04e20a8c7a48f5f1e7247e4206810d1e8d3ce62a6848f1ea9103641688b5104e22fc0e7843125320f041c9840c851f0a849e986f1051d28d60e7805f01f6267451a8827105623644278159229e172400899bb1eaa14cc4ac98030dae4f4c7a64a3581f63a54c4c8f53238601c425d84d309a23d547af8f5b0f8a1bccce784a8933b073c00380030072453c7a48859279a238c4ccc6d712b24b9247bc061042a022407d8281257a48147a2919d277e600c7ae81cf1e86049c8df88dda4a63d6a469cf4d104e459c95146f586361bd2468c27d317901f62a6800f064267f400c999b00fa3d7a448d99b1ebd03e618880f90386084412e88851112452c469891d11223d7429a947b0d1e52540458f4d1eae1d5486d90f30b92187c33048918a9a17749c291ab24ae12943778f571ea61124c648f5e907b0444a4e4631864246922a9c0f300e1149e446916711c6209c24c800700e90b5e00786d705ae3d2c18e82a30a9e517a16bc2d71d9e1b5c29980fb00c6003c2a783210f0a202c39f8f5106ce47fc0738f4d011e08544488f4486cf0c640338f43039e544216bc00f00f60ab47a39289248a3d5c2a3822d864267f20bdc0d30a8e1e4c3aa8631044a0c2c16a40f58a82042c07a8f5b0d3615f43cc817a83cb022416f914482f73d7c03285410216003cccd80f51eb61a6c990857c81eb042c2a080dd1eaa01ec7a38065001e05ec7af999b01ce07947a780f910160cac1938f511e963d340e2843301ea1b744418889233a21dc45081f5322e1a24116425f90860ac20f2c0650a82042c0078f5f33364a120bdc10b0a820194007817b1e9e0ab4944928482f748ac7a4810b0a8201ec7a380f902f642cc13882a51e9610e440587991ea215f40e280ff0d1264a4444417ba456042c2a080dd1eaa01940078f53096205ec7ab809301ce01ec7a38439065e3d244058327087e3d34181982a837f149c24b417b81ba3d547a984b129b601ec7a380f9065e48ac7a4810b0a820194007828702f663141528f4d06060b7c5fe417b9eaa14dc045806300f63d1c7a5880b1ea2071416b80fe81bb037400f817b1ebe42bc00f807d1e9e536c03d8f4701f211747ab808b08aa3d4c22f802f1d2a3d642928fb10a6206fc7ad86910986157c51a88f711ea23ac47499ef29e2070c0e08f510c3e3d0c7a2884d2bee61120dfc6ef270905ee06e845d08aa3d4c0bd8f590a4a3ec4baf417b81ba042c99640ddb04603740afc6fb1e950376c1180dd0dde3d7a06ec17b01ba3d642a5807b1e8e003cccd80f502be0c3418899fd1e9d057ec1186d70a9612942e485e91e86070c0af8f5101f65254c4b8f4d107a3d120bdc07b1e8e152c25285e91e86070c2e498230dae0324a778f5f01ea49720afd4fd329903d613c827f1e9243047a740dd80f63d1c2a584a50bd23d0c0e185c930461b5c032800f021653bc7af999b01ce056419388571e9a452ca3a400f837e057c7a580dd1eb203ec007825f1d9e01ec7a380f51eba07940f381e11e863d447a293910632021c8c3855302f503d612f8ecf001e03747ac80fb01ea3d540af8f4b037e038c068853522ea432c7a4801f009a129c7a986d7098a0d9c79c91f684bf003c06e8f5901ea3d5407184c709a63d4c9418f5e844353bc7af400f81ba3d6400785311eae14d47ae80f51eaa08848d58f5a844303747ac800f0a6a3d740f38f5103ca3d0c0ed8f4703c24e4407d869102f710c48d9400f81ba3d6407d8221001e3d1c0bd8ecf11a23d440f18f4303ce3d7434781df27223d140af8f4b22d646cc42b843922963d3c8608f49042209d412f48d181ba3d6407d822102f63b3c1b3800f1e8e057c7a58061037e0c64065887711a23d0c0f28f5d0d1e236e21881f491a3057c7a580dd1eb203ec1b381bf063203d47aa9a1711a21724138920286cf03747ac80fb01ea3d540af8f4b01c6022c04380bf1eae3d1422e81dd03be3d0c7a89a170b9212920bdc0dd1eb203ec0bd8087000200247a281dd03be3d0c7a89529259505ee06e8f5901f608840af8f4b037e0d9c7af828523f60c640bd4367801e3d1c06e8f5901f603d47aa815f1e96038c37790b51ea60d9c18c831506223d447a68f4f03ce654c7ae98991f621a3c8f2436781ba3d6407d822102be3d2c0df91fc801f03747ac80fb02be3d2c0df800f03ae07647678f432b4a3d4207dc0f701f6236a141c07b1e8d088636b82211d9e03d47aa80e301a24cb425342218dae03d47aa815f1e9606fc0718221094e4d9422a8f571ea6022c01d828123d908860af8f4b063209640bdcf5102f626720eac281004903d607a8f4303c607944064153895e49b207ac0dd1eb214cc0af8f4b037e03d47a380fb02a617547ae81e703c23d447a293910632021c8c3415381ba3d6407a8f4701f614cc0a98f5103be3d14c4b815f1e96) (q (ReplayFast.packedGroup 6 0x3a5436b92bb27ee3d547af827f2176222c12e46678c3e13f47ab449584e209f443341cb90863d62065c0c301a6049c7a28021004e07340e58f5d21ae3d42061c6f7004e008400786db01ce03a424a8f5101863d2c03081271e8a021c095812901060454017802d1d2a202c3e88f5d039a25647ab85390c42032c422884710c224748a588ed28fe199c1e585c911460b6c9028f4c91471cfc35d84e50952113c7aa46f7804e1b6c0618f4b025604a40178e9511863d7c37b86eb1ea91bde01380c31e961b6c4618f5f1d2a1bdc7a6812902564fdc017802d21e64ae237bc02f024e04a409586db004e008400780e71d2a030c7a588c31ebe4fdc45180e9092a3d440308f45010e020c08a87d110163d740e680cb108e218448e88ed0dee3d5c4acc75121cd1bde0e68e931d2e113c310947f09ca0f441ec874123b6199a36dc4951ea2030c7a58061024e3d140438083022a006c0138e931d2e0354297828f0dee3d342a68f55244e153c2a48f591eba3d5c0e68363089e032c8c88861231e51fc36d98c307a20f6436f86e123b11d4e1408ece8def049c7a286f7039a153c7ae46f78a5e030c7a58061024e3d1404380830196211c43088ed017d1b6e06a895933c902fe2978115005a15342a785491eaa3d747ab862128fe113c05f449581863d2c03081271e8a021c0948083022a00b420381cb051e1bdc43084950a5e15342a78549108e3d547ae8f5711da1884a3f844f07ae1b6c27244958dee218414781271e8a101c0618f4b025604a4013802d1d2a1d4c36b92bb27ee3d547af88c3217612547a650bb8396020c08a802f042a0f5ca4a888302de14dc442861f1eae463427e873f0589230e007827f050a3d3ccfe8ece892b1ddc24a4753805e0a3c0938f4501863d2c094812b004e008400780e711461bdc4618407005a1d4c24a92ed1e991d4e0308e950e7e1f443a990baa1cf13f427b86470c7542eebf38f4c91473a544518f5d0a7614e47aa8f57208f12a485887d091473a544288f550a663d6445185371ead228e82385710ed65baa428c5e909511bde14781271e8a072c0618f4b00c2021c0958129010600bc74a80cb10a23d7437b85330a623d547ab85e92576643237bc02f025204ac0938f450396021c04180c31e96018414780cb004e0084007852f01ce21447ae88a31112101c0168e951eb24e6c907810b1e8e3d3c767843304fa0d143c386f71eaa14dc7ab90470dae220c7a687550929411e3c289738ea21f4237bce950ded214674a853b1eaa1bde95d9294851f0084013800f051d1b6e39f8f4d092b0fac16d40c3825604a474a949b0042009c00780c3051f03a407d80e70a863d62061c02d04de09c40618f5500c6049c7a283ad1ea2072c094812b1d2a1f440438083051e3d642998845118a125421784311e9e3d1c9e682a133da3d24767803923d912560e58083005a48c42048f4d07961d4cac7428f824e3d141d68f5101863d54016826f04e2018c0e5815d010e020c0108027001e620c2a18f4701ce10c4088810b323a3b3c5878b07092a12448a140c3825204ac74a87d102ba00bc37c84a8817f13941e5956481730a840858f4f1eb21e2425c8b268107030c3bb83870dee3d54061873f017e032406280b9061a0454017801b0042009c0168e9504de09c41478f4f061e0c4c7a68f510ea61d541d687d11eae3d0c846812f089e3d1436d8ecf053a3d24cfd885111d6020c24484e3273a3d6236dd14f1126439401c882d1e9201dc9e29a04851f003c9e682a105463d247678f5f051e1b6c7ac4865805e1bec3a8838712e212a240ac3e51e891bde05f802f0df64a52331c4231ea1198633181548187045406185430a9a153c2a48f591eaa3d747ab83630cc23d0c2ea94c50cc7439cc614661817e3a54093812b075a3d44be3904686c712ec9528ece862f25cc7a140c3817e032405c830d005e006c0108027005a003c74a80e701860b6c7a6830f062e3d3c7a899fd1d9e0a0c36b86f10dee1bec7af8f552d760eb49058299025e3d0c00388931e890a0e3c2836304dd030e013830d0042003c07380bf005e006c0168e952d6a030ca4d878504de0d8c21190bb1e9d030e186802d025e108ca4b9664817f02e41868115005e006c0108027005a003c7a5831906220c547a88f4f1e9a45147ac80bf276e67f47a38ecf01860f2cb5a83e51e8a0a0c16a950f069a3d244058785007209dc7ae868f0cc2167427e8f5723a2614ca3f46618dae032405c8e950fa24aec9fb8f551ebe12ec974948d1eae13fca3542839e960c647a899b91e960c547a687551eae1cfc18c8f5101860f947a283cb06223d3c01380bf00424edc7a391451eb203240628115005e1a3c310947f10ca23b446384e50cc2113c2e4969b1ea9030e7a583111e9e003c013830d017e67f476783191ea200849db8f47228a3d6418a8f4d019202e4017802d1d2a0b6c3a9838712e2202c87987771eba04ac2548f43313e3d5205fcf4b0a923d5c2a68f55089e153c7ae8021228a3d6418a8f4d06223d3c18c8f510192031406180bf061a0454016877d05aa0b6c17a83cb07ca3d247a282110c4251fc42f8865102a231c01c86631d9e1a3c1415145801e150c90050f38ea61f42858c5490ea24f0a857c3212642039c1b78f398a9e5142036cf4701d23d3c03681130386) (ReplayFast.packedGroup 6 0x422407992d9324e3d4a25ec281097e54ac7a9850f1eae14dc22784990a4e238c44188311e9a01d437a920c892b15e4326857c82bf3d7c2a1811125aa1e6474a815f0af215f43ae86a082df5054308873282db0a8ca2f415f9ebe1e640add0c50e65055e010800f24d5030e18e95b71eaa09bc22586d700d2003c3788f5f0186666c095c2631eb1030e07d8533241502fe0b08f4281773b3c05d80c70192030c08a800f017e0c849074115804200a400c802b0126666c7ab8f5f0a6e3d543779488818701a4d0040bf9e8e3b3c7a780bf0a5e003c07380c300da3d2a061c0bb018e0324a8840bf8656258c7a540219d2a00bc0958f55017e3d14096812f004214bc29d85371eba3d5c31a897309f900860ab8f5d004230bc0b6808386423d3a010c0c31e86055c7ae828f01863d0c041811502de008404483271e9900861908f4f01a600847a580c31e86017c041801b232246741938f4d092a4812010c32b02ae3d740618f43010604540b6802102be0a3c0ad402182ae3d740b680c31e86020c08a80211d9e01ec7a381c302df057c8c3402181863d0c2e4802102ae3d740b68083022a05bc8c3828f839e53fa0b7c12b1eaa12ec0ab8f5d017e3d14017800f011600047ab80710a8e18d427a88310d0e13fc47e86890abd00860ab8f5d02da02fc7a2812b1eaa030c7a18083022a0084013800f1eb24b8c2a08f4701ce070c0858ecf02de17242e78f5b0d361a1c31a8f57011645ca0b7c1571eba02fc7a2812b1eaa030c7a18083022a056c420808b096a3d5c7a98635215905b60108027001e03a407d80e70a823d620abc1571e9605b419480c31e8607440958f550baa02fc7a2812f025a020c08a8e95051e056c044808b1e9a3d5c1f295670eae1f420b6c0c3017e3d1409683b082af055c7a7832102da057e05f8f45005e00b4044808b1e9a057c7ab416d82ae3d3c190828f01863d0c0e8812b1eaa1754041811502b5055e0618f4303a204ac7aa85d50106045461781571d9e01ec7a3815b005a02240458f4d1eae05b43aa958e82db02fc7a2812b1eaa030c7a1811507960f947a894c522924b820abcc2f02ad057e2a4875505b605f427e415781863d0c04181d12a21032e97a9905093d02fe05f81571e96030c7a181c90106009c0078321051e032ccfe95111d9d032e0618f430392021c0958f5500be020c29785490a9e150c4238f571eba3d64471844f0baa0d8c24b40bf9e9e032c0ab8f4b02563d540618f430042009c00780bf1ea2057c2978533097a05bc073415f9e9e02fc7a88c2f01863d0c0e4808702563d5404181153422056a05fc0cb185e055c7a580c31e860724043812b1eaa017c041802d001e18c441f884512f2057c0b6885d11d623142e485d50b9e3d341e58f5d1eb602fc16d873f0eaa3d5c22784e50c3e1a1c34e840f08663d1a318c12b1eaa030c7a18021004e003c297853301ce3d64085816fa7363b3c4b18f46819730bc0ab8f4b01863d0c0e4812b1eaa020c08a802f01ca0cb41938f511e9a0f5c065815f02de14dc30f8f570efe13f2204d1ef1ead055e0108027001e055c07480fb185e3d643188f4e82af021c0618f430392020c02f815702563d540618f430042009c007852f0a7614cc7ae8f590656620c90780e7021601b4767416d82563d540618f43010e072408a808302b6173c7ad85d51eba017c42288c5107e217494d840902da3d1c21681892335057e0958f5501863d0c04381c9022a020c0ad85cf1eb617547ae805f108a231441f885d24f60f5c9188189253610b48cd8f4682af04548be415585023d2a095c12b0a963d740618f430a5e074429f8f5901f6045404185451eae022c8c3412b803604ac7ac99db0cce3d3c01784a50b92129c0618f43022a055c2ee8f5d03a205548728c2f0dae020cc9c815e82af199c7a78c2f005e129c36b84a501063d6c0ab90e5105a64e47a586f31ebe1354c9e466782563d640108027001e098e0888630825700bc25386d7094a020c07d86671eba17747ad80dd1d9e1b6c0ab84d11e9e215c872812b229620b47a58071000a098a36dc02f094a199c7ae85dd1eb6020c0ab885721ca452c268882d05060b147a5466781f600bc25386d7094a16642e480c31e86020c08a8e9503a214d40ad8087294a3d147a5812d2b910a0e6179899327a3d4c8828f5e8257009c016800f1d2a0a0c18e91f912d604ac7ac42c1858201ca162c27d11a20b06002825a82af030c7a181150b92055a141c0c31e8604540178283063a0c7c18d8f4b1ea23d3425284a70b921b5ca39885528e90a0e0618f43010604540178021004e003c74a80e712d667f4074810d1eb23b3c7a381c3229e461c8728087000220b47a28071025a04bc26986eb1ebd04ae2988f570df621941414129ab92129a065c863118a225442f919d042a0b0412d83352461030e0418115005e3a54093812902563d1404380c301960c84196832706563d3c7a88f4d1e9630bc1eb80610db60b147aa88511eba411c7ab947f0a724582162c0c306423d3c1958f4b04f60c9c7a6920501860cac7a58061024e3d141968f51064e3d341eb821506423d3c61780cb01ca021c0418115005e22148ce918d10ba4644162816f0a6e1cfc33346db81860cac7a583271e9a08541908f4f185e0cb47a880e5024e3d1409581290106))) (q (ReplayFast.packedGroup 6 0x3c74a84ad038e07140e08f5d1ea23d142f48f55248a3d5c2a398c10c6a13d489d83e328f112b6256891e845b152411645658042003c0b044ad881a536c03d8f47095a3d5421c85539e8e03ec2a88021001e05842f085e91eba1abc29a89b713664562256c07b1e8e49147ab8021095a3d4c032804d1ffa14cc03180fb001e3a5421c8553096e3d6c87a948b02c23d2413885db323208947a6455380f63d1c9228f57095a3d4c22b804d012614cc031840d29b6019407d8021001e3a542a9800d11d223d42a4855f09fe0584a35984f09e9103603d8f4700421a3c348840c8aa701ec7a38439004214cc0078553231e49ac24b455381f621d40fa44ad8a66018ca6d807b1e8e03ec010800f095e112c87a81611e92172424b88e1231e452c8c88439050e548451389df1f2a3d2a1b1c533095e48e2161c5330102522c03f80d31ea60074257844b04de1b5c24c42c180f63d1c29985490a9e3d5c7ae9245254a1a3ccf88f5e82af3d547a5815705863d220abc31100c603ec29780d50a92153c7ab8f5d01160d8c0ab9907108a23a436e914b104e3d7c16090bf1d9d055e0e381d11e8e3d0c03d81571d9e630c47088e3229620c416042c386220cbc2a48f570a9e3d741b1808b01f614bc4878ecf007253948f6828f838e3d1a0f2c5491eae153c7ae8363089e022c107806301f614bc7498e9704ae085c10f8f491e9a0c3c16f828303ca21148c893c70f1222548c782c3092e12643a085d30ba217549778f4307a66832141c1d103a626020b6c54d02f6003c0b6416f801e152c0b7831d02f605b6293816d112105be9c28f5b09a2152c7a7816f095a17242f48f430506209c427828f02b105be018816f04e260020b7c4551ea600ec22e8f57270a3d6c268854b01f601cc195816e8a4f003c0bd91f8878f0a641468f5f1e921bc49e641ef87964b820b2cf4d03d23d3c2a98f510866178c2b28f4f0aa63d4421999b703d230bc010800f087e149c134826715d22c3c1eb8f4502fe06240f7887510f222cc4528165078d178e7a88f4d011e3d14b3283d7087e28722a9d9b7185e008419483ad074e154c7a184390bc658f44c682691381178e0078827109e453c21189988b9f09a47a78439052666dc6178021001e02442e785e31ea20eb41d38f432c7a2c3c4138413109e26648a745e384d23d3c2e7843903d2101c21f8b0e8b9f0244132826704d210e41498c2f0aa63d44189856505a60b748b491cd11423d2441588b3278a01dc1e3870f1ebd1596617802107960e0c97088c1105658f22a9c439052666dc0f48c2f00420eb41d38f43230a229445b83c702ca3d347b6963d104e20b4427887722d66734a668f4482cb1b5c21c8c2f322e05943848f49278a3d7a293cf4f08720a4c0f48407087e2a6a0bdd3cd1e9200e40868f4702223d6402e80e901a666dc0bd828d1ebe01bc151882b04de4f4c2f18f4d300664ec4c0417b82223d640868f47279a3d2407480210522134c03b882d10ee22d40bd8f43075a3d4421890e9081610367ad91bf1eb905ee07481111eb2134c9e68f49052201dc413884f021a3d1c01c993b22d63d347a2840d27a6087c7a88355270502fe37f85f30fda1fdc5944011897e034c7af93c51e92138c41388d9017e12fc0698f5f278a3d24271883111fa209c42791a1105601b47ac853300c603a4c6184971eae1124008817b021a654c7a38f4d12ca66dcc01898082f73d2406a80d31e9e05ec3c28811219d05ee7a78f4901d2035474a87870aca158434584ff1eba13dc0bd90ce89c700e4074855300e63d1c144810d1e9d02fe010800f0b92173c05f44bd84fa30bc8f843c188aa67c411042359e86073ccf0416f904e233c29890b51ea64e7401d923d089a138c3c398ac82bf12fc2658a1882b742dc7a940f386561bc4a2f406d81e63d3c7af855102be033406780d32736042c7a38ecf00da3d2c0ad8f4d337e0c441498439185e3a4c74b816f1ea600eca7491bb105a20bc45a88a507820d1420193f482df0c4461792971e920864149805d0872008402c8ffd00663d5c22a808b1eaa14dc8a3884505ba2314cfc82d282b703cc7a785511ebe057c9cd8f4702163b3c0368f4b12c63d0c0ad8311052601746178089004246fc7ae9089038e467a0adc55102be4e6c0858f5b0f323b3c0368f4b1e9e0a4c7a3843902b61b5c3778f55097e54b45809089337210fa036cf4f1e8e034c61786f1278a3d24c958827117e66dc03682351301057e7a787990a86003c0af8f5b0a4e12f407380911e9a05bc7a586f102b512f67ad806500d63b3c7aa84bf134105be13d8f5b185e1e6430f9167097a209c21c8f4700f605ba30fc8830dae056a25ec27b062230bc25e4527985e0c34196832706563d447a68f4b085e09ec90284bda33a459c4508827067e0b7c7a4922b02df3b3c03b84cb097e3d4c7aa845529dd057e3cc85430afa15e47a78c2f001e1a6c3538f5d1e8e42240e38439097a3d2c030827b02be1b5c293816f065a0c9c7a88f4d22de600a0b7c78502de039a293c06500ce143e8ae8ece897b3d3c617800f00d20cac378945f318a0a7c3c28271111d057e617800f062209ecd0a99671e9a3b3c048832700ca039a079cf5f0f32150c74a811102be1b5c41e86f10dde3b3c7a58f550af215f424a84bd1eb61a6c3538f5d1e8e) (q (ReplayFast.packedGroup 6 0x3d740e5831329fd072e0e184b90a66018c0e588d911d2003424c41cb8f12477207cc07d1eaa06fc7af810b1eb212e429981091e9e03a406a80d301fa1b5cccd807b1e8e230c18881f501f103f603e8f55037e3d7cccd807b1e8e03f47a586dd0396034c06a80e90212042c4618f4f1eb203e41888533097207d62068ee3320d072e03e8f55037e3d7c07e8f4b0dba666c03d8f4700ca003c0e581ef1e9e098c190822d1eb2039c7ab85330972153c2278f5d093242f44bf41ef9e9601f40df8f5f33360194007827f03de039c2a181571eb107be0df8f5f04fe01f47aa86dd00f63d1c193832d1e9a3d4444190ef12f9072e03e8f55037e3d7c07e8f4b0dba020cccd807b1e8e019400780b91e9e1e2413f8f590a86039c1968f51086610fc61840b980fa3d5404181bf1ebe666c03d8f4700ca003c1318321045a3d640738f5701f614cc25c854f089e3d7424c868f231e23e405c855e81fb020c03d8f4706564f4cc008609336e3d3400e8f4922ca022403e8f5500c606fc7af80e90212042c7a78f59061e0b7c14585332f3501f604180fd039607d47a4807d1e96530cc00407d837e3d7c03e8f4f03ea3d2414581ef11f24674a7341f5839606fc7af807d1e9e03f40858f590f12034c3048f4b062209fc0f788fb114a09ca0f7c1cb037e3d7c03e8f4f01fa042c7ac8789185e15340f784a683e767fc7a141cb837e3d7c03e8f4f01fa042c7ac8789185e666c03280210dae1bec7a5831104fe072c45088a7233a23f412e820f04223d24025803303df115422e8f531eae1314c7a41cb80fa3d3c0df8f5f0df63d2c13f831101fa042c7ac878904e503f603e8f4f0a9a020c0df8f5f333601ec7a38065001e039c186832b064e0cb47a58f4d1ea209fc10a80fd0dae09748ce88a12a460f3207ec07b1e8e0cb47a883271e9a01f47a781bf1ebe0cac7a5827f010603f47ac878912fa45bc450412b85be0d0a07ec10b068103d68598f530966020c859810b037e3d7c8e58f49333a66f205cd9b32739020e0df8f5f3336019400780b91e9e020c07d812a8183524489d408381723d3c1538f4905423d2c108810904e206fc7af999b00ca003c04199fd0a5e03048a283191eb23d4403e822d24423d547ab84b9089e527c24c40c1837e3d7cccd800f01723d3c04199fd0a5e0a847a5827100f63d1c032826300fa153c7ac8f551eba12e436e81c7320d020e04180b9837e3d7cccd806501723d64085800f018214fc073832f065603d415840dd83de05fa060c0b91eb2042c6178271037e3d7cccd807b1e8e0194010800f1eaa0374060854301ce0cac193832d1e963d347a88089042a220c21981c52932222429b853b10ee3d5c7ae81f30312532c4438f4481eb02e40e540c18d12030206ec10b037e3d7cccd8065001e1b747a5832b234903067aa80c11e8602e47ac810b04e206fc7af999b00ca003c07a80dd0112022c7a68f570a7a551207ac53b01e9037603d8f4701ba3d441898063021630bccf7889d04e61e1cb4f40dd821606fc7af999b244d03060608f5101ba0a7407e40dd82a20ed2060c0b91eb20cbc0df825f001e019408581bf1ebe666c19491a4817309c403d8f4701823d2c21c82c31e86070c06e80b91ea903760df8f5f0f1230bc03d8f4701ba07d443a887922f62294c8b897d068e3d347a882dd043e4e0ccfd8f4481bb01ec7a3868f01b902e60608f4b00f63d1c1618f43038610e414e8f49185e09c40df8f5f3336019425c83231ea20d143478f5d21ae02e49988b00868b12e429981f510f667c2161c07b1e8e03047a58439037e3d7c3c48271081a66dc1d68f51062625f42a988a71eaa23f42998450818306fc7af878904e201ec7a38021001e0c440608f43081a03e47aa8273114e23f4a498f5b099e25fc9598f5c84e730bc03d99dc81f30c4429984b90dba67c447c918f233a4982060c311185e09c40df8f5f00f63d1c0e180c11eaa14cc25c994a818309cc03d8f4703860c4403081bf1ebe1e246178271018203e47ad91df0a6214d486640f9818201ec7a381c3062201840df8f5f0f1230bc26791e701bb03747ae40c180f63d1c0e1831100c230bc0df8f5f011603040058f5708ba151407c8f5b099e67c447c9841233a1724920825c81f3022c7ab845d00f63d1c0df8f5f333601940108e9521b64d942ec86d7312603e47a4427380f63d1c0e181bf1ebe003c344868f0d223d747ad82730116021c0608f571e8a151c31a86870b9217747798f5484e701ec7a3868f1eba070c1888061037e3d7c3c48c2f04e210e406e83451eaa478444e41bf80f63d1c2568f4300be070c30f8f5901f606fc13882ad054a0aac7a78f4b1e92536c21c9521111246748a590e510ee22848a785e3068a00242aa8844837f06fc7aa94ef003e01fa0dfc61f1eb201ec7a392451eae15242568f430042003c0df85c90baa3d7413980871e8a532c31a92db0d0d09ce03d8f47095a3d0c30f8f5901f602047a794db0a66070c02f9191231e18c454e82c321ea3d2c1398f488c63187c3188f58837f01ec7a384ad1e86187c7ac80fb01023d3ca6d853322fe02047a794db095a3d0c30f8f590a6601ec7a381c301f600340df8631895e522c7a940818212020230fc6ff00d912b637f84ad00da3d622f1cc2f2c7d03d607a8f5c895b159403d8f470042) (ReplayFast.packedGroup 6 0xc4413e8021001e073c7a1825b111a459c41388d1000e05842e492aa80070cac001406582de3d72001c0031eb201a4036800f33364692001c069004630bc0268ecf00ba003c0328f5f33360a5c3c484d301ce14bc2a68f550a9e15247ae8f570506022c0018f43075a626c7a840038baa1984c61800311c620c403e40658de201947aa8023009a3b3c00793c51e920a24039826f03ca517a039c0651eaa008c9e28f49009a3b3c144803900fa20bc4528c2f016e1e1c05c80731e9902e6187812a80e701a4011832f009a3b3c00798c50b9e53947a340658de6003c0f74023809a3b3c7a780731ebe008c0328f4b063a1bcc0b64065809a3b3c1408f4f004601ac00780fb00ca3d5c049928480cb03cc7a480f91e9a3d3c032888322ce209c07d80f501723d64011806b00e63d7c0268ecf001e14c447b8f51063e039c37789e881f73d3c2a6802281f303d405c8f591e9e008c03580731ebe0134767800f23fe03f4a7d85450f0e3d4c7ab803b098e48f2079c0b91eb23d3c011806b00ca0134767800f01e503d605c8f591e9e008c035806500e63d7c0268ecf001e0aa41518f491e9603ce079882722ce682c7a6854d23fd03ce0268ecf01f6474205cc0f51e9d008e039806d004501ee2bc8495218d008e03d8f5500ca003c7ac80231eae02e47a6809123f23d2c0268ecf23de238c41884bb01f666d205cc0231eae3d547ac807b00e63d7c00780b91e960a8c07940b980ca013476791ef11c2452c140888280473d547ac8533009a3b3c25d80fb00f60194007809323f23d2c07c8023017204747a640b980ca0134767831b06da0dbc17a827101723d22011c07b001e024c8fc8f4b1eaa03ec032804d1d9e0c84073802303963d343aa82db082a0d9c7a841cb8a66013476784bb01f6047618a81d481fb0c6c4d240f980e61e6c7af407b9eaa01940398f5f00f6047407e806500e60134767842d03963d2c1168f4700da3d642a781f51eba03e446f422d809a3b3c21e8f510502653444688e303eb0134767806d0a9210247ac41cb8396201c039806500f666c40399a02839701cc032807b250e3d7a0dfc04d0ea5047603980651eaa01ec0728f5f009a3b3c08e81bf06d61e849a0828d049a3d220dfc04d1d9e677c17e86d8823b01cc0328f5500f63d7c0268ecf1d2a03d47ac92870a923d5c8f788e3106201f401c927f1e9103e643b840a81eb01cc036407b9ebe09c415482a31e9201ec7a5407d89764b7203dc04d1d9e01b47ac80fb097602e2032c0731ebe01347678e931d2e01ec7a580f904e20aa47a48039037e01f47aa86e10dbe0194036879b1f9a3d6416e80fb097614cc16b80f525ba3d74413882911b2459c467887d277a0e440fa85491eae022c22798c3257e17442ea88490f86250408e9205039507d619086d71d2a4bec3c2407d80e63d7c36b807d1eb21e9429f99450afa508c399407d8a9a013476780731ebe03e41548f49007201ec7a582710dae003c85a8f53098e4b74413916701fe3d4418f807c837f03e436b800f037e0d3c0328f5503df153403e406580e601ec7a580f900da3d641b0842d009a3b3c7af82a91e9200e413884bb05ae4b747ae8827105a459c43b80ff081601947a841bf900e013476780731ebe03e41548f49007209c403d8f4b1d263a5c0df80e50a5e01b47ac80fb0f360db416e8309057615347aa86e10dbe12ec16b92dd01ea3d742a4882710523d5c46c88cf10fa022c22798c3277a4afc2e885d5072221243e18941023a072ea0b862109c906fe0398f5f0f3606fc7ac804d1d9e01cc7af80f905523d2401c827100f63d2c36b800f03963d5403590b523fe3d4c26388d325b9072e0df8f59100e013476780731ebe03e41548f49007209c403d86d7001e12ec16b92dd1eba3f34413830911b247fcca980671eae3d0c2ea98c2837f01cc7af87a5092903f63cd832106dd03e60398f5f0f3601cc36b87371ebd03d613b821100724b7411d8881105d01f603580e70056129a03dc6d700e63d7c00782a3063a517c06d8069215d01ce0268ecf001e666c03986d700f603d47a580690a4e4f347a480f91eaa098c03e40f9863a01340b68ece81eb01ccccd800f0dba3d54190973c80e701cc0268ecf00d63d542608a4700e601ac03480670dfe54bc1d940b9999600e48a94083a27209ba03ec48f1eb10096260802480e7666c007832100e6039a03dc04d1d9e0a141488f4b279a3d22039c00f3336098c7ac804d1d9e15247ab854d1eaa47bc47188310a9e3d7426980fb00f63d2c03e83c700e501f60268ecf00423a54001803b00723d4c7a48217271a0eac18b407b809a3b3c142807680cb10f47a3404d81fa1b5c026806501723d3a032c07d1eaa020c0df8f5f00ca03d47ac4065809a03f436b807d1eaa06fc7af999b00ca003c29984b90f1207bc19580e70a920b047ab88f9089e3c3a026c1bf1ebe04247a7829501f23d2c0df8f5f02123d3c0858f590f1201f47aa84b90a6601ec7a3804d1e861034cf888fb114a25f4d06404d81f23d2c0df8f5f02123d3c0858f590f1201f47aa84b90a6603a407e86d700c601ec7a380650042070c0e599f111f223ec47a918f114a12641b1849d12fa00342278f531ea223a47ab804d10b63ff20e5c0fd02163d640848f4f01d21b5c03e8f55037e3d7c03d8f470d1e)))) (q (q (ReplayFast.packedGroup 6 0x3d14cfa99cc801b001c7a181cf009a3b3c00688531e9d004610b938c801b000c074804d1d9e01740038f43039e46448bd8021001e04340bd8f4704d245ac51a8f45070667cc8ad400b800e095c1da400780223d2c00982710046001c18c8662800f00447a5800d22ce004c13892051e9a000c0038023004a04347a380e9009a3b3c02e825b001623a4a9c81c11029004e0088f4b009a3b3c1408012804b000cd048006802700447a5800d22ce22fc0018007021a3d1c9028f4d002610b401183cb004a3d440e28319082100962b28003000e04347a383e5269206d4ab094232cb9008e0088f4b001a459c9028f4d1236000c003810d1e8e04447ac85650b9203a40268ecf275e3d2494b80ff341203147a8880b1eba1a3c332401380223d2c0069167240a3d342b28003000e04347a381111eb2034c0268ecf1d2a2a6c1ac8013309664d410785db04b63d6c062908e802700447a5800d117e000c003810d1e8e0f2c2098f51038a62e2008c5650006001c0268ecf1d2a05ec1d582690df6526c37883c71eaa176cc988a9c801b000c00381111eb204347a3856500223d6c2ef8f5d0d1e00347a5887101d20eb4cdb88db1ea10046001804d1d9e001c0068f4b104e04447ac80e9019e03340108e9509a2138cc4c8f491ea6085c1d5938c801b209c0268ecf0502000c00381111eb21594074804d1d9e494c7ad85e11eaa12ec03b40078aca001c7aa85e11eb63d3c0088f4b06220134767827d000603a400984d11eb200340af88770dae4b5a009c565000e3d542f48f5d0bc23d6c0268ecf1e9e00447a5800301d212f443a88f9001a3d6429a868b0abe0f04cf8939d1ece3d7a006c565000e3d542f48f5d0bc23d6c7a78003021e3d1c0e3868d0bc5001e7a780111e960c440268ecf04fa15942e48007104e23648b3800d004603d412e80130935008e2b285c9000e209c46c800d1e9e00447a58311009a3b3c13e91671eb214cc24b801304b5003600388271e9e00447a583110aca17240268ecf097612fc7ac8f5b01ea177c0068f5c800f01347678f4f00223d2c13e85650b92000c07480071eba177c7ad84bf00ed001e188804d1d9e09f4001853b0046071c7a3939b33da01f4162800725562232011c00301d20134767805d019603d47ac84bb004500467a7800301d203340268ecf00420eac1498011104e58f2011d24f000201f2008c0231eaa01347678f4f00420eb47a883130aca172400180e900ba23640088f5f098202fc7ad91bf1eba14ec141953080230eb47a88313075615942e48e9500221b5c376800d0fa217947ae40118dfe22fc01083ad1ea210bc18980111eb646fc7ae8283081d00460268ecf0022000a011c3ab0aca000c06a8e950bce4ab4094400d8a76236400180e9009a3b3c02e849d093e12ec006939b051e23a2001c021001e00947aa80f90006152c7ae81d11e86058407c80251eaa000c2a58f5d03a23d0c2518072800700947aa806b0046000c7a5804d1d9e09f400780b7104e459c9028f4d0122551205bc0fb016e3d640128f55009a3b3c01180031e9609f405c890c81f702dc7ac80251eaa01ac0268ecf0046000c7a5827d185e003c07d8f5127263d3407e86d71106459c41381150bc2237208ac0031e96003c0128f5500d603ec7a893931e9a03f407c8f4303923d140479a0f01cd03f607d8f5101f201cc0798f4280e702dc7ac8073004a3d540018f4b004630bc0268ecf0bc217a47ad8f5d09a21a2c9b284bd1eae23e42af83c1273903ee07c80251eaa073c0e981f281f303e47a68091004a3d54035800f2a8a0094ca740f9816e3d6403980251eaa008c0018f4b06220134767827d185e0174044949523221b5c41580b924763d4a05cc03b098e4b7205bc073004a3d54035802300063d2c188804d1d9e09f4617805d001e14fc036999b01ce0c9c7a68089016e4644a4a882b0dae4b7c0ad40b7804a3d54035853f001e01b4ccd80e7065a3d440e781d3038a3d0c7ae8f47109a1dc434f4073816e3d7401180031e960c44617804d1d9e09f403982351ea200947aa806b022a435a05bc02300063d2c1888c2f009a3b3c13e8073046a3d440128f5500d6003c29a85391eb23d5c196918080e700947aa806b009a3b3c01180031e9609f4010800f1d2a05842f385e10bd23d6c7ae85350a723d647ab806d022a11748c084d5064e3d349029167104e234496f80351ea66014a7a90b6804b00840078025018e02da012c0031e9601cc7ac80f5009a3b3c011827d062230bc012806c816f02dc93580b700ce03e429b853b1eae02e47ae40f980e63d6401180031e960c440268ecf04fa30bc06580f58dba01b205cc0731eb215040268ecf001e460405c84b533ee678c2bb40b980e63d6401180031e960134767827d00da0c9c36e8f4d110622348b388e3104e126c00388d0816f008c0018f4b009a143a039c48d0046000c7a58311009a3b3c13e8c2f001e055c25d853300e63d34048832701ce019c7a180b9130a02da05cc1cf01e63d42039c0031e960134767802304fa12340ab80731ea20cb405c80f31e864a3c0478f45039a66e2079c1d1337102e60018f4b011214cc0268ecf0976008c188827d185e02de02e914280e7000c7a58215011214cc0268ecf00460c4413e8c2f00ba4534299804d1d9e12ec01180031e96) (q (ReplayFast.packedGroup 6 0x16941cd43238bbe612218ec79710110c5e2fd865b22550c563fc956c85e70434c6642ebb0e63fe499042d785ae2e341f98b8a85af0ff41fb8bae858b10141fc8c9a85871f5c9ab42c182fe06140f08638854f3ca42818f2685170a2c1488c4a85374ab42524297803a00b40a442959a0e33f423a8cfe85232094145846f187d0a3e09f813929e50a2ea8388248167040405942898a0244aa142c539272d0a0e0dc804f036d09fe02a8051037509f64bd87b70d9909de09295ce84e71d7c926425f86f64e2cbcb425d87f2669212dc1210301092e080804f015d08d695684a8845b1c6c23886b7288264fa10fd7df2d4638f2001c0032a26087c38d870f1d01087ea89821f1d1108863378172843f544cbdf408981121c6cb3d42158062083e19382d283eb180c89641f3805a006c12741ef85e61b3a0f2c75f059e0c220eac55b0f15073e3b09092839b4d2486281310be616ba0aac13f02a9072e3b182452cc5072620990f7024f049c1d841c58b1a164482141c18ec60d6c3d341bf8ede1db20bdc7cd074505be24094d082db6424949416586f60e7c1d8824902ba00ca0afc7b30f5e4cca0adc7d312ad05663b2830a82af0dec949912908820ebc02a93ce82ab09249a5412b8bca03ea094c41b2519047619c843b11961e3208dc6852fe10456017801f028d03feba28b40800b00147c28f7905be3dfa07ec3bd15c903ee3e783b081f3038413740f5adba131c79940f38fb61fcc86283af076211043e2980d309103a6151844081bb1b04b8440cf9d323a6cad840cb8ec61d942bc40c98e021ad4c6c401180d20042063c315292903161ba8403046e501c15e953f03220e6a061c405212d0306385878a817f17e4afc40bd8ca65b0a05dc2bd208102de30d85c081131c6c36a408787fa624203ec01b02725b8a03bc75f059e1d62039c0330d860b440364071828a59a49a5406d89e24a2a032c249028a0e8a026c75d0eca589a01cc105015900963fd80238fae428a010c7652831004e3e683ae801f1ae444b400d8a6a074c474400b865a4ed2004c1213195001e3108e38800b001481882e72015001617582e31ffd000ea8093a52a0638ba000c0131e9600140038f43009a3b3c0068001000603a4010800f00163d3c089830f062600247a68f511eaa01b410f84c1327a008c7c088268017004c7a58001000e3d0c00180cf019a013476780211d2a00947a880391e9a1fac7a4821705360e9c0054039804a3d440098f4b000a001c7a1804d1d9e003400180e90042003c10f80231e8a224c01a80391e920a6c17a824a804b000c0888f5900263d2c00280071e860134767800101920314074899d00de209c08d8ed280470f949dc938322761924cec4013801a0004010800f06320c547a88f4d00263d141f280c12771004e0038f4300020c547a68003019e45147ac83111e9e00140268ecf01d245ac44990e5007600e44168f531e9201dca7d84d31ebd00160268ecf02aa00040268ecf000a3d4418983c71e9d00160268ecf000a1b62006c00100060134767810d1e9e0c441898f4b1ea2003414480051e9100360008003021a3d3c1898f5106223d2c06280071e8600247aa800d104e6844d03400d80064e6c0268ecf021a3d3c0048f55097603a403b400980020c4c7a883111e96031400180e901aa03340268ecf00423a5437d83a72e3a1724b1e9a07104d0006000800d1eaa031c0038f43000603a406a80d3019a013476780091e96004c2988f5708ba455c46182208027001c7a18003009a3b3c7ac939b02223d1c4b18f4e801300347aa80c7000e3d0c00180e9009a3b3c0048f4900263d640888f4f3256209c42781590b926722009c00d1eaa013476785351eba1bec0b74009801a3d54001804d1d9e0024009829b04d2008c7a3939b0a6a0192011c04d1d9e173c0b240138006034c0068f55042e1bec137400d800e3d0c001804d0a6614ec7ac939b01763d72004c2170006034c0268ecf04e209bc0048f4f052e680a004c0030222684c7ac40058006085c13880cf019a013476780211d2a0e9c9c682931ea6030c7a740018006033c066804d1d9e008474a8001000a3d2c0048271074e0a4c1468f4f1e92085c005c01101863d4a004c009000200147a5800b000e3d0c00180e9009a3b3c02e8816801700840078e950112022c0438f4d1eae3d1410f83e52706559c89d875f0c5e2022002c1bf0002001c7a1800b01e60012004c0071e8607447ae880b000100160048f4f037e001c7a1800301d203540268ecf00ba23a48c8916d297a209c8ce80050b9201dc12e84910dae124a005c0071e86000c074804d1d9e02f48ab4009800e3d0c00180e9009a3b3c0868f4703865442000cf5100163d2c00680011ea600840448f4d043e022c7ab8003019e633c7a48009000e3d0c0e780e9009a3b3c0098f4f229e4554c95401380060134767817b04d20a344c54001801a002400080071e86073c00180e9009a3b3c0098f4f02223d6426393d100e1004e00680871e8a00240038f43039e000c0268ecf0042003c009939b1e8e10cc8a791b510ae062446280dc8027001c7a18ed3009a3b3c4138293017100360038f43039e000c074804d1d9e0174474919110e245ec00680071e86073c00180e9009a3b3c02e8021001e3d649cd81111e8e3d3c8b584332536) (ReplayFast.packedGroup 6 0x24b449b9199113622b406249b3882a5afc93e49a587ee0fe45cc4713934a1c4c741871f1c511c4e38987071c4526966238c690e0a31b24cec7a11e7e62ac83b499980b24b1a4c5c3f707f22e3a4c2c759064e64d24c0c3250fd525fe203996092fb11c404447a1a9c21e8479b4979a7a654e24b9c6530b8d25ae92d85f092cb10ac7fc4341826a0d024b1cc11077e33a2117c22f18c1062e0c58f6a92b30eec5e049578c9a473a48fce851d0e5774747491d811e55fa0c5cee1032a062c7b0491b900a1aa2489c7dd1c9a3b22083c107088d1c9e44d902e8e4b1c94bde950b1c421c9c6334725922638bc3928c7092275424a858719188d243e0c88ccc896712cc9974563a0da41e42579080813b02742b1490d8f86381214ec29d234d001e28080068bdf17bc78e87cf11d923ee26f911291f30cd419e8cd491ef1f543eb8e58813b46c404e48f5a11a1712476d70930b51a361fc868c91c31f4446fc59d0b3600ca46ec4632715236e6388c0b067230ca46cc11f21da05820edc6b103b61aa246bc5b721a9234e40686ab095a1aa2465c7fb32c923162fc86fa91875df4b4842c78ebe1d8cb488423058e651a460c54900ed22fe5ce95552c3222de1679690916713ccb5a48a991520fec2018bc2915333ac1ff8ba0914f11c4b8848a596260eec57248a39ce21244746489d8776342a44bc69b0ae9225616791d69127090c1d24255a06a09541d748918bf22d1241ac549316d054e0a988352589223e046830313f90f8e0ef83e31dad21e66f08e3308e63912335c6b5046621e2171c41507d106463028603196d04de1fa8b8a8233190c335863c807b00f407782e30232064409b488db0ea2032445c1110af92226b5b8b288f771f643dd819e910f11d4b04941e8a4714a4a6e8522910b02ac3b295e08757161c0b483aa89af17dc87e94a909ad220e2a8986c91031c1435a993e90fb19b4406487b8cb2581428448798e0e1b422ebc5fb0b0e196c2eb4875a53a500a438cad315ba180456b48698ff61ff466f4867830a060cadd812f005e038c25385f08d1b16140b487fd004a4ccc346825c90cb156c3c843418c061f4c35b82c302be0d0436581f490c7180ca0148618fce345242fc0950a5521763b88d0890b7601401986c328b1198e38d866290af0064c9b48558aba55ea429c08d060521467e78afe909f08f4122803281d703ac9fc484d8b1a4db2424cfcb040a1aaa423cb47152604d45734845abca34ca286cfa1124a1f5c23785570c020b0c34b81950a19210e76b911102fd209e4138b0c90832c4c55783b915c920be2ca867d105d20fe1519567060520f65b38b1303da2a42418ce7d2ac62fd2417d36b259e17b2414d46b0c712096412944e904f2aa41dc8ade904b177c967936a902f66045b848159b36341c1dd8e228fdb165433e98f904964b3c2f8944f0eee57d23f5c7c90f9e4852160c2c10c7d1f1609681848f875e146ca47a5aece135a256c10f0959066620181988ba30d1c2e841c9870e0722232c46521611e8625c94f88f2f13b497842138222084a03cc10900f1054e29981528edf1d94a57476d85ee44823a9c2dd33a11d061ad98fe8e7f1d8cc1e435d8c9a51ba125c64506b906b60d6824a83bb1634cac418783ba061a384c02b27551bee3f0987a8def1d8cc1d46f587fa5c2a375c7d728391b861c3981685c31fe4170419b87fa066a36fc7f92f451b7632995e88db7006c90346d98fbe4122357d69d1395103e20797cc8d2b1a04acc46918e3657ba22fc45508be1712345c055224914560a3814b00ae4da203cc2ad00f112fe02984570a2a121a07ac0f52dba12fc25b84b11e5103d607a868b0996130c798468ba0ba134479240f581ea417a2a7c6b50e0617e42a7466faaea2c42333c4750c064d8a144c7d30c060a22331c7d312f644b449587b128991986303967d124a249c49789692b9a5132312c7031c490a262c289612c9a246414486248c6b1a4c312855109b66712199c3330f1918c633e86452a3e57d41ae462f865e15443c8461faece4212304c82103a917a635a97650e021eb4a0f45e38c9262c22eec763256917469f896268b9f15749fa45c9a1ba3f222b2c1fd2c5515563f085538e0644b22a7c49d2955151689687ef0f6e51722a0c5df076908a613582288a7b095c37345398fae4cca29bc49d2b1114c635986cc8a5f04c412e45278c9e49dc99e450fad2a0e0c21195bc8a0705a4b7e44e58eca4ad2271c4af0931130608a8486897b193c9f044ad8a86002a251c3ff12f5127e3ea87050d6a4374c9f449d8f5a1b3224dc64d2c59126635a87050dc5124e05284e681eb03d4839448f8b1e59a4928448d9f9615e43544199826a066222ec23726ed084e2a1821288a31f543eb8dee889f1f6c78687d088671aec35f82da882313c4473859d0292015c0279444881f103c2ff97b6881f2c642fc8b1a881b61d43d3440baabe55f459e44098ca216fa1e6c0570b7643ec0a6439b86ea0fd41cd40f38706104c07990f6879743148df880c86530ec41d9832901050f1e2f99332878344bc43498f68757137c48b8742874f24644898961124a065c34a43678836055a1a7c7d70ffa48d4ae59126868f1d7485343458cfa165499d409b808211ec46b809a868708dc49788a92d0a1b3a1a0c7d912be20048508933115a))) (q (q (ReplayFast.packedGroup 6 0xfc63fc855f07e211343b88e24889b0fc43fc855f1c5a01c46f981091b3e054432e86590cda19f470b86131d22387c3fc87af089a1c0cb2b857f24ea1a3a1f8c7f90abe01c46f9810907e2367a347c1ed17c50fc63fc8e2d00f21ebc3ff8e1f123e4f5c513822b02620fc2337cdf72f56388a2afc55f00e2054432e867d1c9a1dac038855f0c261ddc00187331d95197613c880c8ac3005c46f98d10065157e0a8847b00f10e26321830c80e7190c33687cb0ea218e2038c07902a219142c783890b8a01cc2b08053268e59a40f2848100e22ae45408ad30abe2c822eac58f0fba2034a56824b0ea20f8c3e840738ac201e40a8858f280219141c485c526aa01cc22b845b049619b433e96670c35174e56982371641157e11b8e9d012e2c5a039c017090e63f40be807289170eec683444d8f6e5834381945c87e34d2c1c5c3bb15c50e260a8844d0abe04c40848079071216ec245838b00e201540278561288a079455c87ff0ba90e2e0a8848b00f21914a00858f0fba0e2c3e885d302fa18fc2b0875704f20fc22eacb0115022c8458b8b1f15a6025c11b81ed0f75174e3fc847d16490e2e1c5837d028d122e00b81512802163c3ee80790ff205e49fd813b0282174424587d12d6a13cc592448b8c8a500423e98e68713005c0a886450b1e1f7403c85bf00ae122c0bc93fb0dba0e249e4448b82a219142c785bf00ae01e4a0087dd0ac2122c31f817d0a2a11f4c7945618ff22c922afc6450c220c32226c15100f2113423dc66d2b65113600b855f089a054432294010b1e1f7403c861b0b7e015c22b96b508f605e49e486dc88f70544226861b0abe222408487f904123aa423d848b89e2122a2afc44d02a21914a00858f0fba042403c87f904965d0c31f866d041205f430d88891d5214541be807108f613863e8847d802e489223dc66f1c2d11360a8807906c719f4ad94319802e191433e95ff049648dca00858f0fba051c1be947900660894b4843139b3e2b8c1dd8e2c861b005c3368f9111a50ab62cd883485435e7c6fb4279884601e212cc0172f7108eeb258952841b16a488e986a838f005c11f978b0d8223820a9d6ef046e4f544a941518ff62c72099c0171365042600b89b300f1031e3b88d54817354cc0ea409d924a61aa042c69712b6422a040d3f1191501e63fe8aea80c7005caa493390596237a030d7f30379017e3b0820c80bb1fec852404188fe1022006c041010a14d4962850701e220dc419883b231e21fc46a88cf11fa017c006806302a612bc1b1844b0ba611ec2af856108fa196c32f87010d6a1384474805d0f1a254c4aa892f120224c49bb93750dca08444078259026608e202ec7870dae0c44189830f00ba3f044088fb880bb0174408902b075a416a02ed033075a4072006c01700be4b1441d88fd1066233c41b88d510fe20ac07885070a6a15440208469012a3efc0069079333613142af85610d1e1e247f6904b021a075c19080e704f21524814852520e208ec657844d29e2404c23e865d05ea1c0438c80c72079003602f8fbf258a20ec47e883910ee20dc415883301e2141c29a804108d2021402e9029001a0184825808100f20ab40848faf01723fb40e3868f032a02748e0995e817319640eb807f1896006cbfb40819e660a0405c406180ba40a403092c5106e467441580f10a0e14d42a8804108d20c4440d81c71fda020407a88d11e650206a90901305564ea2006c061061a0034196905880bb017496288371056020202ed2c5106e20ac150805f1f7e20cc078808520960c6402e800d02a1017604a805d1e660a74809904b0de24f4c181828713b10c661898151875a416202fd2c5107623f441b887f105620cc07885070a6a010404a808500be07442ea88e902a240a413c82a10632412c187872920790c6628380f1258a20dc415883b11fa175441981d1010a14d402f88e9012a010443f8151205209e4040c3190542020218cd8771e650a8613882a5063109e629a9079098a15843c4904b04f209c4150831981723cca13cc7870fee1c920a8c30d02a20c6418890591866412a11dc2110d9609e411d4c338aa211a432c8c4b04e202e479990c1055a30cc83c82112491312e75f85350aa2311c7f6868f0abe020407a4c47887a440a619d01320223ddc7db9015203217562ea81529863005c09f9810985f043418d836e975f047c0b04b9db02a0582153c2a71db52e3625a902497171ae47804a47a70206f251ac60731dd11ee225847a944f1ebc3dc93da942f19349a04a1382864c6c3e785c094230fe42814a07a6ce589a4e4c7612681271625a8fea937f06bc98a49bb857a576a4d6c5832f5d14de23986b50a6d005ea51801685c70df417149a98e0e52c24d0c14332a1266e322934c8a6714cc24b4995828625ca4c8c7fb12f50566055815880d759549ec406986fa5e52033c1433066654200bd4a71322266c00b83bb1391005ea53806700d2549c3f998a12cce0ecc1b989a1218a1bfc00b94230c224cdc39789bf138a1f644ca89bb135a26a43fe86b50b061f9403549c59426285c5038a110b061f943ea86b50ffa01ae2399150802f01ac03389c52de6005a50ec27b1df128663b1934093fb1ad438086cc916707f4bf242d182f20b4499f88b32e850b463e788df05a20fba4f4c0572de9277e3ea95ae936f) (ReplayFast.packedGroup 6 0x203c32b8bd70d1205a431586291fae1f0429d85cb03a60f723aacdf507f22f5c32785751bda156c7ed83d10eaa40fa43fcdf51bee37ac03485050df6277c4078bd702d23f6443dc50127e9203e3278dae8a0b37d41fb83f507f232c467f8bd70c9e15d46f6855b20d241f47ed850507a23e2c81f81b305ee0e922f5d8e919fd09e63998003090601a446884db217217ac23a8fd504f2353c43f8e0e84f3233c23a880f02d221ec43b82788bd711440348e091aa6388c7108e1d0b0a235437d88c500ba17cc6fe86590bd523567108e230e66000c1fc8bdf0c9e15d4709855b0c06187484048d18e66000c2418b2108ea3f541448e0f119f35647178e2702d21f845f286670c9e3862144c47500d20a246a7887f9c22382c3f089df0cce0fe4703864f17b50a2623a8fd520ca0834310862302d20a2443b887b97c2193c2ba8e150ab641a243bc06910ee277a144c47500d209e47148be11b3a193c1f982891c2909e603494b107e224cc13c8da312da570a43bc3cf106f106c82a42799b92193c5e0416b84f220dc0b5483b9c4e43142f994cf107324144999533296120de3ed98a8906b27f449a89072b0e533a0b5c27909b611440b58ddb1bce35246f28dd71bbe1c5441a87e10eee378241ac83510570fdc657875f105520d62c2806903ea017489688339bba19642f9877d091920ae1fa88090fbe33f20b5c77704f242e4241806900061ccc0b58d4f1c1237ac7078e0b2f4e3f544ef881b87a21d5481c416b82d62c621f6c3f70d1e1d7c658416b8eaa1ccc001848308a201a42c2816b1ab238bc7138e212a2a1f8435a8fd520720f648a8416b8b0a1d54399800309b6120c228806902d611d47ea9039101e0f444a483ed1c2a2584b26805d11e617cc43d480f88ea356c6aa86230a9e27f46a689352ede17aa0b5c5850e66000c241845100d2354c7118e1d0aa61f843af88091d663a8c75d8ec107a205ac0fa86fb00ba4fd429a85ca90070eec1df87ff99fe4cac61b468f87ea4d0467f42798eee09e4139844d1bb635246f28dd7195e37842c283f7218a17cc6ef8dd708a201a44af9333126604c499a822b046e0e9467e444d8eee09cc034844d0eee114459087571a9637d465883f70d1e1eee6c98789802e1e1e51e99628d1f1ddc6f887010d1d1d5e03484750eae356465f8e2707ee1db64af964d126617ccb9694b08eaf01a486285f3299e2414481893313fa355465d83f712f50f5e1eb86dd0e53561cb2646dd87ee0fcc64e43d7991634d41fe83d68d1f01a4b80465d8672207c4a995330f190f5e03489df1aa909e613c8b1727e61ddc2418069089a000c3998553163211d481c820d1faa188c1eb862d90164152311c4751ab635543f086670a9e35443398d4c8aa7005c00180691aa629146f78cb91c46388470e83f70fc2231437d81f51bfa17cc709867311a50fc61f989de84f309e43ed874f10110fb603489de84f309e43bb806907da000c1f88de71a92375c6578ddf1bc21f841fb855303ea17e46ee928d1bb10fc613c83ed07e111366a78e091bd6383c7058cb52f4e0fdc4ef43f18eee40d4241845100d2000c399844d07e2352c6fa8df119620fdc4af89331f924cd461b822b046e0ac467f996d30950fc623a874f07e10f560348d591c5e389c1ea87e10d6a45422f4c8cb1aa9113600180691aa637bc65c8e231c4238741fb87e1118a07d46fe928d1c250fb63af87770e66000c228806907da376c6f38d491bae377c6f085850fc21ad44048ea323d23ad21f6c7770e66000c241806907da353c7048deb1c1e382cbd390551faa0f3c4ef43ed8ebe1ddc399800309060fb43af877700d211346a58df71be21f844048ea31d863ad431183d5079e50aa226c75f08ea0fc675d880887db1ccc001845100d2354c71088091d463b0c75d8eb50a020f3c9fa43e988ea277a13cc3250212200c3af9934841b41bc83286211fa905466868cff1a120a54683854f1a01042692684831012202c3bb80030e663b0c7518ecd1d76188470497a71bd501e60488c31074606ec121876c80e308ac098934a80d301e43fc810902a201c41f887db07d2367c6f9806904f2203432c866d0cfa385c2f1958517c60834571930d2a4a18b48f983e682a704c49a4406987e2561c1f487f91c3e01c46f981091b3e0fc43ed815100f209e440686590cda385c0a9806915c608345f185d11bc6120c2ba96572d163ada034c80d0fb60df4034952517a24fdc3f9415387d21fe40a883f104f2203433e8e010cda385c70f8e2b00e237cc3ed80791c4a651c38085e92e72378c57186470ba2431c0a943e987e2561c3b5865d07d20544336865900e2042403c87ff07da09e4caa8777089a364c67f8bd71bea37bc6f68cb11be261ac380823727aa2492226c3f104f21ddc32e807907da65541f481510cda196408487f30dfe11340a98da11c3208345f2415382a219b432c807102121ee43ff868f02a632746cd8d9d178208dc09a93350f5a16a20a9c7ff041a2f7c0a98b8e8d1f36647099969196e0d0c2afc9532ddd11366748d05173e342c63b986b12b65bba106c7b9026a08321f6c15100f20fc43ed864902f2202413c874f07d90fa61f887db02a201e41be82792f2a0fac1f4995507cd01b632384f100da64cc31e43f180e205443fc855f1c5a0fc42f9838930d1)) (q (ReplayFast.packedGroup 6 0x8c58b4117802e658420f9879311a610a011c023022e5b54241845105062c840d48deb2f4e38341e783d1aa665d5a1e7c0170d6e29043ed83f707ea32d468190c50fe617cc37f88872cc204c42c0858311260e941d08df90e6e086c12487cd0702446c01941a9822e2c840d4820d163106a65908023022e0a0c2418df31c56595c2c281a900d2561c9ec41a9802e37ccb2b8a492daa1f6c1fb83f307ea0fe465e8d9f15c62f8c86287f332c217cc37f841f2e32533c1158905074a0e7c499813f0f9e1f349c789fd301e389423381a909421852141cd571aa6352c6a7820daa6601e208bc117162d07461dd8cfc825b005ccb141178046045c6a580171bd637cc6f7812d0f0e364a096c4df07e6588208bc02308a201a40968b21022e383c7158e2f071e36840e880790d6e137c2c28475041a4f620e8ce0f07ee0fd465f8d0b03a20a0a1c7c6b709be161423a83f327b25d5c106d6a72ade1fa48f14117802e1144011812d164211d408b8a411c2238347b783f332c6365a08bc451004604b4590820d022e0e3c1e79731123d0f3e2c284752eae11d40348e2d2fa64f621c7c3f707ea0a0c37f87150e4a21140d58cc0850711d407680171492658a106c58508ea114403483f312ea257c9ec89391266083448f84df2f81083623a94552fa638b208bc4751b3e368c26f811683a31bfc39281ab84860d4c1d282b92312111a0d4c0170f02193c404820111660a0ccae9873270211120cec0170f022034196957928d104b66ab8d531a9e35646ad84df08ea045e38a936081db137c9b0407989be11d49b04023962e2c6458e80ed08ea01e401187770fb6061c0b18585218a17cca6788ff1222189c32c880d0efa61140ef802f025a04bc0c184a70fa217c43a597ef0c2903b608b807900461ddc0b184511c12388407690c50be601a44ba964d12224bdca99887a81db1d54076411780461ddc1068d4880471ddc01140ed87ea06743ef8d06804701e40b18069000603b46ed8de71a92375c6f085850fc2045c2e58023225a07d432c85f91bba37643278866822f1f84034882b004644b40fa883281db1ccc0018079030e120c228838f03a237d46f78df71be20f3c1f983f507f20fb45eb864f035206ac0d285751bda156c8348fc31f663e2c7f88477022e03b40e1884a879f005c0b1808f00d2257c4ba893323324cd411583cf1b260f444bf83dc87a30dcc1ba97b0879f0eec9498cfe83a301e41c787330006061c0b18483164211d475d8fbd07aa0f3c1e88e0b1c520744a0f86b30f62199c70a864f030a1f1409787d087ab11d47078e2703a252c21e7c18708ea3ef40b183d5079e426c097984510190f5600b84751d76058c047806907a2382c714858503a2507c3d886671c2a0f549ec85f30bf210746ff43d587ee20243af8cba87a311d40b189fd163a074649a8907125a24442c292f7299e189c2d684dd0b9a0744c1f8859118e19949dd86890aea41a21e7c069079e382c7148d9d0b0a0fcc9ec80230be617e432c85ed1bfd0f3e03489fd07e224b449a8da31b2e2444483854f0b0a189ca678d950be619642f6438f800611440348d531a96353c6ad8d5508ea16143f086b50a9e17a433391511a9a35441b9838f251a3364c228121074101e63bb8079162d05ae7e48cae80f32c640b587cb00f21d5c1e788070eb202443be8581164211d41e88e27218a17cc41c85a687a30f44407943687a311d4106806907a21ca410683f30d321c046ce43d19c160fc46cb43cf889a01e2144c02d2e7508366a988351a9501e63bb8078833b0fdc97d8cb880f305ac3e7858108a201a400180791bce35246f28dd71bbe37843f0819d0b96257ca15893306ea4cd49ae8cfc833b005c51b87c700d206740fa912d1bba17cc2fc88d30ce637620cec3f725f632ba03cc733000605ac24184510c4601e46fa8def1bee37c40ce83ed0eae14120cec7e10f9e1604034895f285624cc1ba933526ba33fa084c097033901e60b580030e661604241845100f22c8423a8fd50eae0a2470783d50c5a083203cc16b00061ccc31187c70b02120c228855308ea3f543b683d1079e40e482a841b07f20fcc0b587cf2bb21b745e0875f02120b3423180788edb3f5440d876d07aa20da3b6c76d1645206e034881b32ca389a40dc0691036277c6ce481b80d20fc45914553a5f6154a3b6c8771fa9188e2418d531a96353c23a8623041a1d5e3be983682d71ddc58b816b1631074e0d7844682d7074c590847502d620ec707416b963a074ca9981d3164205ac394c4750e510f5e034876c82d705ac0e98b21106a11d42418699012615241eb873710363f521ebc47510fe203c1eb469988ea120c228875710fe1cdc3fb820d0be6225c34c94cf20d224142ad893313fa385243fc805100e21fc86283530be6111cb8c86a30456195c0d895d090ff4cacaec483588ea353c6ac88351aa9203e00b996130f20d7c223988103fa195a3aac80707ee0fcc1fa83f91972366c6838bdf0fe61cdc12195d10366224a0e9c77702d61144034800303a6376c6f38d491bca375c6ef8de10b0a1f842e5895f285624cc1ba933531d233f22e5c7e107ea0fe467e8bd50c9e37743018279adfe4f6a0e9c733000605ac241845100d209e46f58d4b1bea37bc6fb8df110fe136c85c87550df6277c4ba89112332) (ReplayFast.packedGroup 6 0x2ac01085490ed64baa1cdc023002a193450c8814818f005401184511aa6356c69a839b19160ff406398190c59031e6a98451002a008c1cd8c8b0ada193406385f30bf24abc6a640c780d20ff4c488967018d0e6e1e2981907361f7c040862d80d225ec4b480c7ac1a031a1e2c64d14320e6e1dd8cd880470f14011878885e71954c6e4023963a005401182f315d618b459090c50be60e6c3f986ff0cca1954c6e8ab90ba65c6c592439b95722b4c54085d3026a21d41cd46b9802e183c20e466587ee0fd463b462d878a0d9c179c3c5004600543ed93f10eca424c8628615083611042218ff905e50e9e1fa95ea8327177c1d8418f8cb6064ca01912311fe063cbbf419383260e9cb7243c5878a2c622a7c5050fb601a43b2934127e219345eb89611bda21b4b7f8f98878b008ca998023002a11442a78665078a1f6c2f4862d1c42368465f8d0b046e01a44af893307724ddc62295351c4d18b63ed85e90c5a2c021e2cb1d164e19943ed85e91642114435c81690b0a1f9c034895f12ea140c49988211222466432c92f7101a022c203878d315e0f746748a0b0f7e0de41bb833d0d9e1b3440c88b507891ae63ed93f1150119963328b1c8d330e3c7cd46658fb617a486285f30b0a01a4b7f85388c5b01a4312d7011571188e48385b48bd30fcc36e83f927e22f022a7c7db00d2354c6a78d591a6a1614040895f126617a466c83b91842188c09a8bb127e21fcc645872f046e153a311c0692b0e4cca2f4c0690fb602044b089070b9b16142dad0c52e2644a2040d9ab07fa02022c5c92b0f7a1b3a282c3f707ea0fe46588cff0a0a2f5a011c0230b6a162a2e5c2271c5916d6ccd812c8b5b0fdc1fa83f9198234342828be68b17005c22880230b1616b452599628b5b01a44af8821083650e22d1ca4b0259162e0118aeb002e0fd400a858b141a658a2c5c3f90fbe04b41b393f113a5154ecc293328a9f4cd46aa45058fbe4fc2011c0231bea364c6a580691bde37dc38a83f308a20fb61f6970119610fb64018df685df0eec67f4023802a11440118aeb07da38247078e111b2e383438a83f300d20eec4af97571a06226441084690a0a32d419c82bd21160bbcab78551012a136c2924505a6560efc61d43ed95d6008c2288b2107da247c24b8b2907e601a44af89410e4a1adc38a83bb108a4cac65f82bd0e890fb600a802315d62c8428283ed1c5a5c6c11592932dc114ee3b280ab061114162828b008a1720842da878c87db1b743b283ec8a0b008c5758b2107e61414715971b04564a4c44e450595d60fcc228801500462c841dd85050eca01a4228970118ee32f4c74971a8a0b0fcc03483bb12be2084b80878d065e0cf42828ae3313a31da282c06912be20843c6832f0fbe0dec282850b2e364c9c11582bb243e424c487450b98864cac65e4333857a24f2011c01508a2008c57583331c1e38446cb850b0eee382a285c0690a161f841f9871507e2168c896450b80d2142a299c3bb1a05142e3f086b507e61c544af83f1331e50ac499893f08f20cf41ba8377266a08e43724333866613763bb8002892f368438a8da28667114400a802315d6125c199846b08ee114426e45058b0a4ccc9af98ee89bb01a44af88210eee389cb80878d19760cf4620932b07763422199caeb092e2ca400b806912be24cca58847926ee1ad440f89672c1a17cc26e8a291b5a3724339833289bb161403487e121420ddc1ba8373002e0efc2f987e100d2257c49f86e504ae0ebc405823914965704199c64d11a508e64af882106665c04a9094df0471125e1f98b0088ef1ddc6ce446b8eee38a21f6c3f307f257647b88bc08047366c01180ed8eee3872011ce211c464e8c71187e11aa60fcc03481f5225a4fd470985f30bf2154432692af1bf9005600b80ed002a28dccb140159632005c00a802301da1dac1f6846b1482658a235d61b041a310c3f990c508361bfc2f995692e3208c465e43ed9c12387c2c294510cb2587435c973e81db03b458b43d79f9208c419a838f8e4e24da076cb19002a008c2288b210ed603b41c78b1c879f1c1cbab438f88ea01a42c2820d1b3e0fcc1c78e252cb21fc21c7c3f307ad03b66a7820d1aad005600a8b16807f28dc096401580460f3c1c78771163a13743b585051bee37c438187e1002e37cc35b84df147228f451d842d0ee603b4be084f908d611dc4a3894b125624c447993770dc61b9410883ed0b0e162c6f4801505d6238c0688365092e14cc29d850b2d5e05a45eb803f2ee2202c82645058b0a141471686b707d9141628287031645141603c84751c4a1f842a786671c0204a470b44dd9c1237bc3b58e1f09ba1dc470e44dd8b0a1ae41f6d99f2e7d0e3e1e7802308a20e3c7048deb1c225e9c6cb83f30ed63834bab870307ab1dc4705438f879e008c22883d507da11343b8847508a20e3c6d18d9f1b3a1c0c076438f87e613741c797311c590f6635b84df0b0a11d447d95f90dd624141ec92fe871f01a41c7862489bb0fcc23a80ed00d26594712444d9bee364c22684638ee237c2226c06907e625ec49586b50e061b3c1dd85ea87db1dac01143d5879e008c22880691bde388c6cd858507e61dac70f84df2d4e1dc470e87e10d72478cad443cf8046354c6a58d4f1ab61dac6ab80c70e0601e2141c7570fa106a609893328047)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5408b845115d62c846d781a90e2a0bbc6c9806907d90bbe0d4864705de1ecc3da87e3101a101c034897531de4ccc8cc822b026266141ee83a502c6547468042ef8e2a01a48964043802a206400a8b210e2a045c3238aeb0352010c6c983db061e0bba1edc66d0fc21f8c4068df11bd2101c3bb8595117637ca177c7ef12da2084b778cb10ede0bba021c015022e191c021830f8be60c32021c01515d6045c0d48b210c8e1144034804285bf191c880878509d2596c29281a32585010e336871512ea257cc77912d233220843d987b52666203420395b507ba0f6c187828702c60b7c02194670c7906a636e876f2bb1045e0d481170f11064640c8014822f120c3ff8575022e379c717866f1c36156c30e8daf20cd045e3ff81a916422bac00a84510b4601a441c85f30c063934a8f976b0a9a045c7b789df2b8a1ddc70a41178c06290c1fb83f90322045c5ee48398fe22c5a3ffc015103206a23f8c71508ea1fc42e441a996422bac22881a90ffe364a41bc43926b51ffe6fa8df707e61c54034895f104256d4b80833d19620eec3ff41a996422bac2288069035220d41f988371bca38bca8a8e192b82200cc4793d912f604c43de892b0da60eec11583a5108920de57583f3002a1144034897b120620dc6f3866f1c3625242ad976509b63814c058be71b5e55ea41bc06908a225ec4958715077636bc89688370f620a5436648378e2a01a4c77912d04561ecc0119332906b36446d18dc9092e200c6cc41a9964e00545908aeb08a220d441b81a9107120ee0e88d9090731c5403488391b2211d47b7996508ee367a41cc06912f624ac38a8643077633f4186941f0be61ec48964837802a190c575845100d2379c3378da307e225ec71489030eee0c3471685f32c4257e426d86691c0906a603487150c860dec18685f331de44b411587b303520e8a41ac6431f2219b41f986dd2bb20fe46c88da3092e4d045e084750ebe367ca2a892d126a24bc49c890712a602fc0ce8d951b3a50fc33448338eca4932415c0170c8e19b4c43880d06ba107cca085670a920464a9d92c2903711d49a7895303a920663369450901f1f7c1bd829a900711d433387f18f621ecca0d86cc8fd3156c83345c9ac9655ca02ec22b004704c41d240158046017400a854f8fe6106c3cd8440810362ccb8f8fc8802b017400a802308a202046f58d4b1bde364c3e287711be21414034961b186e153c2e48cb08f8b33fcb0d83b9186d020602e802301021a323c3cd03077230ea346cb012c3618b620e8ad28b97118c6824533973e0ee45c2444d889a341a0e7c3b91841020629981cf00ba1f6c00a8023010217a42e5862d1c1118d619a834e8c5b1fcc37f929304565c6c3b58e0c8b971f6c2f48b211602172c2c287f30dfe16d48949293120a2424098822b126621bc7cd8f990ed6385a2e5c7f30dfe4a4c115971b0ed62f8a040d61b0fb6354c69a8c210ee202046aa8707252608acb8d876b1aad073e02e87db002a073c0114493802e50342b687610cf21dac24993208a67017400a97630045118e1dc8c3c889b0ee461f441d87722a7202ecb1900ba0054011844d1b5e005c2f9864d281a1074207444d889a008c228806915d614cc4c584631c121e1c708446388a20174575853308c6274c0964533963a0054011805d089a11445758b290ec23dc43328b210b0a14cc3b0806912c225ecb268919125225a4234960d078a667c31a4533a81a005c2b68773040254ec33c880b221d148e3b8873888c71614034999f14211136011805d07ab504c096405d8046114402e8d4b089a37ba063c06912f625a4b06846280bb008c00a80c700ba18b42998daf08a201a42918e091c2232d45ed998d12ce0f52291c4510b961f1470d8be70d1a0a842918d0c8f8b1b74034897b12d258343b5874580d21dc465d99d31c49172e36e806919721dc470e876b27d2387a299c01500461d847b88533002a008c063862d00ba11446d785ca8e4f55dc70945cb8dba01a439385cb0e8a368a3b6c7711b39172e2c287611ee21b74034876d1a1a330470d83752c9a25d44b08469122224a431a8659101a1dac20385ca8edb01a44bd89692c1a0eec3b08f7110b91c9e3b08f71102918b602e80c700460054590876d2bb214cc6d784510c5908669f899af02b250f410c876b2b1d18b62c280690f8a195431695830e4d1f162c280690f8a3434b268975266611a448881310f7e0a823e2c58500d21f14674964d12ea4ccc2348911026204d43df8bc08f8b0eec31647bf81564b340dd84db2d311db6590845100d21f7c2f4876d1c22381c301878792f625a41ead60d07a91db62288daf0a471f7c2f485228e8b25ec4b487298ee258346ce45238b0a139e03496ff26650f163b88e1487371dc45f0405d818e008c00a845107361dac3aa8815078a017429943c58dba19342b687610e52073c2f9891b0d62139c0808523078a02b202ec64d0ada1d1436e8069002e1614a06856d0ec24f6423499c5226a136c02e865928a607e499047558fbe073a1e2c01f21b10e6e00a864d004615b40638a192bb20e6c1e287550e531ca4299ce110a66365a3aac64d0ada1d162f992af081d1ca62c2862d0e4e05a409a940311fe2424488886f0c4e44bc32c931c8e4f25645f3462d80d234347d089672c1a21721e2c56d0ec2) (q (ReplayFast.packedGroup 6 0x19b411086192c5100fe01f8b1881870fdc3478763196100fe021801509ce00fc36581910186165433e880d0ee2107c3e38805112d030e0c886cb007e139c0218aeb08a239341ea898b01860d9c3b885650cde19ec660456580d225ec4b489032c1a219a061c98b1c9a11440348ddf17be37f470f8cb90b060af499980c302624d4ca5941918322139a01fc01709ce010c00a803f0b2a19f49f3877302e61594ca0403f802e005402184e70c9200fc20d945106ce1dcc34095fd2ee100fe00a804309ce15ac7268b210c261924241876310123ae423a803e8ad7005c324866d1f2254ec3cf88090f4615cc2b598732351139e0218aeb002a114435c882509ce1b2c43d88750b2a19f43b887750f8e201c402921511061ffc1ab830532b6583c06888979086580cafa86408fff1dc4034897b12d21ffc44b99d31c59225e6d78745ac1a1d12441c06908a225ec4b4888308a219bc71687132ead220e6d7960d1bc23854620871d100521d6034887b12f6240c4b48e4d10ea58343b8886690ff11d4bb5986b17a921ee1f983f9178121de034897b27b2240c2c187c310eb379c70297651c35219e6f08e152eca37fa273c0691c46366c7098bdf0e4e0fcc0f684e71bfa19f44068771080e1f1c70e9235100e1f84abd961303e9139e2c183bb1a0e0fcc27348258d72010c00a866d0c861dc43c487c7904a20ba3c4c6430c320c3235ccaeb002a1b2c4338b210f8e1e2435c859510ed1ae636e84511c9a17a435c4789802a1e242ca980b28d61b623c4c6cb0f8e2bac36e8451164201a44bd89030f12674c05fccc1195e02fc65947c7802a010c3658867164219243b18a1910121f1c43a88778cfa602cafa960290eb120c72686130bd23ae2433c043002a21663368f91109520ee41d8de69097005c406842b2645088600b8f910cda165411047ff998232bc65e8cbb08ea1c0cbab479f802e3e4433687c70443088499147899bc638b405f8e008d971dac02146b9b02619ee034897b27b20b0c49585830b4a08dc68045e98cde11d414a83bb1b21045e3ef93668087010c58c406b971e31dcac58cb28087005c021801500d6045c2d687f30f3e658a2d6cf911055142632390c6822f0054021806b022e43143f986150fb6165433e83450cf6621c40687850dde1ba44b542df8d6a1f94bd64117964e010c00a8aeb00d6191c186860f08a2045c58d8647061a17cc3ed85e905be1dbc2c180691502560c56942df8fb617a458080690cba2ae208bc01515d6010c03587f30dfe191c186860f08a22c6c2c187db0cda191c18685f3310e17a40348f910cda207c9fa93d912a61544234819d30da07e416f406b8086005408b850928a201aa284c67d284913a67dd906720d6417c7f4981a822f01ac0218015022e2c621eed2c30c79045e1c485f316422c5c7c886430d722c6c23a866d101a107c7c886432bf2241447881170c7a02e49614117802e19b44068f9109b615242849881110502e600b953b04c645c2035c06b164d025600b80e3324a51a2035cb2100862bac00a845100d201ac32c866d0cfa025440f89250172375c6f695872a8502e6575804316420054035866d0cfa1964228958700d202544bd8903103e249458b95f92a8637ea04ac3f31b2636446cc956b2a66206a035cb2100862bac00a845100d201ac04a881f12a6045c6eb80b91bd9045e0219587022d0cb6bb597571c2d045e00a8aeb00862c84228806b012a11440218b1700d225ec495847527b21ef4a99941e812b1f6c1f986dd07f2364c6c88d99178211d432488090ebe367c35b95330d9a50d40ea406b8c860e242f9860f00d62c64406840700d225d48cc809527b211d458b40958b021f04a3298fa80d71f6c1f986dd1012364c6c88d950ebe11d42c18d9f2a665982021caeb002a11440348b21022e191c0218df700d616b4a2886590cda19f470d8e4d1c0a449c2c1881f03d24ccc9ec892508d21a4c2a891011c5a0254ce98cc0812b04c4863937b305901ae7178df700d2368c1f9832d1c36207c4bd8801124a240c44d806b0cb219f47268e05224e1a4cc359375295607a42a88be7026211a4a69910126f602547168cc1057a4c62035c3f300d237dc70d8801113625ec48186471b5e0f7466084e91c0a52ac03587e51c520ce41f980690eee5c0471686cb205d13a63238595068a18e471684db07a70af4ab7406b87e601a44ba919912f6240c40f88c926ea04c4035843b09d207b45f3406b87e625ec48194ab0b06200444d970100d61b2c1e9893c89d310ec0f49129036e62ec68643dd87e601a44ba89390c8e13a47028595068a18e41ee8e2c89d301a46fb897b12064dd4a55813108d213a42d1d37b1da207a4b1b44e9854244a4686432d802e19b46d183f3149a01a440f88c9101a101c196842b0ace61b40f496e108761dbc66042ef81564c92021cb27022e2c84575801508a2010c17794510cb219f472684e907b61e22274c01707ee0fd4187841b09d21f8c51f996289d31c543f7857f12da07a4410844507db0cbcada43dd89b65f02187ccb70ede3412177c04316421c5400a811715d611440348daf05de19f418783dd2f7637a21eec67d07b71c5403498ef225a08ac3d987e3266604c4cc283a51a010c3e1f986dd07f2364c6cc8d950eca2f042c187e301564c943f742ef8086) (ReplayFast.packedGroup 6 0x31e00a80c70cda05e4bda954b055a551a063c03f018e37e47028e031b2a376438a847506623804bc282198fbe0864404433188ea1614207966084333814701871508a21ddc3af8dff043232ca063c03f018e103c189c83b0b0601a423a93d90626368c1fd8d0c86271fc4187c89d1b410bc63bb80bf890600fc228806900061ccc2f48ebb10121d7c0a881f512c2437c4838237017d07d61fd97ca818f005c2c18015007e1f7c1be8ef7101205c40fa8767018e1e04212931f01ce67640508131037218642078163091a16a432c88ff1222189c7078e110fe2376a063c5830906000c39980c71bce378c6f085f92ee658e2063c40f018d07d63af877709061144001873303ea17e47088da30cde3304714821987fa232a0fac069018e379c6c88caf0fc65c0a063c4750c3241b201fc01508a201a47118d9b1bfa160c2fc803f17be2054061c37d2e0a128a01fc5f90b060054228803f1bbe01a41dd8d070fbe0df486397052c5e32e201fc0150bf2160c522845100d20eec68387df06fa2024b828915128e25ec1fe8cb902aa1d7c70f803f1c12010e3368062807f42440b183ef05761d1a00ac015007e031c0d4821901860054021803f018e50947c8876b03e90866321942483eb1dcc3ed866d105620343b881f50321031e0638d931bde2bac061887b007e010c22880690ee2586c6f88c370e0e25ec49583b90bd64dda063c0c30086005401f87730fb6086432380c70b2a19f43b5880d0ee207d432084652bea113c110c3a90be1031e00a82190c8e2c8457580c310f600fc02184512c3644543b5834108a200545758043007e030c43d8b210432190c323961b222a1dac06385830bea0c3c2fa8583018600fc2288069071e25849ec890708ea0ee42da8cfc8433030c021801506262c8457580c310f6010c00a803f08a21b2c10c961b018e088488a82f11b2a380461c8dff07ae1c1cb8d8cb304661dbc68042f18bea160c3b0887b0fb60cc46cf8c2b1b3a1adc383966108d2142464e82bd04623f2449689371272226c3a482f109b6217a198c5f500d225ec495838f07720e9c1988d0917c228640f6863519750cc6034897512724c2435b83b90bea160c999813127b211e4236896112521f9438390a12e360dcc11583a306ee0de42fa8069173e282c0f6957b30d60d3c29a865f06620cec40943a795c6389450c8fc919790e3e03485f50b064ccc0988c4318822e1435b87e5026a42843f98c1106e61bfc1d1822b2e350886228801515d6010c01f80c310f62c843658219018e586c88a8221068337647008c391bfe11d41e742218bea160c110830f9b22367c6158d9d05d71c1cb8a42218bea160c228806912f64f644958475051621e41dc8fc919fa286465740c7ac36366470b80c70ee2385461e846307ae0c3a063cdfb0b06031a10cc0170ee61f6c336880d310e1dc40fa98fb0322166c2ce87610ada126ca4181d92c364bcc296952708a612220fac1df02fe167442141918cda63ecbeb863c8187010c00a803f15d611440c88def03ea1924cca8cb1018601a46c98801113608646f9961b186e08c419a902e8433045c3e24191808600fc00a819103eb15aca1281a98cfa51420c8c043007e0054575845116421b2cbb1885903521924cca87db0322165433e980b101a1dc4a35925b289d064636e81f500d225ec48181910432376470096151a010866bb28de32e5633f20c8d61b043236546ec8e01032230e210cc5830b6907d60348caf2aba32ca0d4c649332a366465b876b1c2e06a4b0d8c3c83530f5c1e2419184620cd41c78f72818f5dac03493d92c2e0cb201fc1911bde0054021803f15d606a42828df70c8e114411080c70be620bc72641a99bee1d847b88cff07761eea0c8c015007e191c021821906260054021803f04321dac323876103224d0440c8aeb08a20bac0d48e051c3638b45f38d0d026a4dd448288ff121222648cc88ad018a0f5466041a99c9a107c1a083a70fc601a44bd897503ea240c38181a886830e9c0348bd91c0234041ba8340883f01a46fd8e171a0a160c3f186b706ea65a44ae890714550bae00a8043007e064440c8e4d0c8e1d849a08aeb04320e9c22880691bfa52ccafd4219802e0644021803f0ec2005432390a930c61dcc10c980b05d61dc427693650ae207f405191352a3e490c0de4219802a00fc323804303221d84404876b04324d0440c8aeb08a239343098b21083e38b46868cc1057a08dc75898471d59107e332806912f625d44b489032c1a0f140d4838b8ee237fa0d4c0690fc652ac1c586c703e9064600a803f0c8e010c0c881a9062719f43b887c683530054021803f03221dac1108aeb03521d84323845100d2393427383131c0a160c999982d10110c4e034831312f625a43a2431380d21dbc18986b712f625d44b4960d083d139e00a8043007e06441108e4d15d606a43b0864708a201a47118d9b1c262f7c6fe88150b061f8cabd93d9266607d42a8846902621bfc29687a723260e92110c6470cda1dc4b1487c70c31064600a8aeb007e010c0d4876108a208647b881910ed6205427382211b4633047168d0d057a0dd4aa08237044e226421782ec89cf165433e980b0ee24d94b0142219c9a01a44bd897512d2583411086b7083f1f0c1c5c0690b061f8c40e837510b908861c58d9e8323))) (q (ReplayFast.packedGroup 6 0x17ccbe787f7061a1bfc39b8781091a2c5c58e865923e9018e00b9915002a0df40b897391dee1f6c32783312846018c32c866d0cee054c98f80e70b0667640508131037216a40b188ff1222189c58e4063802a05541be9885322a3bdc3ed864f0662508c031815303321c6461a8c43041a30ea0ccc583162e5c5459241539bb238041068df8818f108c061d695007f61241d840099602054c0638009018600fc00a8451043238bc70d8daf00d22f9c1ff896110da3e8446484a3120620040f682ed1a1a0a840cc940302c63844323951c85db226c0f683ff00d20df437a8cc10eca233416782bb264e38b210ccb2702a6030c00a82191b5e63bc11590e32a19086600481f587fe2a020a9cd9b1c4600245ef80c31c260eec68383ff03da1c9c710801508a201a4abd91271f4220042a886591192226c37a8cb926561cf4392861d0412399a063c0c300121144063872705dd03b61d483fb07fe1d949a08b9e801303b432a864f001103b6061803f002a48dc228806901da054c10c8da11b46125c6e48d991b2e16141768ce90aa607d445b8d9f07260e547cd87ad10c50bb600a923705e20bb43f08476825704ac3e842eda46e365c2c287ef27b6259c098892f269608ac99a84768433054c061801501da013401f82191c5e386c6d78015246e38442c2845105d908660618daf02a60054076804d007e08647b8889c85e30bc4b134219802a01a438a821931de44b41dd822b0fc2438c68493b312c5086600a92370432589ca8682f18fbe0df40aa9263259a51e44424219843222dcb944219809a3dc20a9c0c3002a03b4026803f246e388c7108d9b0e4e38240a98585002a1144034896112f65934999891912d211a409895c30f7e38740c7c7772c4d054e1fd8f711a0d03b606180098012031e0638daf0c3a054a063cdaf002a20e46f28e1910061c949d98002801300fc00a923708a2388c7108d9b0e4e377c7048585077e30fc0048e1f2c4e4cac68383fb2f5100261df8c3f002a01a400486fb01d900261fd83fd1a0e32e41be824302e24cfc9a5800903c9030e00a9755007d02fe33992af0a86123201fc01508a201a401f80bf01863934063864704320bc40c78da317ce386c70883ff1f4207b449298f6831f0bc4034837706fa0f3c4bd830f07fe36640c78d96861f01a41be83cf12f60ea448a87e30b062f945ee8bdb07b646e40b1933e843339347118d9b1bfa384c5ef88151c1207b41be98f7079e249a063c6131c9a0c3a061c0bf007e005422880690c86193406180c71c0a380c6ca8bd91bb20d3c38a83ff08ea1ddccb28dfe818f00fc3268015017e190c061845100d208641a08e2f1b4619bc5f383ff13be11aa061c4511c46366c6fe8bdf102a38241ff837d079e264205fc03f0caa193c063403f88a200fc72680bf01860c4c178ce051c060bc46ca4313807e02fc726801508a201a42c183131b462f9c1ff933302620a849a48d0c8627114400a80bf01860c4c03483770fbe0df41e7897b218e0ea21edc0690e2a1fbc4b397731b3e128c5f140c3807e02fc726801508a201a46cd8dfd17be20542c180c286f30df4b834313807e02fc3098e4d002a0c3e228815305de20d410c8e0305e32f641ff83da85df01a47108d9b1c262f7c6ef81ed07fe0ba205fc03f1c9a00542288b21018e013405f8e051c0636541ed83fb1ee2340205fc583007e031c00a804d1642393422880bf1c5e368c70d82ed85da3dc468642ed80d20fec40093d92666226c23481310b46330411b83392d260bb205fc583009a1f8c177837d017e589c0558b270e2a1fbc4b393252ee6385a177c30f0e2a0f6c3f782f119d2366417781f485e30eecb9482ef1a0902fe034837d079e25ec05f8da107fa22dc65f40c79642184c726815305e20054189837d018e2c9c3f185830e2a1fc43f797751bc5054e2ba84831c5e379c33787e91c35031e00a80bf1bca386426e8802817f1f8c2c1871502a64f6a01fc01508a200fc06380bf06f2107c7028e031b2a2f64700871507fe5c6cb92890c883f160c034841f06ee2eb468682a1266617cc1c184232d2a0c34ade441f802e160c27f868900d21f7c1be8ef7218e0ea44bd881f1002232444d83cf1c5e368c5f38cc106721bd40f481eb084a07c499985f30d561ac433c856683e304c40f896ed07450f3e2c185f92e090ea6cd48bc1080a32721bcc75d10121f7c1bc890c874f19b499d43798b061f7c0348377305a2eb499985f30712143a1bbc7e30bf20ddc6d08bc119d2100c1ed437780d20eec4228b9f07fe44b205fc0c7007e114405f8341069f38147018d9517b2376470083ff08ea3dba1a0c01508a201a42c182191b4619bc5f3834107fe59641c442198bf20c4c1be8218868338446d18de71c5a2f9c26f83ff2c4108662c180690fc65c144bd82190b92125c1ff95e2843301a46c884a317a902fe01f8219071217cc05f8e0505e3380c3f88dd8817f08641c485f30eee031c01f84510b0602fc3ef88090ebe0d0210cc2f1018e00fc22887df0eee20243af834f06ee37e46ca8dd908ea08621bbc5830bf20d021a7c00308a238446d1866f1c5266a446543418682379c6f28d9133520f6a1a0c06908ea4f64cd489430fe2368a063c017002a031c19887c91ff605c421285670c320cee00b97c28663431c156c3472c4d) (q (ReplayFast.packedGroup 6 0xbc40508771061608ac58b8475065a1ad43698935120e533c58e41cd81da0094004801508a201a459083130a0a25ec49589030fe6438c0e686ff0e5608ac23a937710f11416b0d83ff0ed62f645ea8b850ee22f8c2c182eb17c10c4e1898014804b03b46d78024802f005c47a44fd802e2472273c0170bdd137600b9878895b005c470449b802e237a24bc01711a5123600b88ec8917005c42d4479802e1a2a23bc017111911b600b884e88d7005c2564465802e149a231c01732c1103600b840c82cb005c0b24277802e09da229c01728d1113e00b94f2884b005cbcc428f802e0a3a12fc01704bd06fe00b81be883f005c9c64263802e098a005c01700150fa600b96ba87cb005cca043db802e62321e8c01730e50f3e00b9882878f005c99043c5802e3ff21cdc0172ff10e5600b93228717005cc074377802e159a1a8c01730090d3e00b97e2869b005cb154341802e5e2a198c01729e90c3e00b944a861b005c38442f1802e0d32168c01725e50b1e00b931e83eb005c88341a5802e4b8a0a8c01706a1039e00b80e68067005c019409d802e4232012c151013a03b4004801508a2009470d8d0d07f606940fa8be7054307b41fd830c834b0054034866f0586593415092371c2100960a88015001202740768451004a122c0d281f5802e1d843ba87730ba248dc32a87c91ff605c40738571014644d429484570ed613f2012c01508a2122c01281a583d607d2012d23700d20694163897b12d25834ad986592d2a1dc40b180251c150b1e1fd8cfd10061c0c42e41a5aed60b420a8c009034a05420fac06912f6207c4b489252c1a56cc32c83c530d60e6a0d2c0150fbe1d8440486470ba2143a0a8c0ed1b5e03b404e8009002a11440348151034a07d41d4897b103e25d4481892512721f7cad986590cfa21fc32b964d0b4e4d9c70687bd118507d600b8ef706fa1f7c3ba87730ec6286432b867d0b2a1dc440687d1084e4e7ca35834d0c820f94cc883070e725d3a0d2c01508a201a47098bdf07fe064e0f682f082a303b400a80092ffe005c004801506fa05c43b98ef7069a286430e84232d2a06947ef409d81da002400a845102a22c840fa890d1c9a064c1878e1b17ce343415093752b66240432c809c832717443e4819283eb2c8400481510ec203b4726801508a23dc40fa8e0517b20ffc16341f582a200243b087df1012191c0768f711c9a114403481f51c362f9c70881ed07fe579a0fac0ed1c9a005400481510b062c8422887e3058e1d847b8837d07520ffc3b5987d17c62e1438e977526e107460f698f682a303b4726800908a22c840fa81511bb2340423a83fb10ed05462c1815103a2379a0a8ce4d00d2594c1fd877102a107d659080ed0906184c7268009002a0c4c10481f51bf6640c6ec84751fcd07d62c18b1700d211d40fa93d886270df40c9c171084656cc7f2977881db005400480ed03260c4a196ce0b041a3892189d5b30cda143a0c9c7db032503b60768b00861f07ac034881f12ce0eec68089630bf258349d98d08858f0df4034881f12f6259c1e7960d0715064e32794e3140d03b6b708009002a03b41be845100d22ca454083ff12f60f3cbaa8b1a81db1f7c32794e3022e589a021c37d2d49002658c8b0100860b1c076819300110c3603482f1af4a449a0c9c06908a207ac4b08907002a2a045698b1f026a4dd458d8383084656cc0c990c4858f2c9c16380ed00120054228806905e20ffc40f88011192226c1868b1f157207b437a430d80d2128c481876f0b9a2c72178c04315010b1e590804301da002400a845100d2447c09890c50fe6438c2f986ff04560b1c1ff84a30b164cca163c7f30dfe43142f98bd510362f720f8c37d084e3e0c40640ed964e010c00487db08a22c8407681f10c9a431c03481eb12f624ac5698ab9077208dc54e93352a6a2c8a0f8c1eb03e22c82141c13515a507c622881f1162e11d41e88b2483e301a458b83e9058d07ae1fd83ff173d03b600480430fb600542288ef7050613fc32690c701da07ac00b86730c1e234a0f5c0691002226c40f88c906fa1a245408ab916360ce4ba886f50b0615440f481eb0d6207c41e34283962e00240218b2108ea005422880691502128c48181cc80872c9c00487db002a1744590845100d20a0c021972912f62004495889b05e22b4ca99847501be2ae2178ccfd2f0232ba177cd03041a2b8a163c7771645010e14180090fb6005402185d11642114403482ef05e233f46f183fb0772257c61a87f30e5e1bfc163850a85e31fcc37f90c50be6206c19683fb1a090bbe45b801485db0ee461a42d19c0e34141fd964c850700243ed801500861744590845106fa0a0cb139425246e037416890c50be62c5c23a806905da0ff4ba8964d0ab6381a176ccb72e96206a168c0171dee438c923934885071f6c2e88063284a48dc10ccb17164a083458e4063802e055477b837d0fb61d7c167933f05a205d423e82830eb1010e0048043002a1f6c3278b210662508c2288063162d06663a7969080c701a44b089072b0e57e458d4043802a1f6c3278b2106620fec1fe8063149637946858cbf322a0554715820d0086383a031c3fb002a1f6c3278b210662018c67e9729322a2b8c1068d030cda552c2a497d880c70ff455c801528460df43ed864f16420cc4c8a988500c6) (ReplayFast.packedGroup 6 0x2404a800d0ca61f74404876706f215d40c485a10c3622240e487cf0b1e16443ab85b7000e1ddc00187330952420483c906d20fe3e34280844b01e2026a003c0091112186c0a0813b0ca61f7440487670aea069c0d680b101a203540b0829b0d0e1ddc27480030e6642047e2907920fe3f7400390828393025400480bd10ae07221bcc2ef0c36194c3ee88090b1a6544c9096f708be0c4e3a6980a85df194c9aa85c10b8e164c2c8848705de014c030400d80120034a0081c8801b002416f813b05ba02542ba81530ca60de42c685910b6616dc444831313460034226c1b9071f611484d880c801b07f400696bd101900361e8880b2d361e04001873320da42047c6800d21050c4e189800886f3002416f813b012a054c3298379071e117c0dc997f00121f741a9834b0899117ec228ff92275113662389a308ed0e3e05e885702590de600482df0627054c32987dd101206b4189432d84966112189c2ff088d0b7e00486532d66072609681528333050c32998e30c36602c2a4954e812b054c00481990ca61f7440487670402025409d81410626072433c82df227616cc0dc93590d610b7ea05847d10120b7c3e843138cda1d3412542df8402072433c938f101606e49c091a883930804a9d880d26b261140dc4095a81661c404a86770cda072204ac095039b1df40e641c98cf207220ccc1532816106ca2891a90cee19e41ed415382a62c020b5c383084605c4bca96aa82a700243ee816b0ba24ad40a981990ecd054e189800902d60b7c3fa8153065a2c821b2c36f06050cb63ee85d115a62c5c3ea92b5065a5dec58e432d87f61d7c0348975122224e4b4b96f11c025bc48dc8e1682a70df40a1815326950c4e18982de804b0ddc01242ed8c5e3b4216fc16b00120836b6896e082d72c045938009041a05ac590832d15d60de41ba82ed0faa57643ee806907721fcc3fa8a9d163e2c6c4d18ab90dfe54d41c78339046e1a645918b1705be2c942c0858726520d9458e438f80d2156cba88ab886f305ac5694365b1fa13c43ae817708fa2612176cb21065a1f540b595d9041a00243ee806927e243143f98b1f162e17cc37f82ec8677621c97c824a865b0834189d53700110bbe4f4848685db156c41b82e885d7117ca9742a1856a49bc1584295856a669c1584291b092644210cc6dd1a6a0ff4645420d82d65b820e2c7cb0389072632987dd10125acc0e482c7304a06da0f8d97d0571073622982c701ce041496d41c98ca617042e2869d25b606dc2908053323644ea0b5d8eb0011054e7b481430ca61f749f8824904825c8c00b40718cf201c4c3783c681db1c743818c4080e30d941e3406b80c643dca2881c90cf2060200ac403080a31da004c01502660022031c66d2a790096327833a80132c64031958700c61f6c0128d9b001200540768ce900d636442e8877117823674201961b185608cc383971b00e101ae034847500d62f0409a8403058503b603180251b36002400a845100d20df4b0d8c2b01da21ac3b886471b3a365c383858502a601c4b8d935f2665054e01280ed0012018c00a886b0c8e366c03581f10eea1f6c51483a90ee6073407340ed802a00240128d9b00c6586c615806b08a201a46c8847501da0ea464e965312f60b0c118892b0b4903b60128d91002a00240768d9b00c6586c615806b06261dc46ca876b1b3a160c1758d9e80d71f6c2e881531b22365c106807080c75b8401280ed1b92368c6cd8009002a11443ef837d00c636443b085d11012191c6cb858500d630ac38e872912ce5dcc038c76b1b3d01ae2c2806930fa0ea41bc40639b32200c381876c804b0094ac3807100c60094076801500d60d8c00a84510fb617440f5806912f6240c10c816b05422a020b5cd03173e0a0ca01406b804a1f6c00a800901da01c42e880630eea1144b0d844d0522191c8f986950ee6191c0f5876100d225ec40089031136172c035867b08d261943b880e70ae24404296943b02d50a46b0d87db0ba207ac034897b103e24ac4818925043207441508b850ee208cc5f0870726ed07466808d0303a22e7a10ccd051c0e65a4a01407181da018c0128009002a01c414882950ed60d8c10c429583d611440348e131bbe341c5ef81ed052a28b465c429586260052148c015246e2c843b5821880e303b4031802500121144034961b00e207ac226897b1256240c1488295222a219a14ac70713524ddc119829485232e1461a8291314a3042038c0250fb6002400a807102a763943ad85e280e3002401280632c361134034876b02a6160c03883fb2ca60bb2038c2ef19f9018e00a8009004a1dd43ed80ed1dee07c403185d110d6191c3b980e7039a0ea400a87db03e221ac3238ef70eea039c0e685d10ee2586c1be845100d20cb44bd881f1256240c4928071071e1414bd2986a8a0b2f847e48b8e871f5be461d432d802a1f6c0f8886b0c8e3bdc3ba80e7039a11447048cb90b0a1dac70f86232c8907362b887611dee0df417880a506162254ba0824924c614920b5c38f187101c661e8e151c0e1c1ca17937680c703b400480252c3600541be87db08a201a40e68b2100c60c4c1d4897b12560cb42ca87710fa21acc0388475051605ac43c4071858601c4369432d8cae5da49264313b32a0d8c32b40638ee648dcbff81f11dee1dd4073876300c6)))) (q (q (ReplayFast.packedGroup 6 0x1c00a808b0c8a286434641998c5a2c02062c681101a077ca56408baa6e1774062961b0fea022c0cc8b010f0e172c20e8d012d9e074449198b2833334d40e78cd8818b286489485b92189022e2998bc080e30024a9b8014808b10540389450802b2ca40cd800700121f7400a8415008a067ca2890f700e30f9c9be4045800e066c00a84152ad1005659087d30336001c0348071008a1dac20d9451034a1dc40ab8219150200544ba895f103e25ec8cc889912ce22ac575808b018a19f4444960d1645031668180c51c19022e3b89451196a32ec33e88892c1901160388b210fa6066c003806915d61daca2887710cb206940cc83670cca05a44ba895f0a0624448cc89330f7a1f0431483df011601149f78ae31c4a08dcbc640458f7a27d465e8cbb057e5abc38194b10b1201143674199800e066c0d2876b00d206643328219171e674c5f14219800e106c00487dd0ca60c7422041a58eea106c3b894510ec6504cb2193130e72069420640718336001c10c945105be01c210ccaeb043200243ee80070336192c8f9942116421dac03889d3281a27dc51f8a37149207d60b4858703e90866003819b281601c620d807128a1066e0cd8b28833f17740cf420d80b202720cfc7dd0ca6281a0cdc0090336083411c419badc208641728009000e1f4c0348b0115d62c7c0f682ef15720dec0cd8645074214bc58e419b817a01a4400886f16021f749348b1f03da2bac0c48b17012e066c0cf816902622c743f682f38c364d52177c7d300d21d8cb358b1d2dfe097210cc2e5033102f610c85dd01790666003800903322a02172c0070012192c50c82e485d31c4470e42e58432001c0348b2115d62ae43b599d3164907d648b93fc83331f743298143022e286440496270ec20bbc0cc861b0b1a1714c91845f2ded001e004800703ea0b8e86294511db204b216fc66d148107d65938b29000e01a459087d503ea257c410841b07da11020fac1f508062b4c0fa83f9080a001c57582e31572438c17a95f083270b9449640078326431416f800716010ace2c68424800f064c8628b21000e02f459382b32dc1064e0c98b008423071cb444193842217cc003800900d22c843ea82e90c222a041ff8193163d0ba610882df800e002411cd6e106fa438c9a484230a1e5a5402a83b106326122108cb0100120b7c308860d0be62c845938009000e2a043ea87f30dfe02f40348b1f03da449c40f89750cb224944a99199101a101c32e878d067a2bac1088239315e058c0b494ad163908e660881d12a6a175419d42118dfe01a43ea881f12a61e3419e897b125624ec004838d06f6025439b932b196632ec35a87e513be4cd43728045042208e216fc007017a5b845808b2716420ace59487d500d21c541df8a9d26561892153cb9d076907d60038a808393156c9fa41a78cfa1f1a0a9c34906aa039a05ed9ab10f634d204ac6f10dd2591a003c1530266001c862800905be194c04a8153000e050c05e883315720bcc3f984470dfe0cbc5758b21164a174c34c40bd85be001c0a980090ca602543ee85bb101207f40fb90f128a21a7c76c85250a92137204ac007218a00240a980950286069c7e9813b0ca61f7440485b303ea06e42238443101602f40e483590e9a1d9a0fac009012a069c0a081530ca61f74b638808834f054c1008007001202540f48143218a17cc0d341ad854e3b7c28085071db9025600381530012194c04a858f0b2606b41c781b6835b00240a98007012a0bbc2d886110be607a403381a780d22bac5908b27163e2b4c58b87d507ea0ba204ac6530fba2024ca88095037a014cb634095b2a2648c17786110ca65acc3fa81fd012a06ec05e97f30cfe137205ec7dd07ca15243be87810392443488b409583ee12fc0d1863f001b106cb55400782a6002432987dd1012001c3ae800d0276069c04a858f0b6e1134a2899e90d3e149204ac1a70012194c0a981ad0372001c006813b012a06a422f409580121f740a98007001a194c0d381ad037204ec04a8809017a144c0e4880b08850726196880c835b00240a98007001a46240fb81fd034e04ec0a18d2b0282194c3ee88090eba431c91f81ad03ea16fc234847f28a21a0c20d909f0392666c5228a4913de5d5a0e4c0090fba00cc073847722721e0c0018733056607220fac00902a6001c00681ad03fa069c2dd94510d061a7c292809309b907260028d2d17f906b600487dd02a6001c0068653259204ec04a8809017a144c31f96bd28a1069e0048153000e003409d80950ca61f7440490c7011a22e4051851f034e16342d981ad1016118a0d6c88907ca1e0400187331cce2c7a0d3c6530fba202429080a3218e22e40d3808d017a5144342868303ea0f441908444812b194c3ee8809040202540dc80f10cda61b4288824a81e3611489d809b8cf2203204ad40b0146147ca9d867707a24cf2006c6530fba20243ae96b3001a026cca880950a42144c0dd81bd301607f40fb97f3271e1f4488680b78f021e0c073409b8ca61f74404800d0b1e164c03085211de225ca030c0610375025632980b6801b194c1009851036e148428f85c5213654ea003c1530012194c3ee8809012a00343b383790276001c04d83131346117c0dc81fd03ee03c440686830efe039a078c77d07a1026e0a086530fba20240d696c6800f) (q (ReplayFast.packedGroup 6 0x90c90f956705d3621412182af2282432ca1980d30fd5038e28484f701c6053c17446658f9e1994c7d41e3a656078a3abc47308e22caa311c2430c4650ca3a9c7df00ca5c8a26ec78109b91ca62ff8b0688cb1f7c2c6941103ba04f421241e38ee2078a1b6c37b2c75078e1bd8269075e0ecc0f1846506da1ca43a9837b04d20ebc21186350fbe5e1c1aa87d3225a25843d989070eae44a434681310b52295a3abc37b04d20ecc0ae99d68ea71d4c003472986f609a41d783b303c60db4232837b04d20eccb2386bd02ba271c3944501889e14023a9c60516891d3e9ee859508491d1e1bd826907661f7c0ae97870681096609e825886db0db4307c26906f60ebc215847686db0db4a10860f28421f7c1bd978704d20ecc0ae83af0846001c1aa87d30e8e44b44bd87b312061d3a1b6c37b04d20ebc211871d000e09a41bd87270fbe5e1c1d9815d06aa1f4c896897b0f66240c1b6874fb3ae0dec894868d073e04c411585a931de29521b6c00704d20dec39387df2f0e0ecc0ae83af0852106c3e998eb0e520064066836d21960abc11598ef14ca28bc42a89d48e530d04394474d9ed21a3423f80668e8f0d543fe87af0ff20c4c3f7959f1ad9183e00383552faa183c17097d28e8b0dfc1c7816f07151ca62c687df28b25a041d186bd071d1c9e30383988e434104919902c807b00f4827471d8ffa1fe457d45ef8ffa1fe42f78e9f1776025c6b24711ad9a10041fd8bfa8e1f0d4c15c4709ac4e1a12381c7e7198a0ff4bfe46fb9b0e1c0c6c046f5aeb6320a372c6e51772101464946e587ee0fe45c946dd8dba2ee41ff8d3e8aa7154c69f83f519e91b86b1385468dbb0fcc1fc8bcc8d975e845b044fd8376521427e46c78cda1e043c184528b97172c1b8c2fb06e11ae64488b528cff19fc5c483f717351aae0f68a308d3f4c5c94640a7814e072a32bd5572ae114d629a83fd07e63252313c7fd0ff2309a2a3c6270a8d109e2138ff88acf159c32b8bcc8d2b1a54201840116fd1a565c0840517ed1a461f181df029e0e82347c3f71a791a363458247047e1a22345c39f074a04fc1c54689871630c41d04685b38e1d4c8028c748d070e7c1d081f333a919fe20283f918e519ee3fe87f91b0917a632185e8882b504408a84148cf31d9495b46658cda0f8c40642b38fba0aca32fcf8f1f4e3c942628f308cbb0e2c1c783a08caf101465246418c820fcc1fe8c988c8332ac1fb8d448c6b1ff43fc8d8a8c5f1ee42d3462d8c860b02314c40508022e6a313c3f307fa324a312c3570616188e8a082b88c1f181459f460d842e09ba2f7c7fd0ff2325a2f5c66d0c86126c97c86388bd31f2c33688288bc71f8c3f08d1c8ba74d64cae45d1824605222e6c3f5183d0f6e1ed986e8b97014402a81bc86570cacca345c58ffa1fe46a1432b86560eda2d8d46b0b39168e33986ac8b3b19f4968459786a645c22c9d5c11689162e07080d106d5039606980e50af51626ae98ad68a171064285446b951a07b45b141c1838211acab44571a79a11022b4c5710ad2039a2b5d10d0245026e215809a865b0cb45a6456787fa0ffc5c94565968217e45a7455387e60fec6704547994a0fdc69f4535994e0fdc6a045338e36001a297c37b33ae14a688697fa8a4f58d45b0451f87762b82289c3bb1a39112e17887a685af0b5c22583f9080a3222288c031003e093a1aac3550a222dac3878b2086271ff4189408381f6020a288c7030e362c8a174d4ad0a8e1422076c69101da1a441748c3e8a1707dc22145098b1e1914283c2c1024218fa282d90b08ed140604e87d089d365d456f44bf8fba163c3e844bd82d25a9a219c7dd013a0fa2192c3250865125e1fe8c90861b007c186448f891e108423b448f86f60edcc24952488ef0ecc232c37b02c2047c1d043d98fc60f62226c5ff15450e3e0a2838e813f191ca5f8639013e126a061c3830185112e1ff82d6888b30c4894441583ba105220ed9570b811056243884c881b1f2c2f386fc86ab1dc41aa43ed95ae17e456c43e7a3aa4cc21f2c3ff2b2d0f7e90b82f486ab0d5438a871b164d073e3fe81ce87af675c14b815d09cd0f46339849686ab0d545b7438f827a00ca1bcc35f087d0d563908b20865b17e459f43238276005a18ec22b02b1084621182110a1d0c661ff840319e90c4e3fc8d7e85eb1b84c1842ef83d62f042018ce885cb15b40ac80212c9e3b4216fc1d121f10afe2cb84248473080c112c35f088d08661be839f048e43e49a481d1824205220e7c3f7312106963b08f7083330d4cc8095d0819f0804a05846509790056326947080131de43bd80e6800f002400a82e3000d01c611282d8800f0054003800900e2108cad987710ed654dc06787f50706108cb55858f2cce4434cd140cf870607841f54043ab66108c862804306465492062c1ed012e033a045c7d527d902062d990c480e300240038015034a01c42c780c501161f7424781990fba43141bd87f30c1a0e94395813d02c20ca2038c0150012001c0388b21034a022c0408198817b0ee45694081817a4314c7587f30be61834395876b039e34d46ca8d971b3a30ac6cc8c9d01022f020e7c7d515d607440e7821903da61fc4928b1d31ee2c6a10ccb8f17c60f5c5f041d180d230f461d8c392cba579a0e7ccb71c2a0f5c70b41a5800e586c00a408b8012) (ReplayFast.packedGroup 6 0x17441d247c38f86001c7a0906d303a131c840853f101d152e2418a170c9a146c2a547c380b2120c24480152f21146601a87e7081e0d5430c8691000e14641d487e7081e18647a087df20da607426390810aea21fcca290ab0a7e1af400f857d05361744082837d0c8e1f0a28cc0070fbe225c02c8483091200c422a824f129e146486348979e8241b42638897210122e6017801f029122b693983a49077131c85590808f8745e42a881830732319454287c3150d1a6606980e1040d1a4626e80348a0b1f7c77b837d095913e635083770ecd13763f3873306da1cf21aed1d527c500d601a835c88ef0dec446435d881e0d7459440eb9e8203ac7c6435986f60ebc20c835886bb2df44568b4686b30dec23b4321a55a438414d40f78fbe22e201ac0f7118a00d43f941ad85260a341408ff4821b233c353844680f33bf477f84af1df500d601a929280df237c78440358dfe03dc3ef88d7218a185401a84470882080c351869d0a0a092437485d126920e8434887cf0c76005403c4035a18a043421680f711ae0c8437786f10dd2464c19790c50c2a08ac37f87df071a202c1ac836b22be1a0c06a835d0f9e0df41bf839d1332001c41d84f9049e00d426e806f035913765768b310d322aea1acc6ff05fa0d649a08a170c8601e626e89bd1356269c03c89b091c71f7c37688b891c3462c7cd48df9e0a12bc78348d781ee1cda46ac6a3101101be037828111a7234c26384bb2045234e5c6902691573c542578f168cbf22ac59343c98cbe267207bd535225205b4469406f879222d4416806f01d603dc7c484b51f0d234e3ef81490702049488848d180ae01641d246a9a96e4b9a2a5c6a9129e152c92f48cf82224b02466c8c70ecd232e8ba90cb028a0e92463c5bb0e3711fc38d45fb96d217ec5aa48c5a346469c1d24505a5260dec20c850491874a4c11f887a821b110c4068441021a46f245dc7cd08cd22e689481230f5922ce62784df18bd22b65aa89ad16e122ae5918ab90dbe2c8244ec70b16d52266239960928ad225e2a1888a9123155c725488b911656e42234873892221ca447c7d52fa122361cf83a100aa4322443c6f9076522161908784910711ccb8b958890ff43acadc487b8fe60dec0b6929302ae093c20c829f08ed21e69c2846687530ea41d248778fae257c49984730d9a1ef49ec44d78ab2135a43ac29f0dda609a425c7010d6a221a26bc46f0922135a27bc6731095124e4d785ff134506462b684930d5905fe04d864308f619b41ee854909ee0644017817e90d72f340b48dc090cf056429d831b2429218e3f087e31b7913b62ce951d09da05dc019485f82be44b242ec7e30bfa44b22e6c5cd181d15be3fe935a815b22e4056856f0d6109f64b38969125e09f242dc08d019a0364427c36f060d0c26048808d06112136678840317911a3e3df8603092f1a3c1f98496908b2f2c6794843a4f20bc44da80e6907719943e848398ff21adc8a848378ff2663241ac3ef335a096a347c68f19451c6e38d83a0905f0fec1fe8ab290570ffc1fd8ba68be34aec2f8482982b230bc29d48258612575c185481dab3a2c122b3c3f307fa2fe2084c567179a32940848da6878b3b441e2802090374c1c0a1899900cd0bb617681589033396c71a88811be515ae2b58148902b15743c5481387e60ff46464805993e0fdc69b4803adce37023ffc65128e11fb62ae8e3e8fd31f7cbe247c9ac4629ea3e3c763226d138e54595ed1619030627180c08e8b15349cc471b8f9e1d12363cf910d8d16b63018802892719b4249406380c616b2389c091111d03b60768712868710041a146618e3619823e1c5fd21fd18a61fb862880bf15b402f47c18ca6284a22cc45911ad1e5e3fc8ae28c8f191c3cb47bb86f666823d4c7d311ed0f861f089808a071ff4281427d8faa09f212ec7fd04b90c5e3fd83168823191c208415f8f52057a12fc7df04bd1eb61bd99d685330a64ac6475b8ebe52e2393c5ff323d1b6e32388e68acb15945bb46bfad7e5b02311c7e51715123e393800686db0db40f144058db60eca1d4c05724e50ba6174840507ee2eea174cc9707f22e5216dc893028a61f41a9875b05d20b6cab3862283c7078c3f3848f26560ea43d685f30d7e0b5c3dd98090f7e0ff41fb86031a791eee0a193428d7f17cc544837d1dee1634a2c86bd0d7e0e3c9a585c31dd6648c1a047ada656078c1aa87ad2c4e1e1cc7587c08f5b4cac24781e30f5a0b5a1d4d32b091e078c3dd83a925fa1f0a3e2c3fd07e62ad23e1d7d507fa1196582860516010ea63dd932b091e078c16b8ef706fa11941d497d50c0a10141fe8bc48f774cac24781e306aa1eec16b878725fa1f063df92930456151c7cd9777126a1ecc48396ff0b511efe3df8ca107ee34e23dfc3fd07e6323a3ddc48f0f5b3bdc3a3c74725251e7e6e38db526ea36fa247c1e32656123c16b837b04d244a41d783b3027260ba3c3c78719520fdc6a1478787fa0fcc64b477b8ef61ca41d4477b87fa0ffc53c448f86fa09a4247477995de17e4578476f8ede2ba41fc8a7e8edf0ffc1f98a7c8edb1db469b83f917851db61ff83f3176502963b280a520c514b6350852c85b70d4c4498243260e0514174883f22c602ba054c7650486224cc42837f0eda49cc054830b05b60c223b6c53b02b20b6e1a482da8eb7))) (q (ReplayFast.packedGroup 6 0x607429f888a86ff02ec39e84770e650d66003834d87ce0d3426284c71e810d3679d84cd210109e67178de70ab6386a05dc0bb006a09e41a683592ec6120a1acc1e71ed21fcc98388c70e626654bc9434d806a186430d834d1ed2231a1a6cfe10fbe0d34a719792869b194c0a1985100a6080492a87df26ce4d2c37b913730524f2c9c083590d5909e605d803504f20d340a187c1086617021a6c0bb1392120a13cc0bb006a079e3298655090502ee05d87df069a00d403386150402502c8b8933d04f2079c356435990165a8205dc37f038202ec205835908ee4ec2205c37f006a1fdc033840f089902ee1a6803506fe1fdc033840f26821d84003981d0f2a0f9c7bd840f051666ec05d437f869a1e4c9a0434d806a194c3278615006a193c32a8807069a601c1a681c1252600d4329864f081614441bf434d806a0d3499881af22510d368628739000e1e641a644338b220164b3b848686bf0ba4bbb86e485c741b4c0e883b1e81041e5938b170ab62c7a075cf21095e3c8a01ac03501d6232c462835f020d03ae075876b05c50c9e468809308ae1972171c2e3064e0d9c121870e85b30b645b38559165d0c9e9498327252600d428c80ea85c70b8c94943ef8e7207060e0931485c703ac3b580eb006a44a40b685190e7a0b8c1f78359b2160d621f7c0350b761f7c3af824126de1c940e182f90aea121c7a084551fee001a171c03501d6146439e836706f605b489480eb006a1f7c3af824126de0b8c1f786bb281e0c342194519a2521f7c86285b90b66086c139887a88ef09a41ac4451a27e15c2193c3270e7903ae075836686ff1144b4d837e88a342ac226d81d000d0c9e14f835885f30c9c44442db819a03641b540eba52600d422887c7006a114407582db085a1f7c1c687371f2e03b49b782f905fa110489f93a7000e113439080350a3211da226c44d156114662dd912888ef111c01a864b306a528423b952726d911de39b86a7000e4ec41e44451848211441ad8763262a55a40ec869921d60b44917830688a303ac1248241006a0b6c39b82e307de5e74003894f0aea1d9422843ef8fee03b41f744518ca211fc9ef865c87df001c193854a85c71fcc30d40eb81d600d412082490126197422b82410492024c04e82e313365344b6a42e38482092404987df027a0e7428042d98aae157459a41c38b7a11fc9ef838e81d765fc1248241006a1f7c1ad82fd01d64dbc0e1912905fa1f7c94841c3806a1fcc30d919303860b641714327ad6e17ea16cc5750c36001c16c894e85c760cc2e142d98fbe04f41ce83208387194429540eb806a0d6c16d82e30e7900d63ef803505b20d7401a40378016111a01ac0350ed64a4c0e18037006a08ac123823f04860c9c075845100d22c8c5938a811642628c55c43278906122422b875d005e1b043ac832707dd03ae0e193b101d603d430c80370486230a0cac77d01cd03ae0e180eb328a065422386a708ee103c399981c88ef065407584470d4e431221ec75f2ba10fbe169814926910656075887f088d03ae949803706c209c4216838d23260aa40ca8619081e070c00193e501d5070e3bb8034832b00dc0c2c2a90fe503de2a18578806f231401b4099a10e392c73197dd1cf900de01b876b006900de9498037006a0df49a4805502920484a0283ee80eb15d41e4403d9e5a3cf479a4037807a1fcc2078477006e186411587251e8201d4149904f087a615c07b407595622a6453b8aaf15520fe4c77403780ea11dc01e87f3081e1c947a08ff3088e3f140e1842d23263e3401b818505ba092404c818d032a3f740e88fb489bb0f2400344d3a3120e9201ac03525250f9e836906709a63caa05dd6df0e3e0d545b8405780ae122201ac03501760f9c8d340bb806a02ec1d4c41b2c610dfe4a7800686db009c3d640bb81760db426e85190d060dfc1278007003e5a6c4a740bb806a1e5405d80350fbe0ea40ec879d088114663f9861889bb0db405d81c100690f8e10183c686db00d41b6872d048e0f863ef856b22510db601a836d218a148a1d4c6a5238d0db605d80350f26186430a86a324990d3637780f481770db401a9315088e110c9a483a123260f841f1834d0fe618642078c6515262a3c53e8a7906aa02ea1a6c3a90069079e0f3877306990ea63cd844686db00d4998839d262a1a0a13dc6b707550706a0981c084f31e8c350421980aa49420d5c1ab04f60a0478d41ab9e160a4c80f4035806a09e41b697cf0356086417483a90c32247c7658b512f762dea1d4c7f306db0db4949406f91a601ba1b6c03509ba0db413c8243047e21ec30c436da18a2dea13cc0352f9e01d401e87f7123e1fdc5bd8b511686160c3f18278830b44a40b68297049d01d630c87f3007b1cdc4718358806b1f7c01a87e706aa1864207803d00ea061416cc39f074a1f3402485d0830b09c4216838d053a0aac11f824304320b643904075918a00f601a87e7081e18641aa842d071a1a4428c827106da01d4bce88d1075208fc12184830912086432f8647005e0b644a78149030a4104390851d1f6a3f749e6803d1f1901d63f3840f0c323d04836803b0a964f9403a454ba0da3d04c0e84c7328a420228cc691006a1f9c30c840f06aa146400387c30a9600d43f3840f06aa18643488f410fbe41b4c0e84c72102651485586bd003e) (q (ReplayFast.packedGroup 6 0x125626184b120ed119e279846688ef395c731855b1c6d0c16cc98304889b0f5c2268e5888af1f544bd971b21be24acb2b881888ab1ad46d9445187ae5cd49d08e8a841f083c945444d88de11cc72343d788e211cc71b4279a10e09e21e0c6432bfd0eb63ea97608717545c2d78b4486ff1fc43b643598d6a0ba20abc37d071608540ab43278e2e1c145ba42e98faa4652162d5df16e10b06017864509e60b02140cf9b266a3a2a0facb7b15262d545af8aff16e22cdc0fa8acc83b30ba45b2885d16a100ee162803b1cf2360c5f78e6b078239ca0e9c4f30a1100ee0b687d50076257c49993771cde39ec32d8e7483131f7c33e849b333213cc3a8838b0fa105b63fd87fd1aed00ee4af9127007624cc99a8e7882af1f3407a838a82a31fec3fe8d72822f294452c8a690bea297a03dc56500f5044630189aa81eb13bc94540cfa66a2dc203dce752806397a01dce7b1b12334c1fb9126806f0c0c185875f242900d601d8035218200dc223403b806a0e948c48447006a4aa41d24035806a076401d933d082e10648b880cf28160dec94987df2f8a054417e81110d1a08e4b8480e70d8219c427c953a80770764894807b02ae04e40989293045663ac1bd816d0fbe498c01d80290056033406d824f2c364cc41eb8daf0c3a06bca4489c9022e15dc07a845082af26fc50c403b80f644a401a837b02da4a4c3ef803b218a586c90b82190bb60eca01dc03500f6055c209816d06f60764c7587df24c644a409c9293031210b46d7861d03a60c9c90b8219076616542f3840d308a0894076803b205a3d0483681af050227241454327806a0dec0b6912925261f7c998837f075a0d620e9c07b03b244a43c993410f36074a03dd12902624a4c115803503b263ac1bd816d0fbe0d9c9959263025a024c06680db259a01ec19390c50fe617cc39b940f089a114651b8a45147a5e24524444d86f653dc37686d90b02666c4dc89ab137a5c844e1440b93c2279c4f5978913c50c9e6d7873d064e102a219c06f078622bc8b3920505b23c4a205ca4d149628dc52287f1147904463ef940b22e2054499e831f0c9e08041b581110b450f9e345824104921a221aecb19162e11d459041d9806a04a401a87df03b21fd43f99293225205b41bd82970ba22234c2b8875076509763ea825c83b3076401a912902da0d9c99583e728260704b3b835d0e710f9e9498367048207643b2932b006a0dec0b691290fbe102c93183e704ee0d74446832887cf02341f393de86bb0dc41ae418da4e20632205c3670ffe07621f3c093019a036c24a852487af0dec998872d04d20dfa1cec1010a490b164d282c5177d0d7e033800685f70d7c89641d9806a1f7c949912902da0dec0ec87f50fe6174444683b3053e1bb422841d9806a0dec0b6912925261f7c0ec92ad05f60e74c11861d0ba22234868439d806a4a4c894816d03b20bec1b8c37b0fbe1744446888685f70dec3ef92ad0b1a04f410d92bb291107661b8912903b215d439e82fa86ff629c1d74371a6560d9a1adc50d1cf90bee003820787920bec4a741d9806a07641b0835b252644a41bd82070d050d761bd87df0c3a0f5a103c7df0b1a08620ecc441088e076410380cd02590d661d9821709ce09dc95695c925290c9e193861d00cd0546327928102a254ea193c58d13410c065b7847316890bee2dd988882a319d43388150857f22cc637406780ce0d3426a84c9099e3ca2112d81d296e52ec35440eb844a03ac25a84c720ad08968298f1f09764142106c5430d3d063635d81b681731c8c4c484b51eca000405c818d1f2506de4b882bf006506167738fab096a3eb2086c4c709764112081cee51dd102ee7d899c11f5102e67ce84b51f3d019e1a6806380c6132c2618f3e80c73cbc2689068806f47542694035806a00dc1ae83a4806b00dc01a813f2312468c11290ca806f00d410680370caa019c30a8201267a02e49a483a100c606da05cc035017608341ac803700ce185409f80b9267a45c418f810d05f6040c0c2836a821b00d405d820d06b200dc0338615027e02e48b8865531ba4cf418f839d281608043ef81b903be0ddc00a86ad0fe60aa4931821933d2149205cd33d22e20c7ca0582010caa637434590e3073e00c4c1c87cf0f9a14ecbf78063221606e41b591090a42145ca9a88790d59018e0ef8063271d019e7b488c700cd00de01a8037017245c43278201074a172cc2840b9806a04fc09c8359041a00dc8b8864f281602ec3ef80b9073a0dc440482fd0ece11f43f991710c220aa48b8864f040206e440487d105fa043428886ad0c66167a05cd33d22e2502c10090e3073e5fbc9c0995d03be4e3c33680b8806f00d41ac820d017618547b486530286019c3f993072da2648c92a832726820dfc0fe830100c2092c1f3889305522334220877d006d0f9e3299341260e206c17e880b08810dfe32981432682019c4688a47088d0d6610680350fbe186c100940b0c9e45c430c814300ce06f446897c5118e4e02106d0c506b2102c02c8035041a10cc244845506fe0f9c00344339ed2050c38d440b86b2234401a87c106fe0834244800708aa0f9e4a7851b1ee108361ac803503ce120c42b925502861f0410685c080773d048368fdd1fe600ec8bb4359806a033c01a8995081e0dfc1ac80bb006a2654207837f000e) (ReplayFast.packedGroup 6 0x1ec43f187e105d239a221dd29300720dec3ef829f07b360c488682f48667089400342d58d8a568a12ccd751efa1c4c4fd89f91402280c4f883d913fd074e24d846680731dac008c03506f6004412c803882130ba41624039802263ac01c85f306aa0dec3e980350fbe074ca1094590d664a4c115823f048e10ec16a83330c6214a43628211083e4ab416b8d75225214d4098880105d20ebc43784e3080e042221dd42130b10426084843b16dd042669f886b021110ee3e9881f119210ec56243e19aea43720e9c37b002200e41aa87df03a64a4c11f832d848e0cb43e8849301390cb688686c508b6118429a983083a700e401a801131d61dec1aa837b0fbe0cb4115823f048e0ccc013983109a214d423489bd26a217cc0e9850d21bd0cce1bd87df0b9600bc32e41d3a8024d540e9838e865b00e4008837b0fbe0e940a2813d0926172a008c03506660044b13837b0f1e004401c837b006a0f841cf822b065a12dc06d81110d3e26e225bc7e700720dec1cf823f0be61f7c346848d255a56fc3398dae87c300441f0432d8fce1de4728832d2ffa637c28386b886db115c1964341885246b2008c03906aa0dec3ef83411dee438c9a4823f048e108cb4a95390762048400886bf255a14d21a0c03906aa0dec3f380350fbe4a4c115863f0aca03741a0868d1382287c4de86b5096e0ba21a0c36d006a1f9c01c823f048e18fc2f9837b0fbe12341a087cb02ba17b4339855e8acb1f9c01c92930c7e08ac1aa80350a1a1c0c19683590ac918fe2f983891b5d157e1aa87e70fa6164c68c98e10a4e2a0c2af987f010e1fec57945358be60a7414f86a9000d01ce490897480730dec01a803900e6096613481e30d76591a039c03906f61f7c0398ef7269200fc12c4073807263ac1aa837b006a1f7c0399293045608fc25f85348a0f0af4bac44bf8c8a163c25f863f2c0e141a31fd401097e266c886841e8aef069c25f850930620994b0342f3b1d6163c2bb806d09e21b6c17945eb82d23f5a039c0730bd517ee2fd86ce80e74a4c123803931d60dec3f3857700e6148c09e82f28bf724cc4b685bd0fdd17d62de912c8b9711f43e8964704ca0272291d4010a4500e601a833306f600e41cf823f0fbe172c77b8445007f589cb4a842301ba00fa2e5c5cb0bd70dec1cf822b06aa00d429ac5350a8e054489685618fc22daa29ac5610f621ebc3f0853505d115863f793d712ce24bc2b045d38fbe158c0bd45cb86f600e41cf822b225204fc09c8035095e15c22e1d84d2c0e602a2dec7e10fc62d3a276d3e709d916967c885ea8ae30d542b8896728b61fbc5b585350cf61ec41744571925e008c2b0c6410a8e4cd429a44af8c920e7c01a87df096a401c0e34411911a0eca107c37b082213c41d1823f041e1f2cc7e933b259e202cc2b4039806a00e4199c77703c500e601c81d18a1e5a540be87ac807300d401c82d706aa1f4c02e896728b61fbc5b587b10f5e1ecc174822b074a04c429c8b4080730dec3ef8333007261349f386c3252644a412381d1031100e619980350fce1e2401c4211a1c63bdc1bd87df042101764978901103e1edc3fe81510d9e0174257407380e60f72199c03505ae0d543e9802312ce516c3f7867b0f6225ec400892b11364a4c11586cf1afa372c7408ccf066639fa011c3550fa624bc40f87b70ffa1fe418986cf1ada08ac0118a2680730b5c1aa87d30072516c3f787b10f5e1f8c4bd8e691c9e24ac367805d02bd00e616b83550fa6259c4b6881f10421ff43d78561007234fc6c096ef192515863e98967103e1ff41aa85710ac234f469b8d3f0b5a34e22b8c7af0ffa15c46c045618fa6259c40f87fd12de24a41aa837b0ac2289c09883a304564f546b08d790d562ee22b0cd6b176a1aac6ae43dd90fa026c336864308524be41ee407386f61f7c04d866d1f2201cc32183dd095a204411f9854896b193c3368f912fc21a34018801f0ac105ee01a8655200e12d201cc7ef09e24f5c13e822b08d24404a228039003a013c0bd820e8af31f7c40389850d661f349ae82e88aef1ddc0d3450d8ff61ff457941a78c8a069a0a7c14f25926494c3644af8ff61ee42d48d6880db19b4039806d1019125e28684970a8e1efc2d684ae8ae3359c6bd8d6f0df6199a1e0c66d0c860f042b045638eba424a2a2cac128062af229fc75d256d0b562c68041071e3baa12dd67f05aa096a291c47d097d14867778fe3098e271216ac0e105aa66b228ecdd30dbe32b228dc2ed08d227f228cc475268a507a28bc3fd2e010dfe1bf8bbc8a1b190438a854689f31adcc6d44f38a361d9a033c0670792673c30c437fa6f20dfc36e41ed83da2da2265c6512445026604c844d20cd0fde1fb84ca83b7076c10286b089cf5154a588b7289ab1ebc2a244d39b060af466844d1a55a4384b8e40b181620182267d7db099b2c345828b131606212c58743818d4e174a0abc38100c2055cb7180b181620346068913a87ef0fdc1fe8d4682f305e4324859b09e618fa265cc9b07e632b2264d59f2261131635a86e326e61b3a261c7cf117512e689d96b0896f1f144cf43c592be0b0c9ec89330b49084e018802f08b6083c12183c50426056225ac68d09671b0410a80f489631b843df87872f1212be4098804892b12bcb39849520d212dc83044af8ac612cc83384b920bd))))) (q (q (q (ReplayFast.packedGroup 6 0x40ec2e843e186fa3bdc3ef813d013a13821ebc49109890e2e7438e8305aa56a21adc44d0cdd013e995804e818b1ea400390dd08a1013e1ad80c5009e1f7c3b5852e818b00d40089129016a0d6cb0d804f28420b5c09880c486b7013c3ef83d706b61fd4297435b871610c401a82d700220d6c003438b80220f5c02781a7087610c401a82d706f65164359838b000e000c3ea83e1103e64fc4a98e4b102a390a1ebc04f0fbe0dec06e8431006a0b5c23387f50efa129c22a867d07ad1156027803505ae10c423387f50fe643142f9877d08aa44a2233c007009e1f7c1bd80dd00220d6ca2c86c32252272c1c7435b890615d40018733089a3af4834908708ee2fd41ad8e4a88ab22e425381310dfe00d40a88455099905463db815088ab1bfc2418007086215d401a82d708aa012415588ac88ab082429084e308d6127c43b8b2a8863013ca10867308621a7c2a683d68863013ca1087df06f603743be8673094e0f5ead087ac875b1ea421d897512be24e449983ad096e541499a8e8f1c963dcc73143ad9d0e3a0c16a96d287170b5c7238e871b062fbc73982d502d2137c3d542d589a63a1a166c01100b90b0652c8a71144a28cc5278a6d09fa29d20e9c1d30065053e43b814f1b6d0a8e3fd87fd1a75053e1c5887708a9017624180071c9a184c2ba8098809f1f7c02e804f06f605fc89480e3284a44a402e804f265602d4098803502fe0b5c00880c481c7038ca3b8508809f017401a87df009e0824995837b05ae44a405a82c10fe6586c86293b107b215d415282a3000e18542dd85210226138c16c87d501d6053a0e5c29703950b06008805d265607d20f0c3b12c8220320efca7313ae28945028a4f1ec6298a0a7cb0b160e0c5c58440eb887210c478c92b101d5013e02e87df029e013c3f9837b07b2099414f83a3039722e416a404f8022053c02e803503c204c40fa8243115a013c0e581de83c3004402e889303e9053e02e80110c9654dc0a78a1903e9053e995805d0fbe1d9c9b7405d86f600d43ef988505ae01740f083a102620b043f9961b218a1bfc30a85e9029e1f442c086150c8619b431e84db0be6001c1d68b4516de2cd41668b74875b0eb42ac8b3316622cac29b8b2c875b1e2c4a98821075a1f544779447114e257c3fe8d5c875b240447785a9198e38c4b468bea858307843b580110409084e2f48f9109590816399846683c301740f0813d028a148a062c2090189078602e858f05820e8c4cd8247090d01ee5aa8b15092211aa02ed885006a1f7c1d08131016a078414b88b921aa1dac10987d10d6601ec3f990c50dfe185404d8baf07660a7c15282a3099e17cc00382050be60b5c1d6815100ba25844bd8953120e24ac2a2908b1daa156426386cd166101eec42803505ae00440b687a916e22df44b0897b120e24ac03d89fd07ae001a1c5c87731b63692102cb6f2a2a1b3449a8907071505463fd87fd0f7205446af85191ad1077e0b68b7d16e2141c0ef41e18742621400880350fbe04f40a285cb30621dac01480cd01ae666c50f84d1040a272c3f990c5054a001c42b80f70c221484271883d133e07844c7451d82da1ea4067c97b1256033a283cb3716ee2d1c57f84fd88ea0fc224ac0070c3a15d42538494819f2df40678b76896f1b4c9d086b51d15124e30c80070906651411244678c32000c0038483081e113483640c5818a2c520efc1df1ba9116e5cc8bf317e21b7c5f740c5959a2cdc54980c516d1115e3808b7688771ff43fc8d8c86db37546e7851d1ba10b4e1ff83f3177d0b3635a851884271dfc1694157ad66055a0f0c7d50a2d077e6e797fd1ba236ac4258db88307060c0ef81e110190046995801083c70d2416681e3027e30c427782132599078e32a84fd29a505ce340817282131d6c02781e4820f0b640834023a386531a008c0350022008c3b481e28047008cbff8010804700440849677002204243b08f710876008a196c7df0a5d00e614f9292804700440849677002204243f380230eaa3932011c01102121d5401a8039021200440d2800705ae0d5401142fb81360f1a011c2fb0046259a17dc7ef28b61ecc3f18e6d1cca393cb908e68821300d417d98eb05ae00e41aa837b0fce0cb4a2c9421034e1acc6ba836d252608ac084436d85f60cb401c98eb034e35d401a82d706aa0db4115846686db0bec196803931d600d41d28131034e35d4a1082d706aa001c89685610fa62584896866310da1f846b18be91c7636a47cc8e40865b00e41bd82fb06aa1f7c1ec826506da0cb4949436d8fbe0dec01c83d9006a0becc7582d706aa0db4b0f829f0bde17d21b6c03906f60bec1d298eb027a15dc6ba803505ae0d542fa42fba526091c11f822b00720d541bd8011006a1f7c17d852908b6115c89485c302624a8407f87e909ee1e54003802b019a432ca4483c881ff35d41b6868f01fd119e233912c817302e44c340ff81fe0d6429344678f621f841748b6a88b70bec949823f045600e41aa837b00221f9c01a87df08ae44a42e1813108c236bc22d44618f261fa222dcd7506db12c41b6912c88af0bec21dc7df007214ba1b6c4570ac10bee9498247047e00e41bd87e70fbe10ec17d912902720f6495084d1053a001c30c822485f710ec949822b00720d5401a961f05ae17bc1b683552c3e17bc11582d705f6) (q (ReplayFast.packedGroup 6 0x38c11f8254815b0974008836706d244a40a2813d06f61f7c1c4809b0c96212433b91a304360aac056829b0e4a001c39e8777044a427422c833103ea096a155c7df0436192c3bb97b284b700144c7421b802244a412e91a3013604f40b083890e6a096c22c85910435096e1bd801104b5097612e861a850b2884a00999b05ae27440ef912d077e1f8c4f24281805200ac36241f580221f7c92840e3816a0b5c14085ef01c617d40fa42818fa20b5c23e8523143e17d44e5425d8fbe0dec89485b30fa200441b38369028a04f412e86bb2d02140484e824f0e4a1cf4046800513b627cc1df8a0484bb44a4008813d013605842d9837b04b71f7c19441d99aea0d54365971b03b1095600280cf819e2b32123c69b310e0dda011d0fb004507b600387250e7a0b8a03fc07f0e7203b40f6424380221f7c12140e581ca569a121d49b300108fe3bf9934846b1cec10dc007044a4a7c1af40a981522ac210ac0110d0508466378c4f18d2315cbb68c5c82271e6408983c6829f23e46ea88f9029d083e7238e7309be3a1a106cbff1812075460241ed800e3934309854a8327064c7cd400f86d24e9c00741e784364ae20f1c27f2dc501f6324817700f9072e3bf8194838f1f7cbfa41898ec6210a0bdcc6d185231a460582bf18de1f547e34157952a2ab454f93fd1549054624292650745053e19b8cac824f161462c410d8e0e03ae23a996480cb01941cf82410cb901ee62a807b189103763658231019f5e3c56140a9954e17f4551403d846200f425b407b98464ff4628403d9f925412007cc6f18da302c61488db001d00e633985f0802300e4a9a803d0022272c3a38038809f0514159403f8e2e21da01ec60f007100ee1698bd307f2351a01cc0350fbe00fc01d80392846037432a90070d1a00f41be9709310a013a037cdc11b62161403d403d8076037401a803f0caa00e4a1190070d1a4cac10a817b25260dec224801f005e00c4b0d84ff002209c43ef838d0fe6431400384ed0682470ca3c92ad053e0aa4155845f0766177c3c294850a86148403780a9019e0f0c18888b1115e22d44759167105a260c902803d1dda0a1478840dd807600e43f987f522524cac1bd9293048e0a7c2028148819f02a421c852080f7151c29c403980f600ec3f9837b0fbe00e41ec40a99e320434455407b8076431401f87df0ac6132c30a406786ee434a01dc03b265600fc3ef82ad00764a4c123932b06fa108cb4a8127042100ee033803f00f602a401d40c5841a1a7c2d180070e66498c2a69189079100ee94980670f5200d401f803b034a01ec00883f7087608ac067407b807600fc3ef85630ba600d432a900704860294055815903c614ea033c03f0e9a00ee01d807b0ed6019c196407b807e00ec3b087df223200ec894876b00ce0dec3ef81ca80cf59dc01f403ba65600fc01d806700f60d14196407b80ce004401a9293045601ea033c01100760dec01a82d7034e4a4ca2c800302da08ac35982e916e100ee1bd803505ae00fc00887df252608ac11f82470076147410786470d8a272c256403ba52608fc1bd803f0fbe00ec17984be8077004401a80c5225204c401d8bf51b1e3a24418825d1ced00ee949837b007e00d400880c500ce44a409e98310fbe091c11f84d10262132c1b6845b000608ac29a81ed0075019ebce800300cd0316008929304560dec01f80350fbe060c00380030e6608d406280eb01ba11a4894813d0ac660c4140829d125e1e84ad540eb97ea363c73b88a30bd503760b682d721bd03166c18bef1d0639cc7358169013312447eb407b8f520b5c12d40678412001c399861b05f2017403d907880bb1ccc30d82f91fe5013e3609626807f013c02e837d310a3bdc34687df007d01769958099009e004401a87df00ce1fccb0d90c50dfe1d9c00385f32f8a41d440485751aea194c0f3837b22524a4c02e8131036606bc115829f05520aac25881130766178429080c5029e37146d88da710063732062c2d901d5019e02792930456019c00898eb225202641bd82550fbe4a8421d803507ee0d6c6d7861d206e031416a40678132013c3ef864f2f8a0dec89498eb25264a843b3813f027208fc06e867308c213dc3ca86ad000e00ac8ea86c500cd03761ec84d1053a0a7c24984dc81331dac99581c702ae013c008803504e21f7c1c68189225204c409f813901321fcc86286ff0aea120c003877d06f60d0494980dd095e4eb411f829f05561114a4484f502a20ecc06680d7200e176c10584330a4210dc075857902fa29aa04cc01102ae062404c425b82da033a04cc483000e15d46d7861d0131055e027864f0fbe4d9c0e3942325fa004401a84b52f8a19cc0b6877d0ebe1dfc3a582c102ae114c09183d1027e117c1c041c78ed6071c0c4801100bb509402e42058fe60a7cc1841c7809e193c3ef93670312004425a97c50ebe055c09c837b30624a4c14f87f30409055e1d083a5048e055a0c4d8eb009d05f62ac87ec809f013c871824704b64d243ef83e1059a15ac123823f06fa3bdc3ef81c702fa0622166c3e104b6013c8718247047e0b3486285050bd21852166c3e1009e0df4c4290e3048e4d2416f876b009e096c8718247047e3bdc1e082cd07c3013c1be988521c64d24123813d0421096e027934921c608fc123837d310a096c1f088350fbe) (ReplayFast.packedGroup 6 0x1cf203ac59f293660c2011c00f0f021e0c04d80390022008c94981f300ea023c89d83770d8d01d6327827f2216093c01480e680471f7cbe2929301ba1dc43b3400f86f6004400784232d224f4c1d7400f80721f7c01193f100ea4a4c8948039027e04e4011865506f600441b3921703ea0ebcc18842b0b2a44ec007922d321e06e2007d293007244a409f8011242e01d401181a506ce02b40a187350456003c544857080eb4a4c8948039027e050c09c80230caa0694056837b00221f7c00a80c5007b485cc184023815a4a4c01c837b00221f7c01187750c1a44a409c8143075e0eccc18842b0ee64a8401e824114321d8cac781b332f2656c178802b0502079cc0685e70f360cca01ed1290072050c1bd92930022008c3ba860d075e106c09c9831027e04c4056807f045607d42ca80ed01fe0fdc03a803d166d038e04680cd2fd100f63d48d75007a083c1c5407f80221dd4306837b0fbe026ca71851103e6079c03f813f049e0f6401484f680ff193cb5981e3016218cc1ca4023815a4a4c01c837b00221f7c39a80e32252050c950807f048200d401188070366563ccad997910b6039461892ad09b9008e01c92930022038c89487df06f600d403f8241015a401c0118c310b36170c1948173175d008e01c91290286038c949807f04821f7c1bd92a1027e004439a90071862008c95687cb0652061c086811b021e48b430e8332821f04e400884b90372043c8c184dc821b185c46c833280ff1f7c01c912902860dec950813f0262038c008870d015a4a4c115836700fe03fc0864113a2765ab2086c3f70759038e056929300720dec00887df0c9e5f143b382490482227c071813902860314c18982703c1038e32796b30376038c078802f025e079a071c5e9095902b61bd80110fbe02b4b4882cf27a6108cb7d96a8815b1dac01c87df068e00e4894813f02864a4c06e837b0fbe4a8405681c700ff4a4c0fa859500fd02b6894803900221f7c071875f021a02b420d937e821b4a4c0718241007244a409f81430272037423e802281c71f7c01c92932252050c1bd92a100221cd406e85110efa125203fc01100fd008e1bd80110fbe1234011807e8163078c0308051016103761bd80110fbe193cbe285630ebe07cc06e813f049e485c0fa8029076660c42ed83d081bb026c32796b303c603c4336877f039901ee23b8e531c6e41ec730407587ee05ea038c14f11b500f63d4895f126600f4669810d19910176600807b18a5013e2ec95c88077126c12f403980723bdcb4a803b06f644a4090805d009e074202ed6912d2a108c1bd801127a60edc1b195ba807300ec02e807500b21dc401c405986f61f7ca2887bb0bca526a01cc0750fbe0dec01d805d04d60164949824901ba559c894822b002201c43d485d102920dc444687cb0d665684c3080390cb219f42f987251aea1dbc1cc82e909c6449a038c26b04da1f7c1bd978700225164a10838f0df21bb4038876501c503763af818c80eb01743b8837b0822004401d805d2526016412482410fbe0decbc39421225204f41c790e1075e0ecc048808d019a036420d836f22ca0c1c3b2857b139600eca10837b0022001c39e875330b20d342f080e280b301743b89293002200ec0f987ad06f60044a2c858d284207d40a2816f009601643a280070e7a01d202ec03b06f6004402e80dd2526085c306913f01b2085489488b902c9037602e803b06f651642c682230485017601d837b0fbe44a402e9293075e0ecc44694590b1a08743b580dd143216e436292ad101656fa06ec0110fbe086202ed12900760dec00887df01ba4a4c02a8241075e0ecc39a841b0852057444694592842017436292ad0cf2038e8d180070aea081a02ec05d08f90376894803b06f64a4c02a83b3111a16340fa40cfa34e0cca02ec0cd00b9031e3e985930a2e3462056c0cd01b201761b79782807700ec1bd80c6807744a41bd80110fbe00ec949805500ba052444681250ee20ca202ec77506f6004409e98310ee2183202bc79b022500ee894837b00221f7c02e88b9015a4a4c02a81490ba2223409286b30d761eec1d981f5053a00ec3b290930c2e393402b81ec807708ac45c9265081e00ec05ac61703d900ee0bf803b1aea1ea405a8b7116fa2dec10890dd281102d6098835505d2217c59f403b86fe00ea056d12900ba0a5c1bd8011015a09bcc1380e1175e0ec2056d12900220dec3ef80ad024a047c19440ad86f660c2038c08d019a213a02ec7df06f644a4038830d00ba051409e92930456090432e80d73336503c0b087bb0ede26f4b8d89c28153024404680cd01b20d92038d129027a0dec00887df0152089403840a9a25204f41bd80110fbe16cc038d29330620ca430680e1175d0176894814506f600443ef825d015a017403880a90f960f7c94940a9828a04f41bd80110fbe1f4420496810d76522c0e180070e7a0c84279894e80e31f7c1bd912900ba0c34056836701521f2c2c7877700e209ac17a407185ae0044038838e81530174056836705ae44a40a2813d06f600443ef87d1084a1aeca00807183be0a140ec80dd015101761b380ad0412097400883692252051409e837b0fbe1cd4386822503ea01c4204948b05f201748278f4120365972038c0b501c6086c06780710009089600885910b6e468c11a421b816a))) (q (ReplayFast.packedGroup 6 0x1dc4008998b00221fbc4b3827d000e11c403e8c7880a700740088adc808f1ccc1a9805305720ac422080470606104cab340af846e63b2056c66308e21352035c73f0e820074080405386a61d7cb00401d86aa4a4c00e806b00a6106ca2881291e7202b4231844308821a7400c8027110a07840a396410f9e0ed4a8c86f1015e4ffc7da405386aa1f4ca288129026619b432c8053077a29dc5518a99154a161c0d24053818a21a45728ab300a62a5a035c01d0fce072400e929300d626f4096406b8836032c09980c528a219b404d81290166514433681330a1a106c0658129039a3ce404d835500d61f7432580bf01ce51844e0898f132e03ec35a83752ce101ae3e9806a8167031420d9451039a0d5443480b30fba02fcca389930395032e10183788167178c1f6912c80df2dd422e8aca80d725ec495806f00d62aec59998b5166901be5a28abd316a2d02035c47501d6037c563401d86aa4a4c00e806b28a204a4336876b00de13a408483bd2b222a8c54c8aa5153e09ec53b406f8eea0074035876b0836032ca28866d02524a4c3f38361038610fc059869d00de103c12c40afb0ce0fb42fc8d20803b504c3a0873f262a55a40fd8203082602bc00e81bf3071075e54b8ae11f922aca0e8c75706b902fe20d9451039a1dfc13380bf054d073613498d52fda59020e4c353260608e420981c903e20aba0e4c353008e432c21e8303003a60e20e1c3610392192c20d945101363ce43ba843f04061a74a3080fb038507263058414838f1ddc3cb41238fba4d549b4851508d214c409141c38b82107426085be832319340c841ab80222312021c043001d03d636080f480831644020409f819a027a0d3c7fb0bad06961fc8502808b011487b418f863e311a0c6c7fd07e1061e38b853682ff1f6c489417b853e20fa0b9c029011a57f4403882482ab575417f97c482a3318c63581d51899053e4b3896d0c12053a056c75f015a024400c8304829f2e84c3f8cda828b100c1fa8b8282132b8c35b8109028a2e1c1188c13182e30641d58c0c828b064c47082bd19b6137c66f410998f22e2463e8c7f075631ca03bc7fd0391014e19b815a803f0b3c3ad80530212006c00f899b00ee1f34af9933e80ef01dc46084f482034c54ab490eb02020c3a0a1c605104504dec268595044104be302846f00a104861dd8adc822f193ca00858f10fa19b408a863908521524163411590fa61b421492d281a30344896850f0cad044e28f8b0e821f17fc39483bb15b1043667283bb0b89042e6dd83bb2d9503fe1b181a681fb108c4bc969081db560457140518fa601444b387ef0f5e5a0a028c90100a1039689687ef0ff2259c571890107762f3c8d7879e81bb1f8c3f0851310c5034668f83bb1b85033eac88ae28197559c3f583ae818f075c1da40c58cfe18a42018136818750440ee858d0c160454c2f8146817f1f3420d8341328d02d6c33860332ee2182058c0fd155d02b620d8f3901360f6c0e5407fadb22b7203ec7d3174220dccc1407b8ab25b5c682406f83f60f8a031d66f1a1d01862ba87fb0ffa3b1410f8d7080bb36b41dd83ec80a71d6c02981e480b3533cc528c1880a318bc40f403b8fce003a01cc605299d0056321863a801f1f7c1bd8039001e005477b96952d2205d40c781550596113c0db80238846030a00ac01500721f7c01186550076401c8638366807700e40118655034a003c1bd80110fbe04b401d80ab225204e409f842500b220a40ac853b00a206e418d836f0e9e034202cc13906f61f7c1208c31083e237496640518156195441481590a7606e418d95a71da2008431b8458807700e401181a5001e0dec00887df00765e1c02e9129027e30c4212826b07661cf4206403b801e00e41bd8051225204e409f803b04d660c2028c039001e0dec00887df00a204e40a1806280a304b401c80230caa00541bd8011074a0a440f98061022601442159217076d008e00787710045013e4dc89ab134e16b44de4023809e008c00a800f00720044037807508360164c0f40758122401c403885a80df00e40078023009e1f7c1bd978707cd013e0078771002a00e41bd8011009e006401580cd1ed2045c0a891650169013e011801500720dec00887df25260904027861722524a84618873d00dd01c655483bf161901be3ef92ad0022033a027d8eb0071008e01c802300fa013c01c8649001e0dec3ef874f027e44a2027c039004601f41bd8011252644a409f803c8047008c01480110032013a011c00f00ea01743b8802280bb00e400d81390b3207d41d24023802a0d9c3ef800f06f601d4bc38039004600448948131027e0a3c618842504d616043d4807f0eee1c946ba84fb0f021e0c84e881f0452254c11583b3075e4a3c2ed805d3012031c038878d16f9017603f87a91aea25d449c83690a7201740d5810b00f663b41df806e80ff125c1fb407586f600e4011800f00221f7c894813900c704fc2128289009f093c94940238022050c329931b03e602c200ac03906f6005421196952eaa05d40f0401586f61f7c0118015252609241208213004600e43ef97c525260bf4327889f0456538c00a875f001e1e043c1809b06f600441a7946d004e00ac066999b1ed25acc8c18151026201d403f8007019602fc03183c90816013c9d3407f802200e43ef802329c6) (q (ReplayFast.packedGroup 6 0x484ce1806b028a195a004c05d0042165c01080ad00ba037404e87e701ba186400886af004202b402e873300120d2404d802480130044055865502b24e540fc81ff00124ecc07d40dd804202b4030c765226d008602e80ad01561d9400887e70c3603741a995d1287a08f412280910202008403087332c6660e4ab44061ac9260e403040ddad6e017405687e700220d54b70812109ca162423981230e5a0d5c06e811302b21fbc35a822b2131048e00887e72dc25d2445240ad80ba02b42cb80ad00ba00443f399c32dc2043c23881230c3216242418eb929c61fc4452412380ba177400887e72dc203b64528011226e1d7c27c95c6815b590c05640e58aea120c0e8810720cd02b63f396b700ba00441aa99c32dc204842d68589015a177439980d1a766546a04ec35705c9022611e82a92b1e50f202ed64300b90186134843f31aa5fb4a41405f8ca21d94134819900c2186c9ef8041005a09a4122846d013a0d44bf69259076610645d74009a81e002202ec01106aa1f9c3ea96e10d5e0174396802d114a017c033876527661e0404d87830eee563c0a9938901cd019e00887e72dc20484008810f06aa4ecc3bb8657021a56b442e990280bf043c3f39487003a670c1158471015a022420183ff0fc633ba02ec0110fce1ccc072805d0ec61f9c35783550eea1dcc0c8809b0ed60b44ae3806700be136c234936080bb00443f3873301ba0d543f396e1021e1fbc4b3892f0c361dac02e812301a1039600881130d6a1f9cb70810f06aa007411585fa80bb037402e87ef12ce2404076962519da0392076cae301da0eecac48db481eb194407a847f09de0bdc29541578fce03742c488a5022601742e487ef0d6a17ecce1896712da08ac49788210a350546768855105da1e44115843526ee33da0a7d12d31da0e5c5134145884654e20a1c589338616b409041338122214a090c121161500b6016838504ca60c2097c1790965042611e8245064611b2010c0ab0eba574432a802127290406020839a81f750f4ac98158804307f40fb8353287a0b2407384eb079e0082065c89f272902fe05f942a818b55e4880403988e600e2030c72d0381007e18c83fb17510076949801d33020074030801f252622a200fd29300c2032c1fd83ff018a2e9400f81ea818b007403080cb07f60ffc45f8bab05de0314be4882b126a155c3038929086e1a5a065c01d00c2032c07d82ef003f007403086572c320d54238872702862eac00f8cec81f733bc2018bc68197007403096190cae0d5406288450b5a33b400f8bab05de155c330822d0cb2136c26f824b1099031600e80612eaa195a030d293003a1f9c03099c2817f0e4417440b38fce042c056819a812f33cc42e8cee80c34a4c00e806106aa1f9c04b801d0fce0d5403080771615025e090807780d65b82030c061003a00eca1087e700ee01ee08796e080ef1f9c1aa80ad2dc1018e04d81ca80c3007401d85890fce0d5409796e0808f127cb7040458ee2109c2948180803b011c00e929309d10076099801d008a4a4c1de806107f228240964061a52601141de89cf0259014e5d183f919b9011600e8047008a04cc0a24045a5262e041fc81331819007600e87d3008a4a4c1aa8061077a014c0e3881f12a601dc688806331da0a1cada4077808e00749498061077a014c02281c706aa01ec03583bd00ee342a03dc01d008e01149498061077a014c0e383551a4a01de1de87e70fa61cf42ba807b26b60a1c80b406b8c0e02b2030c04700c227840964061803a011c0228053154e0d543e981330eee189c40f895303aa2aba029c771008b011c3f3804507de106c79c844108c62214048808d24cd0116023801d0fce1f4c9498355026601141de805300c21cd403587fd1d5e08dc5fc406b92f6207c4958953041a11740a8406182661f4c3b5862712f625d442e892b127201840d481571531014e1de813300a602fc612404586aa01ac059813300ee1dac022407795c633949f5912d0fc2338a035c22f00a6306c6918c811a1e2e9c49687e10d6a025c490913d03dd0186601845d18b5014e117937718c60ef4691404780a6007402387e7058a514432c8133003a011c3e9806116c22cc45b780cb15ed0186a2886590266106c00e804706c21dac21f831303d2294c5b04047808e014e0089643139a04b2023c01d00c2123c3f3805300d6011a029c355075201842f980110fa604cc029860300ee03ec5998abb15da1ad411b80c481f701bc2ad81d527ea254c3fe850d125e048c577406f80de2bf405fc9332a8101de5728ad500ee2b3a029c01d0266014c561823732de02fc57a40c58ffa0ba205fc7fd06b102ce303800680c3590c299806080fb02b40034061803a1f4c03e80b30ee25924134841b28a20ed432c81cd0bbe06a4030800705b244aa059c07d003a0e6203ec07d003a02fc05994510266196406287d331da08dc5658ab501971ff4a1340bf8fa60d8405f841b28a210fc32c81e9224e1ebc2bf40c5b1da08dc55d40bf80fa0074b19876b000e02fc2388b2e817f02fc5618b6515ea26dc27340bf97da2edc4dd8b90816765c4c76407d8022007403e8045038e004456a8663000d011656e80b30fba51440228659018a02fc56a40c58fa61ff43d78ce7029e1fba05fc7d3225a509c3f08d2e81672b542d68ad680fb) (ReplayFast.packedGroup 6 0x571c26d82bd2ab10146342870907065b240bc81410276122a024c58d265263f40978177091500e63f380090faa0eec417804915b61fec4b0890700a2162401c96e080a300241dd8ab30242012456d87fb010e259c41780210fce55841aa87d50b1a543403f806b226263b489699c3022608ac3da932904d24ecc3bb82a110a2571c3968227114a10bc18a404980120eec41787e706aa0124025c58910c20092024c009105e008409083550fce012403b99c280931f742ca864900120eec55983550fce4ca403f977b30160d14276885109b6571ccb986b7057a044c9828748804300241aa810b004258640248ab731da08dc56840498fce0824b0c810b07761f2456c87e3225a186c754402182161f9c004835500461a140108589004b5a1c02840218012008c342810b06aa008455b8025054663b411b8096804b1f9cab0802d0b1e5dec024802533850126004868506aa02ca010c3bb001220bc559810b06aa2b643f187ef12ce25a40104025a652186c08040218faa26440e78adb2ef62b3a004c03b00420024053940b0259002601080490012012c40395fd025900260048021038200941a980b1065e0d5402e87650ebe033c09694010d6e1fe4ada815b12a624bc4a289ed0e860e4c50784df1429017695a8049804200941a980490eca0bf400e404b804200941a98049815604b40104025804202d40108089009200240e0805f00961d94012404b80be650c15b804b05ba018402e826904e21b5c21683550fce393430b8ec9209e40b41888261233a228419f916901de3fcc0d88f8c80bf650c15b805f019a45d202fd943056e012c0e083550fce017430d805f00cd022602480210012022405ac1670259022615b8441088e1064c6b4049801200840e0835501120cbc1a980b100921f8406080b5331103060108089001207041a580a7256a106c3af99468113022401081330259029e0448021003a1d94184812c81130084044801302590226b21802080cf15d4b5b810721010186048808d060d012655583bd15c1008600483550fce5584357806100420124134950d00ba07741228589332e0a5415a860508e6229475d914120da02243b2864d0a590126010806106aa044ca8694210b121814264402180c21f9c357956100120d54090950d00ce09a43b888a50aba017412282b505620124197879112a651242c481c502de008202ec26931e20a841a8985d08d90086010865300ce1f9cab08009038a1f74a86812106aa09a43038771114a157435799c30aea11c4840906932e6648c14a83cd01b9008603387e72ac200240e282690042017415a82a1009205ba02ec00902421f9cab0806704d254340308771114a63c4357822b08da01740ae890a80cf0484a8686070fce5584004835502261ad48988967125e2204ce1876500ce162423994490da22294115862480cf1f9ca8681130242181c8988967125e2204ce1835500ce59dc45240678c0e44c44b68821102901863f3956100120d5405382692a1a043c03085890c3211cc8368295048a566c8f586bd0df901863f3806701820184ce140c18fce558403380a72a1a1dc407640a780ce029c3f386af2ac200243b183570f4e15cc17d40a7aa1a043c08985bd114a570c4b3896d125e24fc41080c113f9019e3f3956100120d543ea81210216029c3b888a50c3654340bf855d210215d49f8806681cb241cb2840a7821604843f3956100120d5408986b528b6259c49789010c365434a2699c3014e1624072847306ae5624368831d01f5029e3f381210226042ca2d8967125e1ad4a86944d3386186c4b688210d5e55843288041095241e424880f5114a0d5c07d80a7020208f40ac40fb8412640c7f940f58d6a157499a86cd21021e441158469065e0ae45cb85c681cb042c3f386171d9616f40ab8209290e052c8968ff3032e3ed206ec7dd08da0bac20f40d18136091a056c76512ca1dd43b98569089502ae0098308814b0dec1cf8241225222e44468165227e0eca004c7e7001e029400487e707aa5582052c0090fce1cf204ec88d0f5a0ecc092992c802700a400c825080130024009809d0e5a590c1ab876300220d5408986b50fc202b4326856d01560294185815903b645042f982af0fde095cb7440ab8022044c3f086b50fce5b841aa822b01561624302847321321fba056c0110fce296cce180ad09ee0072056c01102261f843f396e10ec608ac05585890c0a25f2055c011256a030a04ed6430fce1ccc009800900221abc4528089013a029404d80b6813b00443f380130d5e08f4154876501364ecc3bb80b72b1e4e22044c0110fce0d54ce18089003a193c3f386af28420f44339819d0b1217cc11d408980221f9cb7099c308e2156411597468027590c00940258fce18746d780e4802700443f380132dc204842c481230e5a044c3f096250ed6571a009c0250fba194493480110012009409087e72dc222942ae873306aa1f549d980130112195c9fa87fd021a3f3c1a282a281131f742c6877710cd004e3f38733276609a400480250022229409086af2dc216343ee822b048a0aa402e943d011211fc1f48325002502263288765021203d4044405d8cae28d2012c01106aa1f9c0a1802500221f9c09099c30bba1f9c399835500221f9cb7080d100d50096008801d053e00861aa87e72dc2)))) (q (q (ReplayFast.packedGroup 6 0x445be8005003602bc3fe802480371aec134800100222d1c1c182f53062006c01796e1081e18642449594804b00040088005168e5b84207803e800b000ca1080230009005638283d6800b000c32587dd002200040578015000a49a4ce18b770ffa011a002c001002a00445aa8b77015e1ff43ea8b7d000a2decb70800980e6188a002c00100222d540018015004a2d7c00b809b16ee02bc3fe806301a6035402e834f000a1d741bb91330011017606a8011290e060c0b496e10e6612ac04c400581aa034c1a78004804b00040088b7d16ee163c336805d074e092cb7099c309b61564a214015800200440578b55000609a43bb8b7b0d6e005401280a38ee22df2012c00100222d7c2c38b7b00061e0c3c0809b01ce02bc32580a306ee5b8438b8025290e05a43fe87d512ea0694bae89110cb211a431586ad09b60e72012c09b0f061e0401280e6814700445af858716f602bc3ea99c3014612f4a4340a396be137c057834f07a62b3200ac58f0cda21f400a824b080e058cc2484db07661d0c1b988bd1299017608b83dc804b0b1c05181bd037200940784003800200440558b770006029c0118b4716d201740588b7a80bb00040088b4716ee1ad445b876b159a2df400b805d0ff61ee45af977b068a211c28c99c280bb2d1c35a87d5103e277c07582e912a611a4ce18237018a554402e8b5e814f000400880a716f6000c5a380ab16ee02c6b708705111d01765a385850d6a017457340a780020044001876b014d01162398078800702ac3ee800301620e0c211819f0ed60fac01180ff008902c60018001002202ac5bb96e1002202bc3fe849f2cee670a057c8511a8d0106238861f1101000e05580030002004400b8b7d16d21f54b7087330aba4fd45be8b692dc215743fd87f91d8e2d7c5bd83450ae9000e0118002802f115c5be4003800200445be80ab16d21f54b7082f90e66000c30d855d1d96005c8408575005a0104a43885516290106020839b090205042e340a796fa5b846d780a681571dc49d980112dc200045be8b690002157438b87d515fe1ff49fa40a7815636e40538d46815721445a380a78ffa00fa012c387023e009200bc6450ca2194c0b68575002e08249ad8fef08722c52035c7d51436299c5378a5d1496288c35a87fd06ea069c530940114ae11cc2fb806a812f0dd441c4089925e240436a83970b55021e2c185f72cbd014eaad805280ff1574349895b0f1501f63fe85ce80f71804033407989221f94a558905127e1262026c04d102901de35a80be80d7160c3f286ea80d31e944fe4067878a1edc3dc941b0da501863db87b900d2594438b849c80bf180402f94b10f72039449a405f8faa0b0c1cb83c480bb0ba41cb853880a30fec21a8d2710ca344a027cdd107f634c2026c9510c4500e6b0c816b0d0900ce806900f097601e200ec7d532ca21dc72e85cf1ca9005e13c8e7d112238ba002c009000a1f544af893300124ddc00b8cc308e23302004c7d5001265946694017846e1b24689993f1a1900263ea968f32ca34c2002ce2908e23922000c7e70012005c01480910032009c04680cd01b200e4127898f000a4a4cab089dd029a0134a05801d27fe50340008fa306d65302002c009002e00e400c8029049e4a4c0278017001200640148039049e036406b80cd011a009c04883550fce5584019940b028e0074a08940d02c20dac002841b0e6a1bc41da404f8012005c00c80290072093c949804d802e002401c808f06aa1f9cab0803321ee27744f7985931d900e600b80d9003200a400487e700221abc129803928160074a06804d282a04a420d9451039a651a01cc009002e004404787e70d5e43dc4f7802700320d54026814d009e014402e80391325017608889b880a3023404786550375013600b80112802023c3f386af21ee287c00489ef06aa106cb188441065e056c4e3403b846e5d4a01cc051157a672c0af814e80672acc1de8a94804b09a41d94017825a005a010cab715363f24587401780761f9cab0800906aa005c01c9619004201342c4803308ca0092026c1dd2822051c1c3815d076609a4061404b925e0d0cb3680de80930ecc08f98308073005c3278021007217cc1e84039807216240108009002e0d5401297550d0900e60109421002d008601987e700f60082019c00906aa0eec41780330b1265ac012c7e7004900ce00b942100120eec41787e700f62b643f18355225a1ff40118ace802f005c09087e7006600860048ab706aa0144568401782421f9c00b80092c3200841aa83bb00960eec55987e72c3200cc1dd87e7290e1f54c76822b003a1944a86803915b61fec2aa885502261dc445240398faa1674a8e834509b6058cae3956f2c8a0b9c4369300802f008409087e72ac200241aa8039002e162468c85ad3386012434287090706013491b93b3068205c458481130b0a516c99280a3032901263f383550049005e09087e7002e00ce30396e0802f00e40248b090ff6194c010858d0fba002455b87e72ac20d543ea805100be25ec2aa912d00ba24ac08987b133861b349d9877732e64ca42348cd72b8e005c15e813b2ade109401984db0942130a02fc6852d2240ecb3c405d86aa01f2028c401015d01260048039156e008409083550fce1f54028950d0c0e01acc7699c3046e0124bbd980b19ae) (q (ReplayFast.packedGroup 6 0xc5c8458aa50097254c2c78645009501b60018a9a80d72a9c58583b915b901a653f83b914f5019e05e8b0080c70dec86287db0c2a012409e8081227260c2002c22b25260012030c29700930184c13804880c30ec41d780f9175d0176239806680a32a9c5518aab153a010454f40338fe601443cd803280b71f6c04183b480a3016c02890c480b7000c019858b0fe61fd439b80098fe6106c3788008800b000c00240338066111a029ca97154229dc54e8aad026a2262019c54f218a00cc028c61500a2106c2a0945080671fd4028841b006501463f980030de21cda01dd00105263bea019c0c70011005e00b81ad143a3bd200bc28704ea0a34781400580762a541198ab28007000400189cb0006666c0158027003200a4008961b000a4d4401990c52a6a52242f98611002e0174a05955327fe014c44c89a28067000c002801126a227bcb2196b90cad0016b0d800301b603640158027003200a40088005218a54d4a4486110f0a005e00c802b0912009c0a680cd219600a4a0a80f7002e268c9ff9915131e264c0e88253046e00ca002d535000900b605d89a6800b000c002801126a25ae40088003004e00640a3961b01b6033401580292912432c2be800700a212249ff802c80a3001cb0d80030022666c3ea94010fea287c03585cf1371005e06680192196505407b802d1345001600180270fe6106c1e58004800700040088003002e04b4b0d8bad190e018405780112c3601445bd80230eea1dcc0a2842708465a44b4a977b03120a7c40682bb02c62d7c05686592a9a670a028c38306ae225498780a1084206fa00bc00300220004096805b00c202bc00b804faeaa008a00bc001002204b402d8003190e018405788b716f64ecc000801100c202bc6438b7d175a013c00b969105765b4caed8193128e251423483931256254c0a8805119f501861f983f519f5016e096800300b601741c18023276656cc86284230bbe0caa02dc05b116e04b4001805d8022546a02dc12d00060044342842300221a141c1961907d60ec40ba83ca808f0e1cc2e402d830a040a012cb9d221a0582001c12d00050026bf696da800b03a41da40038006586c0028009284654d486287f30fea17cc37f80070faa0094016847310ee223c0308b64805b2cf45a187f90b9d00965938b4516f20c9c447400b807e11cc0304009800a000c00495370fe6001c39786ff218a17cc011961b00221c74023802d004a002c0348b04805b2d045b989ad169d009635a87d500ba2b5c59c8aef004a2cea005c0112c36008c3f986ff0e5e001ca9b8047005a1f54336887d022a0f74c4397e1080e07a40ff800b0b4a520c08e854902325fac0d081a30b021f3ca93820502f60a9402d8abf15922acc55a84690fca025a023c7d515ca2d4c5a28b7916ea2bf418087e50b06025a004c0030fe61cbc00280232c36004400440258b0e0dd43f288728013431430a80070fe61bfc2f987db0faa009438e800916a62d9c02386590cb60cec5ae40098b9e2d2c0048b64808f1f545728b1316ce18d41f2912b00de2a449f88106804b2d8c5ba867b0b9d00763ed87cb0f9e0bd2002c003000a1fd4a1187f3000e1cbc37f90c50be6586c00e87d5008e018c0368473167a009459d406d93fa277c49a87fb0f72241c59d965116ad018e5a283012c9a2d72023cb412e9a2d6a00ec7f52846001c3f986ff218a17cc1a284830aea041c0e88eb7003900be3ed867d068a167440685b126ca04da012c7fb0b9d0016001802d0fe6001c39786ff218a17ccb0d80050b4218540318025005e011c02e4069830e2c1a02ec47313fa24d448394cf00f22d22023c47313fa24bc4a9806301aa034c336942d01921544229806d030e2cb2017c47300222b845a785832c9a02245ad89530cda50b43c58b330aa21d74023402588e62dd403c8b52800b000c01687f3000e1cbc37f90c500220014012953700c62d0459c8ad70d6a1f9402e802f1675017633698db16561d74068804789e2027a012c0030fe6431430a872f276200b400386ff0be6586c00887d50036011c56e8b4b0fca00945ab802f8b0e1fec03b4025800e2d2c24890c50c2a1fcc37f85f300ba11a42388025165e00bc2ea405d80d214fc0834047800e1f542ae85cf019211a403f86592b66143401285d4805f4404a228105218500964cd8141027611f40e9401b8fe61bfc86285f316c62c3c2ae85cf0ffa2be40b588b708d6021456340058006001cb0d8b45000a11c429f8b34800b000cb0d87f3000e1cbc5ba8b5309221f9437f86b50faa6594a5887fd125a2bf4490853d0289000e0088001000600145a3801b2eaa02bc0178b7b008e2d7c2c280250ee213dc5bb88472dc21c14b9b4025800200440028b470006006cbaa80af005e1ff401240478022000433484db2dc211cc9b087050e2e028c5bb402f968e1ddc3b58b7716fa5b84239818d16290096000801116f62df43ea897b125633e4b70401b800200440028b4716aa006c0128b770ed62decb708705010d00963b8801b800200440028b4700062df400d8b77002e00945bd87f90faa0b84bae962101d64fd4566846909b6670c2a88956804b00040088b5500362ddc00b80050006018c06a96e1081e186439984ab2e19006e0008b7d000a006c5bd800100222d1c5aa85832dc2103cbd7401b8002) (ReplayFast.packedGroup 6 0xbd201cc005218a1fcc00187370dfe18442f9942300722a8454e847300461ddc0228627009500e601c8005218a1fcc001800b0c861bfc30885f30fb603cc404827310660a2c0218053040245c417f81bd026200f2021cc15184631541fa975c8073001486287f300061cdc00586ff0c2217cc0048aa1153a1c4423d87770c4e21da005c0050fe61bfc86286110be6508c3ed800300161cac019803900860184024806308e6597c2d3804f0ed62414571893300bd018e027806680bf0ee43358b0e809f1d8c46a93148093508c00190c50c221fcc395803300c21bfc2f98007004a11cc01f988b0b4d010e00180052846431430887f300161cac019803900b200963f9872b28461f6c04d877508361dac012805a80670dec0199129009209049494039800a1fcc005872b0dfe431430885f328461f6c0018043024e001c23985a7120a24cc01c876b29c6014a01cc03926ee307406f8c068087431430880031541002e00287f32846000c39b800b009e017c1bd912900ba04e4c18826d0136010c032405f800a508c005804f00be43143f980030e6e17cc09680630136008c3c180658f020d3a031c0030062001c01184730cae5932030c5850b062d2202fc005218a18440968058809f431400186112846013c00ac37b0029013e3f986ff218a18442f994230006013c02f803f006208c402c8585000e220c2398ad92836037a02ccad707722c12027c003049a1fcc37f90c50c22508c0a58009007e21041b4806904620cdc7d2804f15ae2b644418282809f0ee440e40098fe6000c004400b800a43143f980030e6e1bfc3089423001600d402c9129252608ac02e9915009e049c2da890512661b547cd84731885013e0018c2d18aa5c6c1f9804f18450176862837b0c221fcc3ed809c80b343141bd86112846005600a86828017001486286110be6000c02e800b322a0164420803115422a742c297af155901663ed80f30a1605548b8400b800a431400186110be61f54096800b00622a8454e87fb08e6016448184a3153501763f986ff218a18442f9800300ba017c0188aa10e221fec43b8a9c80bf03cc285933d22e2575420b96c480bb000c3f986ff218a18442f9869500be00c455087fb0b0a017202fc7f300131cdca11809b0011017643b97270a71015e3ed93f080632a9456d83b91611002e0348a76800b000c0028031001601460d5929304820924894837b0fb643143f9861504ee12343a2811b0082029439b9995035e06cc02b40418fe61f6c21286ed30b900f654e88991559002e01880050006002c3b1812d00d600f40208ad3025a002c3f9872b000a00c4001806b007a1d8c0208ad70dfe03f4a8d888f330501063f9872b218a17cc1dc8b01160a2c3c239866b126a241c2d794cf2b3a6394584403d80062a5c3f9872b0dfe000c5508a9d01fa0114239805f1555002e0188003025a01ac420800b007a010443883b900ee2c02020c05115ae0104569405187722c040208b04801721040358a9b00da002c60a97491821002e1fd8aa100162a72025d3d90f7a022a020c47328921574472829909b100c6002800300820dec89480650062012c1bd87f30fea1cac024404b808263ac00287db06f60194894803100060c3439b9733009101063ed80030fe6001c3fa86ff025a01ac011804b0e56014402e8ad900d6001c57080412cea2b5202ec7f30e561bfc3fa80070fb60ee403940518fea1fcc39586ff0fb659d4028404b8faa2104025805d159e546c03e405d8772546c03e8ae8809701142e787fd153101162e683f307f6303201ec7190e3e342c1dc8da0807300e41188237182e30540228c1c807300e41198c7b190a011463e40399806301c0228c0080670dec00a8061074607cc010d831227e18341d880e102c100561bd9293225204fc09c803c800b00540018005218a18541bd868306f61f6c94991290a2204fc6189217043a60341d94005802a001400187f50fe61cac1bd8775004207cc30698308043018c1d24005802a00140198003004200e402587f307321cda025c7d5009601745938acb168a0c041fe807a80bb001c38c833d0aba40843c8847312a62af41fe93d48097012c6d08db70e3e01dc23986d5126a5844894404b9602157438c8ab7160a0cdc23990208073008400a80050066000c86280430be62a6c2b3804a80430054001837b0fe6025439b4015800a00cc0018039218a1fcc2f986ff0e56005430a806f007e01745808ad1160a00842008473126a582c483881d299e2c24c05876b09b62384588405d8faa0ee41fe8ad300ba2b5a00ac7f30e561bfc001806b049a1f6c3fa8015007e001c9d8807907720cd456c8ae103ae1f9435a8491125a400c49094d9296a1b9a03cc00700e72c1c58780412cea2c0a01fcab707722aca00ac7f5000e1fcc395800315462aac3f280148073000c0198005007201bc4208369049a01cc19e83b91d5620bc5698ad710e200fa039c06b160201dc039972f15a101de3008b0480e71f5402e8b0480df01ac388804b00db2a843008a9c80971f54550805d153900e60018033108201ac1b4824d000a1f543f980070fea1bfc2ae803900da012c19e8eab26b5012e420855d0faa2c1c5688ab7062e0cdc584804b0f2101b601987f50072000c420806b000e1fcc37f806d0aba1f545518a97152a))) (q (q (ReplayFast.packedGroup 5 0x4413400b8fe61bfc096800d000254d437a8b6116de001c00587f50006173c3fd801316b248dc324802f0625004e10484e30296518c750400b800204b40068b6f16c254d4007812d00021bd4006800b02d62dbc5b080070aba1fcc37f86f5161a2b7c5628af706721f642b7400baa6a4ec48628001169a00345b78b61000e17cc10484e3001656b475384910035003e007889d1641003e5908b4d16d601345b6400d8002586c413400b8fb23a946948d1b0922341a004c601164100165b795ad1641000e3eb87d91a2d00060008005001d0006002800113960014001812d2ac100160028027000600241bd800b0fe60034a1198310de200ca006c00b004e00640149293049e44a40a487f3006a0234048900700ea1e6ccad400b8fea00a41bd80d9004e60c4c9787f28013001406680030032459406d80d901ae023401580270052023c3ed801300160034a118161218a1fcc30884a5091205344d5800900ce11cc00a872b04de016c00b818f036a02e200ac013019a00648b280d901520dbc01f89dd00750026002800b001a431430889ab2846035c013816101b2024c014800301e6502c0049413222a012413795270c590026004800d8016000c0028013019a00648b280d7011a009c047800d029a005410580e300d2062c1468988802b001400c800b0006004c066916501b200a43f9801d000a024c00680190056122404680cd01b615f429287f300061cdc0798027029a004c00a940f02e64ffc0164015800a006406687f300061cdc005801322ca0b6c3788016801b1fd4001800528020034018800b0026033400c916501b6036406b80290d0e00543f9801d8e5609bc3cd8016802b004c06c80cd0126023404880a910820dbc01f89dd1fa20cdc7ba8621201100363fa800501ae5004006400b800a000c4c640058fb6000c0029423218a1844005801d06f60054019401d800a002c321801d332a00e400290c50c22009402c80670fe6007400586ff0be6508c01f803710b201a201bc473286224d44838231314a220c56c4025800a00740018024803b00e4002800b0c861fcc862861128461f6c0018737008601640338473008a012c04d87830f02008c36386f1016e0b1c0828263003a032c01b404b800a1fcc00580030e6e508c332803c808b000c42086ff049a00fc1b48231066e50c4800892f2916254c00b8ef90de6400c25d879080870024002403980060014a1190c50c221fcc01c872b0dfe2a8454e8aab08e652c44968921154612443f284988073002c00287f3218a1844a1187db00061cdc01c837b002b0054894805d027e4a4c1478241095900f63ed86e90de2) (ReplayFast.packedGroup 4 0x340008011001200d400387f527a6003c3b18a19014a4a4c0d993cd060d003e001801112ee002a006c12d000600440009437000d00160008003002204b4003800506f600f43f94005800a000a005d293000500268948002800f01c45b8400586f600440199129027a00849494003801a04b400080032c36205a001c00f0006508c0968006800704b40028003000f000440b4003801e15d43ed800116de2d8459880150fea000c2418b3f2a6a2dac00390c508de1c2c75b85cf0aa60e0cad984230256177cc2b4005825a000440b800b001e1fd4000805716c22cfc004800309c6004c0028319003e2f32007c019003a003a00ac17d0ab6377a007c00f000204b45b78b4d102e54dc3f99535167e1bfc5b580151662135c0034015825a0004005800f102e1f6c84a400f8002003c0968816801f002c00a80010fb62d845b790c50fe61854397865325f6003a00ac015025a08240008b6f169a138c40b87f30e5e15d40038b6b276205f42488fea802b04b40058001102e431433c861480170064006800b004a04b400d80170002586c5b78b3f00461fcc37f8001004e2b1457b87fd0029009e0008b0c804b508c00b401dac36005a00dc00b000254dc5b8400b80160066000812d3301002e005801780022dc200ac7d70a2d002e005800d825a)) (q (ReplayFast.packedGroup 2 0xe002800306f61f7c0068011000204b4003800b001201540078241036e09dc020400f8002000c008812d001a00141bd80090016015400387df03e6485c22783b3301a4312006c005000600440008009006a001ca1187f5218a0034028800500060dec1d985db008e00443ef800b0a2211e2006c003000a) (ReplayFast.packedGroup 0 0x180011379)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42543 : (runProg 6 (evenMask 217) (s42543,get4 s42543 0) p42543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h54 h64 h76 h91 h94 h100 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42543 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7514,(R u1 Z4 1)⟩,⟨Z800,(R Z4232 u114 114),Z800,Z800⟩,⟨(R u62 Z1518 62),Z5063,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2253,(R Z5676 u100 100),Z2253,Z2253⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3495,Z7844,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z978 28),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1756,Z5201,Z1756,Z1756⟩,⟨(R u127 Z2443 127),(R Z5854 u114 114),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z362 71),Z3708,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,(R (R (R Z4826 u12 12) u76 76) u100 100),Z1121,Z1121⟩,⟨Z1925,(R Z5354 u100 100),Z1925,Z1925⟩,⟨Z2667,Z6804,Z2667,Z2667⟩⟩,⟨⟨Z647,Z3879,Z647,Z647⟩,⟨(R u121 Z1271 121),Z4905,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R Z5574 u114 114),Z2083,Z2083⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6987,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3335,Z7586,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4408,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u91 Z1591 91),(R Z5103 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2310,(R (R Z5695 u100 100) u114 114),Z2310,Z2310⟩⟩,⟨⟨Z287,Z3547,Z287,Z287⟩,⟨Z1002,(R (R Z4758 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1805,Z5237,Z1805,Z1805⟩,⟨Z2491,Z6111,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z418 65),Z3757,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1969,(R Z5397 u114 114),Z1969,Z1969⟩,⟨Z2683,Z6849,Z2683,Z2683⟩⟩,⟨⟨Z679,(R (R (R Z4002 u12 12) u76 76) u100 100),Z679,Z679⟩,⟨(R (R Z1337 u92 92) u94 94),Z4941,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2136,(R Z5595 u100 100),Z2136,Z2136⟩,⟨Z2917,Z7078,Z2917,Z2917⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,Z7683,(R u1 Z42 1)⟩,⟨Z895,(R Z4484 u100 100),Z895,Z895⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5133 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2347 u125 125),Z5733,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z3609,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1044,(R (R Z4776 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1828,(R Z5256 u100 100),Z1828,Z1828⟩,⟨(R u121 Z2550 121),Z6646,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z484,Z3799,Z484,Z484⟩,⟨Z1204,(R (R Z4863 u12 12) u76 76),Z1204,Z1204⟩,⟨(R u71 Z2012 71),Z5516,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2738,Z6879,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4032 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z4979 u100 100),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2185,(R Z5626 u114 114),Z2185,Z2185⟩,⟨(R u57 Z2947 57),Z7279,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,Z7801,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u27 27),Z4640,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1701 65),(R Z5172 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,Z5784,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z330 71),Z3649,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1078,(R (R Z4794 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1893,(R Z5334 u114 114),Z1893,Z1893⟩,⟨Z2633,Z6732,Z2633,Z2633⟩⟩,⟨⟨(R Z541 u76 76),Z3840,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1226,(R (R (R Z4883 u12 12) u76 76) u114 114),Z1226,Z1226⟩,⟨Z2053,(R Z5536 u114 114),Z2053,Z2053⟩,⟨(R u126 Z2812 126),Z6918,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4148,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1484,(R Z4997 u100 100),Z1484,Z1484⟩,⟨Z2224,(R Z5658 u100 100),Z2224,Z2224⟩,⟨(R u57 Z3020 57),Z7457,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7519,(R u1 Z12 1)⟩,⟨(R Z807 u76 76),Z4260,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1574 u27 27),Z5070,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2267 u12 12),(R (R Z5681 u100 100) u114 114),(R Z2267 u12 12),(R Z2267 u12 12)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3503,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R (R Z4744 u12 12) u76 76),Z982,Z982⟩,⟨(R (R Z1762 u100 100) u114 114),Z5222,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2454,(R Z5860 u114 114),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z366 71),Z3715,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),(R (R Z4830 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5358 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2671,Z6813,Z2671,Z2671⟩⟩,⟨⟨Z652,(R (R Z3978 u12 12) u76 76),Z652,Z652⟩,⟨(R u121 Z1279 121),Z4921,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5579,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2897,Z7017,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,Z7614,(R u65 Z29 65)⟩,⟨Z859,(R Z4424 u100 100),Z859,Z859⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5113,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2319 u46 46),(R Z5700 u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨Z292,Z3564,Z292,Z292⟩,⟨Z1009,(R (R (R Z4762 u12 12) u76 76) u114 114),Z1009,Z1009⟩,⟨(R Z1815 u100 100),Z5243,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2501 u128 128),Z6335,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3762,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1974,(R Z5403 u114 114),Z1974,Z1974⟩,⟨Z2689,Z6858,Z2689,Z2689⟩⟩,⟨⟨Z685,(R (R Z4010 u12 12) u76 76),Z685,Z685⟩,⟨(R u91 Z1379 91),(R Z4946 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2159 u46 46),Z5603,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2933 57),Z7146,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3410,Z7713,(R u65 Z63 65)⟩,⟨Z907,(R Z4500 u100 100),Z907,Z907⟩,⟨Z1659,Z5138,Z1659,Z1659⟩,⟨(R u126 Z2384 126),Z5745,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3615,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,(R (R Z4780 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1832,Z5275,Z1832,Z1832⟩,⟨Z2570,Z6694,Z2570,Z2570⟩⟩,⟨⟨(R Z488 u76 76),Z3806,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1209,(R (R Z4868 u12 12) u76 76),Z1209,Z1209⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5521 u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R Z2744 u54 54),Z6887,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4042 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z4983,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2189,Z5636,Z2189,Z2189⟩,⟨(R u121 Z2953 121),Z7295,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3452,Z7810,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z952 91),Z4668,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1712,(R Z5181 u114 114),Z1712,Z1712⟩,⟨Z2428,(R Z5802 u114 114),Z2428,Z2428⟩⟩,⟨⟨Z334,Z3661,Z334,Z334⟩,⟨Z1087,(R (R Z4813 u12 12) u76 76),Z1087,Z1087⟩,⟨Z1899,(R Z5340 u100 100),Z1899,Z1899⟩,⟨(R u119 Z2640 119),Z6743,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨Z609,Z3860,Z609,Z609⟩,⟨Z1230,(R (R Z4887 u12 12) u76 76),Z1230,Z1230⟩,⟨Z2059,Z5543,Z2059,Z2059⟩,⟨(R u119 Z2852 119),Z6928,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z758,Z4172,Z758,Z758⟩,⟨(R (R Z1495 u94 94) u125 125),Z5007,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2233,(R Z5663 u100 100),Z2233,Z2233⟩,⟨Z3079,Z7465,Z3079,Z3079⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3318,Z7542,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z4274,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5076 u100 100),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2280,(R Z5685 u100 100),Z2280,Z2280⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3519,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z986,(R (R Z4748 u12 12) u76 76),Z986,Z986⟩,⟨Z1773,Z5228,Z1773,Z1773⟩,⟨Z2472,Z5939,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z370 71),Z3733,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R (R Z4834 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1953,Z5370,Z1953,Z1953⟩,⟨Z2675,Z6823,Z2675,Z2675⟩⟩,⟨⟨Z657,(R (R Z3986 u12 12) u76 76),Z657,Z657⟩,⟨(R u28 Z1290 28),Z4930,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u121 Z2117 121),(R Z5587 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7056,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,Z7641,(R u65 Z33 65)⟩,⟨Z877,Z4456,Z877,Z877⟩,⟨(R u28 Z1612 28),Z5122,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2332,(R Z5711 u114 114),Z2332,Z2332⟩⟩,⟨⟨Z296,Z3582,Z296,Z296⟩,⟨(R Z1018 u92 92),(R (R Z4766 u12 12) u76 76),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1820,(R Z5248 u100 100),Z1820,Z1820⟩,⟨(R Z2506 u128 128),Z6478,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z440,Z3778,Z440,Z440⟩,⟨Z1187,(R (R (R Z4853 u12 12) u76 76) u114 114),Z1187,Z1187⟩,⟨(R u7 Z1981 7),Z5410,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2710,Z6864,Z2710,Z2710⟩⟩,⟨⟨Z693,(R (R Z4020 u12 12) u76 76),Z693,Z693⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z4967 u100 100),(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2164,(R Z5611 u114 114),Z2164,Z2164⟩,⟨(R u57 Z2939 57),Z7158,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3424,Z7769,(R u65 Z67 65)⟩,⟨(R Z914 u114 114),Z4556,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u1 Z1674 1),Z5149,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2391 126),Z5757,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3632,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,(R (R Z4786 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1836,(R Z5301 u114 114),Z1836,Z1836⟩,⟨Z2584,Z6715,Z2584,Z2584⟩⟩,⟨⟨Z493,Z3826,Z493,Z493⟩,⟨Z1217,(R (R Z4872 u12 12) u76 76),Z1217,Z1217⟩,⟨Z2030,(R Z5525 u100 100),Z2030,Z2030⟩,⟨(R u119 Z2757 119),Z6892,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u7 Z723 7),Z4072,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1455,Z4988,Z1455,Z1455⟩,⟨Z2200,Z5645,Z2200,Z2200⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7308,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3469,Z7819,(R Z163 u12 12)⟩,⟨Z970,Z4704,Z970,Z970⟩,⟨Z1724,Z5190,Z1724,Z1724⟩,⟨Z2432,Z5814,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z338 7),Z3675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1101 u54 54),(R (R Z4817 u12 12) u76 76),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1905,Z5344,Z1905,Z1905⟩,⟨(R u119 Z2646 119),Z6786,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨Z628,Z3866,Z628,Z628⟩,⟨Z1234,(R (R (R Z4892 u12 12) u76 76) u114 114),Z1234,Z1234⟩,⟨Z2072,Z5559,Z2072,Z2072⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6939,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R Z780 u12 12),Z4200,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1499 u125 125),Z5049,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2241 u123 123),(R Z5667 u100 100),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3118 u123 123) u128 128),Z7481,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z7561,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4292 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1585 91),Z5080,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5690 u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩⟩,⟨⟨Z268,Z3531,Z268,Z268⟩,⟨(R u28 Z990 28),(R (R Z4754 u12 12) u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1788,Z5232,Z1788,Z1788⟩,⟨Z2481,Z6041,Z2481,Z2481⟩⟩,⟨⟨(R u1 Z392 1),Z3739,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1961,Z5380,Z1961,Z1961⟩,⟨Z2679,Z6834,Z2679,Z2679⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z3997 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1305,Z4935,Z1305,Z1305⟩,⟨(R u121 Z2125 121),(R Z5591 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u119 Z2910 119),Z7068,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,Z7665,(R u1 Z38 1)⟩,⟨Z885,(R Z4473 u100 100),Z885,Z885⟩,⟨(R u28 Z1623 28),(R Z5129 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2342 u125 125),Z5717,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3589,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1022 u92 92),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1824,(R (R Z5252 u100 100) u114 114),Z1824,Z1824⟩,⟨(R u57 Z2518 57),Z6614,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z472,Z3784,Z472,Z472⟩,⟨Z1197,(R (R Z4859 u12 12) u76 76),Z1197,Z1197⟩,⟨(R u7 Z1992 7),Z5511,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6869,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4024 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1405 28),(R Z4973 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2175,Z5615,Z2175,Z2175⟩,⟨(R u57 Z2943 57),Z7234,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3430,Z7778,(R u65 Z71 65)⟩,⟨Z924,Z4584,Z924,Z924⟩,⟨(R u65 Z1694 65),Z5157,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,(R Z5777 u114 114),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z325 71),Z3642,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1074,(R (R Z4790 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1844,(R Z5328 u100 100),Z1844,Z1844⟩,⟨Z2616,Z6720,Z2616,Z2616⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z3830,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1222,(R (R (R Z4877 u12 12) u76 76) u114 114),Z1222,Z1222⟩,⟨Z2042,(R Z5529 u100 100),Z2042,Z2042⟩,⟨(R Z2770 u125 125),Z6896,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),Z4121,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1464,(R Z4993 u100 100),Z1464,Z1464⟩,⟨Z2217,(R Z5654 u100 100),Z2217,Z2217⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7386,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3473,Z7828,(R Z188 u76 76)⟩,⟨Z974,(R (R Z4734 u12 12) u76 76),Z974,Z974⟩,⟨Z1732,Z5197,Z1732,Z1732⟩,⟨(R u127 Z2437 127),(R Z5841 u114 114),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z342 7),Z3691,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1109,(R (R Z4821 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1921,Z5348,Z1921,Z1921⟩,⟨Z2655,Z6795,Z2655,Z2655⟩⟩,⟨⟨Z635,Z3875,Z635,Z635⟩,⟨(R u57 Z1254 57),(R (R Z4898 u12 12) u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2079 u100 100),(R Z5566 u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u119 Z2863 119),Z6957,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z788,Z4212,Z788,Z788⟩,⟨(R u62 Z1510 62),Z5059,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2245,(R Z5672 u100 100),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7499,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3204 126),Z7515,(R u1 Z5 1)⟩,⟨Z804,Z4240,Z804,Z804⟩,⟨(R u62 Z1519 62),Z5064,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2254,(R Z5677 u100 100),Z2254,Z2254⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3498,Z7849,(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z979 28),(R (R Z4741 u12 12) u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5202 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u127 Z2444 127),(R Z5855 u114 114),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z363 71),Z3710,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1123 u94 94),(R (R Z4827 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1928,(R Z5355 u100 100),Z1928,Z1928⟩,⟨Z2668,Z6807,Z2668,Z2668⟩⟩,⟨⟨Z649,Z3881,Z649,Z649⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4907,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2086 57),(R Z5575 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6988,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,Z7605,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4412,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5105,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2313,(R (R Z5696 u100 100) u114 114),Z2313,Z2313⟩⟩,⟨⟨Z288,Z3548,Z288,Z288⟩,⟨Z1003,(R (R Z4759 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1808,Z5240,Z1808,Z1808⟩,⟨Z2493,Z6286,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z421 65),Z3758,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1971,Z5398,Z1971,Z1971⟩,⟨Z2684,Z6851,Z2684,Z2684⟩⟩,⟨⟨Z680,(R (R (R Z4004 u12 12) u76 76) u100 100),Z680,Z680⟩,⟨(R Z1339 u94 94),Z4942,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2138,(R Z5596 u100 100),Z2138,Z2138⟩,⟨Z2920,Z7083,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3386,Z7701,(R u1 Z43 1)⟩,⟨Z901,(R Z4488 u100 100),Z901,Z901⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5134 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2377 126),Z5736,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3610,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1046,(R (R Z4777 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1829,Z5266,Z1829,Z1829⟩,⟨(R u121 Z2551 121),Z6666,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z485,Z3801,Z485,Z485⟩,⟨Z1205,(R (R Z4864 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5517,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R Z2740 u54 54) u55 55),Z6884,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4036 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R Z1416 u27 27) 28),Z4980,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨Z2186,Z5628,Z2186,Z2186⟩,⟨(R u57 Z2948 57),Z7285,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3447,Z7803,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z943 u27 27),Z4644,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1703 65),Z5173,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2425 u63 63),Z5786,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),Z3651,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R (R Z4795 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1894,Z5335,Z1894,Z1894⟩,⟨(R Z2634 u55 55),Z6733,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨Z599,Z3841,Z599,Z599⟩,⟨Z1227,(R (R Z4884 u12 12) u76 76),Z1227,Z1227⟩,⟨Z2054,Z5537,Z2054,Z2054⟩,⟨(R u126 Z2813 126),Z6920,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4152,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1485,(R Z4998 u100 100),Z1485,Z1485⟩,⟨Z2226,(R Z5659 u100 100),Z2226,Z2226⟩,⟨(R u57 Z3021 57),Z7461,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 (R u119 Z3257 119) 127),Z7520,(R u1 Z13 1)⟩,⟨(R Z809 u76 76),(R Z4265 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1575 u27 27) u63 63),Z5071,(R (R Z1575 u27 27) u63 63),(R (R Z1575 u27 27) u63 63)⟩,⟨Z2269,(R Z5682 u100 100),Z2269,Z2269⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3505,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z983,(R (R (R Z4745 u12 12) u76 76) u114 114),Z983,Z983⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5223 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2459,Z5864,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z367 71),Z3722,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1128 u94 94),(R (R Z4831 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5360 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2672,Z6814,Z2672,Z2672⟩⟩,⟨⟨Z653,(R (R Z3979 u12 12) u76 76),Z653,Z653⟩,⟨(R u121 Z1280 121),Z4923,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z5581,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z7029,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,Z7619,(R u65 Z30 65)⟩,⟨Z864,Z4428,Z864,Z864⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5115 u100 100),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R Z2320 u46 46),(R Z5702 u100 100),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z293,Z3566,Z293,Z293⟩,⟨Z1012,(R (R Z4763 u12 12) u76 76),Z1012,Z1012⟩,⟨(R Z1816 u100 100),Z5244,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2503 u128 128),Z6359,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3763,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z4849 u12 12) u76 76),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1975,(R Z5406 u114 114),Z1975,Z1975⟩,⟨Z2697,Z6859,Z2697,Z2697⟩⟩,⟨⟨Z687,(R (R Z4012 u12 12) u76 76),Z687,Z687⟩,⟨(R u91 Z1381 91),Z4948,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2160,Z5606,Z2160,Z2160⟩,⟨(R u57 Z2935 57),Z7147,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3413,Z7714,(R u65 Z64 65)⟩,⟨Z911,(R Z4504 u100 100),Z911,Z911⟩,⟨(R u1 Z1663 1),(R Z5142 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),Z5750,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3617,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R (R Z4781 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1833,(R Z5292 u114 114),Z1833,Z1833⟩,⟨Z2576,Z6695,Z2576,Z2576⟩⟩,⟨⟨(R Z489 u76 76),Z3808,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1210,(R (R Z4869 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u71 Z2021 71),(R Z5522 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z2746 119),Z6888,(R u119 Z2746 119),(R u119 Z2746 119)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4044 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,Z4984,Z1447,Z1447⟩,⟨Z2194,(R Z5638 u114 114),Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z7299,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3454,Z7812,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z958 91),(R Z4684 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1718,Z5184,Z1718,Z1718⟩,⟨Z2429,(R Z5805 u114 114),Z2429,Z2429⟩⟩,⟨⟨(R u7 Z335 7),Z3663,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R (R (R Z4814 u12 12) u76 76) u100 100),Z1088,Z1088⟩,⟨Z1900,Z5341,Z1900,Z1900⟩,⟨Z2642,Z6764,Z2642,Z2642⟩⟩,⟨⟨Z615,Z3861,Z615,Z615⟩,⟨Z1231,(R (R (R Z4889 u12 12) u76 76) u114 114),Z1231,Z1231⟩,⟨Z2064,Z5544,Z2064,Z2064⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6932,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z761,Z4176,Z761,Z761⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5015 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2236 u123 123),(R Z5664 u100 100),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u28 Z3080 28),Z7469,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3319,Z7548,(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z4278,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u91 Z1580 91),Z5077,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2289 u100 100),(R (R Z5687 u100 100) u114 114),(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3521,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z4749 u12 12) u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1779,(R Z5229 u114 114),Z1779,Z1779⟩,⟨(R (R Z2475 u46 46) u64 64),Z6029,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z386,Z3735,Z386,Z386⟩,⟨(R u7 Z1137 7),(R (R Z4835 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,Z5371,Z1956,Z1956⟩,⟨Z2676,Z6824,Z2676,Z2676⟩⟩,⟨⟨Z658,(R (R Z3988 u12 12) u76 76),Z658,Z658⟩,⟨(R u28 Z1299 28),(R Z4931 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u121 Z2119 121),(R Z5588 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u119 Z2905 119),Z7060,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,Z7656,(R u65 Z34 65)⟩,⟨Z879,Z4464,Z879,Z879⟩,⟨Z1614,Z5125,Z1614,Z1614⟩,⟨Z2334,Z5712,Z2334,Z2334⟩⟩,⟨⟨Z297,Z3583,Z297,Z297⟩,⟨Z1019,(R (R Z4768 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1821,(R Z5249 u100 100),Z1821,Z1821⟩,⟨Z2507,Z6486,Z2507,Z2507⟩⟩,⟨⟨Z450,Z3780,Z450,Z450⟩,⟨Z1191,(R (R Z4854 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u7 Z1984 7),Z5415,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6865,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z696,(R (R Z4021 u12 12) u76 76),Z696,Z696⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z4968,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2166,Z5612,Z2166,Z2166⟩,⟨(R u57 Z2940 57),Z7165,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3425,Z7771,(R u65 Z68 65)⟩,⟨(R Z915 u114 114),Z4564,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u1 Z1675 1),(R Z5151 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2393 126),Z5766,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3633,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,(R (R (R Z4787 u12 12) u76 76) u100 100),Z1070,Z1070⟩,⟨Z1837,Z5305,Z1837,Z1837⟩,⟨(R Z2585 u54 54),Z6716,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z3827,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1219,(R (R Z4873 u12 12) u76 76),Z1219,Z1219⟩,⟨Z2035,(R (R Z5526 u100 100) u114 114),Z2035,Z2035⟩,⟨(R u119 Z2758 119),Z6893,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4076 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1458,Z4989,Z1458,Z1458⟩,⟨Z2206,Z5648,Z2206,Z2206⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7309,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨Z164,Z3470,Z7823,Z164⟩,⟨Z971,Z4716,Z971,Z971⟩,⟨Z1726,Z5194,Z1726,Z1726⟩,⟨(R u127 Z2433 127),(R Z5826 u114 114),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z339 7),Z3677,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1102 u54 54),(R (R Z4818 u12 12) u76 76),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1914,Z5345,Z1914,Z1914⟩,⟨Z2649,Z6788,Z2649,Z2649⟩⟩,⟨⟨Z629,Z3868,Z629,Z629⟩,⟨Z1235,(R (R Z4894 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2076,(R Z5560 u114 114),Z2076,Z2076⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6942,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z782,Z4204,Z782,Z782⟩,⟨(R u62 Z1504 62),Z5052,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2242,(R Z5668 u100 100),Z2242,Z2242⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z7484,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z7562,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4304,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5081,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5691 u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩⟩,⟨⟨Z269,Z3534,Z269,Z269⟩,⟨Z997,(R (R Z4755 u12 12) u76 76),Z997,Z997⟩,⟨Z1789,Z5233,Z1789,Z1789⟩,⟨Z2485,Z6043,Z2485,Z2485⟩⟩,⟨⟨(R u1 Z398 1),Z3750,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1962,(R Z5384 u114 114),Z1962,Z1962⟩,⟨Z2680,Z6835,Z2680,Z2680⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z3998 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1313,Z4938,Z1313,Z1313⟩,⟨(R u121 Z2126 121),(R (R Z5592 u100 100) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u119 Z2911 119),Z7070,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,Z7668,(R u1 Z39 1)⟩,⟨Z887,(R Z4475 u100 100),Z887,Z887⟩,⟨(R Z1630 u64 64),(R Z5130 u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2344 u125 125),Z5727,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3594,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R (R Z4773 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1825,(R Z5253 u100 100),Z1825,Z1825⟩,⟨(R u121 Z2544 121),Z6622,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z473,Z3786,Z473,Z473⟩,⟨Z1199,(R (R Z4860 u12 12) u76 76),Z1199,Z1199⟩,⟨(R u7 Z1995 7),Z5513,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2717 u100 100),Z6874,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4026 u12 12) u76 76) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1407 28),Z4975,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2177,Z5618,Z2177,Z2177⟩,⟨(R u57 Z2944 57),Z7268,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨Z87,Z3441,Z7783,Z87⟩,⟨(R Z938 u27 27),Z4596,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1695 65),Z5160,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2402,Z5779,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z326 71),Z3644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,(R (R Z4791 u12 12) u76 76),Z1075,Z1075⟩,⟨Z1871,Z5329,Z1871,Z1871⟩,⟨Z2621,Z6723,Z2621,Z2621⟩⟩,⟨⟨(R Z519 u27 27),Z3831,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1223,(R (R Z4878 u12 12) u76 76),Z1223,Z1223⟩,⟨Z2044,(R Z5530 u100 100),Z2044,Z2044⟩,⟨(R u126 Z2800 126),Z6897,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4124,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1469,(R Z4994 u100 100),Z1469,Z1469⟩,⟨Z2219,(R Z5655 u100 100),Z2219,Z2219⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7390,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3475,Z7833,(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z975 28),(R (R Z4735 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1734,Z5198,Z1734,Z1734⟩,⟨Z2438,Z5845,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z343 7),Z3694,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R (R Z4822 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1922,Z5350,Z1922,Z1922⟩,⟨(R u119 Z2658 119),Z6798,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z641,Z3876,Z641,Z641⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4899 u12 12) u76 76),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2080,Z5569,Z2080,Z2080⟩,⟨(R u119 Z2864 119),Z6976,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z794,Z4216,Z794,Z794⟩,⟨(R u62 Z1513 62),Z5060,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2247,(R Z5673 u100 100),Z2247,Z2247⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7506,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z3205 126),Z7516,(R u1 Z6 1)⟩,⟨(R Z805 u76 76),Z4248,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u62 Z1520 62),Z5066,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2256,(R Z5678 u100 100),Z2256,Z2256⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3500,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,(R (R Z4742 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1760 u100 100),Z5203,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u127 Z2446 127),(R Z5857 u114 114),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3712,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1124 u94 94),(R (R Z4828 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1931,(R Z5356 u100 100),Z1931,Z1931⟩,⟨Z2669,Z6810,Z2669,Z2669⟩⟩,⟨⟨Z650,(R Z3927 u100 100),Z650,Z650⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4909 u100 100),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2089 57),Z5577,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u119 Z2874 119),Z6990,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3341,Z7607,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4416,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1594 127),Z5108,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2316 u46 46),(R Z5698 u100 100),(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z289,Z3550,Z289,Z289⟩,⟨Z1006,(R (R Z4760 u12 12) u76 76),Z1006,Z1006⟩,⟨(R Z1813 u100 100),(R Z5241 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2495,Z6321,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z422 65),Z3759,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1972,Z5400,Z1972,Z1972⟩,⟨Z2685,Z6856,Z2685,Z2685⟩⟩,⟨⟨Z682,(R (R Z4006 u12 12) u76 76),Z682,Z682⟩,⟨(R (R Z1340 u92 92) u94 94),Z4943,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2145,Z5598,Z2145,Z2145⟩,⟨Z2923,Z7084,Z2923,Z2923⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,Z7705,(R u1 Z45 1)⟩,⟨Z902,(R (R Z4492 u100 100) u114 114),Z902,Z902⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5135 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2380 126),(R Z5738 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3611,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,(R (R (R Z4778 u12 12) u76 76) u114 114),Z1049,Z1049⟩,⟨Z1830,Z5268,Z1830,Z1830⟩,⟨(R Z2556 u114 114),Z6675,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z486,Z3803,Z486,Z486⟩,⟨Z1207,(R (R Z4865 u12 12) u76 76),Z1207,Z1207⟩,⟨(R u71 Z2016 71),Z5518,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2741 u54 54) u55 55),Z6885,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4038 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z4981,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨Z2187,(R Z5632 u114 114),Z2187,Z2187⟩,⟨(R u121 Z2951 121),Z7288,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3449,Z7806,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z945 91),(R Z4652 u114 114),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u65 Z1704 65),(R Z5178 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2426 u63 63),Z5797,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z3653,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1081,(R (R Z4796 u12 12) u76 76),Z1081,Z1081⟩,⟨Z1897,Z5336,Z1897,Z1897⟩,⟨(R Z2635 u55 55),Z6740,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z602,Z3854,Z602,Z602⟩,⟨Z1228,(R (R Z4885 u12 12) u76 76),Z1228,Z1228⟩,⟨Z2055,Z5538,Z2055,Z2055⟩,⟨(R u126 Z2818 126),Z6924,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4156,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1487,(R Z4999 u100 100),Z1487,Z1487⟩,⟨Z2228,(R Z5660 u100 100),Z2228,Z2228⟩,⟨(R u57 Z3032 57),Z7463,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7539,(R u1 Z14 1)⟩,⟨(R Z810 u76 76),(R Z4268 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1576 u27 27) u63 63),Z5074,(R (R Z1576 u27 27) u63 63),(R (R Z1576 u27 27) u63 63)⟩,⟨Z2271,(R Z5683 u100 100),Z2271,Z2271⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z4746 u12 12) u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1765,Z5224,Z1765,Z1765⟩,⟨Z2461,Z5866,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z368 71),Z3729,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,(R (R (R Z4832 u12 12) u76 76) u114 114),Z1129,Z1129⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5361 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2673,Z6816,Z2673,Z2673⟩⟩,⟨⟨Z654,(R (R Z3980 u12 12) u76 76),Z654,Z654⟩,⟨Z1288,Z4924,Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z5582,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z7032,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,Z7628,(R u65 Z31 65)⟩,⟨Z869,Z4440,Z869,Z869⟩,⟨Z1606,Z5117,Z1606,Z1606⟩,⟨Z2325,(R Z5703 u100 100),Z2325,Z2325⟩⟩,⟨⟨Z294,Z3570,Z294,Z294⟩,⟨Z1015,(R (R Z4764 u12 12) u76 76),Z1015,Z1015⟩,⟨Z1817,Z5245,Z1817,Z1817⟩,⟨(R Z2504 u128 128),Z6386,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3775,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z4850 u12 12) u76 76),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1976,Z5408,Z1976,Z1976⟩,⟨Z2699,Z6860,Z2699,Z2699⟩⟩,⟨⟨Z689,(R (R Z4014 u12 12) u76 76),Z689,Z689⟩,⟨(R u91 Z1384 91),Z4950,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2161 u46 46),Z5608,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2936 57),Z7153,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3415,Z7720,(R u65 Z65 65)⟩,⟨(R Z912 u114 114),(R Z4508 u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u1 Z1666 1),Z5143,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),Z5754,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3619,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,(R (R Z4782 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1834,Z5296,Z1834,Z1834⟩,⟨(R Z2581 u54 54),Z6702,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R Z490 u76 76),Z3809,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1212,(R (R (R Z4870 u12 12) u76 76) u114 114),Z1212,Z1212⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5523 u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2748 119),Z6889,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u7 Z720 7),Z4056,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1449,(R Z4985 u114 114),Z1449,Z1449⟩,⟨Z2196,(R Z5639 u114 114),Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z7300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z7813,Z141⟩,⟨(R u91 Z961 91),(R Z4688 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1720,Z5185,Z1720,Z1720⟩,⟨(R u127 Z2430 127),Z5807,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z336 7),Z3670,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1098 u54 54),(R (R Z4815 u12 12) u76 76),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1902,Z5342,Z1902,Z1902⟩,⟨Z2643,Z6767,Z2643,Z2643⟩⟩,⟨⟨Z620,Z3862,Z620,Z620⟩,⟨Z1232,(R (R (R Z4890 u12 12) u76 76) u114 114),Z1232,Z1232⟩,⟨Z2070,Z5547,Z2070,Z2070⟩,⟨(R u119 Z2854 119),Z6934,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z774,Z4180,Z774,Z774⟩,⟨(R (R Z1497 u94 94) u125 125),Z5038,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2238 u123 123),(R Z5665 u100 100),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u28 Z3091 28),Z7470,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,Z7557,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4284,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1583 127),Z5078,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5688 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩⟩,⟨⟨Z247,Z3524,Z247,Z247⟩,⟨(R u28 Z988 28),(R (R Z4751 u12 12) u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1782,Z5230,Z1782,Z1782⟩,⟨(R (R Z2477 u46 46) u64 64),Z6030,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z387,Z3737,Z387,Z387⟩,⟨(R u7 Z1141 7),(R (R Z4836 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,Z5375,Z1957,Z1957⟩,⟨Z2677,Z6831,Z2677,Z2677⟩⟩,⟨⟨Z663,(R (R Z3994 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 Z1300 28),Z4933,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u121 Z2121 121),(R Z5589 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u119 Z2907 119),Z7061,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z7662,Z35⟩,⟨Z881,(R Z4469 u100 100),Z881,Z881⟩,⟨(R u28 Z1617 28),(R Z5127 u100 100),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2336,Z5713,Z2336,Z2336⟩⟩,⟨⟨Z298,Z3585,Z298,Z298⟩,⟨(R Z1020 u92 92),(R (R Z4770 u12 12) u76 76),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1822,(R Z5250 u100 100),Z1822,Z1822⟩,⟨(R u57 Z2509 57),Z6594,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z459,Z3782,Z459,Z459⟩,⟨Z1193,(R (R Z4856 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u7 Z1986 7),(R Z5509 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2714 u114 114),Z6866,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4022 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z4969,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2169,Z5613,Z2169,Z2169⟩,⟨(R u57 Z2941 57),Z7168,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3427,Z7774,(R u65 Z69 65)⟩,⟨(R Z916 u114 114),(R Z4568 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1689 65),Z5153,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),Z5769,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3635,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,(R (R Z4788 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1838,Z5310,Z1838,Z1838⟩,⟨(R Z2586 u54 54),Z6717,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R Z515 u12 12),Z3828,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1220,(R (R Z4874 u12 12) u76 76),Z1220,Z1220⟩,⟨Z2038,(R Z5527 u100 100),Z2038,Z2038⟩,⟨(R u119 Z2761 119),Z6894,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4100 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1459,(R Z4991 u100 100),Z1459,Z1459⟩,⟨Z2207,Z5650,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7375,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3471,Z7824,(R Z165 u12 12)⟩,⟨(R u28 Z972 28),Z4724,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1729,Z5195,Z1729,Z1729⟩,⟨Z2434,Z5830,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z340 7),Z3689,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,(R (R Z4819 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1919,(R Z5346 u114 114),Z1919,Z1919⟩,⟨(R u119 Z2651 119),Z6793,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z631,Z3873,Z631,Z631⟩,⟨(R u57 Z1242 57),(R (R Z4895 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u100 100),Z5562,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6953,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4205 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u62 Z1507 62),Z5054,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2243,(R Z5669 u100 100),Z2243,Z2243⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7490,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z7574,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4372,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1588 127),Z5083,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5693 u100 100) u114 114),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩⟩,⟨⟨Z270,Z3545,Z270,Z270⟩,⟨Z999,(R (R (R Z4756 u12 12) u76 76) u100 100),Z999,Z999⟩,⟨Z1790,(R Z5235 u100 100),Z1790,Z1790⟩,⟨Z2487,Z6047,Z2487,Z2487⟩⟩,⟨⟨Z410,Z3754,Z410,Z410⟩,⟨(R u71 Z1161 71),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z5385,Z1963,Z1963⟩,⟨Z2681,Z6837,Z2681,Z2681⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z3999 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1322,Z4939,Z1322,Z1322⟩,⟨(R u121 Z2128 121),(R Z5593 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u119 Z2914 119),Z7074,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,Z7669,(R u1 Z40 1)⟩,⟨Z891,(R Z4476 u100 100),Z891,Z891⟩,⟨Z1640,(R Z5131 u100 100),Z1640,Z1640⟩,⟨(R Z2345 u125 125),Z5729,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z3596,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1032,(R (R Z4774 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1826,(R Z5254 u100 100),Z1826,Z1826⟩,⟨(R u121 Z2547 121),Z6623,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z476,Z3787,Z476,Z476⟩,⟨Z1200,(R (R Z4861 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u71 Z2007 71),Z5514,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6875,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4028 u12 12) u76 76) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1409 28),Z4976,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2180,Z5620,Z2180,Z2180⟩,⟨(R u57 Z2945 57),Z7270,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3443,Z7798,(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z4612,Z940,Z940⟩,⟨(R u65 Z1698 65),Z5163,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2405,Z5780,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z327 71),Z3645,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R (R Z4792 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1873,Z5330,Z1873,Z1873⟩,⟨Z2623,Z6725,Z2623,Z2623⟩⟩,⟨⟨(R u91 Z535 91),Z3833,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1224,(R (R Z4880 u12 12) u76 76),Z1224,Z1224⟩,⟨Z2047,Z5532,Z2047,Z2047⟩,⟨(R u126 Z2806 126),Z6898,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4128,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1470,(R Z4995 u100 100),Z1470,Z1470⟩,⟨Z2220,(R Z5656 u100 100),Z2220,Z2220⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7393,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3489,Z7835,(R Z190 u100 100)⟩,⟨Z976,(R (R Z4737 u12 12) u76 76),Z976,Z976⟩,⟨Z1735,Z5199,Z1735,Z1735⟩,⟨(R u127 Z2439 127),Z5850,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z344 7),Z3696,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1115,(R (R Z4823 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1923,(R Z5352 u100 100),Z1923,Z1923⟩,⟨(R Z2663 u123 123),Z6799,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z644,Z3877,Z644,Z644⟩,⟨(R u121 Z1268 121),(R (R Z4901 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u100 100),(R Z5572 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6978,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z798,Z4220,Z798,Z798⟩,⟨(R u62 Z1515 62),(R Z5061 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2248,(R (R Z5674 u100 100) u114 114),Z2248,Z2248⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7508,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3207 126),Z7518,(R u1 Z7 1)⟩,⟨(R Z806 u76 76),Z4258,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1553,Z5068,Z1553,Z1553⟩,⟨Z2259,(R Z5680 u100 100),Z2259,Z2259⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3501,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z4743 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5206,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2449,(R Z5858 u114 114),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z365 71),Z3713,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u94 94),(R (R Z4829 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1937,(R (R Z5357 u100 100) u114 114),Z1937,Z1937⟩,⟨Z2670,Z6811,Z2670,Z2670⟩⟩,⟨⟨Z651,(R (R Z3976 u12 12) u76 76),Z651,Z651⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4915 u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2095 57),Z5578,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z7011,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,Z7613,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R Z4423 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1595 127),Z5111,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2318 u46 46),(R Z5699 u100 100),(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z290,Z3551,Z290,Z290⟩,⟨Z1008,(R (R Z4761 u12 12) u76 76),Z1008,Z1008⟩,⟨(R Z1814 u100 100),Z5242,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2498,Z6323,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z424 65),Z3760,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1973,Z5401,Z1973,Z1973⟩,⟨Z2686,Z6857,Z2686,Z2686⟩⟩,⟨⟨Z683,(R (R Z4008 u12 12) u76 76),Z683,Z683⟩,⟨(R u91 Z1378 91),Z4945,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2157 u46 46),(R Z5602 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2930 u128 128),Z7145,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,Z7707,(R u65 Z62 65)⟩,⟨Z904,(R Z4494 u100 100),Z904,Z904⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5136 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2382 126),(R Z5741 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3613,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,(R (R Z4779 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1831,(R Z5271 u114 114),Z1831,Z1831⟩,⟨Z2563,Z6683,Z2563,Z2563⟩⟩,⟨⟨(R Z487 u76 76),Z3805,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1208,(R (R Z4866 u12 12) u76 76),Z1208,Z1208⟩,⟨(R u71 Z2018 71),Z5519,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2743 u54 54) u55 55),Z6886,(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4040 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z4982,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2188,Z5634,Z2188,Z2188⟩,⟨(R u121 Z2952 121),Z7293,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3451,Z7808,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z948 91),Z4664,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1706,(R Z5180 u114 114),Z1706,Z1706⟩,⟨(R Z2427 u63 63),Z5800,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),Z3658,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,(R (R Z4797 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1898,Z5337,Z1898,Z1898⟩,⟨Z2637,Z6741,Z2637,Z2637⟩⟩,⟨⟨Z605,Z3859,Z605,Z605⟩,⟨Z1229,(R (R Z4886 u12 12) u76 76),Z1229,Z1229⟩,⟨Z2058,Z5539,Z2058,Z2058⟩,⟨(R Z2821 u114 114),Z6925,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4168 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1490,(R Z5000 u100 100),Z1490,Z1490⟩,⟨Z2230,(R Z5661 u100 100),Z2230,Z2230⟩,⟨Z3071,Z7464,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,Z7541,(R u1 Z15 1)⟩,⟨Z811,Z4272,Z811,Z811⟩,⟨(R (R Z1578 u27 27) u63 63),Z5075,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2274,(R Z5684 u100 100),Z2274,Z2274⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3517,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z985 28),(R (R Z4747 u12 12) u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1771,Z5225,Z1771,Z1771⟩,⟨Z2463,Z5869,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z369 71),Z3732,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),(R (R Z4833 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,Z5366,Z1951,Z1951⟩,⟨Z2674,Z6818,Z2674,Z2674⟩⟩,⟨⟨Z655,(R (R Z3984 u12 12) u76 76),Z655,Z655⟩,⟨(R u28 Z1289 28),(R Z4925 u100 100),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u121 Z2115 121),Z5584,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2903 u55 55) u64 64),Z7054,(R (R Z2903 u55 55) u64 64),(R (R Z2903 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7639,(R u65 Z32 65)⟩,⟨Z875,(R Z4448 u114 114),Z875,Z875⟩,⟨(R u28 Z1611 28),(R Z5121 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2330,(R Z5705 u100 100),Z2330,Z2330⟩⟩,⟨⟨Z295,Z3581,Z295,Z295⟩,⟨(R Z1017 u92 92),(R (R Z4765 u12 12) u76 76),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1819,(R Z5247 u100 100),Z1819,Z1819⟩,⟨(R Z2505 u128 128),Z6395,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z3776,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R (R Z4852 u12 12) u76 76),Z1182,Z1182⟩,⟨Z1977,Z5409,Z1977,Z1977⟩,⟨Z2701,Z6861,Z2701,Z2701⟩⟩,⟨⟨Z691,(R (R Z4016 u12 12) u76 76),Z691,Z691⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z4966,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R Z2162 u46 46),Z5610,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2938 57),Z7154,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3422,Z7728,(R u65 Z66 65)⟩,⟨(R Z913 u114 114),Z4548,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u1 Z1672 1),Z5146,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z5756,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3620,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R (R Z4785 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1835,(R Z5298 u114 114),Z1835,Z1835⟩,⟨(R Z2582 u54 54),Z6713,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R Z492 u76 76),Z3823,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1213,(R (R Z4871 u12 12) u76 76),Z1213,Z1213⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5524 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2749 119),Z6890,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u7 Z722 7),Z4060,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1450,Z4987,Z1450,Z1450⟩,⟨Z2198,(R Z5641 u114 114),Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z7303,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3458,Z7815,(R Z162 u12 12)⟩,⟨Z966,Z4700,Z966,Z966⟩,⟨Z1723,Z5188,Z1723,Z1723⟩,⟨Z2431,Z5809,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z337 7),Z3672,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1100 u54 54),(R (R Z4816 u12 12) u76 76),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1903,Z5343,Z1903,Z1903⟩,⟨(R u119 Z2645 119),Z6785,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨Z625,Z3863,Z625,Z625⟩,⟨Z1233,(R (R (R Z4891 u12 12) u76 76) u114 114),Z1233,Z1233⟩,⟨Z2071,Z5548,Z2071,Z2071⟩,⟨(R u119 Z2855 119),Z6938,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R Z779 u12 12),Z4192,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5045 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2239 u123 123),(R (R Z5666 u100 100) u114 114),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3092 u64 64),Z7479,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,Z7559,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4290 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1584 91),Z5079,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2291 u76 76),(R Z5689 u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩⟩,⟨⟨Z267,Z3527,Z267,Z267⟩,⟨Z989,(R (R Z4752 u12 12) u76 76),Z989,Z989⟩,⟨Z1787,Z5231,Z1787,Z1787⟩,⟨(R (R Z2480 u46 46) u64 64),Z6031,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3738,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,(R Z5376 u114 114),Z1960,Z1960⟩,⟨Z2678,Z6832,Z2678,Z2678⟩⟩,⟨⟨Z664,(R (R Z3996 u12 12) u76 76),Z664,Z664⟩,⟨(R u28 Z1302 28),Z4934,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 Z2123 121),(R Z5590 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u119 Z2908 119),Z7064,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,Z7663,(R u1 Z36 1)⟩,⟨Z882,(R Z4472 u100 100),Z882,Z882⟩,⟨(R u28 Z1618 28),(R Z5128 u100 100),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2339,Z5715,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z304 7),Z3586,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1021 u92 92),(R (R Z4771 u12 12) u76 76),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1823,(R Z5251 u100 100),Z1823,Z1823⟩,⟨(R u57 Z2512 57),Z6611,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z461 u12 12),Z3783,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1195,(R (R Z4857 u12 12) u76 76),Z1195,Z1195⟩,⟨(R u7 Z1990 7),Z5510,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6867,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4023 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u91 Z1393 91) u123 123),Z4972,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2171,Z5614,Z2171,Z2171⟩,⟨(R u57 Z2942 57),Z7211,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3428,Z7777,(R u65 Z70 65)⟩,⟨Z917,Z4580,Z917,Z917⟩,⟨(R u65 Z1692 65),Z5155,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2396,Z5772,Z2396,Z2396⟩⟩,⟨⟨(R u71 Z324 71),Z3641,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1073,(R (R Z4789 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1839,Z5327,Z1839,Z1839⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z3829,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1221,(R (R Z4876 u12 12) u76 76),Z1221,Z1221⟩,⟨Z2041,(R Z5528 u100 100),Z2041,Z2041⟩,⟨Z2764,Z6895,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z736 71),Z4116,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1461,(R Z4992 u100 100),Z1461,Z1461⟩,⟨Z2210,(R Z5653 u100 100),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7381,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3472,Z7825,(R Z166 u12 12)⟩,⟨Z973,(R (R Z4733 u12 12) u76 76),Z973,Z973⟩,⟨Z1731,(R Z5196 u100 100),Z1731,Z1731⟩,⟨(R u127 Z2435 127),Z5835,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z341 7),Z3690,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,(R (R (R Z4820 u12 12) u76 76) u114 114),Z1108,Z1108⟩,⟨Z1920,Z5347,Z1920,Z1920⟩,⟨(R u119 Z2652 119),Z6794,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z632,Z3874,Z632,Z632⟩,⟨(R u57 Z1253 57),(R (R Z4896 u12 12) u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2078 u100 100),Z5564,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6955,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z787,(R Z4208 u100 100),Z787,Z787⟩,⟨(R u62 Z1509 62),Z5057,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2244,(R Z5670 u100 100),Z2244,Z2244⟩,⟨(R (R Z3123 u92 92) u128 128),Z7494,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,Z7584,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4392,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1589 127),Z5102,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2295,(R (R Z5694 u100 100) u114 114),Z2295,Z2295⟩⟩,⟨⟨Z286,Z3546,Z286,Z286⟩,⟨Z1000,(R (R Z4757 u12 12) u76 76),Z1000,Z1000⟩,⟨Z1791,Z5236,Z1791,Z1791⟩,⟨Z2489,Z6095,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z415 65),Z3756,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1966,Z5393,Z1966,Z1966⟩,⟨Z2682,Z6848,Z2682,Z2682⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4000 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z4940 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2131,(R Z5594 u100 100),Z2131,Z2131⟩,⟨Z2916,Z7075,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3384,Z7680,(R u1 Z41 1)⟩,⟨Z892,(R Z4480 u100 100),Z892,Z892⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5132 u100 100) u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2346 u125 125),(R Z5732 u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3606,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1041,(R (R Z4775 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1827,(R Z5255 u100 100),Z1827,Z1827⟩,⟨(R u121 Z2548 121),Z6638,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z483,Z3789,Z483,Z483⟩,⟨Z1203,(R (R (R Z4862 u12 12) u76 76) u114 114),Z1203,Z1203⟩,⟨(R u71 Z2010 71),(R Z5515 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,Z6876,Z2719,Z2719⟩⟩,⟨⟨Z705,(R (R Z4030 u12 12) u76 76),Z705,Z705⟩,⟨(R u28 Z1412 28),Z4977,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2183,Z5621,Z2183,Z2183⟩,⟨(R u57 Z2946 57),Z7274,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3445,Z7799,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u27 27),Z4616,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1700 65),Z5170,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2408,Z5781,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z329 71),Z3647,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R (R (R Z4793 u12 12) u76 76) u114 114),Z1077,Z1077⟩,⟨Z1879,Z5332,Z1879,Z1879⟩,⟨Z2629,Z6726,Z2629,Z2629⟩⟩,⟨⟨(R u91 Z538 91),Z3839,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1225,(R (R Z4881 u12 12) u76 76),Z1225,Z1225⟩,⟨Z2052,Z5534,Z2052,Z2052⟩,⟨(R u126 Z2807 126),Z6899,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4143 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1472,(R (R Z4996 u100 100) u114 114),Z1472,Z1472⟩,⟨Z2222,(R (R Z5657 u100 100) u114 114),Z2222,Z2222⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7440,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3491,Z7838,(R (R Z191 u76 76) u100 100)⟩,⟨Z977,(R (R Z4738 u12 12) u76 76),Z977,Z977⟩,⟨Z1743,Z5200,Z1743,Z1743⟩,⟨(R u127 Z2441 127),(R Z5853 u114 114),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z361 71),Z3707,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1118,(R (R Z4824 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1924,(R Z5353 u100 100),Z1924,Z1924⟩,⟨Z2666,Z6801,Z2666,Z2666⟩⟩,⟨⟨Z646,Z3878,Z646,Z646⟩,⟨(R u121 Z1270 121),Z4904,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u100 100),(R Z5573 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6980,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z799,Z4224,Z799,Z799⟩,⟨(R u62 Z1516 62),Z5062,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2250,(R Z5675 u100 100),Z2250,Z2250⟩,⟨(R u62 Z3183 62),Z7510,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42543 ok42543)
