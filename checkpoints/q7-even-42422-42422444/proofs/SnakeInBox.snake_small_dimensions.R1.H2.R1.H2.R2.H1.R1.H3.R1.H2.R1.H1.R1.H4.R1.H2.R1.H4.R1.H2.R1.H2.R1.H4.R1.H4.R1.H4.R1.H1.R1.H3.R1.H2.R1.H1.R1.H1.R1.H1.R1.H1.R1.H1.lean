import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30179 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14362001419) (lf 111059801817096) (lf 90117)) (node (lf 88858040197222780681601030) (lf 123159932829786) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 9372062981116543303732) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056439) (lf 1130514566271811592) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 864793387331960843) (lf 720657308937617428) (lf 1155211)) (node (lf 3288719399) (lf 8486457122796149047324) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 7527172404258653405242) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991329) (lf 137998776385558) (lf 991329) (lf 991329))) (node (node (lf 12013756563) (lf 1144050653250650123) (lf 111060741341206) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1026930672914726952) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101304989) (lf 1116998268758130752) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 1130500274902138922) (lf 3506477) (lf 3506477))) (node (node (lf 121506572230797) (lf 126456051843126) (lf 107763280150566) (lf 121506572230797)) (node (lf 106115221553312) (lf 954857686519414828) (lf 106115221553312) (lf 106115221553312)) (node (lf 15436906696) (lf 1035945569556414550) (lf 15436906696) (lf 15436906696)) (node (lf 3375461) (lf 666607516339306504) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 16643981319) (lf 6272586616372495335436) (lf 1335431)) (node (lf 31338833174537) (lf 139653278580836) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097464516) (lf 8265006136212335362102) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523817079) (lf 1130500272888872972) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552835717) (lf 1026932871938015243) (lf 91269397528596) (lf 112711552835717)) (node (lf 35737416605737) (lf 9150620974244193681436) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108004270019068054) (lf 8265123232001670463546) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293449) (lf 134700912115744) (lf 3293449) (lf 3293449))) (node (node (lf 954862087049461892) (lf 12885426216) (lf 828747000140202010) (lf 954862087049461892)) (node (lf 66524279136297) (lf 1008923970718318632) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890961569) (lf 1035937872975020104) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277113) (lf 134702522941496) (lf 3277113) (lf 3277113))) (node (node (lf 4228112407) (lf 109964048269376) (lf 130853293113386) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 9371972904725949218860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207851638955) (lf 9150639022727563657306) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539307) (lf 693629111821877256) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630683653) (lf 94567328481320) (lf 792710503452672012) (lf 4630683653)) (node (lf 102816082665643) (lf 1116978477548240924) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 8486466144289054965814) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 1130494775867523092) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 1035945568885194763) (lf 9932881940) (lf 1695883)) (node (lf 1466419) (lf 1144008871808172072) (lf 1466419) (lf 1466419)) (node (lf 119311441764553) (lf 1144016568390123578) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 134701314785316) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 116559775957036) (lf 91263626166308) (lf 1269787)) (node (lf 136352328261812) (lf 1144042956669141032) (lf 136352328261812) (lf 136352328261812)) (node (lf 15504007331) (lf 1117004865827897420) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 138001863393348) (lf 3227975) (lf 3227975))) (node (node (lf 106113677893777) (lf 123158724870216) (lf 111063023042616) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 7379562419573154644020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856929871) (lf 9372063005305799114848) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539321) (lf 74773099216904) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 5682272796012252938260) (lf 1368199)) (node (lf 24741897609229) (lf 8264961085922410414108) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 9371981917422762115126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941725) (lf 1103512760522489876) (lf 1941725) (lf 1941725))) (node (node (lf 10805715085) (lf 1053967664244621323) (lf 7969741119849947774998) (lf 10805715085)) (node (lf 31339638464533) (lf 954865381221548072) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558297154224275482) (lf 9150548936441364922432) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260709) (lf 138004682096676) (lf 3260709) (lf 3260709))) (node (node (lf 8043492070650799079562) (lf 123157382692916) (lf 972885277557686308) (lf 8043492070650799079562)) (node (lf 69823216705583) (lf 8043618180232095678508) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029808136231) (lf 1144030862041284692) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 138004682096734) (lf 3473749) (lf 3473749))) (node (node (lf 15235080355) (lf 119860995244116) (lf 118760409858116) (lf 15235080355)) (node (lf 48933166948361) (lf 963869283820683316) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712696787118) (lf 1103464381204840456) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 12080734260) (lf 7969786148149640167432) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 155659) (lf 15033491552) (lf 972852292611670024) (lf 155659)) (node (lf 88859811120685952352403462) (lf 136354072559706) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478226456714) (lf 7822257256844736544822) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056419) (lf 1130522262853320712) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 105560632983563) (lf 765693303332306964) (lf 1155085)) (node (lf 4228243499) (lf 8265105201110486532124) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 8633995063081749282874) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 794689) (lf 137999044345882) (lf 794689) (lf 794689))) (node (node (lf 46732801187861) (lf 105563585773596) (lf 6789122479731647971354) (lf 46732801187861)) (node (lf 101717107859607) (lf 1026932871938015272) (lf 101717107859607) (lf 101717107859607)) (node (lf 8265136760400524181660) (lf 918844282663174216) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244337) (lf 138000118366250) (lf 3244337) (lf 3244337))) (node (node (lf 720662262378037388) (lf 139650191573046) (lf 1071947978161831974) (lf 720662262378037388)) (node (lf 13624713411) (lf 963864885774172204) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 1117010363386036310) (lf 1925227) (lf 1925227)) (node (lf 3506533) (lf 5682272789415183171592) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 17046683655) (lf 693631313126834188) (lf 1597579)) (node (lf 31339370061833) (lf 139653412798566) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854107422429315212) (lf 9150449851752004452406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800663) (lf 1130514566540247052) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046280383705464964) (lf 1117004865827602443) (lf 7453277320681902964756) (lf 7527046280383705464964)) (node (lf 62125695639569) (lf 1116978477548830748) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777753) (lf 1008908578629353530) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 1130500274231050272) (lf 3260685) (lf 3260685))) (node (node (lf 47832446984211) (lf 14362001448) (lf 828750296124784672) (lf 47832446984211)) (node (lf 66524816023593) (lf 119854284357672) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101264032) (lf 1117002666804641864) (lf 15101264032) (lf 15101264032)) (node (lf 3473723) (lf 1103500668310323256) (lf 3473723) (lf 3473723))) (node (node (lf 10805829783) (lf 119859653066816) (lf 11811733552) (lf 10805829783)) (node (lf 125907840311491) (lf 1116987273641852972) (lf 125907840311491) (lf 125907840311491)) (node (lf 9224435015574619766954) (lf 9372063002007264231514) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3391859) (lf 6789122469836043321352) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221568645) (lf 117656804573224) (lf 972854491231846412) (lf 13221568645)) (node (lf 129205167038635) (lf 7527046286976412385308) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839151123) (lf 8265123229802647207990) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264353848) (lf 1103483073708097556) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1433759) (lf 1117010363385823243) (lf 6125012669280108625942) (lf 1433759)) (node (lf 3691405347) (lf 1144013269854748712) (lf 3691405347) (lf 3691405347)) (node (lf 136903762043081) (lf 8633977051981774651456) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277083) (lf 138000520839204) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 126455380754476) (lf 972868784883023908) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 6715425585324827770924) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 981901274516242516) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 2056262) (lf 3408201) (lf 3408201))) (node (node (lf 864779649745649808) (lf 13422690376) (lf 8781623057767711047736) (lf 864779649745649808)) (node (lf 8412670172895966150788) (lf 8633941016587685855284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324327) (lf 1053968764158951526) (lf 69826438324327) (lf 69826438324327)) (node (lf 3383707) (lf 6789149491433807593480) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205138888510980100) (lf 94567329038380) (lf 693635708891643924) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 9150404801462079504412) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531272257522516036) (lf 1116992771199991862) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523735103) (lf 1130491477466808342) (lf 8523735103) (lf 8523735103))) (node (node (lf 11879587985) (lf 1144039658134208523) (lf 792716004097916950) (lf 11879587985)) (node (lf 1387137825643986964) (lf 1035930175722176552) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410684874907) (lf 9371927879724791709760) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 1130504672680280102) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 12080513076) (lf 14496235556) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 7822284272944942678060) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040911075) (lf 8486484176279750525014) (lf 16040911075) (lf 16040911075)) (node (lf 3490135) (lf 630578717038575624) (lf 3490135) (lf 3490135))) (node (node (lf 55528357404707) (lf 128657088397396) (lf 770118) (lf 55528357404707)) (node (lf 119310502109321) (lf 981883682330198068) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 134699301502984) (lf 974947) (lf 974947)) (node (lf 12482723851) (lf 7969822176946659196936) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 548883) (lf 15301640203) (lf 666609714825691148) (lf 548883)) (node (lf 1035927981061849222) (lf 128657893703776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8412553067204515938358) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 1130484879725854732) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 963880280480464968) (lf 909808493555646484) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 9371927859933582409756) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 8043735281518988918842) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 1130504671874973722) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283283) (lf 126454307012636) (lf 87971265249306) (lf 117110136283283)) (node (lf 1107986675685179542) (lf 981901273039798312) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 69825364451415) (lf 963880278936961096) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 1130534359763107882) (lf 3424565) (lf 3424565))) (node (node (lf 990879889489035404) (lf 117660227125306) (lf 972868785286086694) (lf 990879889489035404)) (node (lf 1017928978064244931) (lf 9150566939844758159404) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1630363545428901930) (lf 1008926170815397978) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424615) (lf 6493929528659879837704) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 918820095219302428) (lf 6125039685380314759180) (lf 7158066364012550996100)) (node (lf 1400875) (lf 16643981424) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 918834387058524214) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 137998105296908) (lf 17114800375) (lf 17114800375))) (node (node (lf 81605370723245044590002182) (lf 963886877550231636) (lf 101165002326036) (lf 81605370723245044590002182)) (node (lf 91882494649641645491159056) (lf 864785690750451752) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287348809) (lf 1026922977138868282) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 134700912394272) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 15704342568) (lf 101165807632416) (lf 84023517546408279781031942)) (node (lf 136901614297269) (lf 1117015860944044072) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181475939) (lf 963882477960216652) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 138001863180350) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293661) (lf 128655746220096) (lf 130853695766576) (lf 53330676293661)) (node (lf 112713432342661) (lf 7896026217641687826484) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726061) (lf 1035951067114553440) (lf 15906726061) (lf 15906726061)) (node (lf 3539315) (lf 765686706262540296) (lf 3539315) (lf 3539315)))) (node (node (node (lf 882786900221427845) (lf 126453166161960) (lf 7969759128750899150860) (lf 882786900221427845)) (node (lf 6862972516324592599178) (lf 6715425576528734748700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698586323) (lf 1008906379606097974) (lf 14698586323) (lf 14698586323)) (node (lf 2089211) (lf 1103489670777962516) (lf 2089211) (lf 2089211))) (node (node (lf 1187857) (lf 1117012562409111563) (lf 747680004066017302) (lf 1187857)) (node (lf 12148170899) (lf 981884780365135912) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930377) (lf 9150503900445091135552) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440925) (lf 16844832804) (lf 3440925) (lf 3440925))) (node (node (lf 102815008792731) (lf 139649520484396) (lf 828759092217905188) (lf 102815008792731)) (node (lf 137451504287898) (lf 810742498443296812) (lf 137451504287898) (lf 137451504287898)) (node (lf 1603336999258325028) (lf 9371954912317672259668) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375437) (lf 16845979722) (lf 3375437) (lf 3375437))) (node (node (lf 1008911880453079184) (lf 117661435084876) (lf 972885277557686334) (lf 1008911880453079184)) (node (lf 98530627489893313900199942) (lf 8043681235024925491252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994831) (lf 9372063008604333998182) (lf 131407411994831) (lf 131407411994831)) (node (lf 1105960) (lf 7969741112153366380552) (lf 1105960) (lf 1105960)))) (node (node (node (lf 900799099506311300) (lf 98963563118599) (lf 7231817312605183361044) (lf 900799099506311300)) (node (lf 130304007577741) (lf 8043645193033766928412) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522401300) (lf 7896071256936496496698) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140204511772910) (lf 1130500273559961622) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1812127763) (lf 128650377510923) (lf 7969822184643240591382) (lf 1812127763)) (node (lf 1098979476296319124) (lf 963875879145439272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224362949183415074970) (lf 9150611986836148224064) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522857) (lf 134701315047462) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 105565330604086) (lf 6789194543922755797030) (lf 18143888187405)) (node (lf 4362592305) (lf 9150449846254446313516) (lf 4362592305) (lf 4362592305)) (node (lf 16577781927) (lf 9371927891819419615318) (lf 16577781927) (lf 16577781927)) (node (lf 3473755) (lf 7969624018563054534664) (lf 3473755) (lf 3473755))) (node (node (lf 55528894341157) (lf 119861129461846) (lf 13556760650) (lf 55528894341157)) (node (lf 1663051) (lf 9150593965840568942644) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1130496974085505032) (lf 811059) (lf 811059)) (node (lf 12886040640) (lf 972852292208803848) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 1204357) (lf 15704612970) (lf 5682272791614206427148) (lf 1204357)) (node (lf 31338833174565) (lf 126459138850916) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793849541) (lf 9150422830154240180278) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007269) (lf 137998104821772) (lf 2007269) (lf 2007269))) (node (node (lf 95118293082253) (lf 954875276826345483) (lf 6272640663966070390804) (lf 95118293082253)) (node (lf 11745452199) (lf 9371954881531346681884) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 8043744288718243676218) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 1130514567479771162) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283269) (lf 139648446742556) (lf 7969741122048971030554) (lf 117110136283269)) (node (lf 31339772813353) (lf 116555749425192) (lf 31339772813353) (lf 31339772813353)) (node (lf 105785658228184424395685918) (lf 9371927884122838220872) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359031) (lf 16443113520) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 128655343566906) (lf 101166478721066) (lf 4228128799)) (node (lf 55530505183301) (lf 8486529189186280128556) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407546245291) (lf 1035947768579670106) (lf 131407546245291) (lf 131407546245291)) (node (lf 3391851) (lf 82472499068936) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 85771236016156) (lf 720652910891106316) (lf 4630585349)) (node (lf 58827831861283) (lf 810733698323644444) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 9150539923744552026166) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 1103469879568367636) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433745) (lf 116557561593940) (lf 9932685332) (lf 1433745)) (node (lf 105564995961004) (lf 1008900880973791272) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769429) (lf 9371981919621785370682) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 16845635616) (lf 3227925) (lf 3227925))) (node (node (lf 963857191810515078) (lf 98967589650476) (lf 130852622024736) (lf 963857191810515078)) (node (lf 1116998273120780468) (lf 1144039658134208552) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15369789635) (lf 9150593979034708475980) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 16845094974) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516209168) (lf 112163608428616) (lf 107764488110136) (lf 10625756967207516209168)) (node (lf 125908377247941) (lf 819754095744565300) (lf 125908377247941) (lf 125908377247941)) (node (lf 1067481769849749676) (lf 9150639026026098540640) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3424633) (lf 74771488604168) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 9329049640) (lf 107761535320076) (lf 319495)) (node (lf 8633913991695749628042) (lf 810733702350274588) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134467) (lf 9150611981338590085174) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 16845537300) (lf 2056429) (lf 2056429))) (node (node (lf 2214731785) (lf 1144034161448697946) (lf 972859988789985302) (lf 2214731785)) (node (lf 12550824099) (lf 1116992771199516712) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570696) (lf 954868681635692608) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3211553) (lf 2007076) (lf 3211553) (lf 3211553))) (node (node (lf 120409073885339) (lf 112162266251316) (lf 101159230963748) (lf 120409073885339)) (node (lf 69823350956091) (lf 8412535047308448284716) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789637) (lf 1053958868554301524) (lf 15369789637) (lf 15369789637)) (node (lf 3539277) (lf 16846094424) (lf 3539277) (lf 3539277))) (node (node (lf 2885984291) (lf 13691125836) (lf 6308806718) (lf 2885984291)) (node (lf 1646665) (lf 9150503893848021368884) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 1144050653250650224) (lf 140203773452495) (lf 140203773452495)) (node (lf 11543085067) (lf 93467615510536) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 106507) (lf 864791188308672523) (lf 720657306655916052) (lf 106507)) (node (lf 129753983303820) (lf 8486421093999130017820) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510599237829) (lf 8633941019886220738618) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040497) (lf 134700241305622) (lf 1040497) (lf 1040497))) (node (node (lf 14161191059) (lf 1144042957541720170) (lf 82469680824342) (lf 14161191059)) (node (lf 34638441930791) (lf 1116998268757737512) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832853197) (lf 9150620994035402981440) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 16845684774) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397525) (lf 117659958689846) (lf 101166210285606) (lf 88521223397525)) (node (lf 12953518256) (lf 918828889500385324) (lf 12953518256) (lf 12953518256)) (node (lf 16711999689) (lf 9150593984532266614870) (lf 16711999689) (lf 16711999689)) (node (lf 3293535) (lf 6124985639985762959368) (lf 3293535) (lf 3293535))) (node (node (lf 88255274414894044026257412) (lf 128657222615126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99739700883462732043010058) (lf 1053941276368257076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 137997836599304) (lf 2056437) (lf 2056437)) (node (lf 14228185172) (lf 8781532959386884407304) (lf 14228185172) (lf 14228185172)))))) (node (node (node (node (node (lf 155653) (lf 14362435670) (lf 118756383326216) (lf 155653)) (node (lf 88859811084653856798556166) (lf 125358956118106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509461699) (lf 7084387493895012302902) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023651) (lf 16442785800) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 102262098051083) (lf 87970862596116) (lf 1269899)) (node (lf 4228259887) (lf 954848890426392604) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 9371846811632964010042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991297) (lf 1103512760656707606) (lf 991297) (lf 991297))) (node (node (lf 14161240211) (lf 94568469331996) (lf 118757322850326) (lf 14161240211)) (node (lf 93696104703966975552176150) (lf 109958679560232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804045) (lf 1144019866925006912) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 1130504672948715562) (lf 3522861) (lf 3522861))) (node (node (lf 88521223348365) (lf 128655075131446) (lf 7969876236634862157862) (lf 88521223348365)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 136354878750920) (lf 9150621006130030886998) (lf 136354878750920) (lf 136354878750920)) (node (lf 3391845) (lf 81372987424776) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 16644104312) (lf 6789095450437302304780) (lf 1597575)) (node (lf 31339370061861) (lf 128658296356966) (lf 31339370061861) (lf 31339370061861)) (node (lf 990904631520952460) (lf 8412580088802280210486) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147495) (lf 137998105034764) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552966797) (lf 1053954470104891403) (lf 7969741118750436147220) (lf 112711552966797)) (node (lf 62125695672361) (lf 9371981903129110954012) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108004270019068054) (lf 8634058113476532584506) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178765) (lf 137999446999072) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957683957892) (lf 13422362664) (lf 84668704079898) (lf 7822230220957683957892)) (node (lf 35737953542185) (lf 117655261069352) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101296856) (lf 1053952271484534856) (lf 15101296856) (lf 15101296856)) (node (lf 3359035) (lf 138001057824824) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 112163071557696) (lf 828759092620623920) (lf 6375596055)) (node (lf 117111478853827) (lf 1053936878321745964) (lf 117111478853827) (lf 117111478853827)) (node (lf 9224444023324234498250) (lf 9371999951612480929882) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3285391) (lf 6125012661583527231496) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 102263909990440) (lf 882782497342259212) (lf 4630814725)) (node (lf 129204361732267) (lf 1144000075715117084) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 963870383332311094) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 1103475377126588436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302663) (lf 1053959969877868630) (lf 972858889681436692) (lf 1302663)) (node (lf 3691421747) (lf 819754091852234792) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043093) (lf 9372062984415078187066) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293463) (lf 137999849668644) (lf 3293463) (lf 3293463))) (node (node (lf 50029725442067) (lf 117659287601196) (lf 91264163037220) (lf 50029725442067)) (node (lf 1531963) (lf 136347495825448) (lf 1531963) (lf 1531963)) (node (lf 15772442819) (lf 1144026463994773580) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 1130534361507938372) (lf 3260743) (lf 3260743))) (node (node (lf 123705863938193) (lf 125357748158536) (lf 118759604551736) (lf 123705863938193)) (node (lf 7822338331541218279556) (lf 7822284277342989189172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574823) (lf 9150621013826612281444) (lf 69826572574823) (lf 69826572574823)) (node (lf 3187075) (lf 1071931485487136776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 1026915279751708683) (lf 675621310382129172) (lf 1122313)) (node (lf 26941055082509) (lf 8412535038512355262492) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1053942375879884854) (lf 1744981) (lf 1744981)) (node (lf 137455329968348) (lf 1130534358286712852) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 11879456909) (lf 125351842578443) (lf 747680007824130070) (lf 11879456909)) (node (lf 1387139475112869924) (lf 963872580610506792) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224209946) (lf 8634058116775067467840) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162407) (lf 1130496976098770982) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539944263818) (lf 125356405981236) (lf 573476) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 8412553061706957799468) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012121219142) (lf 9372062998708729348180) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 5460866824533992112136) (lf 3490133) (lf 3490133))) (node (node (lf 12013887651) (lf 123159530176596) (lf 13154107460) (lf 12013887651)) (node (lf 1477229061188665412) (lf 9150548929844295155764) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1144045712428351662) (lf 1130485978969063432) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 12214919222) (lf 828737102388068360) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 286731) (lf 15033171979) (lf 8781623031379431981064) (lf 286731)) (node (lf 127005875298467) (lf 139652607492186) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 7896044233139708969014) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056403) (lf 137997836861448) (lf 2056403) (lf 2056403))) (node (node (lf 42333143965709) (lf 1116998269764829248) (lf 792714901499183124) (lf 42333143965709)) (node (lf 7449468971) (lf 963856089681149980) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 918836586081779770) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1130494776270176282) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931262867980292) (lf 109961632350236) (lf 720660606935629850) (lf 10182836931262867980292)) (node (lf 828762948696850582) (lf 112157702848552) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332690034775) (lf 9371864833728054919240) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 1130514568553513002) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489084564) (lf 109963645616186) (lf 118758396592166) (lf 990879889489084564)) (node (lf 14161584323) (lf 9150548925446248644652) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 1144031961552912470) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 675614713312362504) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 17046757502) (lf 84671790792716) (lf 1335443)) (node (lf 10920724719606218145828) (lf 15704391786) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1062970472097415308) (lf 9371810780636921724982) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986798679) (lf 16442818572) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980976582794) (lf 1117004867103031372) (lf 96766955749396) (lf 7527046286980976582794)) (node (lf 91880723694654925561987088) (lf 1144000075715706908) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 9150593969139103825978) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293453) (lf 134700912328736) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856606773254) (lf 15033172008) (lf 972865486348124192) (lf 10256632915856606773254)) (node (lf 94300641436780481776877608) (lf 1117012562409111592) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 123709823844512) (lf 1144024264971518024) (lf 123709823844512) (lf 123709823844512)) (node (lf 3506491) (lf 1130522266074546232) (lf 3506491) (lf 3506491))) (node (node (lf 10671579287) (lf 123158187999296) (lf 96763332050992) (lf 10671579287)) (node (lf 125908377182403) (lf 1144008871808729132) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224444022773874507946) (lf 1026943867859796064) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3424627) (lf 720650711867850760) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 119856096297000) (lf 91268860657676) (lf 10000375941)) (node (lf 102816082649251) (lf 8412490002516081475612) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107586627) (lf 981884781841825846) (lf 6107586627) (lf 6107586627)) (node (lf 16712130745) (lf 1130504671472320532) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695903) (lf 1053962166686400523) (lf 6272586621870053474326) (lf 1695903)) (node (lf 12282405043) (lf 837769590141796392) (lf 12282405043) (lf 12282405043)) (node (lf 123709622493385) (lf 900825486107148352) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293467) (lf 134702522892324) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 128654404042796) (lf 1071947978161569828) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 6862999537914772619308) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 55531981545509) (lf 9150566961834990714964) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457353) (lf 16845094982) (lf 3457353) (lf 3457353))) (node (node (lf 1008894837821505680) (lf 136352864600136) (lf 1071957873766678584) (lf 1008894837821505680)) (node (lf 8412670172896167501956) (lf 864790092018352180) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076833871) (lf 9150639029324633423974) (lf 61030076833871) (lf 61030076833871)) (node (lf 117656804573195) (lf 747672309632122888) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 79791760605864921497911300) (lf 1116987273641295883) (lf 6125012668180596998164) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 9371765730346996776988) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 1144014369366868022) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523604031) (lf 137998775910422) (lf 8523604031) (lf 8523604031))) (node (node (lf 1204243) (lf 126451354222603) (lf 7231952421693516349462) (lf 1204243)) (node (lf 1387139475112755220) (lf 102262098051112) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1126020867820241098) (lf 1008911877164236864) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3309863) (lf 137999849865254) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 136351522422836) (lf 770084) (lf 18143888236565)) (node (lf 1581121) (lf 8043645201829859950636) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 8634058128869695373398) (lf 15504007335) (lf 15504007335)) (node (lf 3359067) (lf 6272523563778688778248) (lf 3359067) (lf 3359067))) (node (node (lf 29140078370853) (lf 14227996756) (lf 15972810822) (lf 29140078370853)) (node (lf 13490495625) (lf 9150566944242804670516) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 137997836386312) (lf 974931) (lf 974931)) (node (lf 12483387450) (lf 8781478916191355863048) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436144742) (lf 666609715362562060) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 15033303136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 182524098199620) (lf 8486340043499488362550) (lf 182524098199620) (lf 182524098199620)) (node (lf 1728691) (lf 1130485979237498892) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 1008916276754251848) (lf 9932406804) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 8486511165991677591580) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 8486457139288823463994) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 137999044558874) (lf 3260675) (lf 3260675))) (node (node (lf 99516339626117) (lf 128653330300956) (lf 7969714100451206758426) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 1008922871206674472) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451407) (lf 9150548940839411433544) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473717) (lf 138000520953904) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 119859250413626) (lf 6789194546121779052586) (lf 1302559)) (node (lf 1613893) (lf 8412724198492798189612) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 9150593986731289870426) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457383) (lf 6789077433839769534472) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 954848888546885643) (lf 6789122472035066576908) (lf 872488965)) (node (lf 58827026571307) (lf 17046683760) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 9150503894947532996662) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 1130534357749841932) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 1026937269984591883) (lf 7969822183543728963604) (lf 1187979)) (node (lf 106114751783085) (lf 900814488306286632) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 9371972912422530613306) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 137999447277600) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 917544) (lf 10737926176) (lf 118209782145171)) (node (lf 136902151184567) (lf 1144037459110920232) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 9150548943038434689100) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 16844898366) (lf 3277119) (lf 3277119))) (node (node (lf 10625612834976808796176) (lf 12885819456) (lf 972874282844225584) (lf 10625612834976808796176)) (node (lf 125908377215173) (lf 8043600170231632674868) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676941) (lf 9150621011627589025888) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 792708304429416456) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 128649974317067) (lf 96766418878476) (lf 1105927)) (node (lf 8633859947400709554314) (lf 7527082315773431414812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916739) (lf 9150593966940080570422) (lf 14295916739) (lf 14295916739)) (node (lf 2056427) (lf 1130511268542185492) (lf 2056427) (lf 2056427))) (node (node (lf 1140957193) (lf 1117012563684425818) (lf 792716001010810902) (lf 1140957193)) (node (lf 12550856883) (lf 1008906378532012072) (lf 12550856883) (lf 12550856883)) (node (lf 1008925627905638600) (lf 7896161332227578953792) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3490077) (lf 138001863180324) (lf 3490077) (lf 3490077))) (node (node (lf 120407194837147) (lf 100067638165556) (lf 96761721258020) (lf 120407194837147)) (node (lf 137451504222362) (lf 9371756731943835041836) (lf 137451504222362) (lf 137451504222362)) (node (lf 1603336999258325028) (lf 9150611997831264501844) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440973) (lf 138002266046538) (lf 3440973) (lf 3440973))) (node (node (lf 1008911880453062800) (lf 125358016593996) (lf 107758448312382) (lf 1008911880453062800)) (node (lf 98531217785703672605851654) (lf 900818889037381684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994799) (lf 1117021358502314090) (lf 131407411994799) (lf 131407411994799)) (node (lf 327691) (lf 8781397851398063046664) (lf 327691) (lf 327691)))) (node (node (node (lf 109960357789828) (lf 98963563118603) (lf 693635711173345300) (lf 109960357789828)) (node (lf 96768634470540) (lf 9371810766343270563868) (lf 96768634470540) (lf 96768634470540)) (node (lf 119311307530437) (lf 8043645209526441345082) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114808566) (lf 134700241240086) (lf 17114808566) (lf 17114808566))) (node (node (lf 10134659219) (lf 128652189499498) (lf 8781478923887937257494) (lf 10134659219)) (node (lf 134152566751380) (lf 1026926274868150312) (lf 134152566751380) (lf 134152566751380)) (node (lf 1126020317460381850) (lf 9371972915721065496640) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195179) (lf 137999849930790) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635348) (lf 109963377180726) (lf 792724798580326438) (lf 1279039888305635348)) (node (lf 35737953509409) (lf 9371810775139363586092) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365720846502) (lf 8412724221582542372950) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490139) (lf 5682263782215928414216) (lf 3490139) (lf 3490139))) (node (node (lf 55528357404677) (lf 123159664394326) (lf 14496284760) (lf 55528357404677)) (node (lf 58829040083011) (lf 9371954894725486215220) (lf 58829040083011) (lf 58829040083011)) (node (lf 679987) (lf 1103478674856214536) (lf 679987) (lf 679987)) (node (lf 13422878792) (lf 7453367386077380771848) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 1335429) (lf 1106032) (lf 82472767504396) (lf 1335429)) (node (lf 22542605918217) (lf 128658162139236) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 7379562420672666271798) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 1130494775330652172) (lf 2007253) (lf 2007253))) (node (node (lf 112710479126669) (lf 981896874993221643) (lf 6494001592850987663380) (lf 112710479126669)) (node (lf 16040452267) (lf 8486529180390187106332) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415255) (lf 8634040099078023069754) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 16845586458) (lf 3211529) (lf 3211529))) (node (node (lf 810733704834072708) (lf 11543085096) (lf 747682206847385626) (lf 810733704834072708)) (node (lf 66524279136309) (lf 1117009263874179112) (lf 66524279136309) (lf 66524279136309)) (node (lf 105785658223678075989245982) (lf 1008916275210747976) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408183) (lf 16845766704) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 12483166266) (lf 1071950177185021994) (lf 2080595991)) (node (lf 55531042054213) (lf 8634103141776224976940) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307900137643) (lf 9150621008329054142554) (lf 130307900137643) (lf 130307900137643)) (node (lf 3441003) (lf 675614717204676616) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 1116978477548142603) (lf 87970325725196) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 1008892084880736284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 9371900852629469298742) (lf 16040714443) (lf 16040714443)) (node (lf 17114783959) (lf 1130491477332590612) (lf 17114783959) (lf 17114783959))) (node (node (lf 1695889) (lf 1117009263874179083) (lf 81370169262100) (lf 1695889)) (node (lf 97318457409680) (lf 1053936877918584872) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865737) (lf 1053944574903140410) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 137999447474208) (lf 3277077) (lf 3277077))) (node (node (lf 963870385950048390) (lf 100067101294636) (lf 765703198936973348) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 126451354222632) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15369789603) (lf 1035940071998275660) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 138004682096702) (lf 3178821) (lf 3178821))) (node (node (lf 106113677910173) (lf 116561655005256) (lf 12348604472) (lf 106113677910173)) (node (lf 117111747289221) (lf 9150404814656219037748) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 9371999954911015813216) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 909801896485879816) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 139647305891880) (lf 9395814412) (lf 581639)) (node (lf 1417261) (lf 9371756723147742019612) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 9371972910223507357750) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 1103500665894404116) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 1053965465221333003) (lf 82469680611350) (lf 3288473609)) (node (lf 12550824083) (lf 1144014369366392872) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454554312) (lf 9150539929242110165056) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244321) (lf 2056228) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 116560312827956) (lf 12348489764) (lf 120409073901723)) (node (lf 35738356211759) (lf 819749697698054188) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676933) (lf 9150639019429028773972) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 2056286) (lf 3375445) (lf 3375445))) (node (node (lf 2886000675) (lf 136353133035596) (lf 14496235582) (lf 2886000675)) (node (lf 48933166964805) (lf 954862084565925940) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144045712696983758) (lf 1130480481410842632) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 11543863340) (lf 6789194527430081380360) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 221195) (lf 100064618741814) (lf 6125039689778361270292) (lf 221195)) (node (lf 129754184654988) (lf 9150503880653881835548) (lf 129754184654988) (lf 129754184654988)) (node (lf 121510599237781) (lf 864793390553235514) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040481) (lf 137998776188950) (lf 1040481) (lf 1040481))) (node (node (lf 10403111059) (lf 136347495825419) (lf 107762206408726) (lf 10403111059)) (node (lf 34638441930775) (lf 1144019866924613672) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853149) (lf 1053947873438023744) (lf 14832853149) (lf 14832853149)) (node (lf 3375405) (lf 134701315244070) (lf 3375405) (lf 3375405))) (node (node (lf 88521223397517) (lf 119858981978166) (lf 7969822193439333613606) (lf 88521223397517)) (node (lf 12953518240) (lf 9150503889449974857772) (lf 12953518240) (lf 12953518240)) (node (lf 16711983305) (lf 9371954913417183887446) (lf 16711983305) (lf 16711983305)) (node (lf 3318163) (lf 6272559592575707807752) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 14362214486) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9150639001836842729524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 1130511267736879112) (lf 2007267) (lf 2007267)) (node (lf 14227767307) (lf 9127378952) (lf 14227767307) (lf 14227767307)))))) (node (node (node (node (node (lf 286725) (lf 14630469643) (lf 9127575560) (lf 286725)) (node (lf 88859811120682653817520134) (lf 128657491050586) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 7379535399074901999670) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 16845438984) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1116994970222805003) (lf 7969714097152671875092) (lf 1400971)) (node (lf 7449485359) (lf 9150539909450900865052) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 8043699252721969889338) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 925793) (lf 1130534358420930582) (lf 925793) (lf 925793))) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 720660605190799386) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1144024264971190312) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 9372062987713613070400) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 138000118300714) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682645) (lf 12214730806) (lf 11140644902) (lf 121506840682645)) (node (lf 4765294659) (lf 8043744281021662281772) (lf 4765294659) (lf 4765294659)) (node (lf 16644882632) (lf 9371981935014948159574) (lf 16644882632) (lf 16644882632)) (node (lf 3424613) (lf 7969660047360073564168) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 16643981323) (lf 693631312589963276) (lf 1204363)) (node (lf 26940786647049) (lf 15435956326) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062962225558880396) (lf 8633941017687197483062) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147479) (lf 1130511268005314572) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 112157702848523) (lf 747678908312502292) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 1053928082228723740) (lf 62126769446957) (lf 62126769446957)) (node (lf 135254427492502) (lf 981886980865081402) (lf 135254427492502) (lf 135254427492502)) (node (lf 3195149) (lf 1130494776672829472) (lf 3195149) (lf 3195149))) (node (node (lf 954862087519248516) (lf 13690830888) (lf 10335338522) (lf 954862087519248516)) (node (lf 66524816023605) (lf 1117010363385823272) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709823844512) (lf 9150639012831959007304) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391803) (lf 1130514569493037112) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 116561118134336) (lf 96761721372720) (lf 6375858207)) (node (lf 125907571876035) (lf 9150638997438796218412) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444023324234498218) (lf 1117012562409291866) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3482023) (lf 693629113566707720) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 112155286634507) (lf 76970511859724) (lf 9463472261)) (node (lf 102815948431523) (lf 6641602571436743295004) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 9150548930943806783542) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 1130496974890811412) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 117656804786262) (lf 5903651740395191353366) (lf 1433735)) (node (lf 3959857203) (lf 864790088797028392) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509769) (lf 7896107289032050409536) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326231) (lf 138000118136868) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 123156845821996) (lf 909818389160312868) (lf 50031738724379)) (node (lf 34638576050203) (lf 139646433361960) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 963886876006727764) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 138002265882694) (lf 3293511) (lf 3293511))) (node (node (lf 123708011454621) (lf 126457259802696) (lf 12348801080) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 8043645206227906461748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856897103) (lf 1117018059967430756) (lf 62129856897103) (lf 62129856897103)) (node (lf 3219847) (lf 6272640657369000624136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926016521) (lf 1053936877918584843) (lf 82473304375316) (lf 40134926016521)) (node (lf 1351106279510458404) (lf 8486322014807327686684) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933972369477) (lf 9150639002936354357302) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089087) (lf 1130488178931875862) (lf 2089087) (lf 2089087))) (node (node (lf 10805715081) (lf 125353654616164) (lf 6789194535126662774806) (lf 10805715081)) (node (lf 1387139475112869908) (lf 981886979388424232) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558295504352788506) (lf 981890279399964736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 1103478676869480486) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 126455917625396) (lf 118753161953316) (lf 8043618171440365453450)) (node (lf 96114251527134608856825886) (lf 9371783753541599313964) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13208400242012121219110) (lf 8265123247394833252438) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 5682227753418909384712) (lf 3539285) (lf 3539285))) (node (node (lf 15235113123) (lf 125358553464916) (lf 972885277960503364) (lf 15235113123)) (node (lf 1477229061188648968) (lf 9371909858729212428340) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 9372022478413690945710) (lf 1130488177992351752) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 12214255627) (lf 828737102924939272) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 548875) (lf 15033524320) (lf 666609713080860684) (lf 548875)) (node (lf 819750800901554310) (lf 125359358771296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 8043618185729653817398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056371) (lf 1103512759717183496) (lf 2056371) (lf 2056371))) (node (node (lf 42333143932933) (lf 1144019866924613643) (lf 81368021499924) (lf 42333143932933)) (node (lf 4228243495) (lf 9150548916650155622428) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 9150503897146556252218) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 1130496975293464602) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626131) (lf 117658213859356) (lf 7231844337501482516506) (lf 99516339626131)) (node (lf 1107986675685277862) (lf 1117004865827602472) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69825498701915) (lf 954873079682203720) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 16845717546) (lf 3375413) (lf 3375413))) (node (node (lf 990879889489084556) (lf 112162668904506) (lf 11140841510) (lf 990879889489084556)) (node (lf 15235326147) (lf 8265123224305089069100) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 9372062999808240975958) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359079) (lf 6124994647185017716744) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 17046683659) (lf 7969687071156861091852) (lf 1597587)) (node (lf 10920724715757726105608) (lf 136355146301546) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695823) (lf 900819988549009462) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 16845471756) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980775231620) (lf 1144026463994478603) (lf 7969786154746709934100) (lf 7527046286980775231620)) (node (lf 91882494582086001678942224) (lf 819749693805658152) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603593) (lf 8486529196882861523002) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 137999447212064) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044682629126) (lf 15301640232) (lf 7231952427191074488352) (lf 10256777031044682629126)) (node (lf 11511308769138242388008) (lf 1026943867054456872) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1859683) (lf 9372062992111659581512) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 138001058086968) (lf 3522875) (lf 3522875))) (node (node (lf 87971601793174) (lf 125357211287616) (lf 118759067680816) (lf 87971601793174)) (node (lf 117111747322053) (lf 9372062976718496792620) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726117) (lf 9150612004428334268512) (lf 15906726117) (lf 15906726117)) (node (lf 3473779) (lf 87970057289736) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221601413) (lf 125351036780555) (lf 6789167508031340363788) (lf 13221601413)) (node (lf 129205167055019) (lf 8633850931400998748188) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107586579) (lf 9150566945342316298294) (lf 6107586579) (lf 6107586579)) (node (lf 16711884985) (lf 134700107022356) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695919) (lf 119854284357643) (lf 693636810148102166) (lf 1695919)) (node (lf 12550840499) (lf 864791188308672552) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930389) (lf 9371846814931498893376) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326235) (lf 138001057775652) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 11543642156) (lf 11408850980) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 7084360466799689891884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542276) (lf 1008922872280514644) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195211) (lf 138004682096710) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453079196) (lf 139651399532616) (lf 107756837699646) (lf 1008911880453079196)) (node (lf 56630151028807) (lf 9150449850652492824628) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324303) (lf 1117019159479058534) (lf 69826438324303) (lf 69826438324303)) (node (lf 10469212171) (lf 7453232278088559411208) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 79174032212100) (lf 1116987274916986924) (lf 6789095454835348815892) (lf 79174032212100)) (node (lf 130304007577771) (lf 8043618171436002656284) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544182333624451366932) (lf 9372062982216054931510) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826438225983) (lf 1130494776001740822) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 1117019159478976523) (lf 828744799506333718) (lf 1543675923)) (node (lf 101716973740181) (lf 900825483422728232) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126020867820241050) (lf 9150593972437638709312) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3408169) (lf 1103489671985922086) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236557) (lf 139650057355316) (lf 15972810788) (lf 18143888236557)) (node (lf 35738356228145) (lf 8412580083304722071596) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577847527) (lf 981902374027870294) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 6493884492663606050824) (lf 3391835) (lf 3391835))) (node (node (lf 55528357437477) (lf 136353669906516) (lf 130849266450502) (lf 55528357437477)) (node (lf 14564270217) (lf 9371927873127721943092) (lf 14564270217) (lf 14564270217)) (node (lf 974899) (lf 1103473177297993736) (lf 974899) (lf 974899)) (node (lf 12886007872) (lf 882780298319216648) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 1106053) (lf 15704580202) (lf 81373255860236) (lf 1106053)) (node (lf 8486322024707295297670) (lf 136354475212896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182524098199564) (lf 8633913996089433210934) (lf 182524098199564) (lf 182524098199564)) (node (lf 9224480056518695862450) (lf 1130488178260787212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 1053952271081603083) (lf 972858889278357524) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 1008892085954936860) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 8634031091878768312378) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 1130511268944838682) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 10469900316) (lf 972862187813240858) (lf 117108525670533)) (node (lf 1515577) (lf 1026937269984591912) (lf 1515577) (lf 1515577)) (node (lf 105784551419033653416149022) (lf 9371909869724328706120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506485) (lf 138000521019440) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 123157785346106) (lf 7969786166841337839658) (lf 2214846491)) (node (lf 55531042021443) (lf 1008900882047959084) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407546245347) (lf 9371972930014716657754) (lf 131407546245347) (lf 131407546245347)) (node (lf 3539303) (lf 675614715594063880) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1409359877) (lf 981870490002604060) (lf 720652910354235404) (lf 1409359877)) (node (lf 58827831877675) (lf 139654620758136) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 8265096208204882935862) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 1130485979774369812) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187975) (lf 1053958868151468043) (lf 107762072190996) (lf 1187975)) (node (lf 106114751766673) (lf 918828887084204072) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 8634112156672061128762) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 1130514567882424352) (lf 3293455) (lf 3293455))) (node (node (lf 118209782210711) (lf 16643981352) (lf 10737991712) (lf 118209782210711)) (node (lf 136902151184565) (lf 125351842578472) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504023779) (lf 9150566957436944203852) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 138002265882686) (lf 3309887) (lf 3309887))) (node (node (lf 10625756950164884652048) (lf 136352327729216) (lf 972878680487870520) (lf 10625756950164884652048)) (node (lf 117111478853765) (lf 8264961099116549947444) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676909) (lf 9371981940512506298464) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 828737101985251336) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 128652189450280) (lf 7969786150348663422988) (lf 73735)) (node (lf 8633913991695816810634) (lf 8412526031313100505116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916691) (lf 9371954895824997842998) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 137998641971220) (lf 2056411) (lf 2056411))) (node (node (lf 2214731789) (lf 1144034160575987719) (lf 828744798566645782) (lf 2214731789)) (node (lf 12282388643) (lf 1026920777309929512) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570708) (lf 8043735284817523802176) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522845) (lf 16844898340) (lf 3522845) (lf 3522845))) (node (node (lf 102814874558611) (lf 105565196386356) (lf 11811553316) (lf 102814874558611)) (node (lf 1126002723126591642) (lf 8043600165833586163756) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 195719848296484) (lf 1035944470044786772) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457357) (lf 1130534361910591562) (lf 3457357) (lf 3457357))) (node (node (lf 1335331) (lf 126457528238156) (lf 573502) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 9371846808334429126708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203773485263) (lf 1144042956669190250) (lf 140203773485263) (lf 140203773485263)) (node (lf 1138728) (lf 6494019600652427411464) (lf 1138728) (lf 1138728)))) (node (node (node (lf 109960827576454) (lf 1116991671687872519) (lf 84672327663636) (lf 109960827576454)) (node (lf 129754184655018) (lf 7527172387765978988572) (lf 129754184655018) (lf 129754184655018)) (node (lf 119311307530389) (lf 8265006138411358617658) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114808558) (lf 137998776123414) (lf 17114808558) (lf 17114808558))) (node (node (lf 10403094675) (lf 1117021358502264843) (lf 82468070211606) (lf 10403094675)) (node (lf 134152768102548) (lf 1053947873035026472) (lf 134152768102548) (lf 134152768102548)) (node (lf 15101305051) (lf 8634112159970596012096) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 1130514568285077542) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305635340) (lf 112162400469046) (lf 7969786164642314584102) (lf 1279039888305635340)) (node (lf 4362477601) (lf 8043681230626878980140) (lf 4362477601) (lf 4362477601)) (node (lf 16711999717) (lf 8634085150467459645526) (lf 16711999717) (lf 16711999717)) (node (lf 3539291) (lf 5903624711100845686792) (lf 3539291) (lf 3539291))) (node (node (lf 88253503491431971867082756) (lf 125358687682646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979623499) (lf 9150611980239078457396) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 1130500272620437512) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 13690830859) (lf 107761266884616) (lf 13690830859) (lf 13690830859))))) (node (node (node (node (lf 1597573) (lf 917515) (lf 693631310845132812) (lf 1597573)) (node (lf 31339370061863) (lf 15301738596) (lf 31339370061863) (lf 31339370061863)) (node (lf 121509793800333) (lf 7822284278442500816950) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007221) (lf 1103475376589717516) (lf 2007221) (lf 2007221))) (node (node (lf 95118293049477) (lf 981896878281670732) (lf 747678906165018644) (lf 95118293049477)) (node (lf 16040452263) (lf 8634112140179386712092) (lf 16040452263) (lf 16040452263)) (node (lf 135254427492562) (lf 963872582355566650) (lf 135254427492562) (lf 135254427492562)) (node (lf 3227913) (lf 137999044821018) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 12080021544) (lf 6789167515727921758234) (lf 954848892909928580)) (node (lf 35737953558569) (lf 1144030862041055272) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 1026930673720262728) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 138000521216048) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 136351925076026) (lf 107763548586026) (lf 4228112411)) (node (lf 55531042086981) (lf 1026915280557473836) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411962027) (lf 9371981937213971415130) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457387) (lf 8781325793804024987656) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 7969714092754625363980) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 1026906483658653724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15973605578) (lf 8043744286519220420662) (lf 15973605578) (lf 15973605578)) (node (lf 17114783927) (lf 134700106809364) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302667) (lf 981902375571374166) (lf 111060607123476) (lf 1302667)) (node (lf 105564995960976) (lf 94565516541992) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769417) (lf 9371999934020294885434) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 1103512761327796256) (lf 3162391) (lf 3162391))) (node (node (lf 963870386419851398) (lf 105564659515436) (lf 792724797103849508) (lf 963870386419851398)) (node (lf 136351858475188) (lf 1144040757645852712) (lf 136351858475188) (lf 136351858475188)) (node (lf 15772475619) (lf 9150621000632472748108) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 16443277380) (lf 3162439) (lf 3162439))) (node (node (lf 123705863954589) (lf 117661166649416) (lf 972878680487936056) (lf 123705863954589)) (node (lf 125907840311429) (lf 837768494254080052) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929895) (lf 1117015860944175200) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 9127100424) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 118756651761676) (lf 1122439)) (node (lf 26941055131685) (lf 6863008536317934354460) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1035927977370370102) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 134700107284500) (lf 2007277) (lf 2007277))) (node (node (lf 3288604689) (lf 123152819290123) (lf 6494001593950499291158) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 864793387331960872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232909840411) (lf 9371900858127027437632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 134704670638116) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 117659824472116) (lf 118753161887780) (lf 120409073868947)) (node (lf 69823350956087) (lf 9150404810258172526636) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820260036) (lf 9371999948313946046548) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391829) (lf 16443621486) (lf 3391829) (lf 3391829))) (node (node (lf 11476983971) (lf 139651667968076) (lf 118753564753982) (lf 11476983971)) (node (lf 40136939708425) (lf 8043744285419708792884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983726) (lf 1103463281693196296) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 12080701492) (lf 792708305905909768) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 352267) (lf 100064887177270) (lf 720657308400746516) (lf 352267)) (node (lf 1433647) (lf 7896161312436369653788) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 9150449853951027707962) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040449) (lf 1130514567211335702) (lf 1040449) (lf 1040449))) (node (node (lf 12013723795) (lf 139647037456496) (lf 7969876227838769135638) (lf 12013723795)) (node (lf 31339772698647) (lf 918844280247222312) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305045) (lf 9150639008433912496192) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 137999850127398) (lf 3440941) (lf 3440941))) (node (node (lf 86322065875085) (lf 123157516910646) (lf 972868784883220518) (lf 86322065875085)) (node (lf 12953452704) (lf 8265096202707324796972) (lf 12953452704) (lf 12953452704)) (node (lf 136354878750920) (lf 9150611998930776129622) (lf 136354878750920) (lf 136354878750920)) (node (lf 3342687) (lf 6493920521460625080328) (lf 3342687) (lf 3342687))) (node (node (lf 30239321546787) (lf 136353804124246) (lf 30239321546787) (lf 30239321546787)) (node (lf 129206509478091) (lf 1116991671688364084) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007251) (lf 134699301781512) (lf 2007251) (lf 2007251)) (node (lf 14228217940) (lf 972852292208869384) (lf 14228217940) (lf 14228217940)))))) (node (node (node (node (node (lf 548869) (lf 14630871130) (lf 130851011411976) (lf 548869)) (node (lf 88859811120685952419553286) (lf 14630649946) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634004080183119200394) (lf 7527109351664846848054) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023603) (lf 1103500665089097736) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 1026926274868150283) (lf 747678904554389524) (lf 1663115)) (node (lf 3154468903) (lf 8043744272225569259548) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 8486421110491804434490) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 925761) (lf 1130491477735243802) (lf 925761) (lf 925761))) (node (node (lf 1220629) (lf 100066027552796) (lf 6125039693076896153626) (lf 1220629)) (node (lf 101717107957911) (lf 954875276826345512) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832738461) (lf 8043699260418551283784) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 1130511270018580522) (lf 3211569) (lf 3211569))) (node (node (lf 121506572181645) (lf 136351656640566) (lf 972868784883286054) (lf 121506572181645)) (node (lf 5033746499) (lf 8265105209906579554348) (lf 5033746499) (lf 5033746499)) (node (lf 16644866248) (lf 1053959968065929302) (lf 16644866248) (lf 16644866248)) (node (lf 3457381) (lf 666607517949919240) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 16644137080) (lf 7231817308207136849932) (lf 1335435)) (node (lf 31338833158153) (lf 136354877866086) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472097464460) (lf 864791191529979958) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121147447) (lf 137998105100300) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 112159515082828) (lf 7453250299084138692628) (lf 7526974222789667537028)) (node (lf 62126769446953) (lf 9371999917527620468764) (lf 62126769446953) (lf 62126769446953)) (node (lf 135254360342678) (lf 9371927876426256826426) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244301) (lf 1130496975696117792) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 14227767336) (lf 130852219371546) (lf 1237015)) (node (lf 66524279119913) (lf 1144031961552699432) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101296800) (lf 9371999941716876279880) (lf 15101296800) (lf 15101296800)) (node (lf 3440955) (lf 16443179064) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 117660629778496) (lf 107763951239216) (lf 10805829787)) (node (lf 117111747289283) (lf 9371999926323713490988) (lf 117111747289283) (lf 117111747289283)) (node (lf 9224444023324234301610) (lf 1144034160576168026) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359091) (lf 84671522357256) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000343173) (lf 112159514787880) (lf 9395535884) (lf 10000343173)) (node (lf 129204227498147) (lf 6862963500321660567580) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151171) (lf 9371909859828724056118) (lf 5839151171) (lf 5839151171)) (node (lf 8120901689) (lf 1130500273425743892) (lf 8120901689) (lf 8120901689))) (node (node (lf 1695879) (lf 1117010364392734806) (lf 693636808403271702) (lf 1695879)) (node (lf 3959873587) (lf 98963563118632) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930391) (lf 8043681241621995257920) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195163) (lf 134701985955876) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 125355869110316) (lf 11140382756) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 1144050653250650152) (lf 32439015923739) (lf 32439015923739)) (node (lf 8634112179769926238370) (lf 9150548947436481200212) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342663) (lf 2007110) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454609) (lf 128656283091016) (lf 130854232637496) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 8412580087702768582708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574799) (lf 1144039658134306916) (lf 69826572574799) (lf 69826572574799)) (node (lf 3416479) (lf 6494001586253917896712) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740061023700435124228) (lf 94565516541963) (lf 675621314274443284) (lf 9740061023700435124228)) (node (lf 1351106279510458380) (lf 819740901605031964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 46734814781461) (lf 9371999931821271629878) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735135) (lf 1103469879702585366) (lf 8523735135) (lf 8523735135))) (node (node (lf 11879456905) (lf 1117018059967332363) (lf 792716002487304214) (lf 11879456905)) (node (lf 11363446580124630417428) (lf 1026922976333217832) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510733373595) (lf 9150566950839874437184) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227943) (lf 1130500274633703462) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539877081226) (lf 128654940913716) (lf 6308806692) (lf 8043618172539877081226)) (node (lf 96114251527134608588390430) (lf 7379562415175108132908) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13208400238163494748198) (lf 8412697199984778100822) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424599) (lf 5903588682303826657288) (lf 3424599) (lf 3424599))) (node (node (lf 1017911383730471075) (lf 126458065109076) (lf 14496235590) (lf 1017911383730471075)) (node (lf 14564270277) (lf 8265123228703135580212) (lf 14564270277) (lf 14564270277)) (node (lf 7584210993) (lf 1130491476527284232) (lf 7584210993) (lf 7584210993)) (node (lf 12214951990) (lf 101164197019656) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 286739) (lf 15301927012) (lf 6124985642184786214924) (lf 286739)) (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 8264979114614571089974) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 1130534357481406472) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 918844280247222283) (lf 81368558370836) (lf 42334217805837)) (node (lf 7449468967) (lf 8265123215508996046876) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 7896161328929044070458) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 1130500273828397082) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 125354795368476) (lf 720660607472500762) (lf 117108525670547)) (node (lf 1107986675685277846) (lf 963886874261880872) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 69825498701911) (lf 9371900862525073948744) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 138000118562858) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 116560715481146) (lf 130853024677926) (lf 990878240020267148)) (node (lf 14161633475) (lf 981879284283686956) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 8412724223781565628506) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408231) (lf 6272568599774962565128) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 85771235426332) (lf 720652908609404940) (lf 1597603)) (node (lf 10920724719606218129416) (lf 139653681234026) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5302214727) (lf 9371846809433940754486) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 1103500665357533196) (lf 7986667575) (lf 7986667575))) (node (node (lf 385035) (lf 1144026464867303500) (lf 792714904586289172) (lf 385035)) (node (lf 91882494649641645491191824) (lf 837764092583575592) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 8634103149472806371386) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 1130511269347491872) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 15435874344) (lf 7453313356075991760928) (lf 10256777044239291965446)) (node (lf 106115288719541) (lf 123152819290152) (lf 106115288719541) (lf 106115288719541)) (node (lf 6913040483) (lf 954875278705459276) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 1130534360702631992) (lf 3211583) (lf 3211583))) (node (node (lf 1318945) (lf 126456722931776) (lf 11811930160) (lf 1318945)) (node (lf 125907840344261) (lf 6863008549512073887796) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726093) (lf 9371972933313251541088) (lf 15906726093) (lf 15906726093)) (node (lf 3506547) (lf 747672307484622856) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221666949) (lf 125353654517800) (lf 7453250294686092181516) (lf 13221666949)) (node (lf 129205167022243) (lf 774704905331245084) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430150867) (lf 9371927874227233570870) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521802424) (lf 137998641905684) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7600842271574581133446) (lf 119856096477274) (lf 693636812295585814) (lf 7600842271574581133446)) (node (lf 12148170915) (lf 954863182198259752) (lf 12148170915) (lf 12148170915)) (node (lf 136903762026697) (lf 918839884616663104) (lf 136903762026697) (lf 136903762026697)) (node (lf 3375389) (lf 16442179620) (lf 3375389) (lf 3375389))) (node (node (lf 87421711769747) (lf 136350985551916) (lf 972870983906312228) (lf 87421711769747)) (node (lf 137451504287914) (lf 7379508371979579588652) (lf 137451504287914) (lf 137451504287914)) (node (lf 195719848542244) (lf 9150593983432754987092) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244363) (lf 16443326538) (lf 3244363) (lf 3244363))) (node (node (lf 8265006124671624773776) (lf 116561923440716) (lf 13153894462) (lf 8265006124671624773776)) (node (lf 56630687899719) (lf 9371810779537410097204) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773485287) (lf 1144040757645934694) (lf 140203773485287) (lf 140203773485287)) (node (lf 10470121500) (lf 91268592222216) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 900799099506311300) (lf 1144008871808172043) (lf 693635710636474388) (lf 900799099506311300)) (node (lf 130303739125901) (lf 837755300114546716) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531270608053633044) (lf 7379562422871689527354) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204511772910) (lf 1130496975025029142) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1812111379) (lf 1144040757645852683) (lf 101165136543766) (lf 1812111379)) (node (lf 134152768102578) (lf 954868679756480552) (lf 134152768102578) (lf 134152768102578)) (node (lf 1126020867820175514) (lf 9371954901322555981888) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3457321) (lf 1130511269750145062) (lf 3457321) (lf 3457321))) (node (node (lf 15944730714125) (lf 102266795671606) (lf 118753564753956) (lf 15944730714125)) (node (lf 35738356162593) (lf 8633941012189639344172) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911015) (lf 9150566962934502342742) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 76974940848136) (lf 3440987) (lf 3440987))) (node (node (lf 55528894308389) (lf 139652204838996) (lf 118760812511306) (lf 55528894308389)) (node (lf 118760746287240) (lf 1008905280094470196) (lf 118760746287240) (lf 118760746287240)) (node (lf 811091) (lf 1130494775062216712) (lf 811091) (lf 811091)) (node (lf 12885426187) (lf 9127313416) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 1138821) (lf 15704342539) (lf 7969660049559096819724) (lf 1138821)) (node (lf 26940786663461) (lf 139653010145376) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 837769593765707830) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2040053) (lf 1130491476795719692) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017453136398098442) (lf 1117002666804314123) (lf 81370168983572) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 9150593952646429409308) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 954865383100809274) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 137999044624410) (lf 3547567) (lf 3547567))) (node (node (lf 117110136348821) (lf 136349911810076) (lf 6272640667264605274138) (lf 117110136348821)) (node (lf 35737953558581) (lf 1053958868151468072) (lf 35737953558581) (lf 35737953558581)) (node (lf 105785658228184424664121374) (lf 981894677446475848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522869) (lf 1130514568956166192) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 126456320278586) (lf 7453313361573549899818) (lf 2214846487)) (node (lf 46734412161093) (lf 9150593961442522431532) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407546245323) (lf 8634112174264247173210) (lf 131407546245323) (lf 131407546245323)) (node (lf 3359083) (lf 7453160220494521352200) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 85769423388683) (lf 7231844329804901122060) (lf 2483101701)) (node (lf 58827831894059) (lf 774704900767809564) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 954863184077553718) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 1130488178797658132) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 116555749425163) (lf 7969876226739257507860) (lf 1302673)) (node (lf 864788446912544912) (lf 954857684640038952) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 1035930176393625658) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 16442982432) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 17046683688) (lf 118757993938976) (lf 819742003734659206)) (node (lf 105565532897460) (lf 1117018059967332392) (lf 105565532897460) (lf 105565532897460)) (node (lf 15772459235) (lf 1008918474234003532) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 2056254) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 139650862661696) (lf 101161378496568) (lf 10625756967207516225552)) (node (lf 125907571875973) (lf 8412535051706494795828) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906480301) (lf 1053965465624068192) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 882780298319003656) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 9060614184) (lf 101164465455116) (lf 188423)) (node (lf 8633913990596238000266) (lf 8486313007608072929308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698602707) (lf 1026920778115612726) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 1130514567077117972) (lf 2056379) (lf 2056379))) (node (node (lf 3288473613) (lf 1144034161180262490) (lf 82467533127702) (lf 3288473613)) (node (lf 12282388627) (lf 100063074762792) (lf 12282388627) (lf 12282388627)) (node (lf 1117012018962530504) (lf 8634031095177303195712) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178785) (lf 138002265882660) (lf 3178785) (lf 3178785))) (node (node (lf 120407060603027) (lf 109963242962996) (lf 972874282441244708) (lf 120407060603027)) (node (lf 35738356244535) (lf 8264961094718503436332) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676963) (lf 9150621005030519259220) (lf 15906676963) (lf 15906676963)) (node (lf 3490125) (lf 16443441240) (lf 3490125) (lf 3490125))) (node (node (lf 2617548835) (lf 128656551526476) (lf 118753161953342) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 918833287546896436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773485231) (lf 9372063010803357253738) (lf 140203773485231) (lf 140203773485231)) (node (lf 11543830572) (lf 7231889363602151653384) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1138699) (lf 1116991671687872523) (lf 7969687075554907602964) (lf 1138699)) (node (lf 1062946280693907596) (lf 9371846795140289593372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 8412580091001303466042) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040505) (lf 1130511268676403222) (lf 1040505) (lf 1040505))) (node (node (lf 12013707411) (lf 1117021359777448042) (lf 972859988790198294) (lf 12013707411)) (node (lf 1499191) (lf 105560632983592) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1035933474928508992) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 16443031590) (lf 3260715) (lf 3260715))) (node (node (lf 1279038238836817932) (lf 116560447045686) (lf 828753595062485030) (lf 1279038238836817932)) (node (lf 106115288670369) (lf 900814490990870572) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023753) (lf 1008923971792142422) (lf 15504023753) (lf 15504023753)) (node (lf 3277151) (lf 666607514057605128) (lf 3277151) (lf 3277151))) (node (node (lf 88255274414891845003001860) (lf 126458199326806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979607107) (lf 9371972909123995729972) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 1130504670667014152) (lf 2023669) (lf 2023669)) (node (lf 13691347020) (lf 882780300064096264) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 1204359) (lf 1138800) (lf 6125012663782550487052) (lf 1204359)) (node (lf 26940786663433) (lf 136354743648356) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 8043645207327418089526) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 1130496974353940492) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093893) (lf 1008918473160097803) (lf 747678906701889556) (lf 112710479093893)) (node (lf 1450033) (lf 1035913683719208988) (lf 1450033) (lf 1450033)) (node (lf 118761685926038) (lf 9371909862027747311674) (lf 118761685926038) (lf 118761685926038)) (node (lf 3260681) (lf 1130534358689366042) (lf 3260681) (lf 3260681))) (node (node (lf 954862087519248530) (lf 12214255656) (lf 765696603209416730) (lf 954862087519248530)) (node (lf 66524816023607) (lf 981902372551442472) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332690018337) (lf 9371972920119112007752) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 1130534360165761072) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 139650460008506) (lf 11409080362) (lf 6375596059)) (node (lf 55531042021381) (lf 9150611975841031946284) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407411765419) (lf 1053962167089184858) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506539) (lf 5903651732698609958920) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 94560953106443) (lf 747674506507878412) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 85769423487004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 8265105215404137693238) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 137998641692692) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 1008923973335646294) (lf 118757188632596) (lf 1433739)) (node (lf 105564995944592) (lf 1116987273641295912) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709622509781) (lf 1116994970223247418) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 1130534359092019232) (lf 3227927) (lf 3227927))) (node (node (lf 7896026205551422750854) (lf 109962706092076) (lf 828753594659684388) (lf 7896026205551422750854)) (node (lf 136352328261814) (lf 128650377510952) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 9150639015030982262860) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 16845930564) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454623) (lf 119860189937736) (lf 1071957873766481976) (lf 123708011454623)) (node (lf 125908377182341) (lf 9371783757939645825076) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574827) (lf 1144037459111051360) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506553) (lf 972852292208590856) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1237127) (lf 918828887084204043) (lf 130851279847436) (lf 1237127)) (node (lf 26941055131661) (lf 7084369465202851627036) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 9150620988537844842550) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 137998642167828) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 123154631360608) (lf 747680006213517334) (lf 9731940489)) (node (lf 1482805) (lf 918836583665713192) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 8043744292016778559552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 16845094948) (lf 3195173) (lf 3195173))) (node (node (lf 6862900449933387776138) (lf 119858847760436) (lf 13153894436) (lf 6862900449933387776138)) (node (lf 69823216705591) (lf 7084387488397454164012) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 1117009263874408532) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 16846274670) (lf 3424597) (lf 3424597))) (node (node (lf 12013854883) (lf 117661971955796) (lf 13153910852) (lf 12013854883)) (node (lf 48933166964745) (lf 8265105214304626065460) (lf 48933166964745) (lf 48933166964745)) (node (lf 1076488969238724782) (lf 1130484879457419272) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 12080021515) (lf 96766150443016) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 614411) (lf 1116992771199516683) (lf 7231844334202947633172) (lf 614411)) (node (lf 3288719403) (lf 8043735265026314502172) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 9371810782835944980538) (lf 121510330671253) (lf 121510330671253)) (node (lf 991345) (lf 16845553686) (lf 991345) (lf 991345))) (node (node (lf 14161207443) (lf 139646433361931) (lf 10066903062) (lf 14161207443)) (node (lf 34638307581975) (lf 954873077803057192) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 9371999937318829768768) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 1130534359494672422) (lf 3457325) (lf 3457325))) (node (node (lf 121506572230805) (lf 125356540198966) (lf 91265773846566) (lf 121506572230805)) (node (lf 106115221553312) (lf 8412670155297269645356) (lf 106115221553312) (lf 106115221553312)) (node (lf 16644882660) (lf 9371972927815693402198) (lf 16644882660) (lf 16644882660)) (node (lf 3514795) (lf 666607515802435592) (lf 3514795) (lf 3514795))) (node (node (lf 56628540153895) (lf 139652339056726) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 1144013269855240244) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 137997836664840) (lf 2007219) (lf 2007219)) (node (lf 14362402902) (lf 74773099495432) (lf 14362402902) (lf 14362402902)))))))
set_option maxRecDepth 524288 in
private def p30179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5a9a8c0e905794d3e2888a2ea69b3a4c4ccc6510ca6195c4cc46ab8df21dec355532fa65e4d2e3288653269328bc33e89b0933328bc4cc835913614d1e0ee829904b14cbe994932f265b0ccc9965345a62e28ba489c96713d20424489532fa652041c9a28e91265e0b8474453458bf2183419782f0a66f49e43288653266d4d0e740866d1d094d0614a820ca67f1c4c377c7a50ddd4cf600c8045265706440b25329a6564ca4328865313060d7c517533b816e030c95f53398bc23a7a99bc0cb1d0219b499ac5e11d094cc61128e88a657195c3298998a653194c4c1932b2652194c4d853298bf21954306865726523a4c791837b0106069c998816701ea0bc2994d335264e0cf409393291e714cd619a932da65a194c98b53338ade084a998d3210ca60c644b3476d8f8e1db2997d32d0ca619e45fc532d8ca2194c51753298caa180432886530c1628bc502850d0a22284499489f8a6571944329867d145d4ca626384a08f731eec3dc53279d2649e473a475d8f8e1d72992c2c505c94c8e162834aa643194c498521981ce4afa612c2591e0930561b586530cae309460a9218a63f194c32b8c2518f1319e02c86530cae49ec10092d31d1930963288653184a0d5c1af8cfe984b19443298c6706b2309260ac35d18294c760e2837ca5a34b4498dc55f0bb54c6616282e2a62b020c329865726294c5e33b8a2ca62b095c12a802b019249aa989c1a7253549e60d59278a61f020c32a8657261d4c4604186550cae00cc01a8e231c9e4c3e07a817d02c94ab607092aca61b3a342c58e98a427484c6f2530b886a3bca984c2251d854c1e32886530bc149ce05b80bd24e5384698393091c2205ac70a530982e205b471b53079c763a1c0b78e16a60b02ec2f052f98ca2194c2ee52ef858a4bba976d2f925da387a981c4371e914c063d986e6a5ff04ac73752fd81b6035c6ed52fb842e087c6f552f984c6097c76252f78db64bd63d9869ca533016410f9298a5e7015c05892b902614bc62498efca5df0b8c92b834a8e471f243914cf781ba036c6f34cf58ca6194467a8cf70b8633fa976c25d1c314bae77a85611e894ba63e286a4a4eb49d415652e79d164b962b08e96a50717d494187808ccf199c6d152b7a56e1b9a1c0c1c507014b8e058809325c31ab43e186a2a5bf020402280a4a5bb195c3298651197216fc65a4a9f8cae19546cc8cb7028a2a7a96dc05f00de4b6632d8045008e063a95ac433086e3d12348c6b101611a2e05886ad0d621a2c34886990e824ad403552d78f661d0296ac05900b63bca969c1d504b14b460ed8202a59f0e1c24983d6a59b00ac12c52cba5363aa2964c4371e290fee2c5838709ba0fea93cc08324f14b1e5128a330b9228aa962cb3f046a2baa961c067000604aa157c2af01611c2e078870aa5831afc09552bf808e01b295ed2b901611c2e38580b0a5771ecc35f4cf78ca619446818cfb0b9233da57dc0dd06e649da57ac6530ca22bd457d85bf15ed4ae635f92b78f661ac2385c6b3246a04aa157c6b5055e1a5634a870aa56b001c1e952b3850a49dc02b805b1cf54ac603d807d1d194abe06d8e04a55b02040c19272a5571f0c35e52a980c201b2953c7a30d913b4e7698deb07ba3b52952c55f07ad4a8e1b581b2a543127409c529f841a0bdc0955285a50a1b8a94ed29524ed4a6e0bd928ea53300d403352978f861b8a94ad2711ec14a4e3e1873ca5231f14357528f8cae19540b1c08302c54a3606f806ca51703cc09b52898d821e8c37452878256019c35e92858f861a62941c7c90f4d4a0636181db04021a54375527f808a01b23ccc7c70f3149f637580b10d2a1ad293cc6570caa49e293dc1db040149e607d8166a4ef0aac93ac0b10e0a1f0c356527380960292938c4351e9901ce02e8072a4db196c30585f924d949be072806ca4db0ecc240526b8cae1954934c08302cd499e33b867f17551c7e30d83ad0a06120234bc6970e3d495e92b8722a4cb186c261864ea4c7077c0f08614a4c3026c215525f828a05ca92ec7b70e1f1f1c387525b8c3a496a24ac62b079e125292dc2cb05e1496631b86170666193a38cc7c90e31495e3e4870c8f57110c235476b8f5617d2368c6d10ebf1eec3af46cf8ed61f2436746718ca218c433852558c9a14aa929c7730efe1caa928c75b249f1f243b5524d838a14aa925c4e10bea1dbc3dd87aaa493195c1a8835305b2094a923c6d10e231eec388524583ca0a6c12952438532094a920c4ad247f1104234523d803200b41e1523b81e6046a1aac65706a948e63288662a46f02ec06581caa46b1e8c3605233859a0bba918c0c1018e00c2917c64d09b548b607281a9039148ae07c8460a45313fc21350bb8c06183c2505067a186419c24890baa44f370431d8d78a44b06a40e5522381ca488602e806ca43f03cc08e41d389fe10aa0e6c1d3016e073290ec5b70cc5486e30b86310c9d486632886530cae32f290bc05d07d601c290ac0e9094b0ddc15e449f894a181424f52139c02137470552118c2617f4177520f8b6e182c2fe920d8a0e198a905c29b04a948260ee8250a40f0fd42c847838f8e1e0a902c60b0bfa480e2db920189fe198a8ffc3f509c947f60818160a3f747ec6a684af1aed47ee25984b91a8947e62298455006147de0ee8299042947d618f832915ad) (ReplayFast.packedGroup 6 0x1ecc3588141262e069c0c980cb01920154328865300fa0a2405880d9256e162c99652d39e6a0bec7924ed3819602f402a80630caa194c76b840d1daa0e0c1c484931da60f42961d3671d8921e643c92b6a54b032c06480c3017a19543298f35081a3ccc017838309264a9410a52b7a6ce0bdc34e81a724f2064c06580c9018602f402a86550c02194432986570c160834015802f02ca10340b48eb51e6a3c2c06c807d051202c435687c30dae06cc7a284a706ba0d5c2498c9e90f34d9c17b869d02824c5c06480c300aa21e42c582130abe4b3c784487985ee1a7406480c300aa084c2af92cf03fa3d3234ec00b02824c5c0d39279032601547368e691cea3a049b380d90d3639bc03e828901621ac43d987410d3a0bdc95b8e7d0b1621e295bc0cb0192030c05e80550caa194c2068e7b005e0e0c1c482151cee157c944c3dd07a54a1e2af820e8d3b49e4740869b1cea002c73693671cde0a240d38e6901b2064c02a807d01621acc3d187330d3a39c41b783670cda21e60fe8e848d3b49e4740869b1cea002c73693671cde0a240d38e6901b2064c02a807d01621acc3d1873302824c5c06580b7019202f432a86590ca6195c0fe8e850cda162c1b38e7d06d6102420682b7005a09e4051816483fb032c06486510ca6024e2b785e48017069c93c819301920154049800b1cd239d474080d9051a1a6c0fe937f01621ac43d986e72702032405e86530cae49ec10092d31cdd07f693c800b1cea0a340d38e6901b2024c306860103f60c4c0a0931700aa0df4738821f06de21e40fe400b834e018c005869d15b7036467b8ea88d3b002c34e86e9843e086c764469d8126064c34e828d04111af606480bd0ca6195c93d820125a63a9a104c0550dd21dec3758201001e0014943400b8126064c06480bd00aa194c32b82090d3a0a3435e800b0dd21dec375927b04024b4c78746e980aa1a8436192c28d7b082434e828d0126069c0c980c900aa03640698e17261e4dc471d8ea701da49ec944812a8017082434e828d0126064c06580c900aa194432986bd0f461acc3748201040e002c2af80b10bca1cd621c92708d7b082434e809324f2183430081fb0626194435e93370e6a2b6a568d2b7040d1cd60d380cb01921944329932e8d7b082404992790c1a18040fd83130caa2b4234ec09324f2183430081fb0626069c0c980bd00aa1954328865726223ab479c80d900ce1a6434e869f0f861ecc3d186bd0db64cdc095812f189e03ac2878734981b19543288657189e0d6460653378dba1b040c980bd00aa195432b812b025e03ac285873582ca05a40da4209819202dc15e81a704364cdc04981930196032405e80550ca2194c32b836b1da20a341048ec51dbe4dc412c8e1903aa178403c87351dc219b41b3534b81620d9c35987a30e654cde06c8ea284130a340498141262e069c0c980cb01920154328865304121e8c36086dd0e660d9c9a580af832602f402a86550cae04ac0d980eb26f5024e04982ff015e086c7684881816e032415e409382824c5c0d3927900aa194432b8e691cea0364146809306fa4a5410f836f03fa22041af888c83fb49e40d38e691cea0dbc740869b03260324328865724ee096c98a8e6f046a4cdc63f4093a4f24e0c70980331d021a6c73a828d034e39a406c819300aa03249bf80b10d5e1f1434686ad0f861b5c34c86a302824c5c05b80bd0caa195c03381fd012605940b481b301220fce1b5825b056d024e93c81a71cd2032c05e86550ca600b407580f5081a004c71a8e7d07e605c40495383a4f23a0434d8e75051a069c73480d903260154064937f01621ab43e18699261e38d401a80672703086c735537f80fa01e4737937da6e2384a34dc4351cf502be0d380c9017a015432a86530cae0bfc9888ead01b2019c34c869b0f861f1435686bd0d4a4ddc0578281050e3c4c782931526e2096412d8e23005602449bdc16902c94dde79c819300aa4ddc72780ed025a124c7995379886202c29bbc1a71d5a036479c819300aa4c3c711807901624a8e21a8f48a52b3c4c17f8e708b97064c05b80c90cb209e475192a3056d082614381db00fa194432986b30dd202c4104855f0b96179494a4c15982a31e2948c01301624a4434646f98ef61be239ac6510ca61cc439a87b30ef61b9c35a82090162157c21c9271052e17929b9d3731d3d4dd62068ed6a6e70d1478847478e6e1d1a9b8c0810ca6195c1358254a6df0a5c2f0536da4ba4c62970d2e101614c4e06c80d31d4a4c4c70d536b81de03b474592791cd94da678083451e254d9e0429346a6c701540699362a6cb00d471f5363812201a497a86a6a6c303c4095535f868a08ea9aec4450a1613829adc50b1b5d4d6603e823aa6af08ac37787bca6ab49ac07a8190a6a71964329865704f609e49a6c29304b14d1e3298657268d4d2e75d932f8cda4cb62f08ebea64319dc5175317a6524d2c99693168e4b1f1c39252bb80aa03640cb81b302564aec36d46f78f461bda98bc99924f24ca43068601061d266699093171d260df44cc5317a65e38dc98b8de500ba011c93752f98ade0a7497c5321a65e38dc990921980ba4862990cde5262f4d34994860d0c0219443299317061e0ccc9a25317a69a4ca4990931706123a441138e88a62f194c3288a2f26521834300830d0666)) (q (ReplayFast.packedGroup 6 0x1f143d9873b0d1a1ac41d080130162118c07780d901a638d47348e1303060472098c0c9017a194c32b81d503b6096473741278c1a1804093835b1c76390435a82ff06261d143e38a5f1596034c17f828d024e002c0c980c900aa06b40988f1d1c624dc49b092811e1d04c607882ff051a032405e80550ca6195c4b78345026208040ea81d704b23b12098c1930caa1bac373877b0f661b0c398813106ce143c2888ec3037e3122565c2ff0e8a0a340c9820894bf0d6c71d8e410d6a0bfc093860d0c020c4c3a287c700aa036c34e8a5f1ec201ec146865718423c3c1a28aca9843064c06580c9017a1954329865704b20954017825b081a49dc2198f5294bf015414682ff0e8a036c34e87c700f6002c0c980c9017a25bc52f866d08724d2a52fc6530cae4a749b9825b04a91f1e146800b0326032c06480bd0ca2194c74e8c670dce1ecc39883670cda4ce23a2c00b04363a2410d8ea30436087c11082ff0e8a3bbc79683771e391d16328896f1d923b341bb8ec3185605142868a5f037a308235ace3b06b63ab435a8221043e3c8c789837726151ad60058e9306b63ab471d81271e72390495b82fd1e464c4435a869d1e751ad60058e9300f6179409381930192015432a8653051e10e415892952582080c375877b0d6a1d1405887c701a63cd471184dd26e2338c2c58f0485630a3c02a80db01621ab435887c30f661c1437382b1040616f42af8cf4a623002c749807b0326032405e80550ca6195c1bb929501b60a0434e8f3b087249dc12d82551e0a0974768530b816e032415e8f129c83390479b52c18ac23cca3e3c0cb017a1954329840d1e660e0c249843507ad1ea63e387a90be94ade2f2819300aa4b0495b8200a583032c06486510ca60a3c9c052b78dd61dec36193609c8338ec093860d0c020c4c7204eef816e032410f82bd1e393ba612d823a9c830bfc328896f06b226224b7c65712dd38ee093800b0196032405e86550c1a180432886530cae182c74583131dd63bf471d8c0d09ba3bd42068ef3094e00bc24982591dc60d14605835d193d303632a86510cae30341ab835d194d38ee06480cb0ca2194c7208e3a9d8719543288657183e33a41af8c729c833bf4775800b1d16194432b866d1c823b8c1a2899e9c830d6c7528efd0192049c775866d05224c2c30686010626002c745807b0326032c05e80550caa1944329865704b20954017825b081a3b0c77a84dd19d2313c17d8ee906ee3b9c06d8eee9c77178477f4c2584b649ca56dc055043600dc0334879868a0d8a34ec0cb01924c1a2f2c0c9017a194c32b81d503b630921adc1af024e002c0d640af806605b4048400b8326032c06480bd0caa183430086530cae49e40d3800b0d3a0d6c057831326263bac77e8ea5265a1794771931504b2096c015802f02ca10340b48ef500fe21e41b78c0d1dce4cdc9b887a31c361aa40484879a65a4c4c0d992bb0dba4dac3d18e410d524c3c0488e1a815f4d9c43c8233256e02ba119c07d1e1902be9b3835b0d3a069c0c9805504663c1475380d915b602c435880af0f66000c9604adba6ce032c06486510ca60a442f08f10815f1a740d393671d4e0364782835b032602dc06480bd00aa195432b86ad0d621f0c3d986a30dae1afc09580af01d60dac1b781651e0205a415b8e3b04b60242119d37f06b61a740c980550466000c988812b05124af2119d37f10f20d6c34e81930196032406180bd00aa1954329865704660594015802d01d6103409586c10f461acc3a180b10512083c79a855f259e3cca119c1a700c608cc56d8233270605a443c835b0d3a050498b81a70326015405886ad0d621acc71d87c30f661e8c9bd86d70d7e1ccc12f8235025e3aa478981b50a1e0da29c1c28904fe3c4a119c1690326032c06480550ca2194c119937f1c7602c4144828b2703178479d4e3b86b61a740d3819300aa1ab435887c30f661b5c35f812b01da38ec0578689036938ee70b930f1c754dfe0d385cb81b23ae2119c16926ce050498b81a70326015404480d326f608cc13080b10d5a1f0c36b85caa6f7034c43c835b0d3a064c02a80910d4e1a943d987c50d7e1abc09780b109264dde1448f3290f34d9c1ad869d034e064c05b80c9017a015432a86571e723aec78780d900fa0a2443c80b10d5a1ac43e187b30d461b5c35f80af02560dac1b780eb000603b478e81651cbe0adc0b4930f04b6024471848798196032432886531e9610dc2f08f6086b70d6c17b800b1dfa4d9c7878141262e032c06480c3017a1954329820d005e07f42068f610b163d4a1adc00b034e064c06580c9017a015432a86530cae21e49898eeb1d4a4c2c99685e51dc64c5412c825b005600bc0b2840d1d8605a477a807f06b61f1435280911c364dc4773836f05063bbe112927686b71abc36c80b106b606ca2f2c00b26161a74775931302824c5c0c980cb01920154328865300fa0a2405886b10f661d047778ef50b163bfc2f2855f259e3bca996c033006a386c9878e409ddf002c985869d019602f402a86550ca6103477983830712124c1e883dd1ddd21e643c92b7887207f49384879a6ce1a7443c87410e861ecc3d186b10d824adc7829377051607f479d52b790f21d043d986b126ce069c0c98055265a3a9c06c92b700fe07f4058932f85223c42996c8790e82) (ReplayFast.packedGroup 6 0x3c4c05782af0b9a4b240fe8f1e8d17162c3348cbc8b9b002c057936725620abc78082890326015405886b30f461ccc00582af1d1e02bc0c980cb0192030c05e81fd1e3e3c749b38f0105120d1432a86510ca6195c3368ca706d2137417b8f170b8310341d0c02f04190dce249866d193d0abe05781fd055d0dc602a868a855f0abc00580af26ce4ac402a86550ca2194c1ad83711d5a3a4c79d8f051e7206a473a80f107420dca1b8c371015e4d9c1ad82af00164ac40c980550ca2194c32b86bd260602c42e086b11d0e3a9c1be87b3068a31fc63c87410b1617322e0c0af26ce0d6c1b886bd00164ac40c9805501621ab43e187050d8619b478785c11dbd1b0e00580af26ce4ac41ad819300aa02c435987a30e660dc41b286ad0f861a640d486bd0d864b0c01b822500cd1b0e00580af26ce4ac40c98345262e08d499892b28d7b002c05793672562064c02a8f111ec249c405886ad0f861c1477085c1844a0974155437180aa002c05782af26ce0d6c1b885c08b9b4c0c33685c90563032c05e80550caa194c7a9840d1e960e0c1c482b08b8f09745b245c1a6ce4ac432a86510ca63ab47498f3b1e0a3ce40d48e7501e20dcc2c584dd0cfa368a1b9c193254602c435887b30e824a9417b8f3309264bca157c0af26ce032c06480bd0caa194432c8653035e17841be835b055e17342e0836f06e60a9c79d8f051e46171c017840d04ea3cd42c58aba8b8f02bc0058e9326ce4ac40c980c90186015410682f706123ccc73a84370e15170605780cb0ca6194406485e1035e0df415785cd26ce0d6c00586590cae171c2e08e9f1e2209d434d45c1801602bc9b392b10326032c06480c3017a015432a86530b8249dc11286bd041a4b0c98f802f0b164dd235ec00b015e4d9c958819300aa170405886b30f461ccc35687c30dae195432982f706ce0d8c2df899919c605140d945c7801602bc9b392b10326015479d85c10d7a49da2e0c6510ca617042e38cfe8b9b032c32986510192178415282a30b9a2bd479d45cd85460a9432b8add05460a9406586530ca203242f0800b015e4d9c57a9372855f06bc05780cb0ca6194406485e106fa4d9c32b82af0b9a340c63d8cfb046a3c44782866d1e1d17369b386530cae0dbc15092c51e090abe05793670196194c32880c90bc20d6c0d7837d0016064c02a86c3256219443298657055e340c63d8cfb0b9a4dcc79d46c386de3cec981836f001602bc9b392b10326015493a86bd844a3b4235ad2b51e9a10bc7aa469d8d5a02c234dc36f068a2d7a2f2c1fd015d0d6e9c182831e0902be06580c90ca2194c2f080af024f049c14782911dd5049e77f828d1e7502be1ad800b032601540578eff1d3e3d84938807b01621ab43e1869915b63b82057c35b001602bc77e8f391d3a049c78783450bca10dc7a545e5824e3c3c0ed800b1d3a01ec0c980cb017a015432a865301621abc35887c50f661bcc3a0823f0b163d4c2068f4b07060e242b082b1a5123d02093c00b1d3a01ec0c980cb019202f402a86550ca6195c12c802f03aa103476f8f53043610cc23185611e9502be1ad81270352064c02a86550ca210e4057837d0d361ad403d80b10d621ecc3a0869d05623a947758ef51dce19b435e42b18bca1ba415845e583520df406480bd0caa1944329865703aa075c2f282591d9219b47538f0b0d7b0dbc26e8ce8856310e40c9805500f602c435887b30dce06a41be84630402158417b8f330cda1af41588eb509ba303235ec66d05620dbc35e8c0c856301ec21c86550ca233a415886bd89ba3c5a35ac12703520df421c800b0326032405e86510ca6195c7458e931d0e3a3c746866d043e0dbc12c888d03aa0ac234dc127035202bc1be84390016064c03e869b1d163a4c7438e8f03b6087c1b782b0815f10e41ad800b0326032c05e80550caa194c05793171d161ad4958930d0162103435892e71d2e0e0c1c487b31d2a1d0494446b58016064c06480bd00aa194c32b825926e2075470a8e8900f2086c9728462815f10e41ad81270352064c06480c3017a0154329865700f602c435886b30f661e8c3a086e70eee1a6c34e80af1d4a3ab475a8ea71d4619b426e82590436146c01586bd09160bdc09d40af88720d6c0c9805500f602c435887b30e821a6c34e86ad0f861a6435181270352002c06480bd0ca6195c35a873b0cda1b0c26e8f0b04aa4dc412d80af1c511cee03d80c9017a194c32b8f0504aa4dc412d80af1c451b0e1ad812703523c3400580c90cb619543289371031a2a440b68adb1c311ad632d86550ca23bac77a8ee30cda13749b8818d1c3605b4548469d8196032405e80550caa194c32b840d005e0e0c1c482591e0e3b8c34e8f088d37182430085730d351a762b092888d37194432b8f370cda0d1465c86679e92158477c41318caa194c32b81311d590d6e09381a90b9504c675a83450b1613746514127824e002c0c980c900aa39947368e8100f604c434d835b1cde39ac10d869d1d0a0a3c333846301b6034c9be8e708ccf158473d4463a4fa080a1adc127019603243288653266a049c73682871d021a6c0058e650caa1944329835b1cfa0e8626e858b0ccd0d6e098800b1cca01ec0c980cb017a015432a86530812103473d840f005a00741c183890ac239dc01c83dd07a61cf439f87410f86))) (q (q (ReplayFast.packedGroup 6 0x266404b473b81b6034c7868f1b26e238b204bc365024e18043298655056218242b980870e6a067c03d86510cae3d7c3368f0d04aa0964017840b012e1c2e0a28cbd197216f466046f58066025204bc40f04b6015405886ad0f861a8c30086090ae6194432980971c5a028c35bcaab154e16f4551469b81760af2345d2f50de90d961b28f5a8bcb157c2ee45cd81b6034c710436586ca0a7414b827d019a02fc26e86550ca2194c7a8840d07124c6c0cf807b1df23c6c7a48f3f043e036c21a837187ba0dc22e5c21f08c5170698d846287f738a413b837384be1a6a1b2c6510ca606b4158c4dd1ea10abe2458138835b10ec2f041938cae0214329829b04b200bc32a843b081902be14d85e08017002c74d80af1e9104c67b084931d0902be2f2860b026218040d484a7015e4d9c7868e7f1e6e0d147af8f5b0ca2195c1b941318b96002c0988e970262002c05793672562064c02a8365035a06a415882af01621abc3e286c71cf63c2479980f1068a05320d6c131015e0ac42f280af02620abc1b2800b26ce4ac40c9805501621abc3e286f30d8e4ac40c981ad02963c341a28f32835b0fec799834503590fee32a86511e0a3c3c788866d14150fce35b80b086cb04c400580af26ce4ac40c980cb0192030c05e80551e660ac415780b10d661e8c39985e506c90e861a286510ca6195c34543699d02137473e4365a6ce3c241a286550ca63d347a584dd0cda3d141b4840d05ee0e82158d37726ce3c2211ec6bd047906b60b48eb302d605b472a8e2724e606b476a42af8196032498387351e950a2e33686510cae267a098c00b015e4d9c958819300aa179415881311d3e3a34385828b016108f6782828b1e7504c609882b10bca002c05793672562064c02a8f391e0a3cec14580b10d5e1f143a6823d07f63cd211ec00b015e4d9c95882b10326015409885e51e763c1414580b10196032406180bd0caa194c20685cd07123cc20fec493025904c615885e5001602bc9b392b10326015435e80b10d5e1acc3e287a30d8e1bcc3bb870b026206a411e81fd055e051c55d800f01de03c411d8e3504b64ab473582611c250abe0579367068a3c3211ed2b10caa194432b823d194e05340789342847b4dcc1a28e6f1e1e19b4249851a83fb05a400580af26ce4ac4158819300aa179435e80b10e1604c40d486b10f661d0435787c50de61b1c0a28abb03fa0abc1b283f304b608ec11e81d91cd50fce06580b7017a196c32a86590ca60294055801d009a103421043658c16180425386510cae1cec71983731c250abe3058601094e194432b808902de1cec73183731c6907f606180c9016e064c057800b26ce4ac40fe82b10bca1af402a80b10e1604c40d48abb07e61ac43d987410d5e1f1437980cb017a196c32a86590ca60abc44685c112de08f412d92731c4a1f1c213423d801602bc9b392b1047608f40ec8ee11dbe162c76942af819202bc0fe85e500164d9c95882b10326015435e80b10e1604c405b8659011209e415781bf056d0abe06180c9015e07f42f2800b26ce4ac4158819300aa1af4058870b026206a432c808904f202dc55d83f30c16180425382af07b20f7c7ac8f3f08fa134a157c00b015e4d9c95882b1032601542f286bd01621c2c09886b30f461ccc35887b30e8207f405b80c90186073439e836b0abe0d941ea8511055d2aee3058601094e194432b8f111cde0dcc787470b85621794057800b0196032406180bd0caa194c385840d0b9a0e2474a4131815e4d9c7868131001602bc9b392b10562064c02a85e50d7a02c435787c50de61b1c0fe80b701920d140a3800f0476096c15d414388fa136a098c00b015e4d9c95882b1032601542f286bd01621abc3e286f30d8e07f405b80c9018602f40b481310286384452f834507e6053400780ef0476394c12d804d0149297e753816b1c89050e0988169001602bc9b392b10562064c02a85e50d7a02c435787c50de61b1c05b80bd14be0d140a68143001e223411d825b014a38b252fc0af13334d9c786413182d2002c057936725620ac40c980550bca1af405886af0f8a1bcc0a281430262001401b93651d8a3864612823a8b8339bc7098e6b24e606b60ec8ee8828705b47538ea303b2098411d41318bca0ac400580af26ce4ac40c980550d7a02c40a2814302d21abc3e286f30d1a032c06180bd0cb617e432a86590ca6182c0d6813102d605b472c80f3111a17044b7921f09020e9c2068031084e0754939801304b60e1c11d8f0a8b8302bc06580c9018602f432d85f90caa183432c865301e6223408d811d05de11f44b783090b8210824b7c0cb016e02f432a86530812029c71484dd1c61223605793670bca1af415881fd00164ac40c980b70192030c027804b1c3e0fcc7124131815e4d9c2f286bd056207f400592b10326032c05b80c9018602f432a86531d7e3a9c75d83f302623abc3e3c38908191d1605b873f81920aea39ec213056e0bdc1b5836287e7015405886b30f461ccc35887b30e821abc3e286f307ba0e141e9855f041e084c0ea82f704760fcc1b1473b9d02397c71880f102de051a385c0af26ce002c374d317261a3a7a361c6550ca219b426e8a908d7b0a2499745cd8d621ecc3a08383005e01541ee928707a50ac62f28437086a3d82157c05507a60e1c15841fd855e) (ReplayFast.packedGroup 6 0x4a6478d428b9e6e0a2c005865b0caa19643298ca313324d9c14a8741194e021c204840d05621cea360c6550cae020c005816701d649e404b931700aa01fc219858b1dc639bc17f812b0d821e8c35980b101b2034c753929b1c3d2b9604b814d0caa195c041800b02ce03ac93c80551e223d8463d807d0e6a1b043d186b315ca02c265ec6550cae020c005816701d649e404b814d1d0a04c477f82ff25e62b9606c80d315c91d0632d86550cae1d02653c0970dd1328e1458097029a26649b386bd1e92031c9b38c9f24f2195432b80c10016059c01580eb085a4d0417b83f71eb639fc786849300fa4bca64fc0971d3526667a48601051618242b980970ca2182c7af8e9b1df23d6c2b092790cda39fc25384931b090d8630086090ae63c3c4cc836098f701547428af51dfd2b2e21680cd018201545658ee31cde01fc17f80b125724bfa63cc0971d2d319e0d08e851cfa30362c58e6e95eb0bfc0954ae59d7e4a6c71949999e22158477143618ca23c447718e6f0cda0bfc630428b9e6e194c32882970bc20a2c1fb80970016195430086510cae182c060842d087605344cc8e9b1eb63d4493c816700fe39fc25380eb092635c464c836115c9266604b814d085a031c06083f7052e002c02a86550cae2bd474b807d051249e40b380b11cf603ac35887b30d7e04ac4cc82ff1de52b961af92f285170a2c79b474181064a3c0b3801f01ea2b94067428b87ee0a2c1b243f7812e002c06c80d31d7238b494d8e9a8517025c0a6842d018e0304145828900fa002c02a86550cae02c435887b30d7e0fdc4cc8e9b1eb649e40b387411cfd266604b800b00aa195432b8e9724f2059c73d802b01d604ac17b93408e8303ac0fe43f7851601f41448097029a10b402a80b10d5e1f14346843b01820fdc3a08f5087ef01f404b93170016015432a86571d2e3bcc7a2816703b60fdc07580f5002600d472a428b93320a2a572c0e301d20642551d2930d31264e04b800b0caa194c32b8e931e0a020c4c9428b86ca0a2c14b8097018210ec5728af51596053414687408517034c145474180fe10b414b809700aa02c435887b30e823a6c7ad8aa324f24b3c73f4af5812e002c32a86530cae3a5c4c98f0895cb025c00586550ca6195c74589931dc52b2e04b800b0caa194c32b8e991e16264e9668166829b06840d28e8124f23a7204bc14d01a6036c78d8f3705160d1404b86550cae264a54ec36f18e505367a48af502991ade6068ec28ccf064c333414d953a01ec02a8c790d6e2b2c9b3835b01621abc3e286f30d8e266479b809700f60d140a6800f0476097476d4acb95963d220eac08501621ab43e187050ca6195c4b7846305ee0754606825704b60aaa565cae5012e180430485730caa19443298ef915963d7a572cc6718f2025c32a86571df22b9479b4c6798f2194c32b8ef91e1a3cdc14680850536096412a819d03aa096c6334c798d6e3c6a572c21f15c9319e03d805501621ac43d986e7012e087c93b820105ee3032624c563184b1ea43c74c219e3a124c7384b5f8caa19443298da71b3e17246cc4ae5868a2b9257ac4351eb52b4632a86510cae0d143368ca68d6f3d6c35b9367012e195432886571e6e2aec7864a9d833a067c79c496f95a202c235bcf37012e1adc4b787351ec210dc54e496f885a0d9235bcef9033a01ec02a896f06ca049c35b80b095bb05b436146b7812e195430486010ca2194c2b98a9d0d6e2b2e2b08d971b3a16fc6cc496f833a01ec02a896f024e02c435687c30d323be456d8eda8d6f025c32a86510cae3d8435b8abb868a19ac653496f819a031c0ce809700f6002c02a860d0c0210ec7a88f5b1df23d241c3828d01621abc35887c50f661b1c3a08aa3259e0f5c73f848b12de4854186813c9547194432985e4953f021c2044a9d8caa182430086510ca63d2c7a685730cda36746d185bd1b4d297e07481ca8a3719b428d496f818e04e40ce80cd018201ec3298657005603ac0798259029a05241a28a5e911b02c495c812c800f02c435686b10f861ecc34c874100d2001c1e847c78caa194c3a6c08708191bd632886530cae32f42e186570de91cee0308295019d0a2e716828b1e190d9632883648127194432980928e1702ec06682ba8deb4b7465b46b78d621ecc3738f11010a4d1c77f81270016015432986571dc20a4c10d81d704b20804010802b05ee0bfc09b8e8481270a7404946a3843e082617f82088ccf3d242178f5086e30a0c1468ee686cb194c9b74097812e3d6a145c29326e1025e1b280971e6e0d141458f5e85630e24071842a812f025c15893671e090ac61b280971e760ac40438735033e01ec32a86530e16199c066827d052610347998eeb1e260e242b080db043e0dc479846678e160d9404b8f3b05621cec09386550ca6021c32b8259005e102c207825504b6180430485730e6a067c03d805501621ab43e186a30dea38b420d80a30d6e1cf43338a9e8e7b194c2df85c325ba051454e470b9e0a025e4cc82b1010e19543298097019a1034017827d0cae3c3414982570e16036c78d470b86ca18043298655056218242b98087081a0e242048735033e01ec02a80b10d5a1f0c34c873d0cda1ade32d86510cb2194c32b842b01461c2c32886530d6d1cf602a8eff1e9a3c7c7a1821f00720f7403540978e76)) (q (ReplayFast.packedGroup 6 0x10360058e0f1bce103470545139e3e049c78e423b810a1964329865704f609520eac34500f61bcc1d0823b04be38ca010c6590262194c28980850536195c12a825904f6008400d8371033a01ec33392d50bc24a3414d8653001619446f79213255e4bec2f281d48bc3002c9468df48a27194c32885130b97032c06485e0829704c40a5451382620dc40ce807b001603747008ef51e1601640ed83450b960fa428945cd86da300a289cf0b1e2e195432886590cae09dc714825f01ae2d8411d8b650de61f1435780b10a263d4a2e5cf0b068a002c7008f1706fa3ad41b783fb00df037c02286550cae31cc3288c7f0016380402e865b1ea614442868c7118ea01bc29243fb9e163c5c32c865707f51706098837d06e717041b4865b0cb2195c13b818d0b960d142e6868d09ba3aec1b98e308d1b195432b8c7316c20dbc12f8e168b9b195432b8ea91c423c740b684dd14d9172e32a8f011c3e3a9c787816d06de137453845c18016195432b8df11bea379c90983451539037677c8131029a0374210c14b07d301149114369808a0174946414b8caa196432b82771e1a0d140a58f1b1eb6097c26e8b608297196413b86550cae388471884dd25da2d8206ec131029a0dc406e85c080df131403740dd81be01640ce807b1e1a0d140ed80dd0d5e1f1436386f30476096c96f83e902d2052c0a380f106d1037678d8eb91eb603749bc43e9808a037c040805d0cb6180432c860b25be02a40c592db084203cc1f492a08b8304c41be865b0cb2109c0c6865904ee196c32a86570a4e3c341a28f5b09ba29b46428ca118e62d8404781b11c2d118e2c58c148517002c32a86511bde378c70792131c160bfc145440d95ba376a098c14d0262021432b865305260964073840c86cb04c40a683650176195c329808505260964206c0210813006c03642b1a5c20252145c66d189d08f629181d083fb07f491642338dea32ea0fed2d924dd05360058e0482633a6c7868f371ea23d6c26e86550ca2195c55d41278caa194433684dd1415025e022928c81271e8c35d400b812e002c02a86550ca6195c14580931d264c9c041927902ce1734015802d01d6049c79a840d1e660334216843b1326096411e8f3900fa068c0fe80b0824f025c04993271d26195432b80830016059c075801f00560a2c2e6931700fe04c477593671e0a0d6c2c58f3b053a049c0a680550162015435887b30d7e4a7a098c09701264c9c098814d83463ce2098c28b01263c4c04b8e930caa195c041800b02ce03d472785cd25321a643e186ad050201fc02a80b1024f10c479c40938516025c049812726ce0d6c0a68f490ca61954043800b00aa195c0988c9f02ce173401680eb081a10b40fe8233016107f602a86b10f661afc73f81fd1eb504c693c8c9e824f025c0a6828b06e2025c0938f151d2e3bcc06d92790d45049e145809306e2049c30686010ca2182c64f9279062639fc77c8f5f1eb6129c17f866d0926311a093c653012e002c02a86510876064c3e3802d071249ac74a8e8f1d2e3a2c746803907ba036c10f806b0d321f0c37192d0812704c47a28093024e04c404b931726ce3d342c58f08824f025c0a6828b012604c40938c790b9a49e415887411e290ac60498127051604c463c82b1081210c42198f6088134c5403f86550cae020c005816701d6173493c805501621ab435887c30f661a6435f8c7b0812118c996930900cd118e03f805501621ac43d986e70d5a1f0c382825b012e4c5c10f82ad0b7a118c10381d705fe39aa204c0551ce22bd477342b18d822b92098c0930516025c98b82b126ce329c93c85cd18ce1af465386550cae020c005816701d649e435a8097262e0154204807f01621ac43d986bf0b82172c2c581310259172e02a81fd1e1d17066068e84881301547858e7d1ea601f4249888c86c33c5c780858b1e3d0ac604b814d0126049c14582b1010649e42e686550cae002c0b380eb0d6a01542e580b10d621ecc35f899901260a2c09382b124f2172c32a86570106002c0b380eb0c1a180418985cd0d6a0d84204931504b617022e5c60b0c02129c304857300fe3d5473e8f5325d6124c46045c1843e1804304857300aa32f493b92750ac24b741ab896e88133c5c94a8e71184201fc9794361856249e42e686b500aa17041b08ae51e2e01f40ed92eb0b950ac630086090ae6025c74f8e8b0ac2025c747821f0ca23a743368b3c81270ac4049828b081231e493c85cd06e23c54779868d0d471a8c73d44098562024c158840924f21a3414585cd06e24c1c14d85c11e2e1d0677a86a31cf91a3604b814c8b9b002c06c80db259617322e0c387085e01fc1b886550cae020c005816701d649e402a80b10d5a1abc35887c30f8a1ecc34c868d0d7e1b9c2e08741133339b4978812c8e83195432b80830016059c07a80eb24f201540ed8013006a391c71a821f05fe49ea2e0c6550cae020c005816701ea3c0472292991dc5102615880971d32024c14580971d1e025c745821f260e0a6c74681db085e01fc14180db00aa1944329814d0b810ac632b80cd018219540058c9f02ce00ac06382b107ef15bc107435ba7060d6c78042b18cae033432980c10caa002c1458c9f02ce00ac12c80f501d649e404b814d07ee10b402a8371159601f405886ad0f861a641fb8ef91cb2) (ReplayFast.packedGroup 6 0x13ca1fdc3f1004104c6042813087ef187491943e980c247da1d0c00b1c150dce0058e0886e3002c700436f801637fa1b6c00b1bf50d9e0058df686cb002c6f84361801637ba1adc00b1bd50b860058de2855f002c6ef423f80163792093c183024d08ce0d481fd80be4a2a0eac5430061059e2d7866282971c4c0a4c7a50dfd04ae06d9298824f038404080a7014a480c0e540ef80be06a409b40b18b6e09d204bc07d033a0d140a3823f0dee1b22037c28d00b2067443c927b00db1b9c3d98730807719543288653007601bc3288653028a01b2037c6530cae08ca036caa70e7a2a9201dcda316be170c6cb402180de0084041800b0caa195c03681a702ce007c00c926f1c0237e403f81a7251e05e40b4929b24f2002c6fa8de325fa376c6ef828300ae068401d809701221a943e286af0295025e005825b04be4c546f8406d8042002c0938021001603bc037809726ce0d6c1be802100da01fc93c800b1bea33dc6f18de700ae06841b781491bbe03b4705843101621ab435887c30f661b5c35f81b7025604b417b850b0d6d052e05884311c1505260058df11bea194432c930f1bb609dc12f8b730cd6382a04bc0210016025c093c06d1bf103be0368e00812f008493c860d0c020c4c037837d024e01b60a480ef00ba196c036928d016e025a0a4c0f5267649aa093d279001637bc6fa8de31bce0bfc1b792fb159901be093829500c2008493c80830caa1834300865700de069c074816700564d04252830e8263194c32b934c824f195432b8021010601bc0d381670032007c07492790c1a1804189800b024e01b46fc41278caa195c04181a702ce006400f80e925360504994927900da002c32d86550cb237bc7008de305fe25ec1fa842712e903be02380830cb6195432b933c812f0644947406f80420534073805d0106196c32a865700da49fc00c804726550086010936700de4be4374406f812e008403780ef1e26002c6fc80e526ce3c1479a80610cb619640368ed104ea011c02292d9009209747278e2302623cc2077c00b1bf203949b380610cb203ba04bc149068a049c037802126ce018430686010cae052c0ea82af03fa0c3c1b2836106ce025c1708e7c86cf195c7978e8506da0bec6014365853a01843068601061e4cca170cf2525a61732157c0e50cb617e4306807500da011c96c82f3039a0d04145c4d10a450756037814b01ca05241a2802126ce049c1ad819d00c217e430686590cae0dac1bc807500da09d400d8047008a4b64179828b055e0bdc43c872f0f8a075478b8e571c524bb40b78a4683ab0e8478f8ee103b20752157c061067a15e4108428b82960084030806f01ca01b400d829d07ed052e0a48345024e052a11dc00b2425052e0109367001637d432a86590cae37ac13a825d24262d820a4c127004201849b3806f001637c40728f0b1e02196c32c806d04ea011c02292d90092391470f92ed1e0e04c6214816f08222922093c06f00424d9c030865901d20d94093813101df03bc0748295057504c60058e010742383a093c06f01d200849b38061001637c493f802100de4d9c07482950cb204c401093671c3e002c6f88f0b00de196c2fc860d0cb20ddc7818ec505de049c02392d900923914783842902de0b842088a52826309e415b412781d24aa2037cf3702620df401093670016049c7008f171d6a3c2c1fd836f068a01ba093c02102620df49b3837281df49fc13c40dd810a482a010ce9b00423cda04bc6530cae0d142314021824e0084098800b012e38047aa8f530cda05241454097812e049c0108131001603740a582af01de382c0a4c0e500ba021432986570b8201b2077c43306e2067432a860d0c02194426e866d0d6e235c18981a903fa01ec005823b01c207240e88169030614746ef851701de1df40a487370d9908ee32a865111aa08ec97e80b901620744359851d0f461ddc28b42af82620084093809701ba10840058df124262b44705414b8296144a06ec371033a01ec005860d0c02383c78f8eff1ec2017407280590e6a137435b82f706263b840d4922d03ae085c0e8816904021474375877b0d961de40a4851501d60aba04bc02102620dc40ce807b00160dac06e8e011dea3c5c7a9805d00b21cd476b821706ce025c714428b9dae3c5c32886590cae3c2c13a83450b8d0376098836b024e008400586550ca2037420683e91bde3bf402e84dd0cda235404b828a87d310341b5805905160fa400592131c1619b4328865514150a2e219814b010a0dc40ce807b0cb2194c32b823b018a02e4064828b04f6102412b436784c6035c93b428b8016484c70592fd0cda02c435987a30e661ddc1b3851b05ee122c09e828a881b052c1b58371033a01ec0058e0f1ec2017439a840d012e38ca206cee101ae098c206414b810a002c32986571bea03940a585c1803601149a982568297002c9108df481bb03740988127004218343008659016e06a40dd831302960a2c13a92de8a27002c2108df4881b3bfc7708059042e49da1b0c6530cae0d849b48c14824f3d4409880210b82144c098837d0042049c1b4800b0caa19447078de72426382c1b7866d19d1049e1be865b031a08ec06280b9024e196c0c6840d1d7e3aec36192bf1c21049e328836f0bc2049c718816d0cd229ca2f0c6551ec238cc26e816d14e1)))) (q (q (q (ReplayFast.packedGroup 6 0x128a3fec087010613dc6ed434b866a1ff41a587e68ffb1f3c3f081090ff90d2e3fe87cf0fd6009400b8335023602fc013820d062a1c7465382c701061f8440382e5028a1c34830906b0e460bfc1a54ca7866a021c04184ef09ea203416383150fc20b9438a86af16be329c4014de588d6378e1728ddf8d7a1d92185c081004a005c041830b0311376e22884f08e3b02f438e45698ad218526d1c0810106441c8358171203d367611a834d0b1e1a8c3944d978cea15326c2c1ed16c133fe298854e994f021c04184570811328e6518ca691bf1a0433f88de9947328c83e816f2069329e653910a99ef02040419109204605c4836482f864220ba67ac61d0cc533a631a8420997b05c40b5902a994f41bc0b89024994705ac0b69010962b05bc81e4b07853207741074aff962a2c1c1cc8afe83c7078c0f286148a3f147c8024ca185260aea64fc67f0cee34aa63dcc7b193e19e433e8d00993f37643438d0498ff19dc4f74c7b8cfe19dc3418d0298f3017c24f48c188ae230263ac5310aa531ce3438dd298e31a1c6d247638ec60f42633c4a50b5e1012627c5010a451aae12f80910d564d62612cf9d0b163e5a446c05711191a2e34593589843190430a413f835603ec09f4c15832e4af40974c0d8c6e0cc421042bf84e2038c05442b9857e02e415c4c0385a60d3a5b9c507014606425b2d17b05f643825b0c52f0a9d2d7e22084ab08d52cf6337878095eb13f4240412581ea057a08fc1250032047a572c45109012b762668acc87971b043cd43c1878200741e54ad1809a106c1c483c291df1af417148eb8c2213ca3bfc77f11de19e44754acd89ee11442414acb859a0d5255dc75d0f0615342f78468954f11442434a9d859a0bca539c3b9090d29c632184a694db190c1874a53876629262278484948f113c2414999877213ca4c9d257264925be2df859091db07141bd48d789f2100427548d589f623060ac84ec90f301ec03f877b08861dbc3af846a8f93045424347c58a7614e401847c388a213aa3ddc60309e5070e03f807d0b2106f60e181bd019d1ece08b82f28f631e9c27547af821205da3d6c6bb04d11dfe475877f0a291e9e30285148f4b177c2cb86628f4712fc291479d8492168a3cbc249069d1e4e34787708f230b141a6478d80fe01e420a478780fe01f43be47858f721e6a3bfc6310cfe23b23bec5310b251dee22184e48ef330942b246d983661b640484777809a029a0d2ca9f0e9a0e240e9419f834a066c0cf41a5834a43340d19122834b06840ce81a5219d067e0cf819d21f11dce06980db20a51dae29e84628ed314040c8476780720f741e98763954601a23abc045014d1d5608082cd02bd1d2e07387418092485a39ec1ab026d1ce607a81a702f2057a37ac5ad0de9040e0af8163020613aa0eac54503a91cde1bb80e9255a060c0258271014e1bfc39ac5030c36198a399c5050cc51cc631e85168e5f1b343b784de8e5b0a5c28b472185960bba38ec025026d1c5e31d85148e0b16bc28942b7852e0ada381c2970575072606481c880df0be403746ff823a049407b82ee8def1304227871e8db34ba436c46f58a6e144a379c03300cd1bc616283488dd7140c24146e9878e16cc91446e78c9a161a371c02f07891b7e30b86628027024c00946dd8b8e1c32358c6b10bc10ab6156868705550e361c6838b0c291b5e31d851686231c64386430b824214140c641278096049a158c30b0c0e0c42144c0790561025e14480968dab01f49af443188624b3a100c07926c501ae02a806a80cf0154033406980aa01a20a3c07b028d016602c8200812b01e404a43d380b60f4a048c07901210f4602d83d087af016c1eb43d580b60f52102c0590409080e02c8202840f0164103412d80ae04b2097c057025d0fe603f83f88da7017c95f46cd8f761daa364c7bb0f211b1e3dd87668d871eec38e46c18f761e122e0c7b30b811ae63d986b88d3b1f0c34e46bf8e721cb235ec7390e2d1aee39c87028d6f1ce437846b58e721b52359c77f0ee51ac63bf87688d5f1dfc3b146ad8efe1d5a352c77f0da51a8e3d2879c8d271e943c9468f8f4a1d52346c7a50e9519d63d287868b8f1f242e346738f921e5a337c7c90f1919ae39b877c8ccf1e8c390464f8f461b722fac7c50dbd17963d885f48bc31ebc2fa45cd8f5a17d22e3c7a70be9004e34980128b831a3c00945ab80c24d022d4c63524c9169e04292448b4b02149214405810e1012056c081015902a604080a885e71874179420d80c20832203c087080d102e043840a8b47194c2d2421580c20852108c0610421083e030820e842701841094259810a0962128c08504a1094e042825284ab021412a455d810a482212bc08504ad146e328867486a3195c1a845178ca219ba28ac6510ce5120e30d848289db195427645138ca616a2277c65509dd13c632a84f089d71954275413780be04da09ec05f027904fe02f813e80eb017403a40a78102029a052c081014902ae04080aa8277017c09d413980be04e2279c6190ab9122630d8488890b186c24244818c361202243c61b090d137632985a6894b194c2d544638ca6168a038c05d00e10bc630e82f085eb187417a42ef8c3a0bba210c6170c9d0d4e32b8352869f195c1a7440d810647f20b0c08302c1057e041815e82cb020c0b244098caa) (ReplayFast.packedGroup 6 0x107c3eb905c9cdf39bc8b14eb3853e087c7224e2d9d1238b23ebc2630fad3abe011801508fe1c1e27f83c28d4f01747f342898bea1c1a04ac28103ae098c1448095079a1a9c98082029d5b173c28b4ea98046005430d8619078d38b67168e289d4f39c43314e5388fa394a744ce8900ba401273bc0c5016a0af2729ce7708fa394a752c01f002a187430d812087f70fec1b84ea3a00210447b74e9d82b23a6e16983509d133a241ee91e89d13430400583d9004600548f1847d1d113a5601180151d113a4e30c85b324193a3e1ec85849d130f1c1e185b31ced3a1e17f91d49d0b01848c24e8180ba3e04030909f1cde423a73fc6490b8e1ed273ec4910ffd00263a192d7246a1a44004812c9cf714746fa4e77803e0054090811d0c3a483273ac5870b0a14d42794e71818a02d42c385b5057539be10d87d09cdb1c3c1754e6b8a06291a734d1bb1ccb0f748dc4e639cc6443c0b790389cc705c40b5902894e7113c2818a72982b0bfc1468c149cbf16dc051842a9cb339647ba8f6302da3dca72cce591ece05bc7cf4e5982e205ac7b24e578a5e153272ac4f919e9394e01180150ab60f1a727c5b50cc5391e24890d08ecf0e143b34e4580c201747e58893a28608948b94891912612ac25b88909127224c25688be9c831b741714e3b83de38ca71ac21704363f82719c7cf16c138c616181ef0a5e2d843169282901320243f984b10ffd389e3e88e270fc538b602f805d20123e6c2488ffe9c53017c24f87fe9c4f07fc4094e2589f6198a711c8130fe60f3c3ff4e21843e086c8a84e1f843e1f42709c5b51bf723ac1774df590361a1440446b18c561ac424a4df180c2017c1584de787da01d237cc01b04191b56307861303cd1b2e0eb828f04051aae090811b0d5314142404147808a379a048c41b001f0e242024005868a097c00281470006003c35540058d964a9c37c86a90daa001404846ab84fe1aaa6f7c0f700360b3c08d4deb816a02cc1c4804f0061379e06f80709bcb071c2934da3831a1da407a926899ef1a8c3b84ce98ce61c3249dc139062523e631286270cfe1c5c41e8c4291ef1af43e0864891e7258c487810913c923be84790950922418a472c061041e009c06748df9276023c48348d9858e051492548d38cae198a467c6390a2d230e22788b98c861852457c04700e522ae267871e914f17c4173489d873621f6298854c8bd717ac2f68de490b31404293483d8c7a1452233c5ef08ce154a41ac643093920be168811105e520662de85330b19201e1d283b70061200e02680ac8fef020404282788fd716f440c47e78a621f6e2a787cf91de1e2a38ec081010a16d413c46e9a1ca45c417f91a2804b00943f5421585f64502012c7e7100608543ed8de70f9e0d2c41784271bce1c740418807028a0094210863110fa20d437482351186144447c46e9810a020c88e911705f2447a012c083010222e40478025002e1334268811d10b214843fb8087010200a400b86e90845201e41e84f5100d21f606080bf010e021430186330c62384a436c6310a2920f66fa8806842b200c6f387e7042a0d2c38e886d107a21f427f889d1bea234a44ec86d1bce20f405f8085004e020c0a2889d11ee08d488e90cb05fa083488b489d810e02042d7922890fb1c7404080831156023c40f88d3028a408c80c82fb204921a60f6855490b3020c04088b91b4633dc17e8dfb20c1212e0ff8778899313246744847a036104487d4839a36e43e417e917e906b448486782fd223520be05f80270419109e2638ce8842b085433f887c842b37c41a58869042a37ac6f7861b084e198c27e88de884f19fc3fe80810106233c0a28427046a23cc2d788a7011e20e481144278cfe02140418846842b21a46f5882f1bde0d2c38e8df50cee109c10a88d9115e051441a44278cfe02140418427119e23cc0a28235108f447441cc32110b1085633f80c1017e021c0408029010a009c04188a7119e023c0a29021117208d410a88f30b9e14f463384dc906b02fc04080270106023c10688b8884f021c04085af084d20c62dd851a905f0d2c4348deb010e021446f84f509fe20e411a8847106a20c41fa882f232d211e11a80850106212c44e911d0642211a425c08701020214047904f209a0fd4190884a907321a46f588df09fe13d441c48b9a046406417e901e9073021c0408029002e0214041867f107223cc45c88cf114e1bd40a2808f079223941ce90269c370e742f0c5e11c331abc2344e178d5e178270ac507084d384e2f184a4903f13d46fa434b8696207c41348698cfe21a240fc67f103d384626584809c1f153c705c6750e25382616182e49bcf02040418de69c0b18fc2514e0189fa12fc5234dffa0f205b48064dfb82e2431244ec831028a22726fcc1ed19fd37de15d837c9beb021c04184ee9be3021c0104def8cfe20e26f5c0810106237c6f3c501038a06321a5c34b066a0c2c0e28802901b14c411a858e90072034342881e89bf0fd426f434b817e009c106871d06961f3c6ed87e70ffa009400b8335023602cc9108315017a1f843f587d5100e05144018df11bce37bc6f584cd0396368a6f8c7d50166005c910808321923e2410d90c69bdf02cc00b9221062a020c6f38deb2232123c88d4deb85fe086c9774de781063e8c17f8fa49bb7130c2278ca78c6a)) (q (ReplayFast.packedGroup 6 0x1f5e42f85af0fad224633f886a90cb0b4c186484983de153a3e5c7cb109216c42d7885e90931f2c3eb883f8b6e228c3c385310f361b042a781ef10891f5e43287870a621e6c360854f03de20fa3e5c07b00fe01e403e81f104d21bf437d87110d82493c339854f0aaa1e1c2f785f107361394174867f0d0a041c3e585af11ea22d44658add11b51f2e44d8899113e2b7445447bf8c621d8e26684208eaf1b042a747078d0a21ca372c4c1090108b614a8212800f08b45b087830dd900060038001001a1d8a182c30504211b6663385a28d4f0b341a8469d88760a6c2cf85de8d1718ec22b849c8347068c58a91128cd713f424145f5943a27641ce89ea8bbb0e741cd8afc8bb7355c1ce8d3c81bf037c3ab45a588a213b2292c615071a147e2a080308a3307742d241859126087c0c243f381ca379a1c2c38507e629140f78a4a87e707ac0f68a54870b28dc51e81f114710dd62ed80cd0bb90826124827480bf180c2fd86090c1e498c14a820e80b3075c02c81f7003f17d4372401581ce379a001c05f0006007c00a87bf07be440a0dcc507032106d62818486803f007c001c69d000504ae221846881ab035436c401f87b237d400a812b07be0f748f08095000614ac0da801f235906d60308e1f2315068e0b8816b205904ae0958015092238a2095c01500ba31e42929008818713342c340b58832198a032c55b0cc5000e353800300ca1f42001c061000645e456d915a80071a6495580150006017c87780ed238a068c249812c802b46ec73e8015003e01848c28e1f2351007e0629214802b44d40018e7d00c2017c06c8015003e02d40cb90df21ce39ec095869f0c9e0dd40dc40b59cfa000c06c80351cf606d436d92f5070a019a00fc0151cfa000c030805f230a43fc0768e7706d63a1c95d40159cfa000c06c80c3016a018402f801f002a05a40b8816b230a43fc82d9125032e02940af825b068608241359163233e2b6c0eb82870d15082602f90ff00c246148d483f3043e08248ea43f385020a348d243859d6639140c2c21b22a5049e2828a46812b008c00a84fd0e0d014e30784868017140c22784868007002c02e8fe7001601747fd800b0f96061432683d900be000c26c84db08ea129c31f863b00a6018402e8fcf200e15844094053818e03142f140038016000c3eb805d012a21244488ffb00ba3fd41c2823b086a147c28e80c7018a030c02e80530f961efc7d681a30926049c7b792151fbe0fcc3a3866b07ae14642af85610cca178c80343f380f20a0406b83f29123002c3534849801621240d785269093007c00a84fd0a0204743e547bf80be01747cc423b818e030c02f805d0046007c30586010caa0b843e3926b094e124c11d88bc8a3f017400f80150c3a186c0908ddc883f198429340958016018402e8fce8017018400591851cde002e0018e6900060f7485a800307ba0f643eb81851092124c3ff800b012a3a94254805f0c7e129c23a864d083e208c35787bf0a3d212602f90eb0d3b1934239c82308db19fc40d441f8952007c00a812109ae1fe417688910c7e11b421f8614812b19347474003830a1a7432683d90046005400183c308fa1f5c424805f012a419424988c70cfe231204ac01507b2008c00181850d3a19341e1847300be129c321833d00be06141ec8023002a000c1e18473094e181c23e82f280071a740c283d900be000c23e864d09ae02543058601094d02561ec81851ca6000e02e8f83030a1a7432687d71092107c45f8493034613fc21a83d91d52018447e8095202a106c85090ab000642f204ac3d91d52103c27f88bf0346193447e8095215523f602e82af1d4d22fe02f9064883f017415787d710921a741ec8ea9030a017c3e59065034622fc80a841d083e198a001c07f00a6000a45fc05d055e0f64754864d081e02548558e710cc611e4917409581a600cc03090a100a6087c04a909291630f642c348499d0201741b7818507b22122448c05f0c1e180c253484988fa3a52404c7650d7a0baa34ec1850d3a11f4858469d80ba0d9c0c283d92162008c00a8e530785147e32486770cfe23e447e423d8c26181c2534185847a1f5c63c88bf0d3a0614404851f23ce0f6402f889107c2477c87f847f091e22c2404c69d18f20f6402e880911220f7c24683db116211fc7fa480998f2018402f8c152316440c2499169043621220c2c0c3016a06140e5469d803e005428084fd023908f63eb805d047a1a748018c7907b2148c4044e7d80ba3fea34ecc7900be1a7474291e721fe46a42478e7c8d3b31e4030805f07be462c8818e892359000e06d821f05021a7444686990006019a744c4931cfb087c4244e2d86e6198a45fc7cb21720f7c85f47cb80ba3e0a11ec7d718f2017c02e823d0f963f947c98e7d1fd11f2e63c805f0f9646f4876848f0ffd1f2e63c805f07be43c4292c4930ffd08f63eb823d0a4a0f6463c88bf0f96202460ac05d20051f2e21a8c7900c2017c02983df226e462c88191db01b2124c3e58c14917f0f6463c880923cd147e63c805f00ba3eac7fe851f1f2a123c45f423d818602d41bb823c8faf0f6406290c11bea3a2471691e907ba0f7c75787d7238648542954eaf9d5e47923ebce891c5a1f5c8f44eb59c1615523ebc3df07ba002c1ec8023002a3d5c8f091ad0cc6156c8b483c50b6e) (ReplayFast.packedGroup 6 0x1ac628584450a660b0c3584d678a1a359a3ecc1f10fb12f0e2618bc29de72e446738e8518993bbe016801d02353bae2a086149dd3038c0524ee78a2214346bc47c98a320d3a0bec503010e1f240188389085605f42434ee386360c9c56a4ee18a2235ca76fc611069d3b6e27b845109022b341c48ed7809e0f1276ac63f0c29383e70782ea9da73b0c1294ed18cea361270cc4430f130e6c44e8e190f1117ce1ce85f29d9b11046b74ab183e207bc5584ec98a0e4982762c39d118d3b0e29d84f29d7f0c641714ebb8cae483275cc39d157539ee73d876108d13ace066802f04a53abe09b84a69d5308c43be4de39bc611c22f9c1090be631d2753c1ef15813a9631b833306193a7e1ce854c9d331c4c33a8b609d2f0b0c31685c696bb2d740f88cfe9d2b14cc2e485629d1f0b0c1714e8d89f20564276861306a13a2e22b88349d130b0c18b82e29d0b0b0c18b81f105c539ee33a887c8eb313ec3ac47d983de2ae220bc08f082d1f5e73d87528ac31f5c3ec85611d093a1e35e82e89d0b0564090818e9d03181427647d7805600b43eb431186020c4470445f38f121e2c35e86af05d217cc2374e7d86322be273dc6c10a99228e38788a29cef07bc5b04e718c0e0d426becdad095635f2737c39d247d1f2e3e585148d9f1b3c3bd4e69821221e2368c6d116bd3986328863b0c29397e31985729cbb18fc2b94e53810e47e424084830712043c0184d678a1e359a3e4c50307761f22722d253069938a671486850cfe353a714cd4d0d02357a6b1cd630cf219dc6af4d639ac219fc6b14d519aa219e433d8d4c9aa335843428d509c43368c70fcdbb0cf2384633b8dbc9b77368c6df867f1b81368e33d86850d02376269ec0cb026d22464488d218cf61a146ea4ced99da2fbc33c8bf299db19ec3428bfe99d733ac34386830d1236f2675cced0d0219fc6754ced9a021a146764cef9a421a04341867719dd3486690867d0d123702690cd050cf633b25e4cbfb0d062f22681c29304b13376015802d04b203343a64a558192032c52a4cd7805a00740904c678d461df260acddf08d12fe60118bf8980311640184bf9818e1d325e7c4ff0dbd2f2e31f849c978718d424e4b158d5e1e2257ec6390ae52b7614d851a95b705143bd4a5584b200bc3a64a4b897212ec68d4a45861e28f60d580fb02c128e63db870f0eba0b942f9846a946f14441e791ec91fb16fc2e48d2091d316fc2e48db091c316fc2e48d5491b7042448c48cb88b61852463c4430ef6494423448c582122422367c6cf0f5d230e2fb86629183069c1be48bf856a09ea45ec79124ae4c6245ac8b519ba19e466c48b58cfa1a1c6b048b39ab21a1c66b48ad97861a1c5ed4563879e158a3cdc6cd0f36164a449c8ad0d0e1a2444948ad915a19ec33c8cea915b340c3428cee914b0e6c92043b1876210aa451c31b1c1122861de84f2913f3974726866d1cc1226e366879a9133226433c8687179d22665ff867d1795225e5e4868717f1218643086790cfe300244acdaf0cf236aa449cdbf0cfa33aa448cdbb0cf236da447c67f1b6d221e18d8327123d2026404847090df077414c825890cf146c28a86390d39218e19e837a90c32ffc33b8bfc90bf12dc25589bc90bb19dc4b64853897212ac5f147858f0a164a141c5011b4500161418004841316c4104484d84423882422c61b118510c602d8430840300cc10045e789fa3842182c4f70bcd077e0ef8304907f141c72f473d89f62302133c0fb0e79064e03d807f1d323a5c03e8e8d26ce3a2c0c98e9f0c121804133436f8caa195c0b2802d0ca6058c065874d004108ee02e836f04760e82419c2cd069d017e2b5805e8b4f16742d3455d8532157240bd19f233a0f747ec45618ac21f6405447df953e101c2288389090d1f6600d801d0faf094c06684068eb30564276861306a91bee03d807d0f21158605c80bb04a600bc203417582ea2072133c5610ae61dfa0bac7df02ea1bec03f8079082a099c2d685b10eb21aec343807900fa2174233888684cf099c40b417582ea1a1440547cb8c0e0d3a0bac7df0cc205d4291446783e209a20bac2670f9605d423388110b5a205a233c4a904ce1bec03f8079073a105c3a986c10ebe11c423485ef08ce21240f887d90b62214a0bac66100f601e403e88b50b6216b443088b303e209a438086a50a4e06bc0e2817510651f2e13386fb00fe01e426584cd0f9616b43eb85b1108a0e6420a87530d8220fa422c67f112d20fe2aa81f111211f5e33f88e68f9719fc47a47578996148a356c1c510b1179e0ac85a484cf1bec133807f00fa179c3c3859112de20642dd877f119e21bc2da88e88bcf1bec03f80790bcd099e03f807900fa099c2c885e78d5a1e7a133c07900fa1d5c2f382668eaf01fc03c87010d5b1ab420a46fb80fe01f437d85ad0b6a16cc45188a510be1d5c2c8896f103216ec3d688ac8eaf01e403e87a10d76099c15188448df71d5c03c807d114216dc2d7886311c6238437d82670546213237dc07f00fa1bec339859112de20642dd88e90f5b233c3bf475780f201f43ab87cb114a16bc47888670f0e07c43d687a08f9716dc45247578eae1f5c2d8883e8eaf1f2c03c807d03e209a437d86730f0e1d5c297877f0cfe224c2bc888f0b5e22523abc07d00f207c413487570df9224e47a85af1151))) (q (q (ReplayFast.packedGroup 6 0x125c76981e50d9a35d45c38bdf187e359429881f105860c6c2218e408d9b004c24b867f1b6e004c09484970cfe07945f78441095e1f24769853118a20b0c18d8e7e873f1ed432441e58f92004c24b8ed30252226c0ac861d059a20cc7ab81e51fca0fdc1798315020e19243db875d073d125e0098f9f14290e7e23584431eb10e56161831b1c8104a64f180138f92226c0ac81411f3e05a4340868502522e2c00989fd113605640a08a2d088214c46d2935d0ede1b043a78b5c82531a044f6401397c62fac43b887517f62eec42984410a164d74298862f1e7e125c3b78395073e04a43af86cd00262d7a5c5c89b02aa05640a08f9f0cae187416688331eae00bc23082f303c6041c31c89fd16be1d843ad8675249e2e2c9ae8b2b1b0a366a7f2c4af13e53f865068dc78d0a287244ac8950cf61a146e34fab9bbe11ba7cfc86d1f3e3392753c1f11d4d34261ce839b1a113e961cd89c89f3f21b4342867b14653e6e7058c74892f125c27047db8c62108418a87da9e0b0b0c29884410c5e3e6a780cf051e013a2658a8c748f271e4c20946dd83e20b0c222862f0dba3a227cec1f105863e6e2e3878119fd3e5e3178f9385861b727c4c09f037136d61cd85e091d323a46da8dbe8e9f0b0c31786cc8b8305040c543f98b8210cc3a783f89f07130c5234ea79d4e2d4a7c0c52f0f511ac628286b09eeb0e4c2a9450d8a1a143c4f84f6783da24727b2c1f10fcd3d8e07281909ec314cc31685bd1ebf07fc2b2449790ce125a7adc02f08c13d162dc86629e7f3d1479f4ea982b20d42463c3f5073a04ac463876102821a8c75483549ea718c477f4337866e13227a1c39d1a4304ac597cb150aa905f60be8b2f19cb284c33c8a16965f21b459782cd0d131a2444d883315ba0bcc0bc837d057602ec28d85df19b318e428a468990da33aa2c8c33f05e115860c5818d0497012c090417d82fa1a246a8859104961a242b08b2f0af61a1433d8d431b4e34847a18d2a8d131a140be868913d5333e22085e08d131a242c88b2f0d0a092c2bd8a2b0d0a27643428a071e8627222d3c6570b4d1a260ac889a8b23164434286810cf637647a988930b231a24342868102fa16446af8f5319b116460be824b1eb6226c0a086850d02333c41982311b4a16446e94ccf84963d6c34486851ea633ec6678ce51e8615ec6654f4d9e9a26ea7a8cf5113813d6e0ac86a68ac305f42b04f59887e11047308d649eaf20cc56e82529eab03fc09d45919a820fd42c88d5f19ee3cea2c8c5930b2214cc2dd88cf1b993d4e166833505dd3d4625689f29e9b12c44ef4f458ede1d7c0954ebf858607ac75f4db58b7a36d2597cb2f02b2226c7104f31872e49022b0c15909f615842774b2f965e3d147988bf09e8b2cbc164c6811e49004e164801302152cbe5978f451e97364c3428da49e8b1a0433f8d90965f2cbc6ddcf0714292cbe340867f1b7636dc41e824b1e8a110c69b83f51e921dbc3888c51172a0b0c18d82e303d62cba054c0a909e53d2673884e49b7719dc6dd4f4582fa38a27a1c44307ea12dc1cb84691e83104c3478760815319840544f3f88861382054c18b031e03840544f3b888647fa79cc01b005e0f0a610c6190a6a308279bc3a909e53cd625c84bb13810d8e151826480db01b41b14f33864a0c9c4904f1d942a272c25b89ec863f0c8c49a4317862e254c4aa831f12d5000e00187f285b70b6c1a74e7d939a19dc4e5497181060d4218bc971062e39f278dc139056105f678e817d10da3c6a0becf1d02f93cb621d867082fb05f479686811e631a145fe4f2d97e23c9633f8bee9ce305047384f238a6616f42c74f1f8c4e18945d84f1d859a1eca78dc17d19d92f9678d8bed0a162f9278dc50f0a1a2f7278bc253069d3c561a88353010a0b6a789c083010a0d4a788c4b3097a26f2787c0b3017a07441854f0d85b600c4785c15506a11f2674d81550f913c264e084b513e51f2674d87c902a204e25c5cb9126ba2e2a16dc2d905b600c277cc0830102063a44dc35306a202143038ef882fb05f4436889a9a7b2a7c69e84a69ce339c428a4317864a0c5a44dc89b0d023c1e3428a30862f0c5c4c34e7d9cfa30a2782c6890d0a26ca781c9f907ea27424b8c31b064a25c244dc30511353ace149825291373bf40be86191e063acc12586650a2a21b43e5851b0c3e18e49138d931b72314c69c82310b76226c6d94f038f4e05f2780ca130d0e26aa77fc33708413bf633f8a1291370b0c90384450a66226a77cd24906a60a6c28b4ed38c4a189c61f47c985a618f43e483129d67195c16987310c7a169e1a785a70c2905f6182817c9d1b0ee41c484069c230c6c4be48918cf219ec708417d82fa092c4488e531b76285c3428da71a862f0c6c583f50a1647c2729c67917f319ec5094a3783820df249dc2d312751d660f582e28d63113c261848082fb2fe42828ef9049605f454f840b087600bc00e8e5309521d646d1867b0d0a2f0c2ba84cf1b4e31ac6c58dcf0d6234aa3acca170cf219dc6c88dbd178615d42678d7711d236c451b8d1a849718642d98eba82fb300c0be8a9f1d66102a0bec3b90b662fe474d8c0302aa3b4c066824b0e9a0e3c0be456189f61d6474685608a4b18e42924ef98f9e224277ac38908152f0e2278bc290cf1b1c3b747cf90ce1f2a2f6c5ed0f9d) (ReplayFast.packedGroup 6 0x225e009888f8a024932431c8f90c91188631086251b150566310862718d5030e5d2801302b2132c0614859838a218a429c67f14551f2633f873d8cee28ca0acc0130d5a056236ec443088235b22e6c441163d169e1618f64892f1edc324415982b20a2e33f8683136506f6221844119bd05ee33f8d5882b305ec0de815905161c5c6b1934500261cf428081c5098a1c5c24b44c5898a14aa145cb6b02b32f3416982cd0c2623545c58bbb051614c42d3846102b226d22d3cd6f08822b72145cd471706356c61c8cdb1a9611142e641bd8026140414584c70e2e06f49269348837b004c1698717098e1cf428082cd249a181c44788b5113206f422187c885170a2c00982d3059a181c30988d50b4e223c459889710b21b745d1868716dd1b760f886dd1a46318c67d839b1d0a377c09546dd8d0e33241cd8d208517004c14585a7838a0dec28092548517004c16982cd0c0e0b042d386dd17220a2c221888f10a61f2644e8b670f9219f45d5489d888607c45d3839b0f9234ac33e8cca911f134477f428b911e0a2c0dec89d037a2d9a44ec1f1113a0e6c63a878b0d7a25ec74289a8913b346433e8cc6911f0a2c44746dd8a62004c16982cd0582184c46a8a470dba110c4568b670d0e2e245bb889d16b522b642981f1174e0e6c45688c78d0e2722456ccc51e0a306a429c4430a62214c5f08bd3177222763178db490a71a1c3c48bc08dbb14c436e8b8516aa214c5ba488f8a622f745d98bd110a71104317928311391b7636e81f110a51b765e2868717d1169e16982cd1722169a2b1c5bd0ac5169e44785a70a6222b436e8cd3183a11144634b918c2623520bdc17b17222f345b54497892e110c3c48bc8979b1ab40094bc99a5a19e46944497892e36a25d3ce8902552dae38b8c7a96cf2dac70c8b66974b313c0094b918026131c6274b8b98e633f2463c62f118d0e3e2208e7a82f705ec1c7888b946a21a633c8a30892f19e46d24469866a0dea1c7c0130a023c2c1c7888b038a125c5d28141171621a44f48443138e0e6c234875b249e138428886791b0d21a628081c5092e35745d38d2708860e6c23487610cea21a45a04b8b80260e3c44581c50a02125c5c5867913d6110c5c84ba58026071428086a70ac12e463c489c89717004c28081c5092e27bc22187891399231e2988f9c91174d241c78013116a110c14587c9111619f43c48cca91171e2469547c98d0e19e43c48ccc85171404145438f9d520e3a24bc4d10a550e3e5038679141506f633e86871b4d05ee00986ad037a05ea0acc2df0d0e05620dec631037a1a1c4da41bd8c6228c20bdc17b037a0e3c230888b17161f2424b8ba519fa34fc632839d182a3a1224bc531118e33445bd8d33092e30ca5c5cd471706356c66d8531092e1f2461c488b82f606f41c780130a02195c5c5888b16d318747a2488b97b2231c5e4438f9d5236846a58b911ade34d42988441073a11a43b086750aa607b459541bd8026140432b85b90dbd05ee1c78b6908c205ec30e8bbb037a1a1c3e481588b9b14c424b41599ba62ea46c4815918d214c47cb44978c5e3e4c74241bd802625c45b4846102f618745dd8b7119fa33840f885310f9230a4445862f0586173433a8b6119f2125c0de4bbb979a1a1c5fe417b9d52004c785817a975b1a1c5184b8b99b61a1c6af4b699d5231c46734add989a3e5c779438f9d52004c785861702f70d440bd838e948f13447a9488f97021a1c5b446dd8d0e30dc36e8d4490b3338c3438d9e90a7214c3438d6d1e0a312a429cc1f1e0a337a2d3ccd50d0e352224bcadd069d06f628b88590bb206f2230c443088a351a1c7c5a70a2d05ee32b860508c20e341c78501084605ec42c417d8a0a120a009c01302fa125c7cf88531b591b3667b91fe8a333b8c4b144978d02004c7cf817d060b1a146e240139f3e146418285191f3e387c44784970a0a146400982d30582184c7cf8a470cfe3c043668e11090e0e4c5c381f117292e1e7cd82e2948f223c28c8013059a3c92447cf9f0a322852366c2d3059a226c0bc88628a333e7c00986070a2a368a009c51900263e7c182c88f1b71004e24b861b0a323e7c36683050cfe14645c58b9500260c1428c8e11060a1464769801303e219fc29884971e02141416f8f9f069e08c45c38a470dfa099414f8b97867a0de25c3c43f072a3142182c4970c3614647cf83050d9b113c5c38e1e860b004c28c8f9f172e07c424b83051b2614c46bc8445175a314c31786cc975b14645c5cf9f0f92387a366c2c30d9917b62f6854e96bb18fc30a851f8a7e147a344c75b08d5004e00986890cfe14643d98bee802714647cf8012968f0e9c24346898a323e7c5f886891c3d14663408f9f092e146430d844f170e368a523c6c10e220bac17181070be23dd4243451996ba3e7c7858a470f92300c74d85190282054449d86410cf636345d68dd126ba1dbc3608d85168d291e5ae8f9f148e0d444b58685028236249ae876f145a1114298874f18d12e1e31d85a70dad2d767cf8497060a2822523c7b3092d21d62608a468027004c70f46cd8bca1af417183191661125e7cf80131c3e3e7c6d1801382fa004c24b86cd10a719fc6d546cd8d02125e009817d1f3e287a0f2d28316c1004e38b801282b32ff47428c6882532c540954013913605643e480130252)) (q (ReplayFast.packedGroup 6 0x419625c8efd20c712a482a506192d219e44b650558cbe148a829c52f0a9b4a0c2a646cb8cfe25a2140c1d70502080a156c28f055a1b2a1e4c41b07912fc64b581f1143d143625c8a12840f14345f88a1680db0a3417f806d040d41461628235069941362d8853d0b453d7e3168f5ea07b4cfc66350398cde1c3281bc53d0b9e168a399c61b0e6540d60f78319205b0b0c3f34ead8c723ab27cacfbd07be458a371c01b0dc50a262e7873084ff140c1dc848080af07fc163830080ab015402b805b1f2907d68b1843722d9076606d827f03b200dc12e822505560a240fa4f118cc206325b1c61b0caa13dc3314b4b8a0a3c42557cb63169607bc557502b8f8e0e2401050299c0213f425f9027809e1202812c35f058e0d2226fc44509bd1c26027811a855b098c06b93010e120ab2811c0f501f213b2810c505090d1b9622786e4a03f05c40b5901ea03714541ba50198536096280bc5030911404e809816f02d640da809d02702e244327ffcfff2025403e5fa900ea023405c83b816d21094036838816d20fd3ffe840816d20e52fd6835816d20f52ede0f581ed17e92cd633f8b3496b33ffc5db81eb16b13ffe0f781ed16913ff633f8ad69fd319fc5754067806e019a7f2c02907893f8e33b8a209fbf2f4408d4fdb83c609426a1c1971d5110be33b867f1a85019e112806687a70dbc11f4387870e10bc1e94fc993963ed633f89c89f3f12444de4f9d811e253a0d7c1af09fa149a7cbc15f00323e5a6a1cbab011e350a7cdc07d00f640827cbc02d07893dd6017802d1ee93e4e48b867f12293dd616e838c9eb3435417c90d09eaf16c45e9429983ba0a6410640ff9dfe084c07f80c9026d06ae07d81aa9ea7011c0904ee38b5a3b8a7a6c4f509d93d16079813a9e670a7410945ed821238222f4c5e90bd935d63098d749e4b194c2d786de9e2347e42404f0b865e496a784c32f0e41395632a8e549e0b069c0af4f018b6e0ae277fd26304212106042808104e62102779c0850532033a773c59f015d3b8e29b85a28b4b13dc2d247498eba1d2276fc2ff23692d7e9928ddf16bd3b4e06d806a825b48d40964ecd828a4d72754c0d903664bdc03442fb85f60be48714e898c36185423a82f29d0b1edc3ae923e95cb16d402984f28f3b1e741248ede8f3b16c43ce48a18b6e22824ccc5b31331055e27d815692ab13dc57247a389fa1e8a212c65712a9002602b80088847109433084229cf723dc9924e4189ea149a70fc04f247a047270cc14509c1384608493248787013c1e14db585a20bc26d1d25f248e4c926d0c10102c122fe13d82790566096204cc099117d367e05c93048abb168c2ae85728853020404384289aeb181c250400581ae00123b4c1c50ed135be221846e989f0efc6274d65881600826aec1a724d134160278120983f3b9c60f8d9298db31b46824d5ba2ee086c7f1432988b20e4218fc31f029f053c79983289a7f24dc33d892a9a6701cc1b94265846a0992674c5330b9208d46628ce90b1d34b61a091509a570eac2298486919718fc4654ce3810e338a5d9cbb3232a4154130915697672ecc12e826320a12ece824825f229d055e0ab8bb284ab0a4c12a4d298cc64d540c64d2785260a5c2d14d218526094268ac235069101260248072835706ac09c4cc38cee330a67dce9b0d4e0cf267bc681142d08ee11d818d0322020c4aa80f5009e0084671c3890061330e661896c99bf38444b04ccb881614e41c484f299870c9c49b4955805e00ac32a926901961f1e3e38020829f3ccc4aa4105829e062c0d4810498db330c1ab8c6c91730b2c45c4c3f9fbe469c1ee91a888c311847668d4a82a7054c2764c058c82319430a4bdd97ba30fa5f5c359180921365f58fb5109a44fa664cf111e11331e0f5822a998b07ac98c4c7b821a00c25c6c12b171931d619f82ee98e70b3c1688030989f0eac6274c6585aa3192638c3070c29306624c861497d730645f54c6585ae00c2631c9bb09722702627c117183930fe63e835f1851307e2878d6e983b20bc17982cf0061306611282171f91305608b82f497172e2c4da4c0f8c86116c16b861497fb14148fc8031021e120a5fdc0a31c2914362868a010a2227ca42fc85f1e992fc6505850b13fd2fae8b8884d1fb5000602d8000863f25ac18f89b486530ca448e4be3936a261c18e893497bb0d741ac8c1894e304d45384bc98c6e2f225e9c5010dbd2f4607b80f90c292f362d886530cc52f2616b830c936f0c8c4db4bc5858a0b0c6074bc181fa128a5d9c45f09d9008e12487cb004512de1cb84b723c1008e5d2802311252e9630c8bb286a7092460141518c8a33aa011c5b102a2008c12485b10303028c13c41518c3213ec4694023849214dc2d885130b4610ec0438619080a008c12485b1174a0d4c0a880cf0ca60acc13b81810cc52eee33f91fa976716c43298ba78a02198a5d2c099056a09da5c8c9ef139a12b44ff4b8b934a12bc4d34b8593c212bc4f84b8388ba101a5bbc9ef0cf227aa5bac67914692dbe5f084b517a52dae5b586870cfa28ca5b5c9b30cf226da5b3c9e9095e27e258fcb1f13d122d645a89ec96ab12ec4ef4b1f93f212b44e34add9392291e33c89cc9353344433c8d14916b272c25689fc8187004c06184a9189d22ce5d689b4915b3ad4171489d8cee262244cc3191269) (q (ReplayFast.packedGroup 6 0x33244e54dd195a62b6425c8ace9b97372c6e85151a67e08ba87ac48d091e43d23a4c445028a1b321f1c4ad24821d241f1445588aa046a13fc27f0c1e26628a1c2470a8a079a8a0c3af0b0944fe3429104a24b2bcc6414fe58b9e1daa5d7c0171fc9297629a8cb293c307bc7db46f3975e29740848c0881a7034c379495f93c204244af5123889e2bd2890c687197d447e4f68917021225aa611c307094526b661189aca20b26cc499832312d1377e35e910488e311c46ef9104a23b377c1744c23925a0c8c4b1435986b2308a88dc6810cfe35da0b2caff09e104060808164a2331a146a04da9983e36a275dd0e11d7503ee16b80fa9f1f186c7c741b3832e06ca88bc4f50a453c3e77c8f0e8477195c11d40c38a92030a002c19d0009431627f90c49b17194c6c550298b6e39525a3c503168d3d5e3298f569dcf10ec7734ef380c23bca529c4c114a5379627f8de48f8713dc3e148678306219a0d3c179034d3e6e03c8f9a9d4f113c81445258ca214924dec2df1d4d22e630e88b8864b0c9441348b5937a22d244cc31b1131444e0708776a1ab046c08f804f12a93fee7fd8c6d98da0f7c1ed8ff49ff7479c8ef83e11ff53a7e27e84cd0a45365e29784af1b2d2c5629790d5162a3a7a75dc0130b6e3aea887c5050dc9365e6cb923ea21b365c4524f5189fe48e22e0c1070b8137662db88d29baf14bc7af4d979b2e1d825b0c1f116c1372e6e58dcd0b92374a6e5c5bf0b86372a6e8cdd11bb216f46eb4b558a26118c14d85e2937b26f425a8b54937b26ec25789bc90bf217c7a889e2a217140c24051098a6a3b52127c24f03cd441616282e8a1df07bc74cce9905d543b62ad8580a1d70cd4872c2ef0c0e1082366c3f50d9a163270cc5111c31438e227849ca1c316bc75d44998b5a126286fc2c70f511e560f887830e1e1e542a750d5895639ba868d13f22b20bfc86a4d099a1234341cc8d2e968b19dc5a250cf8c8a38825fccbf914653f4e7e98404a19b14bc31585e49f6f0b144564b098ade3cca57fc4eb02c917762ee8aff161100fe4b9831d134100f6019803d007e3eda580c01b005604720e4c0b903912bfe57f85dd072e2c022eec5dd15fd432648889e702122592863c0e101550f5e21a849307ad30061ab835f1999073e05980bd039d1a5e07c8c0080af015c34b8f5e9b1716c436f4d7b8f8a32ca4eec0f502c1069e07a81a702c1219e07087938096029a26fd0c7146a137c27e84c31af61a146c544df8a06277427e84df1c42133c4e644df945e13dc27e87930952122c50582071452111426f886709291e4e2458a2f09ee13f471085751416081c51083990f25383e0f78e0ea18f191427e8e209e6b198479a88eb91d60bca048c51304f210ec0484dc1983e3702862c5f70c024872855c1ef21560baa860c5b1049209e2453c7830e1e229c2a750bd82262a7207dce9b180603ec5838312a17331cc17941b5877606d2855ce0b0aa1402e2db827a9fe32eec50a89ed095627f2727c6191c9d19b6804900b0cda3fc2752c53d183314dc2be405f8c2e18dc92c8ea5061e0de402f8c1903551e4e1fa879309bd423e16281f120a208d4233816f05d141e6227827e9e6b0eac1df847f18393c76168810d05e533ce1d69016996716d42794ca1846a4092638c4af1cdd1c16200870497f7046417947478b6e2fea07bc2ef05ea03dc0258187014e140c08e46c581c609ac65043fd87fa16bc3b5433185960cc4178449b9e260d2a102c293057901ae102803700d5126629b84f2827304e409b8499093631c21e8c21f1da5002600483d081b7078c12c406781b6019a1eac6c50e8e0f52035d28500d5017602e80e7019d0fae1f580489327264c99145698ada15a263bc5770b6a39d2636d1e107ba400a631cf1d18c63cd425e89e29847316c679835719650d661ac8c2306be31da1acc35d06b230425eecbdd18d940c62978566a05f254433b894e836703640d950119f0a425411290ac9fff02dc9104fd591b627ba7e9c42b00a2141c08f4dc3826a190c25049039282240c084893882a713ec0a94beba17a104480a4a4d9766068c526488d8a4e136a2edc5db1b85048e02581228793013430c861b07120f2241ccb0704f10046446800900220f4217dc31505f620e246dc8db12d92bce1ae8bea958b2b145588af29f8b0c64491492181ce01d233ec9210cfa24da7c7c44f1da90e5631383949df3045c2828ef89edb1104257846a90ab16cc7b641a383464042427c855210a213a7b6c503077210a27b5c50124711fc61d986e4864b1f8419287f09ed3132c3354e63865e0c3a6ffc5b7241930966ff9068959740bc882816f20f1052e662814b04c91d0e0b790308863398c7ff42619ed609847b4825d1ed9098612f82611f65066e6128f8e825b3f142c58fd281e3066c0788493086204b43a14843810a020c565484190aa210411a88429ed73dac7d882631fa9014e28183b900a62662775c6510c723baa842c085010e1bd2840c5b5077e13ca104c249041241fe13c907d81c6029a83dc68120ef19fc62850738d0a2852838c95320df25dc0848906a0db0c9c49650658c32185c2c34b938d0224aa596c0db1e3108160eb821b04091f663ec8b9303d62cb23cac5f105c51a5e34b8794a0ab419430b84a920aa36ea832c4a920ca186c340905513c5) (ReplayFast.packedGroup 6 0x25d2419c0c904a620ca620c2cf1e4929863408a608f370b1c3cd46258c4a189c6204a938d022a4a3e8c5050fa147862db873482b323e40ac44bd897a284a8efc3ab059e37c284dc61b2135477611a808f209d476630c85b31ea1475e08f901498df0b1463751c58cee1a0462a51bd838a004a8dbc4fd09b146d60718792a3573b8c37a91a98baa1012107cb07041d46965e8811c8a1b14344f551a3926e465e33c8932a32303e46824b458cfe2d128c4c5b504f52c8629c853b1be10a563018312841f083c14a827489672c842594dbd897a36f2607c6190ca614dc6074a3b8d0228ea6d5cdab13e944964f384af13ed3e5e1d18bfc9b1f13d43314b5396a6363a0a9c45702a5398e0dd837a954f2a9c7cb85a489e30b2c731416582ca03d427851239c4e1852836d06d12c5447630d86150cb6120a228c61b0caa114430a44b3961e12cc5894df1823237c26fac2d31bea0d42813d0270905188647c8620a21b1a046d84a4585a6291474d4a958d022a5276aca13096627ea6f8c111006136ae25789e4993f19fc6d54c6f8882042488e846a8d2f1a5c76a4b5d88b22d72617c0f5023919ae2218fab264906be25f912282e706bc0b94591822e16443354c1b8146141c0c64c0189fe37c2579cabb193d174e2e885d3019d0d5e1ab8c1b06ae30046374357a24a0d5c5798c2e9c8b0b1c11a8e44a1c3142c46c50d783c6095a86aca3d0625434619189568d7714c435d854e8f3708d43cd4e33858638ca722c3f5088a051472284e4a19b25cc1908922a173406c28b509b889e2d72811d02321a9415e2b7830ca01306a409e4ff58a0a12240c8804d057d3a8e7518ff49fb7415c8e0841123713df62ef851a9037206c0c74f5ba4d2063276dc2bd04e51f0e76d87c281bb037428b4591822e16427acc60f0ae5164630985909e6b385c4854f2596020bca22fc67f1a21000e001845e9e2b000c85c4d7b800635ea34bc0030d2d147e001851e96bb000c5ae4f0d80063cd2602c00318091f1600187c49697000c5a542db80060b6a74fc0031e19338e0018ce297fb000c5fe4c73800631ca627c003189d30760018c1c98cb000c6324e6f80063c52292c0030a49201e0018806819f000c0674031800600c2713c00323f1388e3cc878e9c2f04244ab4df583560c3a6f8c5b719e937b66ec90e101852e0e7a68b8309dd0796297862b03c9040e08184ee9a4b16dc91c4ccf8cfe2ed224bceb9092d31ee2db86de98f314cc70b455d8a7a1572633c5071e492aee4368586868f0d1c67f45e195921edc2a58aba830316dc0c04347a3461e2a153c53107ea110c1ce82a71cde17843b0834718cd1a26083868895fb19fc692487b80563d6a42bc445219920ae4018498904718540eac00303a91f3e28a860509ea1f3c275481b9aba064240ac5b303a5204e1d3910a901f000c0898c7a840b03a410247ff87ba46022b1c5330ac5085686882151eb2435a3f9c5b30fe51fe62d787f389fe33d23f6c2c305cd1f8e22090de8fbb465c17947b3822e1ecc30990208fa3045c3d98613090511ce8b7900904364642236c2171bd9031e84d8f7d0436422a062c61b012b13f491c400388da000c411406189a24962001cdf500c2000c18a84d10fa101866fa8003062a018433f847280c3000c18a80611be21f8a030c8231056000c18a84270ffe0bdc00183152436133425487f30ff21104030857515fa203c3c4881480c3000c18a921b099a1fe440d84270fe6031c06280611c46204c3ee880f012a389c40a85df0b7a46223eec39b0a5e4432263c52f199d11ce42b8df1064221ea001c4730006131c7ed87d1a43620aa263c003098e3a7c3f68335066615e43ff87f90fc611042bd88130fba1f42263cdf5098e31e23eec7dd1c62203a74fce9f1be92a9e27b8aa6a1bb086c86e47ed8fda206a8cbc613090d43e62da87329057206c33c882aa11f465c87c50838146402a7d9c1172042184c17847ed8d0e1fb204ac5ad0a6e185c91c809509e5087610e8fb2a07718cc2104d97873a365a3abc4fd0ead407627e85229fb713446fa4afd80c214f42e78afc9a3712bc91f4c25844a3f425f3d19721ed1aee3c0878b0e461aec35e908e97cb11442064bb58d02346a565c43b0a2d0a6e231851305363f6a54cc685197d2a3e16382c5176905c6282848882db05c4612416b82d605bc0b6908282d740540b5903a95132a3c5448511153105c6565817102d640725efcbe517be2f9a8d1c6bb04c936f66de8a4b1a990f560479014802306240099268801b0f540974009802200340045133832e06848994dc5869e49a2678ccf10d0e37126d5c6811b553b1610391f2854f0fd476242a185420a9c5d4519f99fe19d43de8862a33b124424791aaa32f465c249848f23ad465e8ec849123b933562228cd4a20319fc645445f8caa185422f845d0061211e4239100a32b16dc0e94b21895e12e459042a596862afc1528af887ab10dc1ea517f88ee48aa743c1ef1d0e43328bdc41d0eed104e1cc8412a29b12d44fd5047a3f636f46c484ab1abd3b862d88545048e168a474c8e91b6d36be25789ea97e74534823825f22a9154629781ef0aa12f7e5f9851117bd2d4e7708dae95934db4324421585fa08524dec9bd159207b40f78b52a2ef24540848968a2e725dc4c384af12f145c621b8766a2db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f3c0378fee981b0f7487f4b21a00e40042c58fd88b97015c27885cb16562c845c884a915ea183c305860518192e4627e85870772156c67a8b631dea00821a5c32f10860d2a595c05709e2172c27e8b2b0fbb22bc02487dc96572c842c285870b962cac5c84c0d89fa1f741768e890a452e460a68ffb0a6a13f43ee82ed1d1218e44454b2b89fa156c1d583bf19ea238423e83729643172c27e85d906ce33d42c3855b13af46ec7328fe68b97172c47eca15096227f2470c32f183a2a741a548cfa38e47042c591988b97172c44545d9915e0bd22e5c4d90ca214fc2c288cf0bb2161c2b785cb1ff6462c801855b1d1a2d8c8b491ef04362c822e5c5b30e6914fe457804905e6184c24244f189e212a487544f18a7e13c22dfcd9f0b96072c234453f866a133479589d689e343ac19a886d0b7e18cc234837901d2072c05e85cb035214fc2788e5f0c5316ac1778def05e916fe19a846906f203a40e580c90576150670985808a7f184429f8541069337c4178405780ae12a445a8c0d066a36d4210921b0c0e18cc5c882f106ea22bc1a488fd21e63e7c8df4349869247247f543498b7e23842e484ad1b01015e87280571396439402b834916ea439402b84d7222e161c8ec862913d92c8658683f5165518a64fe89db14120e5c79883f51e810d268728a3100af015c4368a470c51015e314886d131a015c2ba834908821e244f7c6791441015e314886d131a0cd46de858124260fdc1bd81c700ea0d9c3f9899700ae0d2633c89fe80af015c1a449978cf2262202bc4410c5e0b1c02b835f145214cc2de8c48931b19e44f746c98cf2316a1a4c98d1a1a265a02bc2c700ae08d41a486c90e4d015e48d805712911b263af86c9164118a64e4886d13f636f44f58441066a28cc4c287890c5228743c792130e4a0fdc4a68ca1133518a631484410f123a5450e857514494396872833514620cd483950e5a4be388426990e4a4bf134c92f921b20e5497e90d8a30a3930f7c8df4c49879e312263cc2c718f1015e29985bd00ad26c64d8926f145f28b45158335145e12a490d925e945f0cd42bc92611456486c1ba91c91446170c517526189a22cbe9308a2a914b0e6c59788a4a4df26c401d8a2ca4cb374c3428db8a4c7384c2c3403b807628aa709ce1308fa3c4a01dc03b24c31a1450852139c263cbe90982f4807700ec87549d7866a1084319860509fa2bd48768cf4807728ac26689e924c200ec19a842713f2271c4eb8d0d14450f8e1cb83e2807736f419a84ff0b0216cc8ec8cf506ea4ca401d8f2ea4c3497c3198514a4bf19e45174dbd866a1c82686c397079e0f8a525ca4b1b7a3432712c6551c4931963e28c6510892f5655d8bd499a712bc669525ba55a14aa92bc4f5247149562f7846e9e6f12bc24b48a18b6e0bcc45086111e6d228638e82f31e2a184445052538f5604ac083839311d53d7e29985c91ebd189629984430c49494629984431d2d492e27b87f09c4b16d430c8e24a493186491fc6551c49334e669923e9a5734ac3ee83bf1839491e6a284b51a191d2e0a3874b04f5479638e8e1305de0e941db8c7299a73db41c9810723ca32ca0dec1bd19a54916298854ca3cb18441794f139e261c748f282f31a560efc63952438b6a33d2920c5b31ce948ce38e8f1d05e6184416788071965481e90389c8a45f0ecc8f2446588ca21f2916d1ed1c2548ae0f78e8ea45314d47c751eda3be0bba7d9c4db09390816841820503013be67d98ef9075647b2681c2791a0609ea7b1c075028e22bc7b15227875631ca462c8c51349487e108801b00e5043e08a810f0f892d3641f8ce30e8d2ac65588ac503da2d328bbd17713d5487630391f096433cc44ec856313a9041609d813d01fa041242ac99910aa2c8402951e5905e35ec659861117f5464627a91e49bdb141c6f6499193221eca8bfc6070a293abe77c8eae88ef11dc8c847f98ca61fe21c5c38b22fd08ee32d823a9a3f2aec68f4b4788a62d1a022c04525b1206e32c827b026209e2022c01906de196c32b8655008a011c40d40918122168a02fc33300bd015e31680569c1f0c9c707406b843601aa104c5b10411485e8928a2680db06840364f138e3a3c326bdc71d1af50b6e78982da8ac718ac2b15213809e1bfa6dacf451b6a04ea627c117024d264677c8c4e931f263c25789909eb318147ac520d8142013c215520b8c7e18442b952098c22181c3098391035a15ca101c67f1b5d007e00f8202a2470e6c1cc89ce954f032c553451f8c72194428f4af78cfe2bda1c6c615071a11dc1e14f699ed2179a6dec6451b79147e28f9122a40f12ec4f552038f4633aa8fec44521bd3356254852b1fe1334e66a8cd29ed30ed41d18df11c4e3da23b4c1c50a021da407a818ca3f3132c44751f58d0231422c8c4cb111e1642613c985064224ca57bd1f515ee0c8461351f7978218526d7cdaf13f52a5633f8a94a20f1a045f74aa395460e1a80fc2c3182d403e2608a489acf0eb42154b539ace2d4a204c407081136762998d9c8e87403c80f8743220d47ce299862587ea1e6a311c6230c493abe08b8fb305e20ed41d18c72910f18fc26090e282af221c48e415382a6115c0ab8eae88b3116424e51f18c2612728f6c2ef05ea044c639480f901e0bca8f4c1bb06f947960df85269e4b0c844c448df91be) (ReplayFast.packedGroup 6 0x156195805519f616940cf8257153e3e6c02b842d042a3fb47fb82ff053508563b9869125ae085417f889c842b474c1eb91cc83ef0ddc293419b885e3e4a096c025062a0dac2e589b0804b176401240f183560ac206dcc5300871a14634402580860bd401d80250b0e42148f68498804b00ec17a811905de0b3c784865321d6150423e847b0932362c36f8581004a0d2430886130722165c72f405985322c2477140439e120bd401d80db004a0bbc02191df03ee13f43068cf502320b3c1a483a70b71010e1bc82ef0c0e145406d81f71e120fdc1bd81c705760a5c066803b05de184c57a82f50e72169426682cf04ae161c42a8a9f0086271c1bf88ce808707dc01d82ef0c262bd426680430e7a28c2021c0db03ee3c241fb837b038e0aec066803b05de184c57a82f50e721694266858710aa2a7c2a4829704fa183439b855d09520b3c12b8db505be010c33f84688087010c10a8930808713c4078832d033604b4021821905fa0162278cd0d123e19fc278455d9e121506314837889e313c417e891713b6253c047904a89e3211c53d8c8d16f634d411a814521950dfe86689ca865743ec6068f98804b210c012421593060c8451641f780760bbc16782f50232036c78483f7004a0d2430681f723be11fc1d38b6883ef0bbc309803b03ee43ac24086611ce907de177803b059e0bd408c80db1e120fdc26c861d0c1a11ec33182150c8a095c6da836b05be0dfc2dc80ad0a9215d410881f7127e01bc1308229124507de17d8c5b1f7a3dbc10c81d7007a07dc370866706560bf47cc437f8076136442a858105de0b3c78486111a1621b42df40f78aba45b206dc03b01b61504875858481b700ec177860d01b613f472785d106fd036e01d80db0b6a0dfc07b837886ff43ac2c340f785de0b3c784803b0b560acc17a81190c0e11f407b80870692145490440f78076136410a80db04da0bbc1678f090b5636d443685bf01ee468a10ac4f1007503de07b8219044e3f3a07bc2151306343407840db85de0b3c303860d0c260fdc30e88bf01ee09d406d81cb06fd03de17782f50232184430682b520fa03dc4cc8c7b0b0d1bfe33f8c268ba31334931434998e60d222aeccc911f9139e27e866288d30dac59589b08713008436f429b92f22624288897a816b3f3c1f09180807702d401d85d900920cd424c8586816b11a445a84d70076194c30e85870b0a3a942d684991e5e02d41c4837719ea139c17986130c0e1bfc14d855d15a2174237fc8a10adb444c8c444e78ca6293470f856d0832118a05ac6530c3a2a745268e1f0ada02d42314389807611a42c38585093216b445a84d70dfe2b441c4827b09ce0bcc303855d0ba315bc2e78ee715fa2d92273c03b08d2161c24c8ea50b0a194c30e8a4d1c3e18e43fc8e20871300ec234858709322b441c485850b5a3a9445a84d718823c24329861d0b56198c20c8e1f05e6181c2b985d1080a139c68746ff88d2135c29486fe9a1f068c7c946ff807611a42c385ad0b0a3f94710446998823c2401d833521d60bbc17a8f2f09a6184437f8499002e160423481c7037e174c685ce5f0b560de226ec5a309ba021c0ea4ccf9ff63f22612c1ff0e852d965d9891a963f16ac1be4afd95fa38d47df821f22ad2bf68ba8c252291293602791a4940b013c1e3489d913a261a3ffcccf13951d563408ab88e9b3f3c1ef918485f31d347e8428f851e0be476f90f085f30bf417c90f6851f2d948be4057850e0a3c146919a807700ec0a38057163e1764457804900ea0cd41798a9d188239d405c80b701ca039c26b858704b216d43aa8a4c85f71ffc7e7403b80ae0dac502803b21d6015c7978ffb05f5281618a88531361162e3408a1085f72bf4691403b80ae135c19a803b0b163c246208f2f05de0fdc17a8613140a16041088dfb0cc245fc1bd873905f5281650284d7066a0bbc3088f0909a611a41bc81c70c52342a502c4d7066a0bd437f804b05de184c1fb8c411e12162c02b803b117e1984234886d06f21ce431482fb89da260c17d89f9269e2812685c7031cbd341e33f8b3e990310ac54f4c31805a007408e4c2d8a2a1f22590c6610a45015e02b86450b0a33643e44a758cfe24ca3a6d18307ba461a0e5c0b9039501be037837a839703240e5473f8cfe30c22c5c7211b69034e5a18685166101be074873f0395015e02b858519b2222a02bc057062a176402b831505de181c03785812036034a114c229044e088489e40d386d6015c18a82ef059e1c8410890eb0c0e183430982f507ee187416f846906f21cdc39c80e92426134c37f82bb21ae148400e804f09da03343a68b211a1a034c49140f19f763f0c2c58fb080df43ac254836b00ae0c5417782cf0c260bd41fb872105be157c2ba84d31b6a1bfc027804b1a1e15bc80c846906f221b42908739052e06b4276842300de03c4491822704323a8c7d18a751902051468340f1842a342c33c8c2c80df316c0788fcf043201ba687c057062a1c8417782cf0c22181c1bc85ab0ae503c67c58fa11f723eec0788fc09a1b089c110914b2276162c8a24d0b9576343c68f8d0b1e863462650c31506f1316e06982210fff1ffc8c24033806a00cc80a4c49960619e4582412d825a3f3260ecabb15b90cb67eb8ff90b163fca069c32d0cce1a7c069905b07ba4162037c8171f4e)) (q (ReplayFast.packedGroup 6 0x25d44bf8b1512f905fe32b8351069e05fc2cc866283ef0dd40ea859d0b2a02fc0fb432d8882414a195d00707be47aa17ed07f04e90bee33c895085f3285c3428a3285db389c7b441b1942a06c44da41678ca6059a156c6551b1d0a6e32987348527099c1a8428d8baa146a13ec6851af232ac6298dad1b2636cc16381e5888a0792119cd61097236fa0fcd35b1b2907de2a184dd2462178a0ebc39d1abd06ce33d8c508337307c6e08da90a1636320c5c6811df903b633c8984803f007c03a80e501d9050e31f8fb2827316f46ce412d92fa1a144c2410d937626e41ce89c2803f3c2400f403b884e161200fc01f05ea0bbc3038613007604341bd41178cb6195432c8653004240ac64040b5816a089c1109146821b08cc25341018cfe28fa05acfbd04323f3a02bc67f1579015605a82f8803f007c356805700aa007c19a803b0202136c08b8a730dcd04066278c6306e5015e02a832f0076195430586530c020404010405580aa007c749819a80ab007c356801f0336264419a84db00760cd41a5801f00aa04e430e810d022e044c17683c316ba161202ac01f0d5a00ec1978335003e015c1bb819b025a1ecc63184db02d20b7c47586610316099c02a412d8f66136c0898e750cc20afc0c68267093d015e00f861d0336015c096855b174d04b602b819b003e0d2c19a832f0076264491e84db028604b4179414393223ce491e861d02260bb43e286970b09015e00f86ad003e1ecc19a84db00ae09f209cd21d05e5015e00f87b3066a0cbc01d810d0d5a136c1be80ef093d007e19a832f0076015c1bb801f0c16194c30086550cb60084080849d0b0e04e41dc888c8273182432c84f2820334f4016840a81a328741cd89ea80670d7c48c401f8696066c0a181b305e6015c1bb83350c3a0a4c26d80d10ab6198c00f80e322f5007e19a803b065e015c1bb819b02862a741a581b305e60b3c58f829309b6034430e855b0cc613d408085850abe152416f813904b60a6c7c9803302da07dc3a18ca303ae07e4146801e853739647c941398b0a0b4430886070c2618749058703016e04e425340d18c220342149c14304fb0bcc30391f1007509860fb8e588287066c1a5833500760bb41308c4104fa1fcc26d814284fb00ec19a805703360bb413083771c3e09f426d841f1ce909f60cd803b066a0bb41308e1f199d09869148584842b07fc48841f5801e2d5208ecbeb216901b6329853d1f1d015e01d806d0336015c3f985b310aa182c30086090c1a13cc17983bd023a03cc2534057866a0cbc01d85850c7e015c179861305a20df407784a683b33ddc10b8f7881a3107c279405783360cd403680d10b0a14d401d863f097e31041b5861d05be0bb470f849909e631dc32c8615234a115c025805704ae1c5c73e902f04c230fc40b81d917e50346197803b01a20bcc168812c81a301b40cd80d1066a161429a8e1f164213ca068c03b09fa03440d7406d86960cd401d806d0336215426d8c6318820dcc0a1c61d24820ea41de8c7300620bcc07990bb11961612036c33500da0d2c0a184db033606ce7868d2a83370cd42c3414380da0bcc168832f007604b61be80ef1ae901b61a5833500760bb403684db028620bc08c85851cea196484d406d86fa219c197823303960cd40968c631882387c0368afd0336462424c825317662adc55c8ab5096e2aca0cdcafd0bba474487e918305fe2b4c3408ad8825b0d2c01d844f105e046409687c50336156c1be92370076113c096882f069604643e2819b205611fc67a419b89021984279412d80760cd42c1863f21c500ee01d8025021701d40e080ed81ce0df2049c9ef143900ee01286ad0075019e0e28526807700940338335007630542694067804a00ec26b84d9038a1414293403ba1d600ec012888f01ee45a48e19003044e24cc342892a807700942c387d1116a0dcc7498025065e1f44667923d027622d40b482df007601561b59003220645a485f803701da042c35c80930db61a7c0d98067226e0ddc8d6403b804a161c3e888b506e6333c2ad8cf509f648f430e8ba70b0a0d2c08982ed0716149471040258076009419a80550a7e46dc3ee406d963e072c1064057859a0d4441989dc80ab009419a805500ae1ffc80e803a80ab009419a80570b0a015401d801b005e2384167861d08ea3bac73e40578076009402a802f0036238402b847d08fe0cd42c3855b01a203dc03640d1866a161c2ad8cf50ca62e42036c61d1c59015e7fd8025066a161c24c812d0076215402a801b0b0a31dc0568e750cb2157c2ab802f11c20b3c30e84751d1215a4775857103ce2d1402b829305f60aec068806d03363dba036c21b033607d482287672085015e17d806d00ae087c8d3406d85f63ef410b8c3e80ab009401d806d00a907de0b6821b0e85067e33f8b3a80db0d2c19a8587077e0eac6f888e080ab00ec417802506960cd430e85870b0a39d43308d2b02320bb428f8e7d004a0cd42c2861d00760d2c2c38e750cc234ac17686590aae046471386150ae2187c24084d9095220bc6f883910ad2215463b80ad0a3e157c24c832f02760c5409686490f7a1a3417d832b03ee149c02a80571ede3fbc17f88de80af0bec1ee905b030a30fc8b182ad23d5015609d832b07060dac02a873906860f948e782ff00da087c10d88df2081) (ReplayFast.packedGroup 6 0x334c6b544d39802263c31184d309b20f0c292854b8cfe305a292c3210c921edc3de86930a4a32b475c8c868a4b3d844cd44d9992a32bc6448cb51b2e326a269c6230c3a16d48f282ad062a19243db87bd0eba1a4c26984d919a6494c64c44d9992e30247b08c9289a732546698c9a898f24d45c98ffd0ca202541688c01000607dc6838623003e131c2698b3508ea1364220867f164513661639245073a2492269c5e315cd131e683861d0b6a479415683151fd211d42598493033d12ce22185cc892714cc86f867f0f6e36bc43144758cfe2c62168d17f18e909465348c69186611d462641f7812a00942bf41258cfe36c2012c71d1e2648bc012833f2459036e3408c348007187404a85b104a2495c0fb8003024a169416880db092612cc17a8c38896718742d8925720520cb616390471c521a142698db31af20e7419644939afa354a06dc2d1024a169430e80950b62094492b81f70006036c30e85b124ae40a420fc2c71c520c1420f81d79b9a36240eb84c6883f1a142698db309b235e2182c3051b590b4630e80950b62094492b84db024b07dc04a82510c3a16c492b8bbb012a094430e85b124ae41ec04a82510c3a16c492b8667024a188c04a81f704a218742d8925700060b4481482f38c921edc3ae867f193e3ae420f8d310a5e1f8a168c61d0b62495c71441258c3a02542d8825124ae10ba001c5b10c3a1c7429b8125093216141db83a505fa3c546398247020e000c30f8dbb1fe216148f2831505e509460fb809505a2153412884db143e172c13e84b3092616fc54b44938b960bd482385a508c214943c78f4b0d0a36cc6bc852f03fe2364246856685eb1744622427d89b6172c2308493062a165406d85a5058e09f46d9852f0b8e1a2417a44938b2a149438d878f01b616947a5849304fb09f43428d8884fb16947a581450a16236479f852f0a9609f46e64493858e2cc46d98d7903fe14bc2b3830309262362292c5a50eda149429790df188a31347668c528b9716942308d571a9e2a1461c8d470b96352a26dca99195509460fb82d1177602540fb82d10a9a136c64f82510bb1199e1908b928bb3188c32487b71c521764549852f0c56437c530462b8886110454345d98c4619243db876d0cfe1b742ec90df18a2312c7668c428bb314bc886454d8b62187409285092471136e168842f8cfe1a0465443c38cfe325a168c1f70c3a0f0c168842f133a287c24bc9870b4a118416384db242e14bc2a689ed073a276a217c2d10c3a0f0c0fb8623085e15b42ec91730dfe181c24b873e8c0f19fc61b45d98406176419086070c5319fc58546078cfe2c645918d971675176616386490f6e1d742ec867f083e1b747c045d98cfe1d7420f8d490bb235122b6c67f143910be30e83c30ada178c2178c091816304c6cb8c06885f188c30e83c30c0e0c84160898f085d178e5708ae915c6365c56f442f885e19243db85e30886125c3d4852f190d178e64985e3191d181e303831505dd181e4c786230c3a0f0c324867f0f6e325c75c8c8a8adb19fc658442f9922326479b8c8485a3187404a83c30a6e1264217824705a2007c8f283e70a520ddc2b642d189321c7463a82d1100e16120fbc09503ee15fa2f1c4451f01177624783028bb314bc8fe41f7a45e009419f81f705dd16962d28c450c56317a2d2c62d0c5e360a2cbca030886171c50d8533143102568bf80948707476467541f7a10a07dc24c434b8c461a0433f858b1c5241ec1768ca91b621b7463c425184a22e4a179c6490f6e1d74176d11b1eda38a2128c32120f5079e24c81658766161204ac09505dd04e62d28b42824b450424c4119845a165c10940958afe168c179861d23b20cfc04a81191862007c18a853f024a05941c18139145d059627a8165170613bc3028aca82332c0461891d90b5a0ab41284095803e0d2c30e882f0232025417683b30f8a16b42f3860501ba079c79985168ba312ac62944b389662cc459284ab1635172e29790e08b7f12ac54645a58d0e2be22d1c18b1b75165e0e5837c8b2b2aa43428a9689a7446469c413989a6245c513899d130e282409c894e8a7f032429f43838b2a19fc1c145958c4619243db876d0cfe15744298a0707ea27622b8cd5907ea34ba2aec9eb140e266c56d89148aaf0a2c45942a799e22eb46148cd119c231f46738cfd1716336c31782a68a831a9c4ee853f81963df2292caa11b06366c7668db28a27448463e4139858e051409c446988d23902276c39713a505960b284070196049427641d783ae3502278cd831aae12ac6d944dda026403480a44db89b6261a234c17908d2145226dc99d058e136a0decb71185233e46688c7d037a339c67e862d23e5136e4c389db144e27f44f6862d09b314bc2208e1a89a7374c6a08c691b122ea45548da51c8a32fa23ac5bd0e9111a63028f4c8807100c2ea8462885f16c417e85130b4600748d44251a35609442eb851a851b0a3420240f181e20d42216d247095e12ec688441f9a7636046388d5487ef1e9c46b43d78cfe31721e1c5af1ea10a6e2d7829a874f032478b43918cfe3b521c5c3a31be10e0e6d78a30807b00f482480371ee106c60d8891683eb032c0fa42ed82320bb20eac54503a90dfe43e8e57144507de1df922683ab07540fb808509b90d2677a8aa70fbd0d0e4bc89771302))) (q (q (ReplayFast.packedGroup 6 0x2ef4118824717d2201c0a283c3074a2f84393875f1a3511a65eb8a5910562d440478468884719142c284230cee19fc7568c6a884719142c2818b059e189c756867f0c8a358c73e88610976108a1a5cb190bda28fa0c5c34b0315136e073827a89a71a045ab44c78d0219fc5ca44bd8c4e23dc75f434b86960ecc2f3860518590d2e27e8619069616d472782ad0ca6332c010434b8dfe0d2a259c1570642107e1938952869719fc16786190c8a12cc490834b0a6a0564499833d06ce12f435e87c10c92107c7538e010c7e3f7a25ec94d12d23afc4c244b3859e0a2c3228b96892f0b1460b4493897a2ed2211c67708462aac63587b70212228a217c2c3063610bc1724469823e45dc80a4461a0f60c6c43187b7152a1c3c18d86450bda38a2217d25d10c5108e33b864918d60c6c5ff441fa29a27221f2c68119bd0f5e124809086af0f941ab43c388b60e9a104c209009a430218bc49907ce0ce418b91c2874f18ec5e08e60874b1e441a682c71771096617e8793017209621c7d0d506a10e0e30885390a76203a1a5c6450b090b3e32282ce865b42747bf821b21190bd66ad915885e33c9449b42d18272222a167c139111604e43e442a58ca6208a0a9c1530549090629e85cf1cb9075e43a8586837b0da4211417f89fe148a09cc83d000502560428081016602fc76d402594120fd44ed40038e2e000c1668843069e0d440128155027242f41228e9f0a2a18e404a857e8273000c16680250c3a04e4009851b02fe2a7209cc2d10d5a00960018a9d059a0b441a781bd048a0d4400f8241004a075c617804f027233642bf41399966180c28a4025800606f454e82410f9e0b341a7824509aa009409c4241859a0d3c120824919b21502153ca41161a023c55f41bd80060b341688a9d037a168a150c1851f96085c7ee41bd86a21f3c4ee81a7019202dc6fb4139827215fa0cfc53d0ae5054e1508d0105420bd209cc2cd108618745fd81110a3d034e1a883a7081902566bd83a50b09000e66c800280af175c2ea80ce80870b3c63a40038afe054c328800300ae13ec67a8095132216b409c80d309b606f402181bd1c52169493286851b9a067c6c441bd8b4a314c6d98d4f1b7235e40cfc44109a5054e0a9857e82f708b41be4153800602544c880570ca213ec67a85ad027210bc33f8c270d02188c6bb8c511a9a36c46db8441092504e631d8152812b000c356800300ae0cfc8bf846905e1015e02b8a3100ae0254839405799b2000c02b86511d2615fa02bccd900ad037633f850c812b0254356800280af15fc04a801f0aee025400f800300ae264406e81392466041c85c863b069504e606e80570006264419640dd80ae000c4c88b9301ba19fc286813882871a045ca41398d02364462883210b5a218c3db875d24a503760018057132238a202bc003012a1c5c00f85910ca218745d385ad0c4616d428081c500ae04e406e817b07ae050c892832110c61edc3ae876d0cfe1b746cc8d3b08d617048ff417b8cfe37220a1c67f1aa9037606e814313061cfc29991730cfe2d6c6258c27046a0fd43c2886282870c84429867f0dba124a06ec0dd0cfe34ba06ec60702f619fc2998d451a9203745c04139a2021c5c328861d174e16b42da80570786152c328861d174e16b428081c5064219fc65d8ca5193a12bc43187b70eba1db47b685c11e75015e7f4819f0c52188c09c8ffd0966188c02b867f167e47cc5944139962e2adc5678b11161e14cc06ec3f5088a1e6a04acceb00060e3c14581bd027218e45f1833f0ca218747b58c0101ba3c0404a41398272000c1c1838f05161c5c1534139800606f41c1828b17c60cfc09c814309aa3fc48e14143a42215dc0a1413980060e3c14581bd0c722f8c19f86510a02393c15c80dd012b025409c4383867e3abc77c8586837b15fc1c1871700060cfc77c838f0516107c5d681bc871f3ab41c78cea883f47942c2438f800618747b5838b8b5a15fa001c71700050cb633f8305a3ea189c340858b1c522e546d88ca91b22189469b42f585462dc2179d22f0b0909f611883f10de90946254852283ef18ac53e844514fd075e3fe895507162b3208cc577003d025651885130d0e2dc467e82a3046a464a001ccd903ee025417981d70232000c61c8c4518be314c17a8c59162a09f48148c32800702540fb82f303ae046426d800324ca169426382c704a216dc72a8461143e09f4823853109e216f442542518b4a0c14196841e83af0bcc2d28003098e07dc04a8651180214fc516899d04a2287c24b84f502060fc44c382c703ae28c426c921683af14940eb84d91b06176c1c745259aae357c26cc8191c463d82128c99d0c3a16d415684610b4a289c29984d304a23112269c2c703fe14cc3bc85bd14610bce26981f71776134c83d81f7098e000c2698119012a10bc714862306420b1c17986490b6e39543da85d90b2d046626382d103ee000c04a86510b6a490c26a8ff10232310445f836915fa0ad48bd87bb2171134e2bf8651012a000c0fb82d1003e131c2698c010c4618742da91e5055a0c5426c85250a9a45cc32487b70eba334c9298c3c8a9b153490b8b850886124a2a6c5b50c921edc3de875d0d26334c9298d691ec235b2292c2030cfe188c32487b70eda35242b8855c89b316d43118b670c921edc3ae89e924a6) (ReplayFast.packedGroup 6 0x114c99087a30eae2bcc25d867f174512ee3ca867f0f6e361c25a886288a70ac4281861b0cee16bc46984bb08a619fc4a6445383e219fc23482e30e263ab433a845289770ac493385af0a061e540f884bb0cfe1edc66086491f6e12a41c9901724b6074a25dc1f10bd1090625d84bd056219142c5867f0d022a547108e290b5e062c18b91fb206e0a6412044bd859212ee15884bb02b3056424b867f1702062c5274159856213fc3ca867f0f6e0564128864889770ac44b383f790ba0fdc25cc493092f13fc12844938cfe218c5ed8be90f6e110c3ae917708d511be90285e6859b0b343cb4469858a407a16cc67f0c8a2d1463590352689093e16c824e84b3096468143d3828a0f4a231c53d18090c5e323867f20f62e5418b8db087cb19fc65488f907ca2b22230c6cb064e29d2229ca2516c22532086d123021909a63298268849f1514127442f897e3a2a216c3192455108e3288732883f114c409440390da04e21e1c4f720462b321dbc6771faa396a1d5c6771fa90e9604c8271174d0e7e26a8f28872b3a0428b439183de40d424b87e686af07bc38788a7263248ac379428d99b20a3218dc2490f950ac63e48cd905610c5e0f88e3285eb1f3c44d82f50e8a05840158019005a3acc16d4305895e110473f42f582722e5a176c61b0ca616c427342cf83de2d42158c057051b19142bf426b8cfe45da12cc04b04b109a68428499181e050a119c18505423ee2095cc031d362c1c09541a98c8603c20a1c3bf07563192095ca3d056103760d482b080af015c41e87c88133071428087691eb502461f3852a80af0b3c2598057011f19fc4c24057872a2e4c0478057072a024428280990fe20e4204cc67f0925024606e8395011e024402b839f013216d4665802121f1043e2828cb3021e2b9206ec39500ae191406e84a912aa0ecc664868b1c41037602b808f0caa0e541cf90f9013312f426340918c8a023c02b83a709320ecc2c28ead1c41015e33f805704660244254808f05160e7c1618645111e292c8fd85771c52189c25c8db71b2236c422181ff0a661de42dd86d711d1024633f808f00ae050c2da86190466332c313864900422e9c3db875d219e02441c98cb30c0614d485c40918c8a1a04714812b1b21015e0a1808f174a037432282cf011e050c2da84990726008c02c86270c921ef4346805706720c5c2c2874b1d5a0bd41ab91790436456a02bc233059e023c0a185b50a6e12640488023210a0e7c04c867f0c4e19243db875d0e4a090c118839304d20e94812814105da39ec083826b0376015c067846308060a32135c18904d60df2176cda702563582134cca50256325a119c1431c4a023a0a1c67f046609a41db83c3073e19140a18305097a15dc52542698466023c1db828b073e09a418d84bc84d3071428082510c4e19243db875d0eda19fc1344233873e0bb420f84bd095219dc33f82330d1647ea20fc4c705db023c176828a87871914167808f076e0a2c42c801284d32e8c5bc8b8104d22e3a1dbc08f074e12641c9839f078603741db43c38b5a49221dbc6270c9212f43db875d076e1a145c0812b171d0ede5c68b7c874f16b43298619174d0e7e16782c9072b023c14582cf0c8a216218dc4a9111d0bb60e28e4084d33cec2e087aa82af19fc5ed408f811e0b3c0ab8269011e0b3c20f4269811e0c6c16783211239062e08485eb14721922047c67f130a062c33f83a7059e186432282ed16322f6c6978c7f1c52023c2da82ad1a9215c41348d550aee481c8bb842e84d30b0c6ac862703fe14cc38b8d45088a09a474b839e84d311143d4872f0e361772047ca831ab22e0475f808f03d61c4c0a48269046208d464b8cd911361f3c1a7853f1b410bb6167867f12d20e9c33f8a2b03160e9c33f82ed122a19dc1db86270bda1af43e0864902121c543578f6d05860f0c2bb8423085a1c5c5918b890dba36040f58533072910b66e78da70a66110c2f244238952445a1e1c4bb0c8a39f438b842c876f189c1db83c31ba90ede31385ed0d7a1f0432484bb0c3216d415683b70e1a0f0c6e792511b4d0f0e30c85b5055a17b435e82c3078632cc29684fb0bc90f0e30c85b5055a0e4c27887170db90ede29a85771966345c1c9844309e10bb633f818b059e2a5488386450bda042434087150cee36fc357871705d90e9e16784b309320e4c2d6818b059e18641d3867f1772299c61b81090d0231441db8209055a305c3358c4a876f19fc1d3849903160b3c5dc8c370cee31ac533810915ae0e4c5ad81eb101212bc38b8c42874f126421183e70726062c16786450d0219fc1d38e291c422a545f7846109e247ec221868b1b210e9e33f86770c4e126421183e70aee0edc1c985ad0a6e42140c582cf0c3211a4237820905fa0ab41188247100e13841d384f115560f0c54584af1d0a1922278c1091f5617b21d3c43f08861b741d38da689c30b0c3138d5516322a0c63f8c971a9207fc1e181451a8a0e9422287270e561ee436186b30c920c0c24784e088df108c234867f0cee12641f38577072601640c5882b09e211bc51f8a4f155612f42578717151511be08485ed0e2a1abc237911709f7110c50344f19aaa2c646978b81150607fc0f5808f207d11a633f849907ce0edc1c985ad0a6e42140c582cf0c3219144308a5917b611a410482fd055a)) (q (ReplayFast.packedGroup 6 0x297c1bc4099907a0bd404c888a81e30b4c6fa8c030c822c1c0784099862a1c8404c421d8cf2441204cc475062a18dc21084d10a92160404c91050cf211bc398917f044d026623a83150c6e1084268821d013213d426684a9084e017c41e836d1b161ab45bb831712ba255c1fb8966862f07bc18b436d862a11d431b842109a220f402f821d099a109c3568b7709520fc418b895d114a255a18bc4530cf20f944ff421d862a18dc23a842109a215242c0821d0596089c398801f0cf9089e31b9056843b089c23a83150c6e1084268809909ea1334213883d1b16087462483170cf22c9c1fb8b40862f2c8c1fb8b3e844f0c5c23a421d896a2c620f6d0d1134104a60f781ed169d026618a872108ea087411383150c6e108426684d10952109c30b8549078e04a4882883d00be1104731838101320e9400a80a3078234241b64441888245dc235875b249e114c2248be888a707bc249444997c22ffc5de8e1914b104a623a821d078e20f40944441888611044f84129862a18dc21084d1095219e44e68679062a109c09481ef12d90f1e23a83150c6e108426689eb107a2632113c305062a18dc21084d10a92089c47691050cf22aec23742cf92b60c8c4d24227862a18dc21084cd09a2109c08f82cf0892441415c822703da0a8c84583c712b625744528e16878f0c8c46242cf862a18dc21084d1099a12a4213805f107a0f1c167917713d61b7423587610cea3e942aa43c78a92263433c8a0b11b626f43d581290eca320c6ef8bd4862f0c5431b8421099a1344213831711da441449186870762115218bc3150c6e108426684d1084e152418b9105124e19e434384970762114a18bc6370842134426684a9084e017c41e83c7059e2b1c58c8aeb062e45dc23843c78cf226f41e344b58cf22c72257c3231345125e55d8ccc892727ec4cd8c6f1229017e32b805e88eb20f4232446f926e26dc4b6446597f2118e33c8685142d11565778453914a2bc2167c453059e2af2229c1ed03e22b1a224c93d064624e2114d13f125626ac1918960844f2424191890482530e6c4528555025235c210ec83d2345037606e83fa8433086410e422386f20fec385873a843b08a410e8fae8433088c10c82271f8d0fc61f8891b03de24e2037c31500de3282223c31506f5107e10383a080bf0b4c02f8e9a881f130416c8115076a40821fdcbc91e3506b630483fb035a39721fec68514490eee20f8bfd0776045424443c58dd60f1424243f983e21aea1fbc441095a1e221f8c1f11ecd0f964528c8318de29da1e3cb05163a229459343b18a922ac21c8c65308c50d5e33c8fd486973f5433c917684ef02140408276862f2c0c1cd8b1885eb0bd4182c3150e410bd641e8cc285e321bc18642d99f2e2d2a164c71f08aa33ca146c3c7140a3e220f9c0a30a0e2dcc0f9818c813f141c04f83b084a3000c14542478ba60ff20a8c00302a1090e05185af0a0e08140c0908316e60634121824701ea0af470a8deb0855074e05185b71802071411d81d28483141c0f4c5b703d1000e2a4828d000507ce07a8d0483d3040428a418b9a0a10aa0acc3e7107d055e70382011c5d040630088c2800719140018e20811f03cc2b040038d5a040433b808f0c8a000c17841018966023e047828a81b70eb4237408f811e191400187c8811f19dc1588241011e186c28180db02ae16dc91c81010d02471481a8b3282af036c12081010cfe1a0483d85a71729040616480db8562023c281861b0482162433b80db0b6e139c91c8dd9055a0404158861b0a0616dc91c82d882030dbc3228a5b177e2fb40a2833d1d21036e12085890c8a040417a867f0482036c23483911eca2af2080c0db048219dc33f8c6b0b4e2eaa06dc2410b12191442e82f5056219dc120808f10ba1e8c2a4875717aa19fc06d8f1f0a62103c4398b5117c22dbc4388bbd10c6467c11a82c70f6e07cc0f487a90f32111c22484450b1e0fe43be40db9e3e2d245d884b5062d023e1208645011e040471480db03160942080c08f0591036e298864502022982047c2b101b6055c04782410cee30ec81a8b1c82af0ac40ab80db81b60ac40ac808e82af023c120867702ae29ac81a8a4282af19dc0c58988811f0ac4047885d0f9e12e206dd0c50a29023e120808f02ae036c1288681206a2c4c0c5c2c30c4e14c42f6818b0e261c3433a84650b8d094681a8a3a81b7055c047824114c2036c2988645020304240c58e0f1ba1023e1588251048213fc0ab8101011e40d43e48d2508ea418c0c5410182ae0904182903502010c1633f8a6682af0904298834b10ba1c5c0ab86270cfe2ef41828be0869719fc5dc4251848209441a5835709a640d43aa43579eca1a045e2434b85920946158815904a20ac427f82410a62162424b886309261edc3cc8cd90a7e040c1f888310b190c5e32487b715861e0c6fc4305858e0c12128c2410cee21744c482c3206a3d9456042418562191412085b704a2186c2819239268a094414d82b084a3090418b834b0b160ac427f867f1ab22a94128818a86971f2418d87c90e2e19fc47c846907ca080c431818b0f6e30dc387835706950f965418a6f151612bc18285e110c50c5e4b382c907ee0ac2120c24108a612ec2c590cf0562140c30d85af11a6131c0f8868107ca3ab418b44bb8592114e12085490d96) (ReplayFast.packedGroup 6 0x186433183770c161804304860d1036109417781a9005634140c74087810e1d1a021c0a30b6a18644508f1d231206041c184f302260ebc1d4801f0b0a00c412182050182010c0ee80af04763d6460242459c221c3492787230ef609f43c8409f8b6e027c5a642098aa6079e35792548383005c4c341a98c3213cc32c8614834f127424f845b01dd05568ed81551fdd065679a89ba8107020c57e4167832a2f9a0b0c5f70a29056e89a8fad07be44da0aac3df23a903ee3a6918a80bb017402f80fb025718642bf40fb81f6194c331805d00be0e2a033c2d30352219202ece9b06a6091402e815b0a7a1904169865300ce28f420683130c2a19742b7876a80cf03ec0338289025501760ad828901f6300c12682d312e20d4c74d805f0ca6166c773805d057633d4331824506fa033c0d382470562059c98e8e2080bb300c144859b02b603ec126865318060b4c4b88e9b00be33d4331861b02c202ec05b8155146e0704362805d0322335c0908d051fa5058605d80b702c200b42028de51c41059e30c861b223e059a0adc2890a7a190460182d306a63a6c02f86531d3a11440ad84011dce13a461086151e120ac488f811f02cf38f444f89bd0411056e3208e9b02ba056c0f3845712760b4c6018f091d3a17f429e8451051203ec126835300be37d4329811f0cc6059c2cc82b1223e0a6c90a90c7202a0a9c178843d1de50bc607281c709aa3fc4808429b8a4e38820f3c4eb01f703ec41e84f50257017c71040fb8cbe198402f865301f62e9c41e8e2081f73a6c1a982450cbe1984601824d05a625c402f883d02c2103400c802d072203ec301864302560aec38580e716aa101414d84ff083213547fd83ef15b904ae74d8353048a058432f82d312e2103400c802d0722017c2bf8e9b06a609140b0801906fa04ac32f82d312e210340168391065e017c24c81e70b0a0ebc2848057038e02aa122c7451181082659b8bb7173d007600e814d028e01c405d8116807f00fc00f89571f8a005c4b9403f918e005c01f8aec8027091400940238b6a14dc011824909320f5c3828208857b26a422f886d1a250a8615181ff207a3afa0a5c2a302950a1e0f783630dfa1c4436087590be221220cfd04d0532067a0a5c1eb0295097e7ca91688453005c57b8be2831b06440c680f51ea508861d88ac5178e07ac5b642198432213210ec04d1a0507b60f68b531afd021630c8084842b253c11a899c83f33d8481c8e0883db2d4c0fc41d1827604f400c8ffe830b46cc8ce90e9091a439a041c083030a074410b82a109223e320e8cfb909223e2a0c2c185044a087c72340838106124486990dd1f21066e33c89fa832b43d484741199a3a19e468f40f180ea039429440dd80ea01cc05c86f88183033434d40bf842a241a059c299045a09ca04cc36909b601d2042c5b32401020e150915280ef3ccc338405b97e2253a01dc3750336372c8e54027a2ee3f542e190c8802f0c14013803b074a0c942ba802700760c941d29085018202fc05e80b3010201dc00b808501060c542ef88e524420f1c15e91050132109c2bd81d103da1fac8f5918f2342401c89391b120be44e402d83cd050e08840ca825f15f50266013803b064a02cc06080bd017e239418a83fa804f00ec1d280270aea04643ea8827064e1f82013c03b0166005c91080c1017e020c74d83a5210a020401380990bbe1cc406e85b5117d037605980c1017e177c05e88e5010a037415d884f10a2216c42085c92341037615d821880df12a44478ff080770c1401d406187ca0f542f3403b8076018404c89ad0af60c7a030c475007620f40308cc3111500ee01d831508ea109c18f88ed01320c5423a803b084e0c8c037883d0c3216d4156812b01ba0bc408f831f0b6a186427f83f30cc601cc20e82ae81bb16d41b68e011d4e0bb408d802b04b100ee01d8475062a037418f88ed0076037418f806f062a20f404c832308ea03c410e88b509ae08a4178c2b1111508a62da861909fe0fcc6998662843b026419186190b6a0c54078864105da139c1df821d05fa1834178421d8c1a1904029811b01e60c3a06ec0990aea0e0201dc475062a00ec2c2883d043a0c5423a858100de16d411483e501b908a62da831504520f6c79c80dd841e03721edc3f7107203720b5c16b222205ac65e9074834713740d183db086110862da84991a05089e113837a883b0eac88f43f7883610740108c7a87e716d400d83bd0142126445f43bf8b6a0efc73a43e58b6a3b0a1eac60f2102389a191d06d143d0b3e32a84f918f5088e3428d72821f0ee4087406f907a330c03783d50c7a088c1d28315063e109c21087bf064613442ba82cf03da0f1c1e783f307c60f921f9c3d500de47641d243e5924a12bc4ac43239252257419189a687ab088c10ec21d08dd0f1e49789af06462592111c83d1116111c0378315084e06fc0e38222874b02641c0c83d01250db625f9078845318dc3b140ab8156253a037c22906da01ba114c68100dd02ae4ed811f223e02ac1ea891680df01bc50a868504510db64b08327125508a6518806f80de08a2167c2cf124d07b60f6892280df0c54037837a816b141c2d98d2880df0c5441e806f24b2398c1f981c119421c2c39d80b481bb03741bd43179ca63f5205ac0b51a7d04ae095864114890bd61448e20844f)))) (q (q (q (ReplayFast.packedGroup 6 0x496418081e906061d6466282c112fe095c1438231069d0c0e0f487130cea36144bf4301930a3afc38986751b0a2872154c9fb12f207a44a1419b864a0bcc18a92590c9615ec0cd833304462874115898503de157c2fa8fb706a6266c2dd879d0ce24b1a111c2f30af60f6419283150446002433c886d144108ae907849c8447223c92c8374833715ec1ec819b13f60c94179831524b2185c1ad837f001235fc7b58222801307fc161862d0a5e07bc42487810f161c6433786b706020c0c2b290310456068414885c5055200221bfc617188e3dac1ba435ba4b20d6c44783758d0a25f21adc5b1064a0d6c447822286b714bc42487810cde3d844fc418f86d209ea00ec6530caa196c00e840b1ec6063c1b843558c021272079c0f321762f4219dc65b1ec60dca199c63521c50cbe22784a0864b0bcc19a836c85e743ac179836c863b478c1f0900485f707fc18c917885e70bcc17d925913090bee179921b24b2265a179d25920760bcc17d431186321fb217dd03b243628a481d867914490bce0f881ff063245e4128c22d06f1080e084897680af015c128856c80af080c254805684a319fc33b8a33107a0942174c50b152107662908e4e818f031c0ec8225043e421a15bc985063a26ca150ca19121e30944bf429da0b241741f08f6e85270b0c18842659bf207c212bc99b04ae267433c886d133d095e33f899a81f303e42444239847207c40f784ff0b6e071c2db835b0dbd08e611c8949129a336417d42398a920d520f3c1ef05d642ac0f38714846f307411acfb51396272433c8687139a26842ba801f138a0db40f88235127e07a441e8972846b272434389a1046a271c34289c1074e242c00f836d0cf2273406789bf007e0c6c176898b048a26ea11ac23712e607c44e48235127e3f2433c8687139a268455d801f06da07a42ba89c4846f08dc4e44235939208d411bc83d148d08d64b98c1d0b6a3f244e481f10c2e162433c8685139a27040678f51064a15d426c89c480af09fc02b42298d0a278a086c8f307b2043210cc21903e106a60278eef023606a476b41f194ea24d48cb886d126d07a618c82a0810f19540434061876601820eac505077506f61f581bc833b186c273418181fa0cba0a7c181029d05de29e81d482df194c32a801d1ac9059619985a8811b113c70084bf1d4e223c91d84a08117113c207406787ea05146d18993264a0664389870d0e2a1a8c92787230d4a47fc271879102ee17bc225844d046e08e4046808b0b1a10e4948404183e214c41628235263222f45c387130e1a01040a486a30e46119c132858f0b261bc406b816f08220a44219819d25c500ee16281f126321c4c38686a30e4620343348d14804705942da8b630c32195c33184e705e6090c01187f707ca13cc73a83d5041e18443018323067a145401d8a5308f6019c01d82930941071e0a38049085506fe15181eb22a21d620afc1ef0aaa382c1734153a162193485f4139873207bc75a842c82071c4c33a837f1129033e66c8e41107a21b42bf80cf09ea195408180e91c9e0adc28d410389ea1ec406781030ce2155a081c61909ea195421d87a509ea195472780b90e2e14543028f4d027e21b414e84f50a46033c145813904520cec6f3815304321ba456c40cf903e13d43e7815f03d239040e281bf19b2071c38b8103019e21b428a851b0bae18147a687391e0a006401680a5080e148c12b857f075e205212bc4d700a615f20f4ce4101961f3c27a81c503d2040a0afc4f50f4e13ac0af81e98876146a0afc4f50d5a07a40af8161179907a627a81e882bf13d43e782570f4e13ac203802d2322057a12bc4f51e9a13bc1ca85fd08ba481421d8bcd080d03de07b84cf099636ea10ac2eb05d2005c161898683cb005c61340f78d0219fc2658a1281a70db406989f3140226545078a8f03c9034e34282eb13f6281c51284690d7a215a032c0650952223c069871710da03da069c3b30f4e1202032c61b01a6194403240d3895209fc244895509023bbc07c860f0c26006c840804b008e015c24c840b01a6095c1ba8a2d061e009410a904e86eb126425489550902184c06982570af63fec4858325131624fc4dc91dd138d0db683086cb10da25aa1aac55f0b010d4e6eb8b3d1cad0d1e804837c865f0c1c09d4325937e271c1fa89b8804b0094516432385a60e3a187c9db1f3a245a122c14504890c1630c910885fb2d645618aad03e22b52178c9bd16722e840f58bf683e70fc40f942b98cc617fc1a742a78bfe0d5214dc01f09fa132c9368cf4820b3d147aa810484fb19e4514424da23e475a123cc5d0cf23182121c017096625ac44c89868477051c0c64205a12e429410d8f86839307249a841f3928e258c0f5892c83bb0a2c15c815300b60c7c69641d38e5a0aea089c2190af2044a093c41b0eee049c56841a98ab22f420c7cf0313e103e608f811b01f212020c5c1d3038a028c2db84ff1ace07cc8ca4181802e000c28c414d858a07c41a387e7053e328208bc579003d044e326885f15f9043e1f2857b1e7102d630686090c02182c2da81a9075e1d2c0a640438c32028c0218dff016a032c08b404380860812043c65714aa49aa021c043010e141c0519083021e044c0c04043810e141c30c8d25008615ec00f418196e6306c07a80a30a0e16d40c541138b6a) (ReplayFast.packedGroup 6 0xcd408f92590af6096c30b8635055e03fc13383d9062a4c9438986ef01c207bc05f901502da080205fc315017d0386133811f054102fe117829f06f902ce7bd821b2111007605990a102d600740ff8a5121de298a053c63524b2069a04dc011013500760318a811536299452b81ef1cda0b0c376801d045e29e414f900a814b07cc0b6409b8c6a1274309845703520d4203ad01500ea421c0b680be80eb0e145ac81ff17e901961f481df069d009e017857b07b200441798335062a4964083802714924324838917711e600241924027805e15ec00882f3066a49641c98bc3219241c447983530b761b5c013405986da07bc7f0402f8022016403281070c6a0bcc19a809b014a00bc07182710b0201d48bb80a7093204b2053d17b024e0e2203acf8322f62922017c09b020e18d492c80f5005e3e0c524917b016e04dc07e80f2805f03d401782f30136029419a9259219241c41b4925903fe0d841be80e101de489400c8075014e09bc5e740f585e60cd431a832f219249641b6906f03fe0df404d8369005e0d8405280e10b0216d485d81bb1c9d0296179809b020e0cd492c80a52192240c1b6906f03d245da052ca491cd6200a04dc63505e60cd418a925901360a7c0988155065e4324481836d01ea08c40528257198a1c4c3779177198e07a410180be82ab026c098863523e216041798921020e18d419a92590c2e1d143858137005a116c07987c7032a18542ac8ffa8263026c31a92590c2e16042da8279093e068c8f881b9117e04c421081550a6e185400c83bd08ae14540fa813683730bcc31a8921005e0cd48a1851520362f0c0ca8fd5004e03ec12f832b043619b20aac2f30c6a16042da827924b2126c19a8617117e04c421085371eea055401841a384ce47c41a8412da1720d5a04dc09b2312160207ac90306da07ac07a87131d7e41ba07ac14906c645da058c5370b01026e31a82f3066a496405891f101ea041c31a809b01e7116c016801903722922058c63505e60cd4197809b9206026c1b640a59aea0d3a04dc1eb22ee0a8c8aa402f8c6a0bcc19a831524b201dc79983e903be0844109822d003600ac01781e1069e02e406480cd00ea04dc05984a31bb6115c7ea90c912061b64489836d19d2095a032c05924b2019410882130056032404d4075814a02c4053406580b20044079812d24b20bcc31a833500ca01d40d1849d0c1e127c06382af24b204dc06480e30b020aec72785b5037745ec27941a38c6a068a096d25905e618d419a806500ea04b41bb849d08ae02fc13081a9947a127a0d1c45b0939055622d91f6825b127c31a9259093a116c07ac0ef06f901d6024814700ea02dc072849d08ae103411b81a3017d00ce019890681e7016431a801105e60cd430b80f500920d8485080f30e1103d607a8055046d0196871811e80b34964179831512f227dc316833506da07fc096829300ca0af402c805501eb22bc850406592f201dc1f481df13fe0d3c0dd405985e60c5419a836d002249644bc812d1c121c4c349867513ee18b40ff8293072615444fa806500ee01644ff8f5f13f10196179804924b225e415e833506c205540328f7907be427a032ceef023e11fc0278065023627fc07a835f1cde095a0aac6172146047c32583b9035104b64fb925905e625e40ff8011121a0cd41b681070212277c096925905e625e415e80fb00ee0fa40ef89ff069e05540ddc35f04ad06e688e8559078904b6024814700ea121405b80e517ca05aa054c049115e122200ec1ef073a0b9c38987150cea0822008c0a9064a004492c801d03760aa404dc137093d007631a801d18ce08ac179833524b2126c096837d0e8a0aa409b81d500360a3435881210372026c44781d308c50a3631a84590af215d4197828c83ab1d1430b8507055215d40ea8eb30ac20c0438b82dc86032f2c22b8dc485bb0b746f680928553116c5e5428783de225213ec3c104f9007624f8635003a0d5424e401d8aea15e45e183c1003a09f67fd8236844708dc0f98fbd22be066e1f09168825b223c2ba857905e60c5430b812d1d76088c358839303362872111cebb13922874068819b93c2095a096c579139215d45e183c11426276425b89ea802300440548a250e2e09f2087d035142102a605480110af227da054c2f3066a0c5492c80a918ce04b408786170a0e3d8c91f86df0ca2107a096c0a90a0e4932087c5b70b660db44bc894313ea169c4fc40a9857a0044179833524b227dc2ba836d12f2274409c89f4803b3d8c33080988023496430b855f033600440548581008616d400e873301322e9c0878302815300441929259055100460cd8011111e185c92c855f0c6a088c77f810b025900460cd828724b2157c179858117860cd4305860f08b6115c7498301002207148de8d5d02160d6c096821100363ce4054435b8abe048400d8303842204b2008c55f06060c0417986350b02182c749845708b6184c3078bc3066a185c008838d049613cc788889724d1004692c855f02f60c0c180845708b6223c008836902590d5622d9259026e0c0e3a291e88603157c2c0860f24b201642d683a70abe160427983eb02590a1e2af858124b22f0c021810f042216d404c888f0259088e3058354825b088c0ff812c844703ec11b419b864a066c2bd828704462532143c2f3062a)) (q (ReplayFast.packedGroup 6 0x273a013c2f3066a001c0088009062a496401390c906da08dc4ea898113ce0b0c1cb84ad1bc500be4ba83e312ed009e1798007002207c40049259004e012479c8211046e0f3c11983770a51009e003823701e23fea003c01103e2002424582f3066a0c5492c85790a46198428084fd09ea047c03a806306d207442bd802f07d6001c04488f303e6009c13c811d1e5a06942cf8670811307bc1b64007823e001a017c5230cc215ec92c800909160bcc03a81d106d2018c19a84fd0a02047c27a857903e20c54294837704f600bc003836d03de28842888a0280eb14a429184f509fa140432d85790012122c17992590c2e01d410881df03c221ec325861480eb0bcc92c800906ee0cd408f81f1018e15ec059836c80830db40f78092800f23bc83890c911e607fc003401185e60cd4008836c805f047c8338099030900460bf8010803b053412b4011812e15e40208011005e00742bd807524b20bcc1168335001207c40f9848b062a1d1409e8089212a45748a490d905fe41c203ac0970af615e40208011005e007492c82f3066a00240f881f3062a01d4044c08920e2026a044c0891d1e12ac38989e512823b444f3407583e200241798335062a496405281eb120642b410b90a30af6019403a409780820044017801d03e2002424582f3066a496442f8097017e034484a90c9032a0f3c8b240d183d6240c8568225042e3e1490f90a2817f15d40f980a5a12a455c04cc903054645da04bc04105e60cd449080970aea029a04bc02f0082002424582f3003a217c008892103e20cd492c822d046e097c07d81eb0436240c7c24041859e16dc008802f003a07c4004848b05e60cd492c804106d2074404c82790af6025c2bc80a5016723cc83880b31c624322052c009091607c4052906703de07b204bc671037a15e434e40418b6e0b3c008802f003a00242459259008215d42bd885f10da025c14c822d04e9025e0f880090916081c239404190da01040f8800909160bcc19a9259012e02940f781ed2186081442f8b090af23b841084097891623cc83881ef016638c4864857910be025a059c48b088a257c0fb404190da07c4004848b05e60cd418a9259008202940f781ed21863e1c102885f044a15e411690ae814b00242458207212d01064799071122607bc816403b87420dcc24782e0802300bc179801116e60ddc8414011803a0044283925905e6002424581050c2e3aec633802f03e20cd418a80a503e6095c162803b128e1f9c4a5403b84ae00ec50d814b143900ee98c870d0e461bec1628b2f008214c401d87db1051029603a88ee805f0074004802f10da33942558d50805f0bcc19a801d023e141c00886171d76041c0f88009062a00bc8b48c7b00eb07ac0f787d9155e2d7c5bf40118012122c008857b10bd007613f82f30166007428181f100120cd492c8617046e02fc0f781f312fe2f340528074817f08dc28180a904bd02ce1798503003a02a419a84830912182c1dc8c7b014f08dc0f9825e814b12c40878a0c803b140c0f8800905e60cd418a92590af615e4679871f020e10fc3058c7b003a319c052809b0c5e0b0c18887130e1a19d42e380a7143233fc51140a785863a1c2998a1a814b07ac0f78b59173a2e6c0fc8b98800b45841798009091649647a290d902d207c41b58fbf0072350c8958377030605e48ae8afd22ae412488a8299000a453a00ec2f3066a33cc1d6801d07dd026e4bf8e991301025e103916e8113283c50981e9128901d68f0860b06e622ac457404584aa0df2017c65906e601141f58ec924410046749857b067500260f88325005e00240088575143a19e438b8a208023496417980090c6600bc2ba857900220cd418a80750112438c04b819520e20b0c0df809b021a0e6c11c822881370044004802f012e18cc92c82f3066a438c18a9071058607bc456409785e60cd400880090c6600bc871811f03de424a044c6330aea15e487182f3062a272419a917713d603440f340758af208dc31990e305e60c5492c81ef00ea15543c586bd05d63a3c837407587ba0f840f79164805f00242bc82f3062a496415e8325005e01d40f7897905860b8c09c871313a219d42aa83930736405c4ef4075801215d44fa402f85e600242ba8579115e041c19282bd062a49640178fbd12f227d4161819b02bd00be00483250aea07bc4fa401d823e011c1644009805e15ec179801d005e0cd418a925907b20db44bc89f713ea00244fd401d86660072013c36d03de274a00ec027005e15ec31a801105e60cd492c8617023e029c24f826701120da400e809700ea38fc07f401d805e0224179836924b2127c13380a7066a004408f80270af60c5400e407580ea02944884097814a0e12044c2f324b2127c13380a701360cd4008811f004e00bc2bd86350c2e0abc07f8089018e1d1419681370056006401680eb08b603f4690861501de151c059858903b602fc04b8ee904c102fe7b9821b20d1022630b82f324b218d424f8027066a004408f82af01fe099c053809b005e15ec18a837d10da02fc3628089065a03bc070836c81df41ac84c834504ad038607080ef048e0d7c51440efa64a1c5435282c503fe03bc71d86c881df30dc62b8a670f5e07bc1a2908881c3038465c8679196d02fe05f825681c307fc8778c10817f0bcc19a836d05e6) (ReplayFast.packedGroup 6 0x6411e40118c1a02f400980110b6a43e452f82768023004c0088165005a161a019c6610fed00b62608029889e20d2009c0290c1a478416b82cb1c0206bc27e8e4f1dae02548fc811a80233c3c0e7400f805a004416b85b1001e004c3298733023500b6009804f008e00b426083ee805b004c0278047046e16c4329861b0cc611ec7fd40138022004c22781b5005a00cc06f804d201e08dc321801713ae0c1c2534033802616c413d80330076403c49080508077113c23c88348067004c008802f0c2242040eb402d8b62194c39940138b62194c3998012804f0b5c1698a7124d1004e00882d505ae16c43fb8031005e004c5a382691c020ac401381cd046e06c4016402f8c86113c2618c230b51009e00882d505ae16c43fb8031002609a47008165004d00b62d8802b002e44c40ad864d004d00ae0a384db00e1009e17a8582803304d4183822680270e8c80740118022130c26080128023004432988450a86151403685b11492006409987f700620ed405840198ca642ec422401380da194c60c88448023194c422806d002213042618c188023004c321800f0ca621142a2801100da16c4227861b041e1fdc152804f008e012c753811504f216742d08017089e442c00c86711125006615881cd068206c48bc912d22523ea4897903304361044586401382ca194c422853700da15fa008c1330ca6211485d861b08f62f32007c00f0ca6113c45c82cb17f6100c2d8811102ed003e2018e0106623c2c67740079c92392c3314005a4b2004c2bc800501ba004c00885790aea003c13e4005802615e4002810b002615e417992590012003c2ba801103e20cd4031400580320014004848b05e6001c00780130af2217c319801103e2496430b837302260ddc0138f55027e060409d813d0a2a06241308569005a032c3a2847300ea067c204402785e6003c0f880070012122c009811306ee15e442f80190aea00441e0803d066a49641b58223046e018c12d9103226e0a740b4913301a900660098011000e15e42ba800f07820024245885f24b20da400c813b004d0066179800f03e2001c004848b00260da408980110af215d442f83350c2e006483e82bf157648fc2398bdf03da07bc8b440058012122c1798007001e004c2bc885f002207c419a9259023e22bc19d80050306061c125804b0dbe00ac15f8b1f15f9001600780130aea15e44578009091649647a28011000e0f0442f8005004f08dc8ed910318da015417f802e800b0bcc19a800f002615d42bc80090916001c42f811f067622bc00883c10c6607c492c8617053215ac7fd8bd1023200140908129003609cc159820c8027003c00380090916004c2bd885f006608d40138a0e80670024003800f002615ec245885f0d0a27245128027879e479a009c2f3066a0db492c800903e20044003800f0066004c92c82f3066a00240f88011000e003c6e38026806749641798335001207c40088007001e0ff4013c36d141e2834009c48b1cee1e2c35e842d0685003e01d8013001e009c0b88115244600cc1f785808077009c00781710026045417992230066141419a85790076362c111403b8022003c4aa82f30026009c4368171022a4964433922306ee00cc354860b0e6616e41398299012e024a009c033004e003c4aa80090916141400380130af202a455d82371d8a081c18e4013804e003c0b8811505e60cd41858b4b0066041c4aa92590012122c2828007062a05ec0098d8b049e07cc0698fe08027009c00786a902e20454179833506162d2c92c817b0daa001c0098027001e1aa40b8811505e60cd41858b4b24b205ec36a860b0e660114136837c8067003c013857b0a0a02a404c400f804e4964004848b0a0a04141f5800f0ab600ec399400fa4b20bcc0208b090532192c1c9800703e20c5400785790746077c03b80650422084c0f080cd08a21b6419282870111003e92c8041161200440198299004e2ebc3718211041a2c7c2b580cd02de1ccc3e1800f094a16e4139809d0306389c0be404185e600440f88335010615d42bc886d0f86025c020916a81070bcc1f5864b0726009c92c8009091614140828007002207c419a83150c2e00ec041873306ee156c1858ff521da041c08a847707460b640f182db013607cc5e690b919da095c081932481370db412b8fb71fc1025e00380090916081a049c1f1200a463410f91ae8113095c0819318804f0bcc19a83c3000e07c4004848b24b221b401382070112025c8b580930af602667fd8234812f0da490c8047115e03e42bd866104f607cc8b540898786122c1038489090a19843078f5509e60224049c28706d9022686d916f0922459a03ac48b1512143c1744027a4b20bcc008802700660fac43683350786001c0f880090916081c8b5900504364632019c22d0b5615d42bc86e2804f0fac43682f3066a0f0c0089259004e01d414c864b006615d42bc86e3041a02e43bb8273014d00ce92c82f30012122c01d8007002207c419a86171dfe084c0328477017203240e5816702c61ddc1038257030a00cc72c822502d901d601383eb03e2020c00440278012122c92c8346800f40744478007002207c400482f3066a4964013857500c70f0408f836d046e018c044807512ed022625690b7224613b203ac9cf02722792031c36d11e641c40f788a50272))) (q (q (ReplayFast.packedGroup 6 0x447c0298a1f0a6238044fe8011046e186c27f8dd900b628c42a787810cde158c5138cd916e900a630c85b5055a28243b780271462195c042819d004a27b422186791e9228d2013cf07142a00a40168027143e16b430c865305a20214331830f105613f41264029805a245c0148257004e287c2d6861905a20db412182ed055a27b41228a08805b009c50f802d146100a60138a1f146200a4016c3a720e500a64458027143e28c4168831b0c3216b44698029061e20ac12684fd20e500a65188653004e287c0429072804f21a451a8ead05a20db401389870586289c0f882431c75009e4348a35175a26d4168836d002e0a2402e8a2704ae0b1471d893480433364513401983de24d2008c0f719e5003e0078683002200a400788e30cee23fc2018873003207bc49940198052003c013801111c6000c33b88ff080621cc00b807b00fa008445e88f100ba220a008c619005200b44668011080621cc007868102ea23740628f6b116e006441b402d801e004406780290d022372014c67f001d009e007867f1111008667f83cb0f0d003e00780210fdd008e2018b6a80431a1c40e401980f601fc03c86ce802320b433c881c801f003c008800509a2133400f8023038a140411d801900fe01f47ab80210cae19540c9836506e233740434023801e004400284d1003e008c1b6800509a2007c254861702ea0ab43e68e691009008e0078011000a13343fd4019803200860ba8bd2803301f40c9931506c9004601088e70c320064007807b00fe0ab446880110d66008c27288bb088a13f414d88c902020232008c8fb002223d403f807d0f3e25bc0e18f23120216ec3d640218032004447a800f0f0e1e843cf86bf004e008c44288bb0cae067200cc01902e9004601082df02ea00a4435802d0ca6004441d800f00f601fc03c8663055a13f446886cf117500b603c807d0c3a197430d861910ee22ec47380230e02119a014c0111076003c03c807d05da16c445d80230e56009c442824900520ab430e82a71c3a21dc0ae81230212390a014c83b00f601fc03c88d10ef61dd435a87af059a21da013c07b00fa1bec1a68877058e3c2443f4023802220ec007807b00fe01e435286b30f5e1dec43b88d10c3a0ab2010c8770033100c480867911f50046356800f801e202c412801108060062008c005095201ec402817500221c1c3fd84c3099e200411b84450a164d743b787750d8e1afc24a86fb0efe1fa432b805f0fa61cd43f287f50aea04e4408401186da01fc03d877b0eea1afc3b8868f000a12a443c861700f2042437d87e90f9a3aec20a87f4801f003c00840198cf620b2008c80b0d0a23fc33d88dc801f01ec03c8403101621b443b8011110a1bec39586a5001e20ec3d781751176186c27b9238801f100c43b8011110a1bec394868f029201e403e800f11ce119c43582410f1a22a2007c4030c32003a008c4030f4e1c5c464801111aa20ea008c87700f601e40ba8b631176042436887ae801f05d491f400b895200141214009910e00241d984c1089e127431a857e80131304005844f004200240078337099220bc44081370031003e00588870dca198437b900f221e00848da827907d200242608955067e003c260921d05dd003e7778011080a0fbc007849e802346d415880108013008488786f70562221c80784c10916002415a87930afe0f94011842080431b94330910f0dee403c0058887089e130413a827b07d2037c3c98867016e07f410c837d0033329c19f4011863e0ce45138fdb161a2f6417d8c32801f02ec369400b801e002c008857e801f221c00740138a064832007c00b0022161a005c013001e16d43fb800b0266050c00c400b8016004c42290bb004211e47274021801e16d400cc0111ce9003e1d9910f2496294c37b800b0026211429d844f060a16d40078643041e0c8c12c40138026196c3f880110b09004e32d87f10c12420405a86550ca2003c3218017089e01cc1b38021153e129c06683090359004626180288017184416582d70032002c84080110d62130c08d8a488023002c00c85b5035e00442118e208023002c00c8611210206bc16b82cb001e113c08d8a49090e224441e84de8017002c00c82d705aa0b4c165800f0022161c260900f221e004c08d40118016006416b82d505a60b2c007844f0986004c3558a488017006400882d705aa0b4c1658611001e113c28185b7085200b4005803102360ca460d83ff004d006616b82d50c1a00ec00c80810062050c1d1802f02ca161a017c02f2405006601d801105ae0b4c165844f003212fc6e18e01085e0a0c08d40198c860064227803b05aa0b5c019803109460c1c1d180410b52161a019c041001e0b2c16982d505ae00f401d8011175e0c2c08d803310e9010616a82d3001e16d4681403d8b6e340a00cc4790076130c008847d03220b5416b8ce305a6003c2278aff1a0616dc15880188077004416b82d505a61844007844f21023a9c016804f076a013410e80130cc2130c0c8834905622bfc00cc16b0b29004641e800f05a60b540088019005b16dc0508d0280330044753800f05a60b5400984c31c41004e22790270cc2141410e82591491004616b82d50596004401880131c023bbc5e181c52405004e0098bc32405004e009801902ca004416a808b0b0d006630690f90027) (ReplayFast.packedGroup 6 0x185c30c861d03ba0dac2af8f5d1e8e3b641428225006e000c34c86a125261a541c3801d1e9e0f2471540138abe15bc0098f46801b380c7a3856f000e157c30c86170b0e0f64006801380022cb47ae91711e790036000865d04f60f2476c8f4f006e2a8c001400780023c62001c2251da50006832865f0c2e186c32e861d0006004c000811f03920ddc01380068003004c00086170aad000600180010c2e186c1bb800c8027197c30d861d0042004c1b4818c802700840b4800307b2000414f85f70bfe185c30e802506820cf41b580291d4237a4767819900263aa40fd80350626005c71e4029804200040b483d90c32185c30d861d00160db40f881f3056207bc0f58159014636ac0ab40258006186430b861d00160db40f880091d9607bc7f140218042186c30e811f0c2e0094013c26b223d0096000865f0c2e186c6ee80e71bce335472d40218c36187408f800307b2197c30b865d0016008428e8091004a38e40038e5101b200e403483410d3e0dac32781b703323932012c61b001218741d540218c36185c00580090c3a047c00084d51fe20eda00bc65f0c3618740d5808e801b0714037839e80030004001c61d0c32185c0a7800a8003005c011855f0c3217dc2ff861700060bdc000830d06ee0034010858707b20f9c75b80d91db201ac7788efb1dda10d43b3400d801a008601185fd1795003600a8e028003008c001820b03f60a7c30c86170c3a0004184813300160db40f8801303de07cc01082b1013e161a000c0230ade000c17b80170abe122c30c85ff0c2e17f47028027000200940148de11c1a37f40cb800c8053186430b83ed0b0d000600181fb053e185c0008013801607c49ab8012800317fc00b8003004e0004012402786ee29b2012c0230ade000c17b855f0916186430b8eb11d7a399c75581a1001b161c1ec800c8003008c2b7848b0c32185c06c80251cf23a0c21b8e7303320a442c383d90001009606c803700060bdc24586190c2e065c09792350d3e22c40344003802e18640b080030c2e002a00bc02319b2187430b831f002e0ce4790802501821974011865f0c3217ec2ff80271a4e1e5c9a88bdd06b205442629064804f187430b831f06723c8432f85fb0bf219741458bdd05720a640578e5c804b187430b8339063e1864765805b04420bf400482f106ba3c8200bc0170c2e18741a08f268047185c09540218cbe186430d865d0c3a23cc08f8006803b035c13182aa80330024436800a80130a2c28a863d0c7619140044011802207c2009c67f002e19dc009862100ae1922009c67f0e2e28ca008c01106da004c190800b0032006e00f800509a2100c232401980460072001c0031fc5004e00981c10cfe0792009c01d0806005c009801918d60adc00284d103650066010801c8027005c00e84030036005c0088013007e001426886790d0a006200dc6870cf230aa008c3270021004e012801b0cca004c830402587b2008600f801b002e19e415b401b802e006c00ec46100220db200dc403131100661b6840318a90046008886d00270c6400b89890632005c076401186320702007c4cd00090026201833d0c7218c42bf80110c620024008865106f218e431e837b20120944318800f080600640ec801300ae0a3a00cc0e905760a5c28d4013838a076472784fd22e6047c83890b2802318c40058681001e18e431e825100222e4c8bc81ff20ed004631c8631144e1a04092400f880621b4121400b9b76002601382d10016004400980250012253c187800f223e047c055824d017202ec05680e3153e006c854909104a60974853400f8022002c004830f004e004c0128a0913b6245c5168a31001e17bc20a8751249e47fc33c8141028a28d444d8256801f28c4004894f004e002c00980250022245c4ed8a2d001e0e4c20b87510cf219cc51a88190041003e51880110016002418780270026009450489db05a20db40d789fd16ea111420a87530e9e20f44c34009804e002c00980251412276c0088917145a209c0078019143e14c4518801d001227f45ba844519b2289c2de87490d9a39c412b401d846e0e643eb8412803313f42da80611c9e332c3048371210200aa007c00f0026282400589db0022245c0138a2d05a20db441089ed223e006450f82430b6a019c12b80290e221d7c2f682e51ade261c16083931d36300c2798a5d160e28f414a401993da0044168800b13b6245c0138a2d06da00642f94011975a1ab44da400b975a26d40138a2d05a20db40058011129e00b450f80c3003900b68ec888a8023010c0c58586801713fc168836d0022002c12b8657010a287c0168dd923c2047c017402d804e28b400582570cae021450f801105a20db44a7805b042a1c4c33a82648017002c009c0cf1115002e16880110026253c005836d122e009c5168a09028a414439586a502e5002e48b8027145a2eb44da82d106da27b444580cf1412051482887270e221d7c992800b0f55004e00884ff05a20db42db8013023e00b432a82ad1c9e00c2016c91705a20db45048145005a393c3318031943e00be00c8e3c805b0dbc71b40138b6e004448b80db23c22d8c1b78a09028a38dc11f80130055004648b8027145a0b441b68107223e014c0088a1f005a095c1fc894f0b6e48148f08b63036a282401583d2805b009c516810705a2)) (q (ReplayFast.packedGroup 3 0x19348ad805903e100268dc8fe7001246ea003c00b000e000a005c00b003e1ab4013886d0695002e007800280130f7411b40038006002a003c4d1000900060008662800700243e44001a0ca000c1f69055000e000c00086190c2e197430e8edd031e016a003c003000e0394001865f0cba0da43a0842b0561001e00380030cbe19740e382b0800f002432f80070cee14ac67b400787da000e0008f191c06000c77b80230006001c76c80370abe0a0494b8699002e0f42003c007001a37a410f8ec0801b08942364007800237cc763821b1dc9000e30c86170afe380c00b800d000e000c00940178c32185c45840038ade) (q (ReplayFast.packedGroup 2 0xc0068009000200640058007062d003600280090022002c000811f0952054a005c00310da0dec0e28e5306f6071417c40098036000a000c003000a19340018005099e0044004804906ce002c23c90ed0001002600180050012005432683788013000c00284cf0c9a0044004400b800a15d400781170022) (ReplayFast.packedGroup 0 0x322dac00180050c9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30179 : (runProg 6 (evenMask 217) (s30179,get4 s30179 0) p30179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h40 h64 h76 h82 h84 h94 h95 h99 h104 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s30179 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4015 u12 12) u76 76),(R (R Z6869 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z938,(R (R Z4876 u12 12) u76 76),Z938,Z938⟩,⟨Z1905,Z5417,Z1905,Z1905⟩,⟨(R u121 Z2954 121),Z6008,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4371,(R Z7075 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,Z5521,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6224 u111 111),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4731,(R (R Z7278 u40 40) u104 104),(R u65 Z430 65)⟩,⟨Z1363,(R Z5132 u84 84),Z1363,Z1363⟩,⟨(R u126 Z2390 126),(R Z5650 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3533,Z6452,Z3533,Z3533⟩⟩,⟨⟨Z687,(R (R Z4808 u12 12) u76 76),(R (R Z7607 u40 40) u104 104),Z687⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5274 u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z5808 u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,⟨Z3775,(R Z6741 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4041 u12 12) u76 76),Z6920,(R u65 Z26 65)⟩,⟨Z978,(R (R Z4893 u12 12) u76 76),Z978,Z978⟩,⟨(R Z1971 u104 104),Z5436,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3019 57),Z6060,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z292,Z4531,(R (R Z7102 u40 40) u104 104),Z292⟩,⟨Z1193,Z5049,Z1193,Z1193⟩,⟨(R Z2238 u111 111),Z5559,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3357,(R Z6294 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z7359 u111 111),(R Z490 u76 76)⟩,⟨Z1403,(R Z5158 u84 84),Z1403,Z1403⟩,⟨Z2493,(R Z5699 u120 120),Z2493,Z2493⟩,⟨Z3585,(R Z6534 u95 95),Z3585,Z3585⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4826 u12 12) u76 76),(R (R Z7681 u40 40) u104 104),(R u7 Z722 7)⟩,⟨Z1734,Z5302,Z1734,Z1734⟩,⟨Z2764,Z5833,Z2764,Z2764⟩,⟨Z3809,(R Z6765 u82 82),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u84 84),(R Z6948 u82 82),(R u1 Z44 1)⟩,⟨Z1051,(R Z4919 u84 84),Z1051,Z1051⟩,⟨(R u57 Z2086 57),Z5476,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z6120,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4603,(R (R (R Z7164 u40 40) u104 104) u111 111),(R u71 Z326 71)⟩,⟨Z1235,(R Z5072 u84 84),Z1235,Z1235⟩,⟨Z2270,(R Z5585 u120 120),Z2270,Z2270⟩,⟨Z3427,(R Z6350 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z599,(R (R Z4774 u12 12) u76 76),(R (R Z7492 u82 82) u95 95),Z599⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5189 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u121 Z2548 121),(R Z5750 u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z6620 u111 111),Z3645,Z3645⟩⟩,⟨⟨Z798,(R (R Z4842 u12 12) u76 76),(R (R Z7754 u40 40) u104 104),Z798⟩,⟨Z1759,Z5340,Z1759,Z1759⟩,⟨Z2828,Z5852,Z2828,Z2828⟩,⟨Z3864,(R (R Z6803 u82 82) u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,Z7037,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z4959,Z1082,Z1082⟩,⟨Z2131,Z5502,Z2131,Z2131⟩,⟨(R u126 Z3207 126),Z6166,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4679,Z7223,(R u71 Z362 71)⟩,⟨Z1302,(R Z5105 u84 84),Z1302,Z1302⟩,⟨(R (R Z2318 u46 46) u61 61),Z5623,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3493,(R Z6400 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z647,(R (R Z4792 u12 12) u76 76),(R Z7542 u82 82),Z647⟩,⟨Z1568,Z5227,Z1568,Z1568⟩,⟨Z2632,(R Z5787 u120 120),Z2632,Z2632⟩,⟨Z3712,(R Z6708 u111 111),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4860 u12 12) u76 76),(R (R Z7808 u40 40) u104 104),(R u65 Z853 65)⟩,⟨Z1833,(R Z5387 u120 120),Z1833,Z1833⟩,⟨(R Z2875 u120 120),Z5962,(R Z2875 u120 120),(R Z2875 u120 120)⟩,⟨(R (R Z3988 u12 12) u76 76),Z6835,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4022 u12 12) u76 76),(R Z6878 u111 111),(R u1 Z12 1)⟩,⟨Z943,(R (R Z4881 u12 12) u76 76),Z943,Z943⟩,⟨Z1921,Z5421,Z1921,Z1921⟩,⟨(R u121 Z2958 121),Z6016,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,(R Z4459 u120 120),(R Z7083 u82 82),Z247⟩,⟨(R u7 Z1143 7),Z5022,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,Z5538,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6240 u82 82),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z459,(R (R Z4738 u12 12) u76 76),Z7297,Z459⟩,⟨Z1375,(R Z5142 u84 84),Z1375,Z1375⟩,⟨Z2396,(R Z5660 u120 120),Z2396,Z2396⟩,⟨Z3547,(R Z6468 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4812 u12 12) u76 76),(R Z7617 u99 99),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5282 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,(R Z5814 u120 120),Z2719,Z2719⟩,⟨Z3782,Z6748,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4045 u12 12) u76 76),(R Z6925 u99 99),(R u65 Z30 65)⟩,⟨Z987,(R (R Z4897 u12 12) u76 76),Z987,Z987⟩,⟨Z1975,Z5441,Z1975,Z1975⟩,⟨(R u57 Z3030 57),Z6080,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z296,Z4547,Z7122,Z296⟩,⟨Z1201,(R Z5054 u120 120),Z1201,Z1201⟩,⟨Z2242,(R Z5569 u120 120),Z2242,Z2242⟩,⟨Z3376,Z6308,Z3376,Z3376⟩⟩,⟨⟨Z509,(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z7401 u82 82),Z509⟩,⟨Z1412,(R (R Z5169 u84 84) u120 120),Z1412,Z1412⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z5705 u120 120),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3594,Z6554,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4830 u12 12) u76 76),(R (R (R Z7713 u40 40) u99 99) u104 104),(R u71 Z736 71)⟩,⟨Z1744,(R Z5310 u120 120),Z1744,Z1744⟩,⟨Z2770,Z5837,Z2770,Z2770⟩,⟨Z3835,Z6783,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u84 84),(R Z6955 u82 82),(R u65 Z65 65)⟩,⟨Z1058,Z4926,Z1058,Z1058⟩,⟨(R u57 Z2099 57),Z5481,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6130,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z4615,Z7175,(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),(R Z5087 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2276,Z5594,Z2276,Z2276⟩,⟨Z3446,(R Z6360 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z621,(R (R Z4779 u12 12) u76 76),(R Z7497 u82 82),Z621⟩,⟨(R (R Z1469 u30 30) u61 61),Z5193,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,(R Z5765 u120 120),Z2560,Z2560⟩,⟨Z3653,(R (R (R Z6636 u40 40) u99 99) u104 104),Z3653,Z3653⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4846 u12 12) u76 76) u120 120),Z7765,(R Z805 u76 76)⟩,⟨Z1763,Z5348,Z1763,Z1763⟩,⟨Z2836,(R Z5863 u120 120),Z2836,Z2836⟩,⟨Z3881,Z6808,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4244 u120 120),(R Z7054 u82 82),(R Z163 u12 12)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4964,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5506 u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3220 64),Z6176,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4691,(R Z7245 u111 111),(R u71 Z368 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5110 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2339,Z5631,Z2339,Z2339⟩,⟨Z3503,Z6412,Z3503,Z3503⟩⟩,⟨⟨Z652,(R (R (R Z4796 u12 12) u76 76) u120 120),(R (R (R Z7557 u40 40) u82 82) u104 104),Z652⟩,⟨Z1579,Z5237,Z1579,Z1579⟩,⟨(R u116 Z2640 116),Z5791,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3722,(R Z6717 u82 82),Z3722,Z3722⟩⟩,⟨⟨Z871,(R (R Z4864 u12 12) u76 76),(R (R (R (R Z7824 u40 40) u99 99) u104 104) u111 111),Z871⟩,⟨Z1859,(R Z5394 u120 120),Z1859,Z1859⟩,⟨(R u57 Z2939 57),(R Z5974 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z3995 u12 12) u76 76),Z6844,(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4027 u12 12) u76 76),(R Z6892 u95 95),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z4885 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z5425,Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z6032,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,Z4478,(R Z7089 u82 82),Z268⟩,⟨(R u7 Z1149 7),Z5035,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z5543,Z2198,Z2198⟩,⟨Z3322,Z6256,Z3322,Z3322⟩⟩,⟨⟨Z476,(R (R Z4746 u12 12) u76 76),(R (R Z7302 u40 40) u104 104),Z476⟩,⟨(R Z1392 u95 95),(R Z5149 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2413,(R Z5677 u120 120),Z2413,Z2413⟩,⟨Z3566,Z6492,Z3566,Z3566⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4817 u12 12) u76 76),(R Z7627 u111 111),(R Z704 u94 94)⟩,⟨(R Z1706 u99 99),Z5290,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5820 u120 120),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3787,Z6753,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,Z6933,(R u65 Z34 65)⟩,⟨Z1023,(R (R (R Z4901 u12 12) u76 76) u120 120),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5461 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),(R Z6092 u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4554,(R (R Z7132 u40 40) u104 104),(R u7 Z317 7)⟩,⟨Z1207,(R Z5060 u84 84),Z1207,Z1207⟩,⟨Z2247,(R Z5574 u120 120),Z2247,Z2247⟩,⟨Z3385,(R Z6322 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z519,(R (R (R Z4764 u12 12) u76 76) u84 84),(R (R Z7448 u40 40) u104 104),Z519⟩,⟨Z1424,(R Z5176 u84 84),Z1424,Z1424⟩,⟨(R u57 Z2512 57),(R Z5722 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,(R Z6572 u95 95),Z3609,Z3609⟩⟩,⟨⟨Z774,(R (R Z4834 u12 12) u76 76),(R (R Z7726 u40 40) u104 104),Z774⟩,⟨Z1751,Z5318,Z1751,Z1751⟩,⟨(R u126 Z2807 126),(R Z5844 u120 120),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3841,(R Z6794 u82 82),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4172 u84 84),Z6978,(R Z87 u82 82)⟩,⟨Z1070,Z4937,Z1070,Z1070⟩,⟨(R u121 Z2115 121),(R Z5491 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6138,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z334,Z4643,(R Z7202 u82 82),Z334⟩,⟨(R u121 Z1271 121),(R Z5094 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2285,Z5606,Z2285,Z2285⟩,⟨Z3454,(R (R Z6368 u82 82) u95 95),Z3454,Z3454⟩⟩,⟨⟨Z628,(R (R Z4783 u12 12) u76 76),(R Z7512 u82 82),Z628⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5205 u120 120),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5773,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3671,(R (R Z6656 u40 40) u104 104),Z3671,Z3671⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4850 u12 12) u76 76),(R Z7772 u95 95),(R Z809 u76 76)⟩,⟨Z1787,Z5355,Z1787,Z1787⟩,⟨Z2863,Z5868,Z2863,Z2863⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),Z6814,(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4301 u120 120),Z7060,(R Z190 u84 84)⟩,⟨Z1118,Z4983,Z1118,Z1118⟩,⟨(R (R Z2162 u46 46) u58 58),Z5512,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6192,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4711 u120 120),Z7253,(R u1 Z398 1)⟩,⟨(R Z1337 u94 94),(R Z5118 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2346,Z5641,Z2346,Z2346⟩,⟨Z3515,(R Z6422 u99 99),Z3515,Z3515⟩⟩,⟨⟨Z663,(R (R Z4800 u12 12) u76 76),Z7578,Z663⟩,⟨(R u64 Z1615 64),Z5245,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 Z2648 116),Z5795,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3738,Z6727,Z3738,Z3738⟩⟩,⟨⟨Z882,(R (R Z4868 u12 12) u76 76),(R (R (R Z7834 u40 40) u104 104) u111 111),Z882⟩,⟨Z1871,Z5401,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z5984,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4000 u12 12) u76 76),(R Z6852 u95 95),(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4036 u12 12) u76 76),Z6901,(R u65 Z21 65)⟩,⟨Z972,(R (R Z4889 u12 12) u76 76),Z972,Z972⟩,⟨Z1955,Z5429,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6048 u82 82),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z287,Z4515,Z7095,Z287⟩,⟨(R u71 Z1167 71),Z5041,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2219,Z5551,Z2219,Z2219⟩,⟨Z3351,Z6272,Z3351,Z3351⟩⟩,⟨⟨Z486,(R (R Z4750 u12 12) u76 76),Z7328,Z486⟩,⟨Z1396,(R (R Z5154 u84 84) u120 120),Z1396,Z1396⟩,⟨Z2426,Z5686,Z2426,Z2426⟩,⟨Z3572,(R (R Z6514 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4822 u12 12) u76 76),(R (R Z7647 u40 40) u104 104),(R u7 Z713 7)⟩,⟨Z1724,Z5298,Z1724,Z1724⟩,⟨Z2749,(R Z5829 u120 120),Z2749,Z2749⟩,⟨Z3803,(R (R Z6759 u40 40) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4112 u120 120),(R Z6939 u99 99),(R u1 Z39 1)⟩,⟨Z1041,(R Z4905 u84 84),Z1041,Z1041⟩,⟨(R u7 Z1997 7),Z5471,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),Z6110,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4580 u120 120),(R (R (R Z7153 u40 40) u99 99) u104 104),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5066 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2254,Z5580,Z2254,Z2254⟩,⟨Z3415,(R (R Z6332 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4768 u12 12) u76 76),(R (R Z7482 u40 40) u104 104),(R Z541 u76 76)⟩,⟨(R Z1442 u84 84),(R Z5182 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u121 Z2541 121),Z5736,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R (R Z6592 u95 95) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4838 u12 12) u76 76),(R (R Z7743 u40 40) u104 104),(R Z784 u12 12)⟩,⟨Z1755,(R Z5324 u120 120),Z1755,Z1755⟩,⟨(R Z2821 u120 120),Z5848,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3860,(R (R Z6799 u82 82) u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4180 u84 84) u120 120),(R (R Z7011 u40 40) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,(R Z4949 u120 120),Z1075,Z1075⟩,⟨(R u121 Z2123 121),Z5497,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),(R (R Z6152 u40 40) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4648,(R Z7211 u82 82),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5100 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2293 u76 76),(R Z5614 u120 120),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3470,(R (R (R Z6382 u40 40) u82 82) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z635,(R (R Z4788 u12 12) u76 76),(R (R Z7522 u82 82) u95 95),Z635⟩,⟨Z1557,Z5216,Z1557,Z1557⟩,⟨(R u116 Z2589 116),(R Z5783 u120 120),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3679,(R (R Z6676 u40 40) u104 104),Z3679,Z3679⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4856 u12 12) u76 76) u120 120),(R (R (R Z7779 u95 95) u99 99) u111 111),(R u1 Z817 1)⟩,⟨Z1818,Z5371,Z1818,Z1818⟩,⟨Z2868,(R Z5872 u120 120),Z2868,Z2868⟩,⟨(R (R Z3983 u12 12) u76 76),(R (R Z6824 u40 40) u104 104),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,(R Z7068 u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5007,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2173,Z5517,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6206 u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4720,(R (R Z7262 u95 95) u111 111),(R u65 Z422 65)⟩,⟨Z1346,(R Z5125 u84 84),Z1346,Z1346⟩,⟨(R u126 Z2382 126),Z5645,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,(R (R Z6432 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z679,(R (R Z4804 u12 12) u76 76),(R (R Z7592 u40 40) u104 104),Z679⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5265 u120 120),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2700 116),Z5800,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3755,Z6735,Z3755,Z3755⟩⟩,⟨⟨Z889,(R (R Z4872 u12 12) u76 76),Z889,Z889⟩,⟨Z1893,(R Z5412 u120 120),Z1893,Z1893⟩,⟨(R u121 Z2950 121),(R Z5996 u95 95),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4010 u12 12) u76 76),Z6862,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4016 u12 12) u76 76),(R (R Z6874 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z940,(R (R Z4877 u12 12) u76 76),Z940,Z940⟩,⟨Z1909,Z5418,Z1909,Z1909⟩,⟨(R u121 Z2955 121),(R (R Z6010 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4411 u120 120),(R (R Z7077 u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5018 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,Z5531,Z2185,Z2185⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6230,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4734 u12 12) u76 76),(R (R Z7283 u40 40) u104 104),(R u65 Z431 65)⟩,⟨Z1365,(R (R Z5135 u84 84) u120 120),Z1365,Z1365⟩,⟨(R u126 Z2391 126),(R Z5651 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,Z6456,Z3534,Z3534⟩⟩,⟨⟨Z689,(R (R Z4809 u12 12) u76 76),Z7608,Z689⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5809,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3776,(R (R Z6743 u40 40) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4042 u12 12) u76 76),Z6922,(R u65 Z27 65)⟩,⟨Z981,(R (R Z4894 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1972 u104 104),Z5437,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3020 57),(R Z6068 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z293,Z4539,Z7103,Z293⟩,⟨Z1195,Z5050,Z1195,Z1195⟩,⟨(R Z2239 u99 99),Z5562,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3372,(R Z6296 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z491,(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z7367 u95 95) u111 111),Z491⟩,⟨Z1405,(R (R Z5162 u84 84) u120 120),Z1405,Z1405⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z5702 u120 120),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3589,(R Z6536 u95 95),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4827 u12 12) u76 76),(R Z7688 u95 95),(R u7 Z723 7)⟩,⟨Z1740,(R Z5307 u120 120),Z1740,Z1740⟩,⟨Z2766,Z5834,Z2766,Z2766⟩,⟨Z3823,Z6766,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4136 u84 84),(R Z6951 u82 82),(R u1 Z45 1)⟩,⟨Z1053,(R Z4920 u84 84),Z1053,Z1053⟩,⟨(R u57 Z2089 57),(R Z5478 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z6122,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4608,(R Z7167 u111 111),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5073 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2271,Z5586,Z2271,Z2271⟩,⟨Z3428,(R Z6352 u82 82),Z3428,Z3428⟩⟩,⟨⟨Z606,(R (R Z4775 u12 12) u76 76),(R (R Z7494 u82 82) u99 99),Z606⟩,⟨Z1447,(R (R Z5190 u84 84) u120 120),Z1447,Z1447⟩,⟨(R u121 Z2550 121),(R Z5751 u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,Z6628,Z3647,Z3647⟩⟩,⟨⟨Z799,(R (R Z4843 u12 12) u76 76),(R (R Z7759 u40 40) u104 104),Z799⟩,⟨Z1760,Z5342,Z1760,Z1760⟩,⟨Z2830,Z5855,Z2830,Z2830⟩,⟨Z3866,(R Z6805 u82 82),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,Z4231,(R Z7039 u82 82),Z141⟩,⟨Z1088,Z4960,Z1088,Z1088⟩,⟨Z2136,(R Z5503 u120 120),Z2136,Z2136⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6168,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4683 u120 120),(R Z7224 u111 111),(R u71 Z363 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5106 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5628,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3498,Z6404,Z3498,Z3498⟩⟩,⟨⟨Z649,(R (R Z4793 u12 12) u76 76),(R (R (R (R Z7547 u40 40) u82 82) u99 99) u104 104),Z649⟩,⟨Z1574,Z5229,Z1574,Z1574⟩,⟨(R Z2634 u52 52),Z5788,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,Z6713,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4861 u12 12) u76 76),(R (R (R Z7809 u40 40) u104 104) u111 111),(R u65 Z854 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5388,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2876 u120 120),Z5964,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨(R (R Z3990 u12 12) u76 76),(R Z6839 u95 95),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4023 u12 12) u76 76),Z6880,(R u1 Z13 1)⟩,⟨Z958,(R (R Z4882 u12 12) u76 76),Z958,Z958⟩,⟨Z1922,Z5422,Z1922,Z1922⟩,⟨(R u121 Z2959 121),(R Z6020 u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z262,Z4462,(R Z7084 u82 82),Z262⟩,⟨(R u7 Z1145 7),(R Z5026 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R Z5539 u120 120),Z2189,Z2189⟩,⟨Z3318,Z6244,Z3318,Z3318⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4739 u12 12) u76 76),(R Z7298 u95 95),(R Z461 u12 12)⟩,⟨(R Z1388 u95 95),(R (R Z5145 u84 84) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2402,Z5662,Z2402,Z2402⟩,⟨Z3550,Z6472,Z3550,Z3550⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4814 u12 12) u76 76),(R (R Z7623 u40 40) u104 104),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z5815 u120 120),Z2735,Z2735⟩,⟨Z3783,(R Z6750 u82 82),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4046 u12 12) u76 76),(R (R Z6927 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z992 u52 52),(R (R (R Z4898 u12 12) u76 76) u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z1976 u104 104),Z5442,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3032 57),(R (R Z6082 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z297,Z4548,(R (R Z7123 u40 40) u104 104),Z297⟩,⟨Z1203,(R Z5055 u120 120),Z1203,Z1203⟩,⟨Z2243,Z5570,Z2243,Z2243⟩,⟨Z3378,(R Z6314 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z7407 u82 82),(R Z514 u12 12)⟩,⟨Z1416,(R Z5170 u84 84),Z1416,Z1416⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5706 u120 120),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3595,Z6556,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4831 u12 12) u76 76),(R (R Z7715 u99 99) u111 111),(R u71 Z742 71)⟩,⟨Z1746,(R Z5311 u120 120),Z1746,Z1746⟩,⟨Z2771,(R Z5840 u120 120),Z2771,Z2771⟩,⟨Z3837,(R Z6786 u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4160 u84 84),(R (R Z6966 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1060,Z4931,Z1060,Z1060⟩,⟨(R u57 Z2100 57),(R Z5485 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u116 Z3106 116),Z6132,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4635,Z7176,(R u71 Z331 71)⟩,⟨(R u121 Z1265 121),(R Z5088 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2279,(R Z5595 u120 120),Z2279,Z2279⟩,⟨Z3447,(R Z6362 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z623,(R (R Z4780 u12 12) u76 76),(R Z7500 u82 82),Z623⟩,⟨(R (R Z1470 u30 30) u61 61),Z5194,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2570,Z5766,Z2570,Z2570⟩,⟨Z3656,(R (R Z6644 u99 99) u111 111),Z3656,Z3656⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4847 u12 12) u76 76),(R Z7767 u111 111),(R Z806 u76 76)⟩,⟨Z1764,(R Z5349 u120 120),Z1764,Z1764⟩,⟨Z2837,Z5864,Z2837,Z2837⟩,⟨Z3939,(R Z6811 u99 99),Z3939,Z3939⟩⟩⟩,⟨⟨⟨Z164,Z4247,Z7055,Z164⟩,⟨Z1105,Z4965,Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5507 u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3221 64),(R Z6180 u82 82),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z387,(R Z4699 u120 120),Z7249,Z387⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5112 u84 84) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2342 u111 111),(R Z5635 u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3505,(R Z6416 u95 95),Z3505,Z3505⟩⟩,⟨⟨Z653,(R (R Z4797 u12 12) u76 76),(R (R (R (R Z7558 u40 40) u82 82) u104 104) u111 111),Z653⟩,⟨Z1606,Z5239,Z1606,Z1606⟩,⟨(R u116 Z2643 116),Z5792,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3733,Z6719,Z3733,Z3733⟩⟩,⟨⟨Z875,(R (R (R Z4865 u12 12) u76 76) u120 120),(R (R (R Z7826 u40 40) u99 99) u104 104),Z875⟩,⟨(R u116 Z1860 116),Z5395,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2940 57),(R Z5976 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z3996 u12 12) u76 76),Z6847,(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4030 u12 12) u76 76),(R Z6894 u99 99),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R (R (R Z4886 u12 12) u76 76) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5426,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6036,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,Z4486,(R (R (R Z7090 u40 40) u82 82) u104 104),Z269⟩,⟨(R u71 Z1158 71),Z5037,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5546,Z2207,Z2207⟩,⟨Z3323,(R Z6260 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z483,(R (R Z4747 u12 12) u76 76),Z7303,Z483⟩,⟨(R Z1393 u95 95),(R Z5150 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2415,Z5678,Z2415,Z2415⟩,⟨Z3568,(R Z6500 u95 95),Z3568,Z3568⟩⟩,⟨⟨Z705,(R (R Z4818 u12 12) u76 76),Z7633,Z705⟩,⟨Z1712,Z5292,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),Z5821,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3789,Z6754,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4083,Z6936,(R u1 Z36 1)⟩,⟨Z1027,(R (R (R Z4902 u12 12) u76 76) u120 120),Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z5462,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z6100,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4567,Z7133,(R u71 Z318 71)⟩,⟨Z1210,(R Z5061 u84 84),Z1210,Z1210⟩,⟨Z2248,Z5576,Z2248,Z2248⟩,⟨Z3386,(R Z6324 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z535,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R (R (R Z7456 u40 40) u95 95) u104 104),Z535⟩,⟨Z1427,(R Z5177 u84 84),Z1427,Z1427⟩,⟨(R u57 Z2518 57),Z5723,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R (R Z6576 u95 95) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4835 u12 12) u76 76) u120 120),(R Z7727 u111 111),(R Z779 u12 12)⟩,⟨Z1752,Z5319,Z1752,Z1752⟩,⟨(R u126 Z2815 126),Z5845,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,(R Z6795 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R Z4175 u84 84),(R (R Z6987 u40 40) u104 104),Z88⟩,⟨Z1072,Z4941,Z1072,Z1072⟩,⟨(R u121 Z2117 121),Z5492,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6140,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4644,(R Z7204 u82 82),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5095 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2290 u76 76),Z5608,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3456,(R Z6372 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z629,(R (R Z4784 u12 12) u76 76),(R (R Z7515 u82 82) u99 99),Z629⟩,⟨(R (R Z1497 u94 94) u95 95),Z5207,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5777,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3674,(R Z6664 u111 111),Z3674,Z3674⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4853 u12 12) u76 76),(R (R Z7773 u95 95) u111 111),(R Z810 u76 76)⟩,⟨Z1788,(R Z5360 u120 120),Z1788,Z1788⟩,⟨Z2864,(R Z5869 u120 120),Z2864,Z2864⟩,⟨(R (R (R Z3979 u12 12) u76 76) u84 84),Z6817,(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4303 u120 120),(R Z7061 u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1123 u82 82) u94 94),Z4990,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2164,Z5513,Z2164,Z2164⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R Z6198 u95 95),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4712 u120 120),Z7256,(R u65 Z415 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5121 u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2347 u111 111),Z5642,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3519,(R Z6424 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4801 u12 12) u76 76),(R Z7581 u99 99),(R (R Z675 u30 30) u46 46)⟩,⟨Z1623,Z5246,Z1623,Z1623⟩,⟨(R Z2665 u99 99),Z5796,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3739,Z6732,Z3739,Z3739⟩⟩,⟨⟨Z883,(R (R Z4869 u12 12) u76 76),(R (R (R Z7843 u40 40) u104 104) u111 111),Z883⟩,⟨Z1877,Z5402,Z1877,Z1877⟩,⟨(R u57 Z2947 57),Z5986,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4002 u12 12) u76 76),Z6857,(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4038 u12 12) u76 76) u120 120),(R (R Z6912 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z973,(R (R Z4890 u12 12) u76 76),Z973,Z973⟩,⟨Z1957,Z5431,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6052,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z288,Z4523,Z7096,Z288⟩,⟨(R u71 Z1171 71),Z5042,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2225,Z5555,Z2225,Z2225⟩,⟨Z3352,(R (R Z6276 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z7329 u111 111),(R Z487 u76 76)⟩,⟨Z1398,(R Z5155 u84 84),Z1398,Z1398⟩,⟨Z2427,(R Z5690 u120 120),Z2427,Z2427⟩,⟨Z3574,(R (R Z6516 u40 40) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z7659 u95 95),(R u7 Z716 7)⟩,⟨Z1726,Z5299,Z1726,Z1726⟩,⟨Z2755,Z5830,Z2755,Z2755⟩,⟨Z3805,(R Z6761 u111 111),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4115,(R (R Z6941 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z1044,(R Z4914 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z5472,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3056 121),Z6112,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4583,(R (R Z7155 u99 99) u111 111),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5069 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2256,(R Z5581 u120 120),Z2256,Z2256⟩,⟨Z3417,(R Z6340 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4769 u12 12) u76 76),(R Z7489 u82 82),(R Z543 u76 76)⟩,⟨(R Z1443 u76 76),(R (R Z5184 u84 84) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 Z2542 121),(R Z5744 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z6600 u95 95),Z3632,Z3632⟩⟩,⟨⟨Z787,(R (R Z4839 u12 12) u76 76),(R (R (R Z7749 u40 40) u99 99) u104 104),Z787⟩,⟨Z1756,Z5325,Z1756,Z1756⟩,⟨Z2825,Z5849,Z2825,Z2825⟩,⟨Z3861,(R Z6800 u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4188 u84 84),(R (R (R Z7017 u40 40) u99 99) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z4951,Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z5498,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z6154,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4659,(R (R Z7212 u82 82) u111 111),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5101 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2294 u76 76),Z5615,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3471,(R (R (R Z6384 u40 40) u82 82) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z641,(R (R Z4789 u12 12) u76 76),(R (R (R Z7526 u40 40) u82 82) u104 104),Z641⟩,⟨Z1558,(R Z5219 u120 120),Z1558,Z1558⟩,⟨(R u116 Z2598 116),Z5784,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3707,(R (R (R Z6680 u40 40) u104 104) u111 111),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4857 u12 12) u76 76),(R (R (R Z7787 u40 40) u95 95) u104 104),(R u1 Z823 1)⟩,⟨Z1820,(R Z5379 u120 120),Z1820,Z1820⟩,⟨(R Z2872 u120 120),Z5956,(R Z2872 u120 120),(R Z2872 u120 120)⟩,⟨(R (R Z3984 u12 12) u76 76),Z6829,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4358 u120 120),Z7069,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5010,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2175,(R Z5518 u120 120),Z2175,Z2175⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6208 u99 99),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4723 u120 120),(R (R Z7267 u40 40) u104 104),(R u65 Z424 65)⟩,⟨Z1347,(R Z5126 u84 84),Z1347,Z1347⟩,⟨(R u126 Z2384 126),(R Z5647 u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3527,(R Z6438 u111 111),Z3527,Z3527⟩⟩,⟨⟨Z680,(R (R Z4805 u12 12) u76 76),Z7593,Z680⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5266,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2706 116),Z5801,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3756,Z6736,Z3756,Z3756⟩⟩,⟨⟨Z917,(R (R (R Z4873 u12 12) u76 76) u120 120),Z917,Z917⟩,⟨Z1897,Z5413,Z1897,Z1897⟩,⟨(R u121 Z2951 121),Z6000,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4011 u12 12) u76 76),(R (R (R Z6864 u40 40) u99 99) u104 104),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4019 u12 12) u76 76),(R (R (R Z6875 u40 40) u104 104) u111 111),(R u1 Z6 1)⟩,⟨Z941,(R (R Z4879 u12 12) u76 76),Z941,Z941⟩,⟨Z1919,Z5419,Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R (R Z6012 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4415,Z7078,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5019,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,Z5534,Z2186,Z2186⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6232,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z436,(R (R Z4735 u12 12) u76 76),(R Z7293 u82 82),Z436⟩,⟨Z1369,(R Z5137 u84 84),Z1369,Z1369⟩,⟨(R u126 Z2393 126),Z5652,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z6460 u95 95),Z3545,Z3545⟩⟩,⟨⟨Z691,(R (R (R Z4810 u12 12) u76 76) u120 120),(R (R (R Z7613 u40 40) u99 99) u104 104),Z691⟩,⟨(R u1 Z1663 1),Z5277,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z5810,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,⟨Z3778,Z6744,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4043 u12 12) u76 76),(R Z6923 u95 95),(R u65 Z28 65)⟩,⟨Z982,(R (R (R Z4895 u12 12) u76 76) u120 120),Z982,Z982⟩,⟨(R Z1973 u104 104),Z5439,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3021 57),Z6072,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z294,(R Z4543 u120 120),(R Z7104 u111 111),Z294⟩,⟨Z1197,(R Z5051 u120 120),Z1197,Z1197⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z5563 u120 120),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3373,Z6300,Z3373,Z3373⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R (R Z7378 u40 40) u99 99) u104 104),(R Z492 u76 76)⟩,⟨Z1407,(R Z5163 u84 84),Z1407,Z1407⟩,⟨(R (R Z2503 u111 111) u128 128),Z5703,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3591,Z6548,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4828 u12 12) u76 76),(R (R Z7698 u95 95) u99 99),(R u7 Z725 7)⟩,⟨Z1741,Z5308,Z1741,Z1741⟩,⟨Z2767,(R Z5835 u120 120),Z2767,Z2767⟩,⟨Z3830,(R Z6770 u95 95),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4147 u84 84),(R (R Z6952 u82 82) u99 99),(R u65 Z62 65)⟩,⟨Z1054,Z4921,Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z5479,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6124,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4610 u120 120),Z7173,(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R Z5075 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2273,Z5589,Z2273,Z2273⟩,⟨Z3430,(R Z6356 u82 82),Z3430,Z3430⟩⟩,⟨⟨Z609,(R (R Z4777 u12 12) u76 76),(R Z7495 u82 82),Z609⟩,⟨Z1461,(R (R Z5191 u84 84) u120 120),Z1461,Z1461⟩,⟨(R u121 Z2551 121),(R Z5758 u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,(R Z6632 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z800,(R (R Z4844 u12 12) u76 76),(R (R (R Z7760 u40 40) u104 104) u111 111),Z800⟩,⟨Z1761,Z5344,Z1761,Z1761⟩,⟨Z2831,(R Z5860 u120 120),Z2831,Z2831⟩,⟨Z3868,Z6806,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z160,Z4239,(R (R Z7048 u40 40) u104 104),Z160⟩,⟨(R (R Z1098 u30 30) u54 54),Z4961,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2138,Z5504,Z2138,Z2138⟩,⟨Z3211,Z6172,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z365 71),(R Z4684 u120 120),Z7238,(R u71 Z365 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5107 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5629 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,Z6406,Z3500,Z3500⟩⟩,⟨⟨Z650,(R (R Z4794 u12 12) u76 76),(R (R Z7548 u82 82) u99 99),Z650⟩,⟨Z1577,Z5234,Z1577,Z1577⟩,⟨(R Z2635 u52 52),Z5789,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,Z6715,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4862 u12 12) u76 76),(R Z7812 u111 111),(R u65 Z856 65)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5389,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2877,Z5968,Z2877,Z2877⟩,⟨(R (R Z3991 u12 12) u76 76),(R Z6841 u99 99),(R (R Z3991 u12 12) u76 76),(R (R Z3991 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4024 u12 12) u76 76),(R Z6887 u82 82),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R Z4883 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5423,Z1923,Z1923⟩,⟨(R u121 Z2960 121),Z6026,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z265,Z4467,(R (R Z7086 u82 82) u95 95),Z265⟩,⟨(R u7 Z1146 7),Z5027,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z5540,Z2194,Z2194⟩,⟨Z3319,Z6248,Z3319,Z3319⟩⟩,⟨⟨Z472,(R (R Z4742 u12 12) u76 76),Z7299,Z472⟩,⟨(R Z1389 u95 95),(R Z5146 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2404,(R Z5669 u120 120),Z2404,Z2404⟩,⟨Z3563,(R (R Z6476 u40 40) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4815 u12 12) u76 76),(R (R (R Z7624 u40 40) u104 104) u111 111),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),Z5285,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5816,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3784,Z6751,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4047 u12 12) u76 76),Z6928,(R u65 Z32 65)⟩,⟨(R Z994 u52 52),(R (R Z4899 u12 12) u76 76),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1977,(R Z5451 u120 120),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R (R Z6084 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z298,Z4551,Z7124,Z298⟩,⟨Z1205,(R Z5058 u84 84),Z1205,Z1205⟩,⟨Z2244,Z5572,Z2244,Z2244⟩,⟨Z3382,(R Z6316 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),Z7445,(R Z515 u12 12)⟩,⟨(R Z1420 u12 12),(R Z5172 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2507,Z5707,Z2507,Z2507⟩,⟨Z3596,(R Z6560 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R Z4832 u12 12) u76 76),(R (R Z7723 u40 40) u104 104),(R (R Z754 u95 95) u111 111)⟩,⟨Z1749,Z5312,Z1749,Z1749⟩,⟨(R u126 Z2803 126),Z5841,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3839,(R (R Z6788 u40 40) u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4167 u84 84),Z6972,(R u65 Z68 65)⟩,⟨Z1064,Z4933,Z1064,Z1064⟩,⟨(R u57 Z2102 57),Z5486,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u116 Z3117 116),(R Z6134 u95 95),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4639 u120 120),(R Z7179 u95 95),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),(R Z5089 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2280,Z5597,Z2280,Z2280⟩,⟨Z3449,(R Z6364 u82 82),Z3449,Z3449⟩⟩,⟨⟨Z625,(R (R (R Z4781 u12 12) u76 76) u120 120),(R (R (R Z7507 u40 40) u82 82) u104 104),Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5195,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5771 u120 120),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3663,(R Z6652 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4848 u12 12) u76 76),(R (R Z7769 u95 95) u99 99),(R Z807 u76 76)⟩,⟨Z1771,Z5350,Z1771,Z1771⟩,⟨Z2839,(R Z5866 u120 120),Z2839,Z2839⟩,⟨(R (R Z3975 u12 12) u76 76),Z6812,(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4248,Z7058,(R (R Z188 u76 76) u84 84)⟩,⟨Z1106,Z4971,Z1106,Z1106⟩,⟨(R Z2160 u58 58),Z5508,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3231,Z6184,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),Z4703,(R Z7250 u99 99),(R u1 Z389 1)⟩,⟨Z1317,(R Z5115 u84 84),Z1317,Z1317⟩,⟨(R Z2344 u111 111),Z5636,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3509,Z6418,Z3509,Z3509⟩⟩,⟨⟨Z654,(R (R Z4798 u12 12) u76 76),(R (R (R Z7560 u40 40) u82 82) u104 104),Z654⟩,⟨Z1611,Z5241,Z1611,Z1611⟩,⟨(R u116 Z2644 116),(R Z5793 u120 120),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3735,Z6720,Z3735,Z3735⟩⟩,⟨⟨Z877,(R (R Z4866 u12 12) u76 76),(R (R Z7831 u99 99) u111 111),Z877⟩,⟨(R u116 Z1864 116),Z5396,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2941 57),Z5978,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z6848 u95 95),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4034 u12 12) u76 76),(R (R Z6896 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z969,(R (R Z4887 u12 12) u76 76),Z969,Z969⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5427,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2964 121),Z6040,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z270,Z4499,(R Z7091 u82 82),Z270⟩,⟨(R u71 Z1161 71),(R Z5039 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,Z5547,Z2210,Z2210⟩,⟨Z3326,Z6264,Z3326,Z3326⟩⟩,⟨⟨Z484,(R (R (R Z4748 u12 12) u76 76) u120 120),(R Z7316 u82 82),Z484⟩,⟨Z1394,(R Z5151 u84 84),Z1394,Z1394⟩,⟨Z2423,Z5679,Z2423,Z2423⟩,⟨Z3569,(R Z6508 u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4819 u12 12) u76 76),Z7639,(R u7 Z707 7)⟩,⟨Z1720,(R Z5295 u120 120),Z1720,Z1720⟩,⟨Z2746,Z5827,Z2746,Z2746⟩,⟨Z3792,(R Z6757 u99 99),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R Z6937 u95 95),(R u1 Z37 1)⟩,⟨Z1032,(R (R Z4903 u12 12) u76 76),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z5466,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),Z6104,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4575,(R (R Z7147 u40 40) u104 104),(R u71 Z319 71)⟩,⟨Z1222,(R Z5062 u84 84),Z1222,Z1222⟩,⟨Z2250,Z5577,Z2250,Z2250⟩,⟨Z3388,Z6328,Z3388,Z3388⟩⟩,⟨⟨Z538,(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R (R Z7469 u40 40) u99 99) u104 104),Z538⟩,⟨Z1433,(R (R Z5180 u84 84) u120 120),Z1433,Z1433⟩,⟨(R u121 Z2535 121),Z5730,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,(R Z6580 u95 95),Z3611,Z3611⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4836 u12 12) u76 76),(R Z7737 u95 95),(R Z780 u12 12)⟩,⟨Z1753,Z5320,Z1753,Z1753⟩,⟨(R u126 Z2816 126),Z5846,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,(R Z6796 u82 82),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4176 u84 84),Z6988,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,Z4946,Z1073,Z1073⟩,⟨(R u121 Z2119 121),Z5493,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6144 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4645,(R Z7205 u82 82),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5096 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2291 u76 76),Z5609,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3458,(R (R Z6376 u82 82) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z631,(R (R Z4786 u12 12) u76 76),(R (R (R Z7517 u40 40) u82 82) u104 104),Z631⟩,⟨(R Z1498 u94 94),Z5214,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5780 u120 120),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3675,Z6672,Z3675,Z3675⟩⟩,⟨⟨Z811,(R (R Z4854 u12 12) u76 76),(R (R (R (R Z7777 u40 40) u95 95) u99 99) u104 104),Z811⟩,⟨Z1790,Z5362,Z1790,Z1790⟩,⟨Z2865,(R Z5870 u120 120),Z2865,Z2865⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),Z6818,(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4305,(R (R Z7063 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1124 u82 82) u94 94),Z4991,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2166,Z5514,Z2166,Z2166⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z6200 u95 95),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4715,(R (R Z7258 u95 95) u99 99),(R u65 Z418 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5123 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u126 Z2377 126),Z5643,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,Z6428,Z3521,Z3521⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4802 u12 12) u76 76),Z7584,(R (R Z676 u30 30) u46 46)⟩,⟨(R u64 Z1626 64),Z5250,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u116 Z2694 116),Z5798,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3741,Z6733,Z3741,Z3741⟩⟩,⟨⟨Z885,(R (R Z4870 u12 12) u76 76),Z885,Z885⟩,⟨Z1879,Z5406,Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5988,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4007 u12 12) u76 76),(R (R Z6858 u40 40) u104 104),(R (R Z4007 u12 12) u76 76),(R (R Z4007 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4039 u12 12) u76 76) u120 120),(R Z6918 u82 82),(R u65 Z23 65)⟩,⟨Z975,(R (R (R Z4891 u12 12) u76 76) u120 120),Z975,Z975⟩,⟨Z1968,Z5433,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6054,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z290,Z4524,(R Z7098 u95 95),Z290⟩,⟨(R u71 Z1174 71),Z5047,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z5556 u120 120),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3353,(R Z6284 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4752 u12 12) u76 76) u84 84),Z7333,(R Z488 u76 76)⟩,⟨Z1399,(R Z5156 u84 84),Z1399,Z1399⟩,⟨Z2454,(R Z5695 u120 120),Z2454,Z2454⟩,⟨Z3575,(R Z6524 u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4824 u12 12) u76 76),(R (R Z7662 u40 40) u104 104),(R u7 Z719 7)⟩,⟨Z1729,(R Z5300 u120 120),Z1729,Z1729⟩,⟨Z2758,Z5831,Z2758,Z2758⟩,⟨Z3806,Z6763,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,Z6942,(R u1 Z41 1)⟩,⟨Z1047,(R Z4915 u84 84),Z1047,Z1047⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),Z5473,(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,⟨(R u121 Z3057 121),(R Z6114 u82 82),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4590,(R (R Z7158 u40 40) u104 104),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5070 u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2259,Z5583,Z2259,Z2259⟩,⟨Z3422,Z6346,Z3422,Z3422⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4771 u12 12) u76 76),(R Z7490 u82 82),(R Z544 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5186 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u121 Z2544 121),Z5745,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,(R (R Z6610 u40 40) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z788,(R (R Z4840 u12 12) u76 76),(R Z7750 u99 99),Z788⟩,⟨Z1757,(R Z5337 u120 120),Z1757,Z1757⟩,⟨Z2826,(R Z5850 u120 120),Z2826,Z2826⟩,⟨Z3862,(R (R (R Z6801 u40 40) u82 82) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R (R Z7027 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z4952,Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z5500 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z6158 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4663 u120 120),Z7216,(R u7 Z342 7)⟩,⟨Z1282,(R Z5102 u84 84),Z1282,Z1282⟩,⟨Z2310,Z5616,Z2310,Z2310⟩,⟨Z3472,(R Z6386 u82 82),Z3472,Z3472⟩⟩,⟨⟨Z644,(R (R Z4790 u12 12) u76 76),(R (R Z7535 u82 82) u95 95),Z644⟩,⟨Z1560,Z5220,Z1560,Z1560⟩,⟨(R Z2611 u82 82),Z5785,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3708,(R (R Z6686 u40 40) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4858 u12 12) u76 76),(R (R Z7791 u95 95) u111 111),(R u65 Z849 65)⟩,⟨Z1822,Z5382,Z1822,Z1822⟩,⟨(R Z2873 u120 120),Z5958,(R Z2873 u120 120),(R Z2873 u120 120)⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z6832 u99 99),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4360 u120 120),(R Z7073 u95 95),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5012,Z1129,Z1129⟩,⟨Z2177,Z5519,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6212,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4726 u120 120),Z7268,(R u65 Z427 65)⟩,⟨Z1349,(R Z5127 u84 84),Z1349,Z1349⟩,⟨(R u126 Z2386 126),Z5648,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3530,(R Z6440 u111 111),Z3530,Z3530⟩⟩,⟨⟨Z683,(R (R Z4806 u12 12) u76 76),(R Z7601 u95 95),Z683⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5270,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R (R u116 Z2713 116) u120 120),Z5805,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,⟨Z3757,Z6737,Z3757,Z3757⟩⟩,⟨⟨Z919,(R (R Z4874 u12 12) u76 76),Z919,Z919⟩,⟨Z1900,(R Z5415 u120 120),Z1900,Z1900⟩,⟨(R u121 Z2952 121),(R Z6002 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z6865 u99 99),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4020 u12 12) u76 76),(R (R Z6877 u40 40) u104 104),(R u1 Z7 1)⟩,⟨Z942,(R (R (R Z4880 u12 12) u76 76) u120 120),Z942,Z942⟩,⟨Z1920,Z5420,Z1920,Z1920⟩,⟨(R u121 Z2957 121),Z6014,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4447,(R Z7082 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5021,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z5537,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6236,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z440,(R (R Z4736 u12 12) u76 76),Z7294,Z440⟩,⟨Z1370,(R Z5138 u84 84),Z1370,Z1370⟩,⟨(R u126 Z2394 126),Z5655,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,Z6464,Z3546,Z3546⟩⟩,⟨⟨Z696,(R (R Z4811 u12 12) u76 76),(R Z7614 u99 99),Z696⟩,⟨(R u1 Z1672 1),Z5278,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z5811 u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,⟨Z3780,(R Z6745 u111 111),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4044 u12 12) u76 76),Z6924,(R u65 Z29 65)⟩,⟨Z984,(R (R Z4896 u12 12) u76 76),Z984,Z984⟩,⟨(R Z1974 u104 104),(R Z5440 u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3022 57),(R Z6076 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z295,(R Z4544 u120 120),Z7112,Z295⟩,⟨Z1200,Z5053,Z1200,Z1200⟩,⟨(R (R Z2241 u99 99) u111 111),Z5565,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3375,Z6304,Z3375,Z3375⟩⟩,⟨⟨Z493,(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z7391 u40 40) u104 104),Z493⟩,⟨Z1409,(R Z5164 u84 84),Z1409,Z1409⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z5704,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3593,(R (R Z6550 u40 40) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4829 u12 12) u76 76),(R (R Z7707 u40 40) u104 104),(R u71 Z733 71)⟩,⟨Z1743,Z5309,Z1743,Z1743⟩,⟨Z2769,(R Z5836 u120 120),Z2769,Z2769⟩,⟨Z3833,(R (R Z6774 u40 40) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4148 u84 84),(R (R (R Z6954 u40 40) u82 82) u104 104),(R u65 Z63 65)⟩,⟨Z1056,Z4923,Z1056,Z1056⟩,⟨(R u57 Z2097 57),Z5480,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z3090 64),Z6128,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4614,(R Z7174 u82 82),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5085 u84 84) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2274,Z5590,Z2274,Z2274⟩,⟨Z3443,(R Z6358 u82 82),Z3443,Z3443⟩⟩,⟨⟨Z620,(R (R Z4778 u12 12) u76 76),(R (R (R Z7496 u40 40) u82 82) u104 104),Z620⟩,⟨Z1464,(R Z5192 u84 84),Z1464,Z1464⟩,⟨Z2556,Z5759,Z2556,Z2556⟩,⟨Z3651,(R (R (R Z6634 u40 40) u99 99) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z804,(R (R Z4845 u12 12) u76 76),(R (R Z7762 u40 40) u104 104),Z804⟩,⟨Z1762,Z5346,Z1762,Z1762⟩,⟨Z2833,(R Z5861 u120 120),Z2833,Z2833⟩,⟨Z3875,Z6807,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4243 u120 120),(R Z7050 u111 111),(R Z162 u12 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4963 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2145,Z5505,Z2145,Z2145⟩,⟨(R u64 Z3219 64),Z6174,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4687,(R Z7241 u99 99),(R u71 Z366 71)⟩,⟨(R Z1312 u58 58),(R Z5109 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2330,Z5630,Z2330,Z2330⟩,⟨Z3501,Z6408,Z3501,Z3501⟩⟩,⟨⟨Z651,(R (R Z4795 u12 12) u76 76),(R (R (R Z7549 u82 82) u99 99) u111 111),Z651⟩,⟨Z1578,Z5235,Z1578,Z1578⟩,⟨(R Z2637 u52 52),Z5790,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3719,Z6716,Z3719,Z3719⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4863 u12 12) u76 76),(R (R (R Z7823 u40 40) u99 99) u104 104),(R Z859 u82 82)⟩,⟨(R u116 Z1858 116),Z5390,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u64 Z2887 64),Z5972,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R (R Z3992 u12 12) u76 76),(R (R Z6843 u40 40) u104 104),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4026 u12 12) u76 76),Z6888,(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z4884 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,Z5424,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z6028,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,Z4471,(R (R Z7088 u82 82) u99 99),Z267⟩,⟨(R u7 Z1148 7),Z5029,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z5542,Z2196,Z2196⟩,⟨Z3321,Z6252,Z3321,Z3321⟩⟩,⟨⟨Z473,(R (R Z4745 u12 12) u76 76),(R Z7300 u99 99),Z473⟩,⟨(R Z1390 u95 95),(R Z5148 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2407,Z5671,Z2407,Z2407⟩,⟨Z3564,(R Z6484 u111 111),Z3564,Z3564⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4816 u12 12) u76 76),(R (R Z7626 u40 40) u104 104),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5289 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5817,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3786,Z6752,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4052 u84 84),(R Z6932 u82 82),(R u65 Z33 65)⟩,⟨(R Z996 u52 52),(R (R Z4900 u12 12) u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u7 Z1990 7),Z5453,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z6086,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4552,(R Z7125 u111 111),(R u7 Z309 7)⟩,⟨Z1206,(R Z5059 u84 84),Z1206,Z1206⟩,⟨Z2245,Z5573,Z2245,Z2245⟩,⟨Z3384,Z6320,Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),Z7447,(R Z518 u12 12)⟩,⟨Z1421,(R (R Z5175 u84 84) u120 120),Z1421,Z1421⟩,⟨(R u57 Z2509 57),(R Z5714 u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,Z6568,Z3608,Z3608⟩⟩,⟨⟨Z758,(R (R Z4833 u12 12) u76 76),(R (R (R Z7724 u40 40) u104 104) u111 111),Z758⟩,⟨Z1750,Z5313,Z1750,Z1750⟩,⟨(R u126 Z2806 126),Z5842,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3840,(R Z6793 u82 82),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u84 84),Z6976,(R u65 Z70 65)⟩,⟨Z1067,(R Z4934 u120 120),Z1067,Z1067⟩,⟨(R u121 Z2112 121),Z5487,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3120 u128 128),(R Z6136 u95 95),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4640 u120 120),(R Z7185 u111 111),(R u71 Z333 71)⟩,⟨(R u121 Z1270 121),(R Z5092 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2282,(R Z5605 u120 120),Z2282,Z2282⟩,⟨Z3451,(R (R Z6366 u82 82) u95 95),Z3451,Z3451⟩⟩,⟨⟨Z626,(R (R Z4782 u12 12) u76 76),(R Z7508 u82 82),Z626⟩,⟨(R (R Z1495 u94 94) u95 95),Z5196,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5772,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3665,(R (R Z6654 u40 40) u104 104),Z3665,Z3665⟩⟩,⟨⟨Z808,(R (R Z4849 u12 12) u76 76),(R (R (R Z7771 u40 40) u95 95) u104 104),Z808⟩,⟨Z1773,Z5351,Z1773,Z1773⟩,⟨Z2862,(R Z5867 u120 120),Z2862,Z2862⟩,⟨(R (R Z3976 u12 12) u76 76),(R (R Z6813 u40 40) u104 104),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4251,(R Z7059 u95 95),(R Z189 u76 76)⟩,⟨Z1112,(R Z4976 u120 120),Z1112,Z1112⟩,⟨(R (R Z2161 u46 46) u58 58),Z5509,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6188,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4707,(R (R Z7252 u40 40) u104 104),(R u1 Z392 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5117 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2345 u111 111),Z5637,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3512,Z6420,Z3512,Z3512⟩⟩,⟨⟨Z657,(R (R Z4799 u12 12) u76 76),(R (R Z7561 u82 82) u111 111),Z657⟩,⟨Z1614,Z5243,Z1614,Z1614⟩,⟨(R u116 Z2646 116),Z5794,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3737,(R (R Z6726 u40 40) u104 104),Z3737,Z3737⟩⟩,⟨⟨Z879,(R (R Z4867 u12 12) u76 76),(R (R Z7833 u40 40) u104 104),Z879⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5400 u120 120),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u57 Z2945 57),Z5980,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z3999 u12 12) u76 76),(R (R (R Z6851 u40 40) u95 95) u104 104),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4035 u12 12) u76 76),Z6897,(R u65 Z20 65)⟩,⟨Z971,(R (R Z4888 u12 12) u76 76),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5428 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6044,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z271,Z4507,(R (R Z7092 u82 82) u111 111),Z271⟩,⟨(R u71 Z1165 71),Z5040,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R Z5548 u120 120),Z2212,Z2212⟩,⟨Z3339,(R Z6268 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z485,(R (R Z4749 u12 12) u76 76),Z7320,Z485⟩,⟨Z1395,(R Z5153 u84 84),Z1395,Z1395⟩,⟨Z2425,(R Z5684 u120 120),Z2425,Z2425⟩,⟨Z3570,Z6512,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4821 u12 12) u76 76),Z7646,(R u7 Z710 7)⟩,⟨Z1723,Z5296,Z1723,Z1723⟩,⟨Z2748,Z5828,Z2748,Z2748⟩,⟨Z3801,Z6758,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4111 u120 120),Z6938,(R u1 Z38 1)⟩,⟨Z1038,(R Z4904 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z5470 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z6108,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4579 u120 120),Z7148,(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5063 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,(R Z5578 u120 120),Z2253,Z2253⟩,⟨Z3390,(R (R Z6330 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4767 u12 12) u76 76) u84 84),(R (R Z7479 u40 40) u104 104),(R Z540 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5181 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u121 Z2538 121),(R Z5735 u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,(R (R (R Z6584 u40 40) u95 95) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4837 u12 12) u76 76),(R (R Z7738 u95 95) u111 111),(R Z783 u12 12)⟩,⟨Z1754,Z5321,Z1754,Z1754⟩,⟨(R u126 Z2818 126),(R Z5847 u120 120),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,(R Z6798 u82 82),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4178 u84 84) u120 120),(R (R Z6996 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,Z4947,Z1074,Z1074⟩,⟨(R u121 Z2121 121),(R Z5496 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6148,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4646,(R (R Z7206 u82 82) u95 95),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z5099 u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2292 u76 76),Z5613,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3469,(R Z6380 u82 82),Z3469,Z3469⟩⟩,⟨⟨Z632,(R (R Z4787 u12 12) u76 76),(R Z7518 u82 82),Z632⟩,⟨Z1554,Z5215,Z1554,Z1554⟩,⟨(R u116 Z2587 116),Z5781,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3677,(R (R Z6674 u40 40) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4855 u12 12) u76 76),(R (R Z7778 u95 95) u99 99),(R u1 Z814 1)⟩,⟨Z1791,(R Z5370 u120 120),Z1791,Z1791⟩,⟨Z2866,Z5871,Z2866,Z2866⟩,⟨(R (R Z3982 u12 12) u76 76),Z6821,(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4307,Z7064,Z194⟩,⟨(R Z1126 u94 94),Z5001,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,Z5515,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6204,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4716,(R Z7261 u95 95),(R u65 Z421 65)⟩,⟨Z1341,(R (R Z5124 u84 84) u120 120),Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z5644 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,(R (R Z6430 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4803 u12 12) u76 76),(R Z7588 u95 95),(R (R Z677 u30 30) u46 46)⟩,⟨Z1649,(R Z5255 u120 120),Z1649,Z1649⟩,⟨(R u116 Z2695 116),(R Z5799 u120 120),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3754,(R Z6734 u82 82),Z3754,Z3754⟩⟩,⟨⟨Z888,(R (R Z4871 u12 12) u76 76),Z888,Z888⟩,⟨Z1888,Z5407,Z1888,Z1888⟩,⟨(R u121 Z2949 121),Z5992,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z6860 u111 111),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4040 u12 12) u76 76) u120 120),Z6919,(R u65 Z25 65)⟩,⟨Z976,(R (R Z4892 u12 12) u76 76),Z976,Z976⟩,⟨Z1969,Z5435,Z1969,Z1969⟩,⟨Z3018,Z6056,Z3018,Z3018⟩⟩,⟨⟨Z291,Z4527,(R Z7100 u99 99),Z291⟩,⟨Z1182,(R Z5048 u120 120),Z1182,Z1182⟩,⟨(R (R Z2237 u99 99) u111 111),Z5558,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3355,Z6292,Z3355,Z3355⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z7334 u95 95),(R Z489 u76 76)⟩,⟨Z1401,(R Z5157 u84 84),Z1401,Z1401⟩,⟨Z2461,Z5697,Z2461,Z2461⟩,⟨Z3579,Z6532,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4825 u12 12) u76 76),(R (R (R Z7668 u40 40) u99 99) u104 104),(R u7 Z720 7)⟩,⟨Z1732,Z5301,Z1732,Z1732⟩,⟨Z2761,(R Z5832 u120 120),Z2761,Z2761⟩,⟨Z3808,Z6764,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4123 u84 84),(R Z6946 u82 82),(R u1 Z42 1)⟩,⟨Z1049,(R (R Z4918 u84 84) u120 120),Z1049,Z1049⟩,⟨Z2083,Z5474,Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R Z6116 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4594,(R (R Z7163 u40 40) u104 104),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5071 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2269,(R Z5584 u120 120),Z2269,Z2269⟩,⟨Z3425,Z6348,Z3425,Z3425⟩⟩,⟨⟨Z545,(R (R Z4772 u12 12) u76 76),(R Z7491 u82 82),Z545⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5187 u84 84) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2547 121),Z5748,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R (R Z6612 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z794,(R (R Z4841 u12 12) u76 76),(R Z7753 u99 99),Z794⟩,⟨Z1758,Z5339,Z1758,Z1758⟩,⟨Z2827,(R Z5851 u120 120),Z2827,Z2827⟩,⟨Z3863,(R Z6802 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4211,(R (R Z7030 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z4953,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z5501,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z6160 u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4664 u120 120),(R Z7220 u99 99),(R u71 Z361 71)⟩,⟨Z1288,(R Z5104 u84 84),Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),Z5617,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,(R (R Z6392 u82 82) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z646,(R (R Z4791 u12 12) u76 76),(R (R (R Z7541 u40 40) u82 82) u104 104),Z646⟩,⟨Z1566,Z5222,Z1566,Z1566⟩,⟨Z2613,(R Z5786 u120 120),Z2613,Z2613⟩,⟨Z3710,(R (R Z6688 u40 40) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4859 u12 12) u76 76),(R (R (R Z7798 u40 40) u99 99) u104 104),(R u65 Z851 65)⟩,⟨Z1827,Z5383,Z1827,Z1827⟩,⟨(R Z2874 u120 120),Z5960,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R (R Z3987 u12 12) u76 76),(R (R Z6834 u40 40) u104 104),(R (R Z3987 u12 12) u76 76),(R (R Z3987 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4363,Z7074,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5013,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,Z5520,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z6216 u40 40) u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4727 u120 120),(R (R (R Z7273 u40 40) u99 99) u104 104),(R u65 Z428 65)⟩,⟨Z1358,(R Z5128 u84 84),Z1358,Z1358⟩,⟨(R u126 Z2388 126),Z5649,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,Z6448,Z3531,Z3531⟩⟩,⟨⟨Z685,(R (R Z4807 u12 12) u76 76),(R (R Z7602 u95 95) u111 111),Z685⟩,⟨(R (R Z1657 u95 95) u128 128),Z5271,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z5806,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨Z3763,(R Z6739 u95 95),Z3763,Z3763⟩⟩,⟨⟨Z926,(R (R Z4875 u12 12) u76 76),Z926,Z926⟩,⟨Z1902,(R Z5416 u120 120),Z1902,Z1902⟩,⟨(R u121 Z2953 121),(R Z6004 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4014 u12 12) u76 76),(R (R Z6866 u99 99) u111 111),(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30179 ok30179)
