import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s26161 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864791193073483830) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 918834384642424884) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 16442933274) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696987758) (lf 96768029491236) (lf 24696987758) (lf 24696987758))) (node (node (lf 1155211) (lf 1008900880973791260) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 1117010363385823284) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 76974940848136) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310388927) (lf 7969885257028256448574) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 1117009263874179100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483357) (lf 1035944469373550650) (lf 483357) (lf 483357)) (node (lf 14832853205) (lf 7010483400919983849484) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 1946378261) (lf 954875276826345512) (lf 1946378261) (lf 1946378261)) (node (lf 125908377215173) (lf 9150593984532266614870) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789637) (lf 90170020102166) (lf 15369789637) (lf 15369789637)) (lf 3383707))) (node (node (node (lf 1597579) (lf 918844284475113544) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 123151745237044) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 1103492970386636836) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 855785095410728998) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401546) (lf 126450682724380) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132504104607889) (lf 1080990361923141684) (lf 132504104607889) (lf 132504104607889)) (node (lf 8191327264458147414166) (lf 87970057289736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3547567) (lf 122060286967896) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044239291965446) (lf 1144037459110920220) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 140200686117023) (lf 7822320312737077985344) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025162959) (lf 12349177868) (lf 123710025162959) (lf 123710025162959)) (lf 3424597)) (node (node (lf 10805829783) (lf 1117018059967332392) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 1103463281693196296) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 8781541974282720559126) (lf 16577781959) (lf 16577781959)) (lf 3489890315))) (node (node (node (lf 9463472261) (lf 1008923970718318603) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 918844280247222324) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1103512761998884906) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 882806693846089776) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 112155286781980) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 8265042165009354391606) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498056) (lf 12349145096) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293455)) (node (node (lf 14563942551) (lf 100059182432296) (lf 14563942551) (lf 14563942551)) (node (lf 106115624272032) (lf 7896161336625625464904) (lf 106115624272032) (lf 106115624272032)) (node (lf 9371950412022486253726) (lf 7305604288900155785236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490145)) (node (node (lf 10625756967207516225552) (lf 1144008871808237612) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486466154191170060422) (lf 1103472078054785036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664420122824) (lf 999900282681540634) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 9328558120))) (node (node (node (lf 1237127) (lf 116553870016540) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 1080976068271767604) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 16443228222) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307161176) (lf 891820490707484740) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456905) (lf 918844280247222300) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 9371954895824997842998) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 972878685320429716) (lf 1026920777309929512) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235375299) (lf 9371909876321398472788) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 7969786154746709934100) (lf 6913040483) (lf 6913040483)) (lf 3482023)) (node (node (lf 12013838499) (lf 8486457131592242069548) (lf 12013838499) (lf 12013838499)) (node (lf 119310502109321) (lf 1103490770289606676) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194343) (lf 108862389141536) (lf 16175194343) (lf 16175194343)) (lf 105562176487476)))) (node (node (node (node (lf 548883) (lf 1008906381149601846) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 1008906378532012084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 1103478676466827296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175186096) (lf 909828290805055524) (lf 16175186096) (lf 16175186096))) (node (node (lf 1155085) (lf 1116987273641295900) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1080983764853276724) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 81372987424776) (lf 122610110882003) (lf 122610110882003)) (node (lf 140204243271870) (lf 108864805060676) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 46731190509573) (lf 1026938369496236060) (lf 46731190509573) (lf 46731190509573)) (node (lf 434221) (lf 1008923970718318650) (lf 434221) (lf 434221)) (node (lf 14832804045) (lf 828752500785184780) (lf 14832804045) (lf 14832804045)) (lf 3227975)) (node (node (lf 1946329101) (lf 1008922871206674472) (lf 1946329101) (lf 1946329101)) (node (lf 117111747289221) (lf 9371981935014948159574) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099004218327990436) (lf 7305703369191469744150) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 1026930675263766600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 136347495383092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 1103478676869480486) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 1071957877524906022) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 100059450884124) (lf 647215) (lf 647215)) (node (lf 1080969475564880016) (lf 1144050653250650164) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798001593970114710) (lf 828753600028393480) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227913)) (node (node (lf 14429642899) (lf 1144046255204073500) (lf 14429642899) (lf 14429642899)) (node (lf 1144019871287656606) (lf 9150503900445091135552) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202833862815) (lf 8781541968785162420236) (lf 140202833862815) (lf 140202833862815)) (lf 3408215)) (node (node (lf 12819095707) (lf 94561892728876) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 1103473177297993736) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 130851950936086) (lf 131407143297191) (lf 131407143297191)) (lf 3892543499))) (node (node (node (lf 10000375941) (lf 1026943869403299936) (lf 10000375941) (lf 10000375941)) (node (lf 3288703013) (lf 1008916274136809524) (lf 3288703013) (lf 3288703013)) (node (lf 14698602707) (lf 1103490772168654896) (lf 14698602707) (lf 14698602707)) (node (lf 17114800375) (lf 7305766433879904206896) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842271574581133446) (lf 123151745237020) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 8265096208204882935862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384981) (lf 104462731952136) (lf 14564384981) (lf 14564384981)) (lf 3211543)) (node (node (lf 10805747849) (lf 112155286732840) (lf 10805747849) (lf 10805747849)) (node (lf 4765294659) (lf 8265105225299742343240) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 6125039689778361270292) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424613)) (node (node (lf 123708011454623) (lf 9150404810258172526636) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964805) (lf 16442818572) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355549855944) (lf 6125057710773940551712) (lf 136355549855944) (lf 136355549855944)) (lf 116557292929064))) (node (node (node (lf 40134925950981) (lf 125351036780572) (lf 40134925950981) (lf 40134925950981)) (node (lf 4228243499) (lf 981901273039798324) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 16443293766) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130777) (lf 1071964475802632260) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675923) (lf 1080973869248479260) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 900825483422728250) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 6493929530858903093260) (lf 122610379350219) (lf 122610379350219)) (lf 3309863)) (node (node (lf 1269787) (lf 117653516009512) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 9150593983432754987092) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 107762072190996) (lf 1876195) (lf 1876195)) (lf 3252619)) (node (node (lf 15235080355) (lf 8486466138791496826924) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1103472078725873686) (lf 1663051) (lf 1663051)) (node (lf 140203907735783) (lf 122056528871456) (lf 140203907735783) (lf 140203907735783)) (lf 116557561364532)))) (node (node (node (node (lf 1204357) (lf 136348770959418) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 1116992771199516724) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849485) (lf 1103500666699710496) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7305766427282834440228) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 105557411659804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 1035951066443415604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804653084887) (lf 82472499068936) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195139) (lf 130855037943876) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 1008926169741606940) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 1117010363385823290) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 7969741114352389636108) (lf 69825498701915) (lf 69825498701915)) (lf 3408201)) (node (node (lf 4228128799) (lf 1144030862041055272) (lf 4228128799) (lf 4228128799)) (node (lf 7822338331541218279556) (lf 9150593986731289870426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219110) (lf 972878684648833046) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9060171787))) (node (node (node (lf 2483101701) (lf 963886874261880839) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 954868679756480564) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 1103490771497566246) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 8191246172719034187814) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 963870381587218460) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 1026920777309962294) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 93467615510536) (lf 66526426882133) (lf 66526426882133)) (lf 3195149)) (node (node (lf 118209782145171) (lf 94561892663336) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 9371900858127027437632) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 130851279847436) (lf 140202699612319) (lf 140202699612319)) (lf 3277145)) (node (node (lf 14966841503) (lf 954857684640104492) (lf 14966841503) (lf 14966841503)) (node (lf 118211393167559) (lf 1103489669972656136) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504023753) (lf 7010483408616565243930) (lf 15504023753) (lf 15504023753)) (lf 123154362794012))) (node (node (node (lf 13221666949) (lf 1035953267681312868) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1117002666804314164) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 134702926594110) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 108863462883376) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 136347495383068) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 9371900852629469298742) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622493385) (lf 8191246156226359771144) (lf 123709622493385) (lf 123709622493385)) (lf 3326231)) (node (node (lf 14563844233) (lf 123151745187880) (lf 14563844233) (lf 14563844233)) (node (lf 13356277955) (lf 9150611991234194735176) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 87970862596116) (lf 123710025179297) (lf 123710025179297)) (lf 3457383)) (node (node (lf 123708011454609) (lf 1144008871808286764) (lf 123708011454609) (lf 123708011454609)) (node (lf 1477229061188665412) (lf 1103469879568367636) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16040681643) (lf 91270202834976) (lf 16040681643) (lf 16040681643)) (lf 126452897726504))) (node (node (node (lf 9740205152083120300038) (lf 819749693805658140) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879702699) (lf 1080980466318344244) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406036) (lf 16443441240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007261) (lf 1071965575314260038) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 1035940071326973980) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 1116998268757737530) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 828747003226963980) (lf 122610245066907) (lf 122610245066907)) (lf 3178801)) (node (node (lf 86871821664394) (lf 139646432919592) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853827) (lf 9371981933915436531796) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 122055723565076) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 1351717) (lf 8486511174787770613804) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 1103490770423824406) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 7305658340891777351716) (lf 16040911055) (lf 16040911055)) (lf 125353654517812)))) (node (node (node (node (lf 1335431) (lf 1008911878707740736) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 112155286782004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027404) (lf 134702523777060) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023669) (lf 828759099599880230) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 117653515960348) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607919) (lf 1035953265466703924) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804250415255) (lf 6051252706886319079432) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 122059079008326) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1026943867054456860) (lf 1237015) (lf 1237015)) (node (lf 106115691372719) (lf 1144039658134208570) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195735) (lf 7010555458514021908492) (lf 123710025195735) (lf 123710025195735)) (lf 3195211)) (node (node (lf 6375596059) (lf 1008926169741606952) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 9371981940512506298464) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007335) (lf 7969849206241004863510) (lf 15504007335) (lf 15504007335)) (lf 94560953008135))) (node (node (node (lf 4630618117) (lf 1035944471588290644) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1026926274868150324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728595) (lf 1103478677137915946) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 12349423658) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 1116992771199516700) (lf 1433739) (lf 1433739)) (node (lf 100067571941522) (lf 8412580088802280210486) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287332425) (lf 7969786148149640167432) (lf 53332287332425) (lf 53332287332425)) (lf 3162383)) (node (node (lf 10134659209) (lf 1008900880973791272) (lf 10134659209) (lf 10134659209)) (node (lf 106115691323553) (lf 9371972915721065496640) (lf 106115691323553) (lf 106115691323553)) (node (lf 8265145767599913156766) (lf 6125012668180596998164) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3318163)) (node (node (lf 53330676293661) (lf 1026915279751774252) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023044291) (lf 1103503963624030216) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081637) (lf 8191075029336124031002) (lf 16712081637) (lf 16712081637)) (lf 94567328481320))) (node (node (node (lf 188423) (lf 3892641820) (lf 188423) (lf 188423)) (node (lf 96768634470564) (lf 981896874993221684) (lf 96768634470564) (lf 96768634470564)) (node (lf 48933972254741) (lf 134704671424600) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 891817192172601406) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 1008911876090232860) (lf 9731940489) (lf 9731940489)) (node (lf 135802505339063) (lf 8265123229802647207990) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 130851011411976) (lf 15101272265) (lf 15101272265)) (lf 3211553)) (node (node (lf 14564139169) (lf 136347495333928) (lf 14564139169) (lf 14564139169)) (node (lf 13624729795) (lf 8265105231896812109908) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095008) (lf 91269397528596) (lf 123709958095008) (lf 123709958095008)) (lf 3375473)) (node (node (lf 2885984291) (lf 9371846803936382615596) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 1103478675661520916) (lf 14564270279) (lf 14564270279)) (node (lf 15168258218) (lf 12349341728) (lf 15168258218) (lf 15168258218)) (lf 100064886702132))) (node (node (node (lf 106507) (lf 918828887084204060) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 1008923970718318644) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 14899675230) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013723795) (lf 981901273039798300) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1117002666804314170) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 7969687071156861091852) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309873)) (node (node (lf 18143888236565) (lf 918844280247222312) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 9150566962934502342742) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 87970996813846) (lf 1876069) (lf 1876069)) (lf 3187075)) (node (node (lf 55528894341157) (lf 9371981911925203976236) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698537163) (lf 1103469879971020826) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452495) (lf 7305676355290286866468) (lf 140203773452495) (lf 140203773452495)) (lf 136348502523956))))) (node (node (node (node (node (lf 286725) (lf 900819990092513334) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 954863182198259764) (lf 94569074278532) (lf 94569074278532)) (node (lf 182524098199620) (lf 1103500666297057306) (lf 182524098199620) (lf 182524098199620)) (node (lf 202317723713584) (lf 7969786163542802956324) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1269899) (lf 1026915279751708700) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 1144031961552699444) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 5682263782215928414216) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310257855) (lf 8191246185913173721150) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220629) (lf 1144030862041055260) (lf 1220629) (lf 1220629)) (node (lf 532533) (lf 1080980466318344250) (lf 532533) (lf 532533)) (node (lf 14832853197) (lf 7305631306099873546252) (lf 14832853197) (lf 14832853197)) (lf 3178821)) (node (node (lf 18143888187405) (lf 1026932871938015272) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 9371954913417183887446) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789605) (lf 7305658333195195957270) (lf 15369789605) (lf 15369789605)) (lf 3408255))) (node (node (node (lf 1335443) (lf 954873081225707592) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 125351036928052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 16443015204) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 12349390886) (lf 2023635) (lf 2023635))) (node (node (lf 918828891447050372) (lf 131948911951900) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 864788446912544912) (lf 1117019159478976564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571222) (lf 828752500516749320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 130856380121176) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 1117018059967332380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551833759) (lf 8265042170506912530496) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862871) (lf 972878683977744396) (lf 140202833862871) (lf 140202833862871)) (lf 3473749)) (node (node (lf 12819112095) (lf 1144039658134208552) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 1103464381204840456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 111060741341206) (lf 15503777959) (lf 15503777959)) (lf 9328558108))) (node (node (node (lf 10000343173) (lf 1035945571099918422) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 954873077803057204) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 134702523875376) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 12349472816) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433759) (lf 116553870163996) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 9150485880549023481910) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 972878683709308936) (lf 123709622509781) (lf 123709622509781)) (lf 3178773)) (node (node (lf 12416376969) (lf 3892740136) (lf 12416376969) (lf 12416376969)) (node (lf 106115624206496) (lf 8265096218100487585864) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843297) (lf 84672327663636) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 10625756967207516209168) (lf 7379517379178834346028) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8486466157489772093574) (lf 1103473177566429196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136355549855972) (lf 107762474844186) (lf 136355549855972) (lf 136355549855972)) (lf 100064618266664))) (node (node (node (lf 1368199) (lf 117653515862044) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 1117004865827602484) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785989) (lf 1103500668712976446) (lf 121510330785989) (lf 121510330785989)) (node (lf 25233924214) (lf 13154844740) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879587985) (lf 954873077803057180) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 9371972910223507357750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 7305577262904345001996) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 972878684649324680) (lf 1144014369366392872) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8338874188302428700867) (lf 8412724220483030745172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 882806691967041556) (lf 6913024067) (lf 6913024067)) (lf 3506545)) (node (node (lf 15235063971) (lf 9150539918246993887276) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 16442884116) (lf 13490495625) (lf 13490495625)) (node (lf 17114734831) (lf 8781541979780278698016) (lf 17114734831) (lf 17114734831)) (lf 109960223064116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963975187660854) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 1026920777309929524) (lf 125355869642884) (lf 125355869642884)) (node (lf 182524098150412) (lf 134702523744288) (lf 182524098150412) (lf 182524098150412)) (node (lf 974947) (lf 12349374500) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 1144008871808172060) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446953) (lf 1117012562409111604) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748167) (lf 5682272789415183171592) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204243140798) (lf 111063828348996) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 46732801187861) (lf 1035945568885194780) (lf 46732801187861) (lf 46732801187861)) (node (lf 434205) (lf 1026938369496236090) (lf 434205) (lf 434205)) (node (lf 1008927827197329612) (lf 90169349013516) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3260743)) (node (node (lf 1302559) (lf 1026937269984591912) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 9150666042126304673878) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 7969786155846221561878) (lf 1892455) (lf 1892455)) (lf 9059926027))) (node (node (node (lf 1089541) (lf 1035937874518523976) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 139646432919604) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 107763280150566) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 864791188308672540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564863632) (lf 900819985864540214) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1777753) (lf 7305658325498614562824) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 12282224791) (lf 1144050653250650140) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287591070) (lf 7896161332227578953792) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610245099727) (lf 111060070252556) (lf 122610245099727) (lf 122610245099727)) (lf 3424599)) (node (node (lf 14966579355) (lf 864785690750517292) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1103478674856214536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 6051252716781923729434) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9328607260))) (node (node (node (lf 11074117765) (lf 1035951068658057312) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1026930672914726964) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1103492971191943216) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 104465416306736) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 125351036928028) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 8486457137089800208438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272279) (lf 107761266884616) (lf 15101272279) (lf 15101272279)) (lf 3227927)) (node (node (lf 12416458901) (lf 116553870114856) (lf 12416458901) (lf 12416458901)) (node (lf 5033746499) (lf 9150548940839411433544) (lf 5033746499) (lf 5033746499)) (node (lf 193520556769312) (lf 828750302298767380) (lf 193520556769312) (lf 193520556769312)) (lf 3457381)) (node (node (lf 12953329809) (lf 900814488306401324) (lf 12953329809) (lf 12953329809)) (node (lf 40136939708425) (lf 1103500665357533196) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549839560) (lf 6493992592248802672672) (lf 136355549839560) (lf 136355549839560)) (lf 117656804573224))) (node (node (node (lf 9740061023700435124228) (lf 136347495235612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 1008922871206674484) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 1103500669249847366) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130745) (lf 13289062470) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 1117002666804314140) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 954868679756480570) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350171) (lf 82472767504396) (lf 122610379350171) (lf 122610379350171)) (lf 3457321)) (node (node (lf 50031738724379) (lf 125351036928040) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 9371954912317672259668) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 108861583835156) (lf 15369789635) (lf 15369789635)) (lf 3375481)) (node (node (lf 12013887651) (lf 9150548925446248644652) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 1103473178237517846) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203907735759) (lf 130852622024736) (lf 140203907735759) (lf 140203907735759)) (lf 117656804573236)))) (node (node (node (node (lf 1335429) (lf 900825487650652224) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 1144014369366392884) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 1103503965234642976) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 108862657576996) (lf 811059) (lf 811059))) (node (node (lf 95117487743109) (lf 109955995041820) (lf 95117487743109) (lf 95117487743109)) (node (lf 91882494649641645491159056) (lf 1080987063388209204) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610110881943) (lf 5903651732698609958920) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 8191327254005001420868) (lf 3227907) (lf 3227907))) (node (node (lf 14295408787) (lf 1035947767908483100) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 1144031961552699450) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001999) (lf 828755799320117260) (lf 53332690001999) (lf 53332690001999)) (lf 3457353)) (node (node (lf 6375612447) (lf 1008923970718318632) (lf 6375612447) (lf 6375612447)) (node (lf 8412634141899923931268) (lf 9372063002007264231514) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400238163494748198) (lf 999900282413105174) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 105562176487435))) (node (node (node (lf 4630585349) (lf 963886877550231636) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732508196) (lf 963875879145439284) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966972615) (lf 1103492970520854566) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 118758396592166) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 1008906378532012060) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 1116992771199549494) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 828759097586614280) (lf 53332287348809) (lf 53332287348809)) (lf 3244301)) (node (node (lf 118209782210711) (lf 864785690750451752) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356162593) (lf 8265105220901695832128) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699579599) (lf 6493929535256949604372) (lf 140202699579599) (lf 140202699579599)) (lf 3359067)) (node (node (lf 1318945) (lf 963864884029063212) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1103490769484300296) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712081639) (lf 7305631313796454940698) (lf 16712081639) (lf 16712081639)) (lf 136348502523932))) (node (node (node (lf 13221798021) (lf 1080990363466727526) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1144024264971190324) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043744303020015894674) (lf 134703329247300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783959) (lf 7969885249331675054128) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731785) (lf 139646432919580) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 8265105215404137693238) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 111059801817096) (lf 15101272277) (lf 15101272277)) (lf 3195163)) (node (node (lf 14564139157) (lf 125351036878888) (lf 14564139157) (lf 14564139157)) (node (lf 13624713411) (lf 9372062992111659581512) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 7969714097152671875092) (lf 123709890961569) (lf 123709890961569)) (lf 3539303)) (node (node (lf 1008911880453079184) (lf 8412580083304722071596) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1477229061188665352) (lf 1103472078591655956) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 15973761226) (lf 7010555469509138186272) (lf 15973761226) (lf 15973761226)) (lf 136348502523944))) (node (node (node (lf 13490004101) (lf 94561892663324) (lf 13490004101) (lf 13490004101)) (node (lf 11879702695) (lf 1117009263874179124) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 16443490398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1999068) (lf 13557497930) (lf 1999068) (lf 1999068))) (node (node (lf 12013707411) (lf 1080976068271767580) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 954873077803057210) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 7010456379322219577356) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 119857371897994) (lf 1026926274868150312) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907571876035) (lf 9150666041026793046100) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 130851816718356) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 29140078370853) (lf 9371954890327439704108) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980291) (lf 16442900502) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 91270471270436) (lf 16040911023) (lf 16040911023)) (lf 126453166161972)))) (node (node (node (node (lf 1597575) (lf 1026926277217255488) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 116553870164020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 1103486373316771876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 7305703377987562766374) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 119852807651356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766673) (lf 1080989262411497524) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068487) (lf 6125039683181291503624) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 130855172161606) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 1035951066443415580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 1117019159478976570) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195727) (lf 7305703363693911605260) (lf 123710025195727) (lf 123710025195727)) (lf 3391821)) (node (node (lf 4228112407) (lf 1117012562409111592) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 8191210135125922136086) (lf 16577847527) (lf 16577847527)) (lf 94560953008139))) (node (node (node (lf 2483200005) (lf 1117009264881107028) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 1035933474257109044) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 134702523826218) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 999900283755282474) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695883) (lf 1144014369366392860) (lf 1695883) (lf 1695883)) (node (lf 3557072917) (lf 9150449851752004452406) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 855785093397463048) (lf 66526963769429) (lf 66526963769429)) (lf 3211535)) (node (node (lf 12416376981) (lf 1080958476085461032) (lf 12416376981) (lf 12416376981)) (node (lf 106115288670369) (lf 9372062987713613070400) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918371161194654) (lf 6493947549655459119124) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3375457)) (node (node (lf 10625612834976808796176) (lf 1035922479140732972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127008023109831) (lf 1103512759717183496) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175112393) (lf 882806692369694746) (lf 16175112393) (lf 16175112393)) (lf 3489988615))) (node (node (node (lf 319495) (lf 105557411561500) (lf 319495) (lf 319495)) (node (lf 96768634470540) (lf 1008918473160097844) (lf 96768634470540) (lf 96768634470540)) (node (lf 1531272257522516036) (lf 134705074077790) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 12752191550) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 1026926274868150300) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 8412724203990356328502) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 6051198665889813790732) (lf 16711950553) (lf 16711950553)) (lf 3244321)) (node (node (lf 14564139145) (lf 139646432870440) (lf 14564139145) (lf 14564139145)) (node (lf 14161600707) (lf 8412679184486756958292) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062240) (lf 7010555462912068419604) (lf 123709958062240) (lf 123709958062240)) (lf 3408241)) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 134702523645972) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 972878685319921696) (lf 1957999) (lf 1957999)) (lf 9060171828))) (node (node (node (lf 221195) (lf 954857684640038940) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 1026938369496236084) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 5682227753418909384712) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640382) (lf 999917876880851032) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161207443) (lf 1008922871206674460) (lf 14161207443) (lf 14161207443)) (node (lf 532539) (lf 1144024264971190330) (lf 532539) (lf 532539)) (node (lf 990912328639266970) (lf 6051252709085342334988) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391797)) (node (node (lf 18143888236557) (lf 954873077803057192) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747322053) (lf 8412724221582542372950) (lf 117111747322053) (lf 117111747322053)) (node (lf 195719848542276) (lf 8191075027137100775446) (lf 195719848542276) (lf 195719848542276)) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 9372062976718496792620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504387) (lf 1103472078994309146) (lf 14698504387) (lf 14698504387)) (node (lf 140203773452463) (lf 7969759141945038684196) (lf 140203773452463) (lf 140203773452463)) (lf 136348770959412))))) (node (node (node (node (node (lf 548875) (lf 954863185621057590) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 963870381587218484) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 1103472079396962336) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 24696987696) (lf 882806693040783396) (lf 24696987696) (lf 24696987696))) (node (node (lf 1400971) (lf 1035922479140667420) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 1008926169741606964) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 5903624711100845686792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773386943) (lf 118760007204926) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46731190509587) (lf 981902372551442460) (lf 46731190509587) (lf 46731190509587)) (node (lf 532525) (lf 1117009263874179130) (lf 532525) (lf 532525)) (node (lf 15101305045) (lf 87970325725196) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 2214830101) (lf 1117004865827602472) (lf 2214830101) (lf 2214830101)) (node (lf 125907571875973) (lf 8486529212276024311894) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 91269531746326) (lf 125909316706469) (lf 125909316706469)) (lf 3441023))) (node (node (node (lf 1597587) (lf 963880280480464968) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 126450682773556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 1103500666968145956) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 972878685722574886) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 136347495333916) (lf 253969) (lf 253969)) (node (lf 1080969475564880044) (lf 1144040757645852724) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076770979996205891734) (lf 7305649318299359805448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 130856782774366) (lf 3178761) (lf 3178761))) (node (node (lf 10671546515) (lf 1144039658134208540) (lf 10671546515) (lf 10671546515)) (node (lf 864796144030826654) (lf 9150485886046581620800) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 107761535320076) (lf 123710025162911) (lf 123710025162911)) (lf 3490133)) (node (node (lf 14966595743) (lf 1144050653250650152) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 1103469878763061256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 118757322850326) (lf 131407143526599) (lf 131407143526599)) (lf 3892543495))) (node (node (node (lf 11074084997) (lf 1080981567373705302) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 963880277192015924) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1103486374122078256) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 972878686393663536) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 117653516009500) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 9371846809433940754486) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764553) (lf 999900281473581064) (lf 119311441764553) (lf 119311441764553)) (lf 3195157)) (node (node (lf 14563860617) (lf 105557411659816) (lf 14563860617) (lf 14563860617)) (node (lf 106115221553312) (lf 9150539933640156676168) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690018337) (lf 7969687075554907602964) (lf 53332690018337) (lf 53332690018337)) (lf 3375461)) (node (node (lf 12953329823) (lf 7896026213243641315372) (lf 12953329823) (lf 12953329823)) (node (lf 8486466157489704943750) (lf 134702523580428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131956832239816) (lf 108861986488346) (lf 131956832239816) (lf 131956832239816)) (lf 105562176487464))) (node (node (node (lf 1630343) (lf 119852807553052) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1144026463994478644) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 16443277380) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 972885284000301124) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 792721505079361672) (lf 1008916274136809500) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653869361651925158) (lf 9371981917422762115126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 81373255860236) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227943)) (node (node (lf 972878685320429704) (lf 105557411708968) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 8486511196778003169364) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 891813891221798932) (lf 6913024035) (lf 6913024035)) (lf 3359091)) (node (node (lf 11476983971) (lf 9371900847131911159852) (lf 11476983971) (lf 11476983971)) (node (lf 14564270217) (lf 1103500665894404116) (lf 14564270217) (lf 14564270217)) (node (lf 16175194319) (lf 111061412429856) (lf 16175194319) (lf 16175194319)) (lf 109960491499572)))) (node (node (node (node (lf 1106053) (lf 1116992772206690358) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1035927976698888244) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 1103490771094913056) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 972878685588357156) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 100059182432284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 1144034160575987764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748119) (lf 5903633718300100444168) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203706269886) (lf 118760409858116) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 46732801122309) (lf 1117010363385823260) (lf 46732801122309) (lf 46732801122309)) (node (lf 368669) (lf 1035945568885194810) (lf 368669) (lf 368669)) (node (lf 1826911) (lf 7969732107153134878732) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 2214846491) (lf 1035944469373550632) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 9372062999808240975958) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 8781442895090918227990) (lf 61029808136231) (lf 61029808136231)) (lf 9060024331))) (node (node (node (lf 872488965) (lf 1080973870792310856) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 900825483422728244) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 1103486373450989606) (lf 13893198023) (lf 13893198023)) (node (lf 1108019663920054450) (lf 108862791794726) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187979) (lf 900819985864507420) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 954863182198292534) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 91268592222216) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 14429708439) (lf 94561490010152) (lf 14429708439) (lf 14429708439)) (node (lf 9371810785588483047582) (lf 8265096213702441074752) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699612375) (lf 118756651761676) (lf 140202699612375) (lf 140202699612375)) (lf 3490135)) (node (node (lf 12819095703) (lf 900814488306352172) (lf 12819095703) (lf 12819095703)) (node (lf 113812943986883) (lf 134702523547656) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175128805) (lf 6125039693076896153626) (lf 16175128805) (lf 16175128805)) (lf 116557292929052))) (node (node (node (lf 13221601413) (lf 1080987064931844192) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 1035937872303685684) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 16443113520) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 7969849220534656024624) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957193) (lf 126450682773532) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 8855392018564662329398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384969) (lf 108860778528776) (lf 14564384969) (lf 14564384969)) (lf 3277079)) (node (node (lf 14563942549) (lf 117653515960360) (lf 14563942549) (lf 14563942549)) (node (lf 5570617411) (lf 9150593976835685220424) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212121) (lf 7010483405318030360596) (lf 123710025212121) (lf 123710025212121)) (lf 3506533)) (node (node (lf 15100813457) (lf 1008900880973905964) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 1103464382010146836) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040878283) (lf 90170691190816) (lf 16040878283) (lf 16040878283)) (lf 123154362794024))) (node (node (node (lf 9740205138888510980100) (lf 139646432772124) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1026937269984591924) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 1103503967784779846) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711884985) (lf 972886383511928902) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812127763) (lf 1144024264971190300) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1026926274868150330) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 6051225687487578062860) (lf 121510733439179) (lf 121510733439179)) (lf 3195179)) (node (node (lf 85231410240267290920763402) (lf 131948912001064) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 8781541973183208931348) (lf 15369789603) (lf 15369789603)) (lf 3408249)) (node (node (lf 15235113123) (lf 8486484153190006341676) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 134702523662358) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203907735727) (lf 828753601907441700) (lf 140203907735727) (lf 140203907735727)) (lf 117657073008692)))) (node (node (node (node (lf 1597573) (lf 954868683179196480) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 105557411708980) (lf 30239724199971) (lf 30239724199971)) (node (lf 120960038027460) (lf 1103473179177041956) (lf 120960038027460) (lf 120960038027460)) (node (lf 679987) (lf 118758262374436) (lf 679987) (lf 679987))) (node (node (lf 112709673787525) (lf 112155286732828) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751783085) (lf 1117015860944044084) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415303) (lf 828747002958528520) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 111063962566726) (lf 3260675) (lf 3260675))) (node (node (lf 14295408773) (lf 1117012562409111580) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 1117015860944044090) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 7969759128750899150860) (lf 69825498701911) (lf 69825498701911)) (lf 3490121)) (node (node (lf 2080595991) (lf 1026938369496236072) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 9150612004428334268512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911075) (lf 7305766419586253045782) (lf 16040911075) (lf 16040911075)) (lf 131950455947275))) (node (node (node (lf 1409392645) (lf 963886874261880843) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732491784) (lf 981890277923356724) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714439) (lf 16443031590) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 828759099868315690) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 1026920777309929500) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 7379562420672666271798) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 7305703361494888349704) (lf 66526963769431) (lf 66526963769431)) (lf 3260685)) (node (node (lf 7896026205551422750854) (lf 954857684640038952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691389105) (lf 9150548936441364922432) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699579551) (lf 82473304375316) (lf 140202699579551) (lf 140202699579551)) (lf 3391835)) (node (node (lf 53328528793629) (lf 981879282806980652) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023060679) (lf 16442785800) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175128777) (lf 87971265249306) (lf 16175128777) (lf 16175128777)) (lf 139646432673799))) (node (node (node (lf 1105927) (lf 94560953106460) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 954875276826345524) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 134703463465030) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 118759067680816) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473609) (lf 918839882200645660) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 9150548930943806783542) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 118756383326216) (lf 14564368585) (lf 14564368585)) (lf 3244315)) (node (node (lf 12416458889) (lf 126450682724392) (lf 12416458889) (lf 12416458889)) (node (lf 14161584323) (lf 9150539935839179931724) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095064) (lf 90169885884436) (lf 123709958095064) (lf 123709958095064)) (lf 3244399)) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 1477229061188648968) (lf 1103473178103300116) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 15973761194) (lf 7305703374689027883040) (lf 15973761194) (lf 15973761194)) (lf 94567328546860))) (node (node (node (lf 13490069641) (lf 864785690750451740) (lf 13490069641) (lf 13490069641)) (node (lf 12819243183) (lf 1144030862041055284) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 16443621486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 972888582535184458) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 1144026463994478620) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 963880277192015930) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 7305604284502109274124) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244337)) (node (node (lf 119857170497674) (lf 1116998268757737512) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289283) (lf 9372062998708729348180) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 84672461881366) (lf 1859779) (lf 1859779)) (lf 3506553)) (node (node (lf 55528357437477) (lf 9150611975841031946284) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698520779) (lf 1103500666028621846) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 7969741127546529169444) (lf 17114718415) (lf 17114718415)) (lf 131950455947316)))) (node (node (node (node (lf 1204363) (lf 1035933476472012864) (lf 1204363) (lf 1204363)) (node (lf 100617059360931) (lf 117653516009524) (lf 100617059360931) (lf 100617059360931)) (node (lf 120960037978252) (lf 1103489671851704356) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007251) (lf 96768163708966) (lf 2007251) (lf 2007251))) (node (node (lf 918813498284261508) (lf 123151745187868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132504104607917) (lf 1117018059967332404) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 6493974564656153624584) (lf 122609976533143) (lf 122609976533143)) (node (lf 3482023) (lf 8781623065464292442182) (lf 3482023) (lf 3482023))) (node (node (lf 10256777031044682629126) (lf 1080987063388209180) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200686117047) (lf 1144040757645852730) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862875) (lf 96766418878476) (lf 140202833862875) (lf 140202833862875)) (lf 3375445)) (node (node (lf 6375596055) (lf 1026943867054456872) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 9372063005305799114848) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040911047) (lf 107762206408726) (lf 16040911047) (lf 16040911047)) (lf 3489890311))) (node (node (node (lf 4630683653) (lf 981902375571374166) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 1116998268757737524) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 16443064362) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 108863060230186) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 105557411708956) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 7527172402059630149686) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865737) (lf 882806691161735176) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 10805764233) (lf 1116987273641295912) (lf 10805764233) (lf 10805764233)) (node (lf 869299194036617376) (lf 9150503904843137646664) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9371954918371161129118) (lf 828747003763834900) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408225)) (node (node (lf 10625756950164884652048) (lf 1080958476085526572) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7896134315035445444742) (lf 1103466580496564236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983305) (lf 891813891624452122) (lf 16711983305) (lf 16711983305)) (lf 9060122664))) (node (node (node (lf 581639) (lf 109955994943516) (lf 581639) (lf 581639)) (node (lf 95119165653132) (lf 1026932871938015284) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531272257522515988) (lf 134706147819630) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9372063017957162926262) (lf 999903583229689918) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11879456909) (lf 1116998268757737500) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 8855446061760190873654) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 6124985642184786214924) (lf 16711885001) (lf 16711885001)) (lf 3277089)) (node (node (lf 828750302433935496) (lf 100059450884136) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235342531) (lf 8855401042256591503444) (lf 15235342531) (lf 15235342531)) (node (lf 123709823844512) (lf 7305703368091958116372) (lf 123709823844512) (lf 123709823844512)) (lf 3441009)) (node (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 1103486372243030036) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574823) (lf 104464342564896) (lf 69826572574823) (lf 69826572574823)) (lf 3892740107))) (node (node (node (lf 352267) (lf 963864884028997660) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1035945568885194804) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 5903588682303826657288) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563509310) (lf 107764890763326) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013756563) (lf 1026937269984591900) (lf 12013756563) (lf 12013756563)) (node (lf 483381) (lf 963886874261880890) (lf 483381) (lf 483381)) (node (lf 999919527894007962) (lf 6125039685380314759180) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359031)) (node (node (lf 2214830107) (lf 1026930672914726952) (lf 2214830107) (lf 2214830107)) (node (lf 125907840344261) (lf 8486511197877514797142) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848542244) (lf 7305649325995941199894) (lf 195719848542244) (lf 195719848542244)) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 100059450884148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8043708269824413548682) (lf 134702523695130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372026984762097385646) (lf 828759099465662500) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 139646432870407))))) (node (node (node (node (node (lf 286739) (lf 963870384875814966) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 981884780365135924) (lf 125355399856260) (lf 125355399856260)) (node (lf 182524098199564) (lf 1103473178908606496) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175194289) (lf 891813892295540772) (lf 16175194289) (lf 16175194289))) (node (node (lf 1663115) (lf 1080958476085461020) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 1035947767908483124) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 828743704423596040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204243271902) (lf 8191327250706466537534) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 46732801122323) (lf 1008923970718318620) (lf 46732801122323) (lf 46732801122323)) (node (lf 532509) (lf 1144030862041055290) (lf 532509) (lf 532509)) (node (lf 15101305037) (lf 7969714092754625363980) (lf 15101305037) (lf 15101305037)) (lf 3211591)) (node (node (lf 2214830093) (lf 963886874261880872) (lf 2214830093) (lf 2214830093)) (node (lf 125908377247941) (lf 9150611998930776129622) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 7010555464011580047382) (lf 15369543845) (lf 15369543845)) (lf 3473791))) (node (node (node (lf 1597603) (lf 1008916276754251848) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 131948912001076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1103503965503078436) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 999900283486847014) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 139646432870428) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 1144046255204073524) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061472918) (lf 90169080578056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529)) (node (node (lf 12282159251) (lf 1144040757645852700) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656622) (lf 9371846814931498893376) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862863) (lf 108861046964236) (lf 140202833862863) (lf 140202833862863)) (lf 3359063)) (node (node (lf 10671579287) (lf 819749693805723692) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821732469624815622) (lf 1103472077786349576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 122055857782806) (lf 127008828350631) (lf 127008828350631)) (lf 9060171804))) (node (node (node (lf 13221568645) (lf 1117010364392734806) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 981894675969933364) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1103489672657010736) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 1071957878195994672) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 119852807700508) (lf 1695919) (lf 1695919)) (node (lf 11437260579116744491030) (lf 7896161326730020814902) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136903762043093) (lf 1071957875511640072) (lf 136903762043093) (lf 136903762043093)) (lf 3162391)) (node (node (lf 14564139159) (lf 109955995041832) (lf 14564139159) (lf 14564139159)) (node (lf 1597507) (lf 9371900862525073948744) (lf 1597507) (lf 1597507)) (node (lf 193520556818520) (lf 6051252713483388846100) (lf 193520556818520) (lf 193520556818520)) (lf 3391845)) (node (node (lf 15100813471) (lf 8412535047308448284716) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 1103492968776024076) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 111061009776666) (lf 136354878750920) (lf 136354878750920)) (lf 109960223064104))) (node (node (node (lf 1122313) (lf 123151745089564) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 963886874261880884) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 1103500669115629636) (lf 121510599237829) (lf 121510599237829)) (node (lf 25233924184) (lf 999906881764573252) (lf 25233924184) (lf 25233924184))) (node (node (lf 1204243) (lf 1035937872303685660) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 9372062982216054931510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 7969660049559096819724) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260711)) (node (node (lf 972878685320413320) (lf 112155286781992) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 46734412161093) (lf 8855446078252865290324) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 12349243412) (lf 15504023779) (lf 15504023779)) (lf 3391859)) (node (node (lf 12013854883) (lf 8412679162496524402732) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 1103469879702585366) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194287) (lf 118757993938976) (lf 16175194287) (lf 16175194287)) (lf 112155286732811)))) (node (node (node (node (lf 1138821) (lf 123154362794042) (lf 1138821) (lf 1138821)) (node (lf 30239321546787) (lf 1080963973643681844) (lf 30239321546787) (lf 30239321546787)) (node (lf 112713566560397) (lf 16442982432) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 999900283352629284) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 3892740124) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 1026943867054456884) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 7305586267904576503816) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 122058944790596) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 1144031961552699420) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 1080981565829988410) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 91268860657676) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 2214846487) (lf 1117009263874179112) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167502018) (lf 8486511200076538052698) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012121219142) (lf 12349259798) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9060122635))) (node (node (node (lf 1409359877) (lf 1008918476045942860) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 918839882200645684) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 1103489671985922086) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 7969885243834116915238) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 954863182198259740) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 963870381587251254) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 7969741112153366380552) (lf 48934106603593) (lf 48934106603593)) (lf 3178765)) (node (node (lf 14429905047) (lf 819749693805658152) (lf 14429905047) (lf 14429905047)) (node (lf 1144019320927797406) (lf 9150539929242110165056) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612367) (lf 122055186694156) (lf 140202699612367) (lf 140202699612367)) (lf 3178841)) (node (node (lf 14966579351) (lf 918828887084269612) (lf 14966579351) (lf 14966579351)) (node (lf 118210990497987) (lf 1103486371437723656) (lf 118210990497987) (lf 118210990497987)) (node (lf 16711999717) (lf 828750302701420570) (lf 16711999717) (lf 16711999717)) (lf 117656804573212))) (node (node (node (lf 11074183301) (lf 1117015861950873696) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1080973869248479284) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1103500667773452336) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 107763951239216) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 131948912001052) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 9150539923744552026166) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885015) (lf 7969885227341442498568) (lf 16711885015) (lf 16711885015)) (lf 3293463)) (node (node (lf 12416360585) (lf 119852807651368) (lf 12416360585) (lf 12416360585)) (node (lf 6644359235) (lf 9371954905720602493000) (lf 6644359235) (lf 6644359235)) (node (lf 123710025212065) (lf 7305631310497920057364) (lf 123710025212065) (lf 123710025212065)) (lf 3408231)) (node (node (lf 15101075617) (lf 1080958476085575724) (lf 15101075617) (lf 15101075617)) (node (lf 48933166948361) (lf 1103466581033435156) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040878251) (lf 6494001599448057430048) (lf 16040878251) (lf 16040878251)) (lf 125353386082344))) (node (node (node (lf 79791760605864921497911300) (lf 94561490010140) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 1035944469373550644) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 16443326538) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 999907981276201030) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 1008918473160097820) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 1035933474257109050) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 6125012663782550487052) (lf 121510733373595) (lf 121510733373595)) (lf 3309867)) (node (node (lf 85232590831888008332066826) (lf 136347495383080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 9371972926716181774420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 118757188632596) (lf 1892579) (lf 1892579)) (lf 3424633)) (node (node (lf 8338730055520019054755) (lf 8412724198492798189612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 1103489670912180246) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 7231871364596804927524) (lf 17114718439) (lf 17114718439)) (lf 123154362794036)))) (node (node (node (node (lf 1204359) (lf 963875882433953856) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 109955995090996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713499443340) (lf 1103478676735262756) (lf 112713499443340) (lf 112713499443340)) (node (lf 1666396739890462770) (lf 122056797306916) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552868493) (lf 116553870114844) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 1144037459110920244) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 84671522357256) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 118760544075846) (lf 3285391) (lf 3285391))) (node (node (lf 116558232961156) (lf 1144034160575987740) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705591) (lf 1080989262411497530) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 828759097855049740) (lf 69825364451415) (lf 69825364451415)) (lf 3162443)) (node (node (lf 4228112411) (lf 1117010363385823272) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 9150621011627589025888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007367) (lf 104463671476246) (lf 15504007367) (lf 15504007367)) (lf 9060024348))) (node (node (node (lf 2483134469) (lf 1008922873824018516) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1008911876090232884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1103500667102363686) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 7969786166841337839658) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 1035927976698888220) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 7822284278442500816950) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 96766150443016) (lf 66526426882121) (lf 66526426882121)) (lf 3293453)) (node (node (lf 10805764245) (lf 963864884028997672) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389089) (lf 9150593972437638709312) (lf 106115691389089) (lf 106115691389089)) (node (lf 9371954918371161194702) (lf 6051225691885624573972) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3440987)) (node (node (lf 53328528777233) (lf 1008900880973856812) (lf 53328528777233) (lf 53328528777233)) (node (lf 118211393151171) (lf 1103500665089097736) (lf 118211393151171) (lf 118211393151171)) (node (lf 16711999689) (lf 7969714100451206758426) (lf 16711999689) (lf 16711999689)) (lf 139646432673803))) (node (node (node (lf 73735) (lf 3489988636) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 963882476215304244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369429) (lf 2007224) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 882809992917844030) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 954868679756480540) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 9371909859828724056118) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 122054918258696) (lf 16711885013) (lf 16711885013)) (lf 3178785)) (node (node (lf 14563942537) (lf 131948911951912) (lf 14563942537) (lf 14563942537)) (node (lf 15235326147) (lf 9150611993433217990732) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764448) (lf 7969732111551181389844) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3285391)) (node (node (lf 2617548835) (lf 9150485875051465343020) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1103475377126588436) (lf 13490512069) (lf 13490512069)) (node (lf 15973564586) (lf 7969786161343779700768) (lf 15973564586) (lf 15973564586)) (lf 94567328596012))) (node (node (node (lf 900799099506311300) (lf 900814488306286620) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 981902372551442484) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834291348) (lf 1103503968992739416) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 14497022040) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 963886874261880860) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 1008916274136809530) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 84671790792716) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260721)) (node (node (lf 981871590588432522) (lf 1144019866924613672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 8486484176279750525014) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 6493974572352735019030) (lf 1859747) (lf 1859747)) (lf 3539321)) (node (node (lf 55528894308389) (lf 9371972904725949218860) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893198019) (lf 1103503964563554326) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 828755800930730020) (lf 17114718383) (lf 17114718383)) (lf 131950724382772)))) (node (node (node (node (lf 1335435) (lf 1080969472745799744) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 119852807700532) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1103490771363348516) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 7969786164642314584102) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 125351036878876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 1144039658134208564) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571270) (lf 7305631303900850290696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3514795) (lf 122059347443786) (lf 3514795) (lf 3514795))) (node (node (lf 10256777044238822162438) (lf 1117015860944044060) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 140200686117039) (lf 1144050653250650170) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195679) (lf 7969786150348663422988) (lf 123710025195679) (lf 123710025195679)) (lf 3391829)) (node (node (lf 10805829787) (lf 1117015860944044072) (lf 10805829787) (lf 10805829787)) (node (lf 47834058006599) (lf 9372063008604333998182) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 108861718052886) (lf 16040911015) (lf 16040911015)) (lf 9060122652))) (node (node (node (lf 4630814725) (lf 1008923973335646294) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 1144019866924613684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 1103500667370799146) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 855785096081817648) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 109955995090972) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 7822320307239519846454) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 891813890416492552) (lf 66526963769417) (lf 66526963769417)) (lf 3260687)) (node (node (lf 12416458903) (lf 1144008871808172072) (lf 12416458903) (lf 12416458903)) (node (lf 106115624272048) (lf 9371864833728054919240) (lf 106115624272048) (lf 106115624272048)) (node (lf 9371954918370892693662) (lf 7010456383720266088468) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3440993)) (node (node (lf 10625756967207516225564) (lf 1116987273641361452) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8486430125394151096454) (lf 1103469879031496716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712081609) (lf 12349292570) (lf 16712081609) (lf 16712081609)) (lf 3489988619))) (node (node (node (lf 1122439) (lf 112155286634524) (lf 1122439) (lf 1122439)) (node (lf 96768634421388) (lf 1035940071326974004) (lf 96768634421388) (lf 96768634421388)) (node (lf 1531270608053633044) (lf 1103489673596534846) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 1071961177267748926) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 1144019866924613660) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 9150593966940080570422) (lf 100617327796375) (lf 100617327796375)) (node (lf 9150593986187843240136) (lf 828743704692031500) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3195173)) (node (node (lf 972865490509791368) (lf 864791188308672552) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161633475) (lf 9150548947436481200212) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 96766955749396) (lf 1859683) (lf 1859683)) (lf 3457393)) (node (node (lf 11476967587) (lf 8412670155297269645356) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1103489670777962516) (lf 14564270277) (lf 14564270277)) (node (lf 110621361578709332299202606) (lf 107762877497376) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 9328607284))) (node (node (node (lf 614411) (lf 981879282806915100) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1080981565829988404) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 7231754255613330292744) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388959) (lf 108864402407486) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 1080980466318344220) (lf 14161240211) (lf 14161240211)) (node (lf 483373) (lf 1008922871206674490) (lf 483373) (lf 483373)) (node (lf 15101305051) (lf 828750301761896460) (lf 15101305051) (lf 15101305051)) (lf 3522871)) (node (node (lf 15944730714125) (lf 1117002666804314152) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342661) (lf 8855446079352376918102) (lf 112713432342661) (lf 112713432342661)) (node (lf 195719848296484) (lf 7453223278585886048278) (lf 195719848296484) (lf 195719848296484)) (lf 3359103)) (node (node (lf 125905692565667) (lf 900819985864507444) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1103489671180615706) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7305703376888051138596) (lf 1974385) (lf 1974385)) (lf 139647305891892))))))
set_option maxRecDepth 524288 in
private def p26161 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4e3b486928d731de435c468f8ef21a3a38bc7790e2d1d063a187408e5b1d0c39647258e861c9238ac7430e291d2e3b087508e271d8438947318ec21d2a30bc7810c2d1b7e3ab87308dbb1d5c36e46918ef61a4234ac77b0dbd185e3b2861680171a5400546938d26002a348c69100151a3e347800a9edb034c02b8f6c8e33016c38c4f2d81da01647964f65831a3d927abc0631ead3c163268f049ddb021477643fd810e0ff2051c0810145027e040809e8447018c111422780c6089a112c063044908a60318228847f021411f4eb9810a3ae2238c63308e10efe03283be826b018409a409d8102027204dc0810135028604080a08b1318c42c444778c6611da239c63308e511be319846e88eb18cc23a407780be01da337c62f0cdd05c6041817082eb020c0ba43c180ca0f021e1c06507850ef603283bc9d9f0d647674fa5808a3afa7b6cf6d00d53d9603d80eb02f205b278bc57500511bbe06a8f16832f065c7b286ef03753d960cb805b05863d921e2c06507893e8e0d285409f4314f429f844909f53e7e2f1868c9f3b03a408d4f9b804a0e5a7ccc607054d3e1e0ee828100c63e1a7cbc1a101913e560ee82069f270ed42524f9180be011403b4f8b80be3e2a35fc0410b6a01da055c6bf01553e3e265855c9eef016c7bb4f8d89b215727c5c3dd00ed3ce679c80909f1322a418a88bc9f0f167c1124f858e0a1a923a7c58f0ece1d3a78ac6ef03811c661338f148e0f1c1c3bd87189f07021413880c89f030a7c06446f981561be408e4f7f85c20cba7bec06304e603227bdc1cf068507ee0fd830305193de605a82a89e5f00b40484f1f85da04fc172495d80ae047235cc6b901551d9e3be87670c2d1ce6189895c8dd3015c116803100d5001e35486f48007034c117826100ae3cbc39c86e9042e001c0018f1e9e5f015c35686cf1e5d3dde076819500fa0be4161816d1eca1b5636586d49eeb077c12d470f8c0e3aea380c7010e1d3dce17e88be9e733ce40554f718096094c362c1df04051aee35d80aa821f00bc02b80d302f201b4362810e9edf03741514f6d9e7e06ea366c1dd0d993dae0278f449ed3015c066808d00da3d9e35486b29ecb03b408d423785f208da7b1c2fd15f53d865418b1385fa2c4a7afc43f0a1e139a787c0631e1d3d7613a832a9eb710f422d46ef8d961b6a35bc6ef0e721ada7acc0dd04aa0a8a79dc08101ba095479d4f5784e6088a375c7610dd53d5639a84e69ea7073c2ae469f8d3e1c92787c2731e1d3d4677185489e9f1e0c39ac77d0e693d362a48ee30cc91dbe3b8876e8e3f1df438f4f4b8c82145433e4f4983520cba3bfc7810efe3c02362c6c50ef61a9a7a3c4370a793cde06c8f369e8b07741014f4385fa21ca7a0c2fd13811b963b486e49e7f1b6c354c7690d513c5e02d822f1e2d048e02c80ab0df2048a79ec0c5065d3c5e017806a8d631dec35847458afa185c78b87449e77012c04d46ed8ef61bb2799c05b1e653ce635c87790d5d3cde040804101351af635e80aa9e6b02ac1d286bd0e131da4384470d8dd21ce43864f3383b60862798c0ed0d2d3cbe035800102351b0636080aa9e371be405546978d2e02aa365c7690d951be636587690d791a5e34b86be8d831b0414886998d321be2363c7790d8d3c4e03580ab1e261a92366c27f00c60b5411146978d2e1b3408d46e19e361b82796c19502353cae2d882069e531de437046d38ef61b4a382c7790e093c9e19c832a9e4b1b5c0de4f2381ae06ec0558f130dad05ce04181729e4302c415146e78d9a1d5c3734f1f823601ac78ec6c71e371de43524f198ef61b1278bc7810ec9082e34c86e8840b0814009820a82ef020c0bb4f1583b6085a0bbc0f702ed1bc614680ab0de23c4e3bc86b89e2302c4059832e9e1f0774111475f80c609fc0ee82248d3b1a743af4f0d8cc21a6e3b7869b0eba180233dc6370d4619ea785c015004e080a784c08302ed2dfe31b8b7e865318dc33143278652030c1934f078cb60bbc09782b505cd1bfe25f8ee686f718cc1bd850908dd1a8635086fe9e0b18cc263866e83cf079c0f4862c8d3f1a7c3ba46a38d461dfa781c12f05d13c0631b867c8df71df437d46a38d461dac3324eff8c6e199277ec1e30051190e321867c8dfb1e0437e4efb8232057a77cc43d08b93bde28186728e431dc43904ef58c921a22399c7810e653bce07182a29de3121438e87278f021c9a777c2a105320322776c27b047d3bae28183f508293ba633c86010efe1e043ac4ee78cc23b962a38ee38ede1dc439f4ee1895e3b7e21d845a9dbb00440128390894f0d642534edb886606bc24e85389db301941df865707793b5e3858ed58eae1b32769c3bf0b2f165c2d0862c9da302ec060802883c707840f1862c9d9f019421683bc9d9b192432685369d9710dc0644ec98a0e1062763c6210c4e128a762c1a50a713b0e283841c9d8318bc324866e9d7f017c07080769d7b017c1f180769d77038c19d82a88a7709dc2fe44a7810e10b41fe44a1894e188c25045378a76031429b4eb983ca08fa75bc6630afa3ad63b687478efa1d1a759c61d1d63141c3394eaf8c56188c0d381a905cd3ab631b85ab0bb62dfe331867b0ed62d9e3c0877e96bb2d745b384b116fd2d7625a84bb16b93aae25f8666888f111422380289d53143c753c43f09c9) (q (ReplayFast.packedGroup 6 0xaae0d4827b06490a9615580b305490dee324864f0f060dec18082fd0a7641bc334889c8a771924327878306f60bec18082fd0c9a192c311889105fe0bf4180886f05ea0c0417e88a7114222644468515062e3d2c3c387890d3a1d0429d8345067e06cc0e281cb20d215241978897095612cc13d847308e2224c284906c8a770a1414e905d11450dee3248759061614ec1bd88d28eb3192432787831d2619a4515837b144119a617a84db039e05841a08345035a09d4197453b9d260c2c33488c886f70dec185830910e60dec1858e9305ea192c82d864f0c9a192446285150a760d1419f81b3061e3d2c3c487410a9212cc77488be8a7722a414e8295119e216411485dd0426389c71484370a750dee74982f50c961e0c82d864f0c9a192431a8623143a1454447830d13520dec19f829d20be289c3ac85dd1d990dee447830d135214541878f4b0f0e1e2434e874120be0d140d981c503961524834832f095612cc50d827b142e11cc1bd906d84b60e0c04e505f850a0a74513905d8bba180a749ce93060e0c0c4474e939d262852766cb670cf13a4e18588bc8f071e0c7498ecd142a0c1c4474ecd8f063a4c185830311792746515830913a13a4e17a878320ba040c32686490c323a4c18588c511a619a4464851520da230c26b8ee9117e12cc33985011d9a39ea774c64d118a192446985150c6a16fc77488ce8cd30bd432786490cd13a4e17a87830206193c3268649145628747498a1b20da2884334c1cf06820d1413a832f0362073c334855a9d271e0c82e861909ae41cc339864d143a19245158a210a2a18d4280850908da3b3450c905f14463ba451385bf142e12cc1b48e929dd31774774505f944216f450b84b31d411e0e82e864f0c9a192431a862106020bf4837905f09ae229c44c888d062e0acc839889d0a2a3d2c3c1873520ea140444d843f1d521d9c1f48561113e174c2dc85db1dd2228a83ac6190ce541ce0e785050ab9417e83782f505fa0c04081864f0c9a19244538899111a225c18b905f113a136c0e78341068a09d419781b10ab541c634e8604a0df0bf418082fb112141b682f84ad0a2a418c187871f06821cf40d98548a0d715842be5063887612b422e505f8876417a3a2c5610e894176325906320b941a625690678a2a3d2c2a490658e821e22831c2fd20c30c04450505f895a3d2c22e87210f094176325905b944a0c2c46650598a0a19ca82bc50508dd415622484f6a0a7110c237439986b20efa1c7c38f002a0e62828c5110a91413e280844308e141363b68efea0971c7c3a3857b0c22116a824c43b0e3e116a823c44308e9411609790438cb612a2820c65b05cd40fe2208472a07b1104238503b870e162281cc65b025e0b9a81bc5690ba540d628183f509e940ce39e8546a063196c09784c9094540be13d832aa05b1db4332502b8c6219ca814c56d0ad600a2813c44309e93e0614b8f80a04b17b40645023853a0d0a810c29d0c11407e03f8079080d407639b876f0cc93d2613d8f48a037020406d80c8a033004410150178a0613ea7dec1bb1f7a023280ac04d0139404e0278206a023033406a8d1ca01f3e140374d1984ca09bc68c500b806a0164067900b0eae403636386aea017060c04650098c62081a803c56f0ba500e6068840100720242802c0d1080200e43b4500380660f2c1d28f8500d94006020809c9fff069c07b81709ffb194c3444ffb89b2156a7fcc08d1f7a06f27fbc0e11d7b011c75e4f6d866606447b64ff583360b0c08d4ff3889213fc28c84f49fe304d424981669fdf067c0b84fed86a212747db423984ce076c11c4feb82e205cc07f84f49fd30f9403b4fe7806201ba78bc5771e2d3a7e74f84271d293f962848fe38c6619ca38cc22d0e313f8632a86869fbf0d741ad862c9aff04fc6bf4fdd8bd61a1a7edc27501c60ce41514fd984ee1a227ebc1d70dd2085e37082169fab0f5c1df4fd380c206b40644fd18ca6148c3454fcf8bea1a1a792c6c71e493f362f185d69f3309dc7cc4fcb87ca05827cbc0611f2d3f260d883249d9706c47654fc78ade17627e2c4c508820dea7e1c5e501913f0602983909f7f06f40478fbd8d621b62765c2831d953eee2b485d89f733cfc0de4fb788660ef27dac02d00d53ece01382069f6316741e24faf83c6081a373c6e704353eb676a800a9f5718bc3394fa98d723c920b7c11d0daa05ba7d3c2bf06493e7628486729ed3078c1044f39886a0d441df4f2f8ca61a1a769c35107ae0e524aec68505060cb23c0c58707291ad6076818d0d661ad436586dd023606ec15f833106491ade1a883948473023435b82388efb141c0e9477b86ae0d5431647798ca6148c3434771887a0d9c22d42e385c61894175470d8e1a0e923b4c0791e711d960328ed2846f01f411b410f81d6043a3b0c0791ed11d5e0c78f9c8d7f017c35f4751831e2572001c18f00051d2603c8f2e80df015c037406b80ae01aa036c05700d901c602b807082db01ec0b6421780b6085a048c079012108e603e823882df01ec0b743a780ba0e9a1d2c05d0749023603c808c87d701fc1f543a380ba0e8a1d5c05d07550ea602e83a88437016c10d421980b6086208ec0590239047e02c811e82430164090411b80b2046a047c079011d0fb603f83ec8e571dc439547438ee21d2238dc77d0e35) (ReplayFast.packedGroup 6 0x16fc40947458c8e10e405f80af0bfe0aa4402828b0fc2206c15781f70e8920160318e1c8f9f12cc25c87cb1cc21f223e3c7cf100a1f1c65f84b30972201c73088388f8f16cc2d787c6900b162c1098cbf096612e44038e6110091f3e65c87c70b6616fc3e747c7801a006410380bf015e0aa43e3822d045e380265cc5af0b7a1f3a3e3c0af017e0aa402f800d0032081c3e38ca690032004145880a8f8f017c1158cb68f87192c179882905d6210c05f80af00be003400c87c30b7e16f415482070f8e1f143e8ce15045608b465c47c7801a006410380af017e0aa4031805f195e37d470f82310f891f0e0318e33001a00643e385b9040e16cc02f87c31c2a08b466a47c38f8639bc3e8428f800e0a3a737c0bd00ca01846d28e9705861634742895d1d451f1e31780bf017a02bc032806300c2017c00d800d055233546d28e331d2e395411787c30f8e0b0c1e58e851d1a2574751858d21fa0e547ce83929cc301940308441094932fe40482131095203e06080bd0c9a203a428c58d04561f42414c2eb1d4201844148da690870bd4325482980ca20a423f8e989053192c17a806105d6019425087eb902e0c0c3f5464b85d620a4325464f879a11fc412464b80c2019425080631cf639bc6c98e2708fe19bc325864f100f210c40382130f9520a606080bd0cde4264407c6490a7d0bae33682eb018202f4267853f1cf11f163e283030f791f8e40782fd0fdd1f7e117822d1bf91f3e401821310550bae25584dd09ae133c33682eb1cf11da618187e285d7030405e85390c5e019400d800d21fe0bac73587690f9e0e5487e87cb07421f1a3e7c05f198201947358e6307961f1a3b4c05f1982019473580611b1e02fc057805500360034117822d1c86382c153824f04aa090471c8d210ce6099c01680cd0a0613a427583911ce636fc7318421080206543b442eba1fe19242d985b90f9e1cec00d800d072a017c3ef82eb105620e4428836b197a08b470242eb803600341ca821305d620a23efc06500be32fc1168e0685d71634032806300c2017c3ef83a10d0a0bac40347cf803600341ca80650f961f1c3e487d10f9e0e841b58e609053018c03088251046209c41588290c8a10ec109856110060ba41568767206543fe0318e228e77003400c82068e4f151c393873aa1fb16bc3e850fb86920f241d150f983ae43de1368218a1eb005400d8021004e111c23950f3886a0efa7bfc27f1efd43c620790ef86a60ff2876c6550d1113c62788f08a1d714b478450e986c218b2873c4e102d605cc64b50e5857e0b0c1978cc882df0654076817902dd438e06c8076a15f07442ac509f898642d484f8137215d438604b8418a1bf018402f81cf02bd43763b687470af5436e3288686a1b3110486bc65b0c59435630982bca1a704bc32d8d3d219d434632a831d0d15433e22484f5073212a2866c3690af5432e0d18ecca1930dac82550c787ea106a862c56904761752860c65b093d139628884e49f8f0dcc1c280289f3700447cd4e71809a028a734c087010a3f1a663c2850c051f7e7348cc7079639c23a1c7430eb91f5e08182bc8fab1f543ef87d6890f1c9c24350bb839e0d02689c24b1a251f5617f87d4a163141c85850af8882148c32984a29a97073c1a24d3f8e4a116a69ec4cd0945337e6a58d3d02f6337a3fdc4ff215d1f6617a87fb21761f6469f4d3b9a7608ac69b47d98fb21f5617e87d48fb31f6485f90c1050a18f4838c66320e21dca861c081001e021400f820704b9430685e82fd0fed42fe040808504b51346268846ea17b0204042829d04b542ee17f87df86121f7a85cc63d0cc542de32b8f92a16b1414261903c99b7351c0bd8cdaa1670c5c5bf50b1810e020420c50af810e020c28e84f89023021c0418501215d1fee3fd8810a15f110c27d50ad8102021412e50ab801e007c10150a98102003c042801f0ce6429e804825ca14b0974851c00f003e081a6d8c7770cc53536224852d09f933ce04380851f9933866708cf29a03073c84f4ce199c235340bf8d0099e733cc6d846f986961be23bbc6a10eed42867d28344a13f148c2ab47a39a7e0c0417e87a2a13b1444273509b805a01b47b387488fb30bf43ec47fb85fa1fea69fcd3f0f554266326866ea12f152c67bc18302f233da84ac5e30c11424e32684cf0cdd34fe18587de99e734fc0c18cf299c305e40bd8ce09a0f05fc683509184f20794112498184e6422a4bdc98b13020da44bd508f83d607b4316508d886e1a142fe508b83ba0892844c42106960eac383c70707d9421e2a8853ea10b016c0eb868e9fab0d447ea508381da1b52840c07f08461ae283fc0d101ae31f283ec54519ad027e06e8251013d41ee0d48170a0f3038c83bc1a3019141d6071906f834a0322836c435078541a6138824f20bf077c11f505d834609d419c83248eff1dfc3b54eb58afe3ad4331449b8896126c1ae862c8c1f0184307505b8c063d3e34e87729e973d3c273460f80ca1282167c4350d0d0b1e163860f059d1696247835d0d0e16941df4f1b84ea0a8a774cf6701193b36042827b01913a4e13f82229c5303f478446f98d221a9a36ac0590df105b6074817f032a05b436a811c90e7014c3c3c587040d1e0e06380b5044a004c03b4759834e03dc09a466988660f0a1ccc42d073114ee0c78f1b0241))) (q (q (ReplayFast.packedGroup 6 0x23435285130d8e09ac6f88756811b01840328d9f00c638b406980bf017a02bc3748e130546095483482411a4e38f40468f770d6a39fa70dc017017a05c2289c18f01d2034c01780550d4a1a9c35586c70d723c6436e8751022206f423c84550a86144c17584de9c03084405e8065002e05e40b88dc49bff119c1c84df19f4e39fa107c6cb01d21d5c10786929bdf08b46ff4d59830635626d9c0af001a094c04d4d7180fa076c3484d59819e023a6aac65b05d934d6255806500c2413c41984a10a1a14641758837906e12fc41d4d03806a05fc0884c79803600342828c78993f060c7df4c7d8c4e11d2406c47d096612dc175884e869f017c65042118422017c660834f0422054c406484580c2017c64842c59f7201aa108c2c5042231f40328d6a8c2f092c048421184222072162c3cb04220d3c03286171ad108461a783c7001a006c108839108ce214a108c845069e054c1628c9f084e21141e38839069e01844068d35033a08444058ce484230f1c41c867300c635640308d3507fe02f402a80170a0605647848d510422350a64fc065193e35aa65cc3350c0e208a64fc84518fb054c1a7484b8bba163a108c0d304211c5638a83d0908b0d3c422846b1acd21161e388451095214e41c8672908b00341a78467002e045c6b3482b8c56189425447e18c76199234fc69f08b508460768210869f20ac162850d0c1e01943f1885318fa052c422834f1d2e0f1c03280610fc20f3c7448d9f08da11f441948458a1a31f430783c700be21143f083cd08f60f24419846d19952116286860f00c6018400c870907963a347198da5108a120470a822d0f9531f60a5855a98f7019402f8ccc8003035411782610d721b54352800100d5214e032880d1ad60f346b747e380ca1f8c73583cd1ced20ae1e380650ce620e44298c6907960f34746470980be33521a7c50d0c1e0194030805f193e333c83e8c8f08fa20fa162c3c7058a0d3c3848cb910560f2c1e68c7d18f63a3263eccb910560b141a7870918f9320e41c8c6698fb0f3463e8e7690570b141a7870919720f1c032882b079e3a246418e6a99eb099c7994cbf845a3f5a65cc709069e0b14032805f199a017c66a87e300be0f1c1e48c83199532163bf8328990731ec63ec14b0ab931ee00d800d08da31e6283839090a7019402f8bb717660f245d8484d831e0702421c5ef0d1120e600d800d0c6618c41ca4823817e02bc154470990460b1441c83650e1120e61a782c5078e006c00688390a9a054c26988431cc5212e00d800d108740ac1ca483982a639e2411c84305891f8e02f8cc08e13019430bc15310351246031878110721f321a7c4910fc50d3603280631c590b160328d6b101a124416283cb1ad20d343548d54869b018c6ac822d0f990b161e3880d0796208c1e68d711ade0b062a68672842305ec10841238b1a09b435e8709075600241a7834d02460b1416086610c2e1daa406c05f1911124602f8543092232242a1880c9093189c31084a4901b124440647158e2a1dd2406c2eb017e02f4031806100be32b4648884319aa12fc25c84b31076211c3e28e610cb64394406484380be054c660482d8b96172439dc5670b111246248873b02a620b41e68825105a0f341e5873b05d6018c00c8e8d108621162c3901290871f4c41cce15045a38ca416c2eb105612fc3fc830b0f6520ae0328e968e77019439d8d6a9053142481e473b87960f346b4882910561cec6aa482b80c6356411682eb104d20a60318d5905d6161c6aa822d104f1f4c412cee50ccd208e00d800d0c6618c41ca8bde8923359c248814d1cee019440fc3cd1cd51246030805f02ca12441e382eb09be11ac40ec065103739ac404c3cb1cc512461e3806300c2006c00b800d003211e4264881b0796315c73c8e231b1e376473184910912034c0c783950f02160470588090c591e0600d800d0f01001600283aa9037019473548098dd21a9436388090241206623c84de8d53161c39d421180f200b404786b30d5e1aa436586b900d6084408d4813902636cc0bf8d029027060c0bc8cf4901f199c34f8ee09017104c3394809857e0ae2403c6370cf120161fa85d290070b0c135853a90033d4433347f5832a420a3f7c0bd002e3c223e2c6531cc11f0e28086728ed31da46428c7902f6320a3b4c76918fa05fc6494769830605e463d4745853a0d12327c8450b66201a325c349200516f66f882311c350bae05f80af00ca018c02f800d00320bac3258829101e210c17987c30f8a1f1c2de82070e8a32b47168769079a0aa42df864f1cc2208a327c06500c6018402f8cad1b0a193c716476980c6017c6568df3046238723a2c7c5101e019403087450ed212943f085bf109a12b442247e18fc212b425c88248fc3209c257883e8ed3203c3e287450f8e16f43f087ef0b661fd4404876910951fd640787c50e8a1f843f785b30f8e16f425c88030ed220aa3f7c82d097221323f0c80f0f8a1d143e385bd0b7e16dc405876910a51d163e385bd017e02bc03280610bfe0aa440288010516206425684b9102e204c25285b70e8a20722dec0bf015e0194031805f0b7a16e46568e2d05520f3470e882d0516204a3b4c00d0032081c3a287e10ed216fc18187f48ed31154031801b001a0e543b484b90fde21240fb836b1bdd1f8640c881f0972) (ReplayFast.packedGroup 6 0x63c24180e900aa03043588f191ae21a4465881d70b2a329c08883671ab23dc464040c18d920bac35d40af8032048c02f800b196e05b4047821107563204060848304c205641a780d702b20d3c0c780e900aa02bc0dd839f0f1e0bf43c840af80be2ed405e80af002e00340bc809d192e19cc2818f088183017c091800b003232dc0b6808f02b20d3c1988333037a109c5da8cc919ae0b0406041bd80be048c0058019196e05b4047821102b20d3c199848304c2035c336818f01d20f1c02f80551996332401e8489073e16540de854302dd165602f801702f241ec64b44898f2a0a2c3c6416f81d21b5435c84790d8605ba1d5c0190246120c02f800b196e09840b6808f02b20d3c06b818f042203a402a8079006a060c1cf81bd0376150c1988333199633241a480c10d7207f436183670221030602f8bb5018202fc05e8429084e336466b908d12ba1a142cd859505a214fc244862c873f1b6c36b86cb0d720bae1cf811c8017048c0b6808f02b208441e3805f069e063c336800b05d6208c4168241066209546408035041f060c04fc0cf1f79002e02f81231996006402f81230422023c0b6860719b210a4241858d0bfe19b40ac834f050a03a41a48bb50ce6027c0058481011a3b5c1d5400b824605b4255805f19ae153400588270f99027e02f800d00fa01e403f8cb11902334c208809e8017084401e8019069210a4136818f02460154005820f109e1af40db87b2801709b42c6842901d20d2401e820f0eaa177c19487730dd608d40eb800b1daa02347fa8c848907018c02f8cac85d702fc05782a682df05bc08841238032048c241416f88aa137a091c2110032023c0b6860f079600bc0ac80e9078e018c02a801b001a048c6ef8dd108ce02443c083911a0a37342068079019a1ba40eb86f91bc9048e00c816d042203a41e3812308ce02440b7808d0ea20bac40c416f803600341c883ff01a600bc03186c91daa1ac43558d5900d6343c11687811a15048e00c83cb02da12ac0478211078e02f400b866d0246140c2848f0909be370c23c816f02f21ecc3d68667087a1a7a091c16d011e00641e5866d00c638ac0c780d3095608440578055001a0274692807903061ec43d986670eea1d042a384270902200c00081231cfa393c65c8e908c1f0f2c0ac83c7018202f400d8017090613fc2838c790a9a3c241fe8ddf1d1e370c745848109c605ba241c3c70796120c33945138f921e5c08587bc890720e4632416d80320f1c0b683cd0796320c2418e8d18f219ca248c18302f233e2241c019011e120c248850d0902183c42382f50fd5124600c848302da0f34108808f0206018402f82eb02be12440318e330676395411787d2892302f405781d2890708440b6801907960f3408183c700ca018474684830942143428988250921144e03080650942030405e864e890700640b683cd07963a340318e330422040c1e380c1017a144c24084831d42198429c8775209e1d043c08e15045a151c3e64513842205b400c83cd0206018402f883f0cce057c3ba81b30e82152a0b6c0190422040c031805f0e120f2423f8cad199605b4289883f097e185a289c3c7018202f403280610036003425085130722193e82787c50a79185e047883f108e0bd4179866b0f8e1f3a0b6c0190e120f2402f8ccb00c632b4108847f011e040c1e380bf18f205b430b855d0aaa1a4c86f82f3102e193c3e585ff05163aec65b469380c6017c65680c1017e006c00690b50a461e041ca8ca70b7216bc75d85fd196e214466c46178206211c85a87b31076042c3fc416d878e006438483c900be332c63c821108fe040c25e8d3502da42d486f8815060e1eb20b6c103017a02bc02f8017001a20cc41e84710f5e3c248738c9702da3204759809c8a27019403084a1105214341758837097212f4427408f80be023c660434d881a19ca0fec03500f203a40c78d59019e1acc35786cb0d261ae410a811a811f023c06683c700ca1f8c40d8c571a42065e3398091803600342098dfe811f0194031808f1036388c37486a91c15023e353881d032e08440308d8f01d20f1c78c86b1005e02f400d8017001a023c1c8809108aa348468181fc811f02f400b83ff081e3484047817f03fb05c46df4197842200640308d8f01d2018c71187e30d4e1a9401783c700aa006c0068e7300fe0d2c8428d711c1638e43c0858708ce0e4c6d98418811b0674240811c80330194735808d18f6084403281971ca20f1c2898839042231ec00c880b012302bc006809c8033035401783c700ca0d3411786ef0d4a1a9c36386b10d2a1aa47098d2703ae006c006801904960ffc0fe85790725006603280190122185c12082450d6a3bb46fc46b580ca01846be8e1101d23fd2289c08d18f601940ac8512832f01946348103032e02fc3878159078e0304032801b001a144c1c88393209e16041fe85d28a273a5c1e78e88832f0cec33980bd015e1df2046c08d032d0b16183828c832f01946f0408d80ca0184700808d032e063c6cf419798f60844069802f078e019403180611c5a367c72880e90dde08bc13086a5058a1b1c2a18751101a3a5c3c68512811b380463d821101a6040c1e3806500c6018402f878b02ba057c70d8e2d1b3e37140468331066a065c73f408d80c201946cf80631c5a00bc05f80bd00aa)) (q (ReplayFast.packedGroup 6 0x78c1014cd79d1e3a641e58cd693db0c244f649f1861227c27bbc1f903ee24e2754cea914793dce32c85730c593d3e0fc81f712793d1628b851117013cce711822f19813c760fa895a9dcb195c316499d83e6267275dc501088636de029804f08e934fe0fc898a90eb3b9477f474d9a7e1d321b0c87506c124ce0fc81f712650d861b08db690eb0c0c185887491070c2c44149d58606275275cc05307293ace1b6904a93f70c244fd49d586122752754c305137d3a862838554931707cc4c54e8b93620c3444b4e7b83ee24fa737c0131ead3986186888c9c7b0c3444f4e3983f238762b086391d6d386e31c8a0c9c231d04700c5150a8d37fe32c82e89bf311248604df18606227a6f7c65b025e128a6e8c657076a127a6e6c6490d0d21d618488749b6f21bc18288909b6718e43314da38bb618226c2c35f21d12dee25884bb16f502be0138015015d0d8618383609b030c2443d48838612220a1b0c30d135502be1b08353015d35f62c485bb072135c6025809c9ab312ec4594c7b98f6229269ad04b20992ca61818b289a1722541838a2e90b707dc42d4d07972a12b45c34d0386da3b7a680c4b1120d1f763ee87a986160bf43d447dd8f420c043ee4cf98ca618b266cc6570b55320e3d9830b1ee531e66418c788f7b1ef418182fd15d128de39a903285f70bec51b4cd385fa2c1265cc2af05791e2622580288d6b04bc35a46798f1219e2658cf810c111c96392874c993f19442d54a3b91420c1c51d47858c7e1dbe3b78784992f185422e4c83861631ee18188dc98f322941838a3c973f1db43314b418eda199a41dcb41107518fe31f85dd0cf12d2e185892496830c2c4bcc30311bd257617a834491b312d425f8b4091af10f427248bd889a18b2434c30f19092156825876c90a714446424851802a081a427c4310c11212e32885c2908f0bec51848459f02097a3bfc77f0cc920fe1be8588907b0dfc20e483b914e0c1c51f4839871620de10085888edf1dbc1944833833e0322414c05304bd209e185830311b1209618588c88a77016429d4823897212ec47547c58fa61f1240dc81b103b0c2c18188d69037225c1838a309033289c18088a2902f19243454815897212ec2568b4a901b067c0e9480b8ff2200e18582fd11911fe6510830111391fbe3f187eb85fa0c2c46147e3912e0c0450d47d386060c2c17e88bc8f9f288c180889e8f8b1f2c3e247cd897612b454047cb860e0bec44747c985ee31623e3c4b9097629423e2c891060228523deca2d05f6285a3d9c8930602285a2d2c4950b491ec60678ff88f5f06bc7f84055819e01523d6c63f10951e5e22490d28d4f038c35347958a06431a3c9c63321b11e4613a90788f1f132c680478d834a421a11bc269046d1d86016876089a3141426840bf835602fa048c0dd01211e2e01a8d588f0306b47bf477d81aa41fa35fc0d90d7d1d5e02c87568eab03847c54749819a1d2207fc1ab01fd05be2cc816e8ea30104871474385ea424a387c2791d711c2621b827d01911be63b786628db707dc2be46cb8c8219e2361c63b203a3aa235ec4c508dd1aee18e90ec8d6b133425046b383ea41aa357c27304511aa60118011040d1a9e19d81d28d470774113469f87fa3eea349c6051e9e199a335c62b05d1193e78e806c8c2f01147a243a786920e9a307c43703621a1429e45df8a5a41522dec04f022d12462488d071b6d1656282847089e3191431d8641173d122607082a889070db41b5897888ab15fc3a1860281ff03fc27843ab81b240021cfc23d04b90e7622184f6869f15cc01441238c6e048a175c59d21e50b5e0d482d701ee04d47a481471e1211248758653093d0b062de822f1bdd08561958fe106490846108821510de07dc441421583e607d444f421190aa21a40fc885682df188430d862703ce03ae139822481230944047c04d0135006e31c856121ba198a00cc58d21ed002e03080190016006c42283cd1b49006e005808f003601840ac8d788037002c00c8211078e0bac01783cb0582006c04886730a061fbc28483ff078e018c03082151b0a33ac6ba840d0f0201e46ac80eb1b4605bc6c04091878e0d3c0488214869f0f1c1e582c10ce5006e1e383cb0582006c006821501820e42175c05f0016018464842c180c220e45f7421580c221141e58d9c83fb142423a41bd8c3a186425441978c623ac20b6c71f0e7a152a091c6a30cf1015601a8c9e801705b4108808f0032048c00581bd00a905be357834b21090306233867280ab056407483c700c6017c02a801b001a065c03c803519a632b465084210696063c0c180cf01820ffc1c8845509a6135c088816f0d861b1c34782150ead030601a807901d2063c06780c11ab1065e1e3883900be065c64041bd801a0f1c005801b03fa05b41c88467037907f6005840d0379030635986b10d96030408e80a9073a07f20dec3c710a6002a05fc4f31e1102f625484de815f080c2c4400b8032048c241805f001632dc130816d011e05641a780d7031e08440748055015e332c1a4803d017a02fc1cf80c1037635c434881831962075c6408db3194d02fe02f807d00f61e4c6588c9705de18241a185e31e9102f6241826101ae02fc05e805f002e0cc41998cc9037a01fc03d8cd3192e3c24192832b09e6178c16c8686837b017c665803d0692) (ReplayFast.packedGroup 6 0x46a8bdc8b310ce084c48d427983ca09e41115179885a0d641e2416f82de26042c451778856151a8bac05900b60b3227bc4ff0a3a13da140c2810451146e28d8554a2e70a143025171825e0592147c0d5051e01ba8b7c50f0a9145b632986870a5a45ae21783fca2d318ac31284a2909f213c2f285d2a2cf071418d833c8e2b1c543305165889a12928b1c7730d3a3e2a8b0c0531bf5450e25891429e4f1d1c38f857f0576117a3dcc1a31e4d095e042808104ae1ee28afc5a31fa9457621390faa2b710841a583a283db08fc0f685d2a01b065408e478b8f1640343ab51598ad217528abc5e30ba90e76280839ca2ab1c7c3884f3f83223cfa8a9c0d500dd193e0698757005e193a00cc42903ae00628a8c3e90ba51e9e17e830b0f4d453e0b58f5ea29b0acc164514b887612128a4c5db0245121e24387e09e7f034c0dd8f3f00d9451e224852d09511be637c8602a28b178c81b51439dfe4126824876ca28313a42e9513f8cbe15e42e1513d8b522bc2211c50d0845427e18187ca9c6f13fc71b50538a02414a386c505213d1a5e02c8696803316343868018a277063c88447f580f61fd289cc29b052a0322894c4ff225144de3a3857e8bf719442fd8688a26b176c300513380a20e427aac16b1ea944c60e8912c8b2b134c2ca50258bd64092897c27720e944b6190831f019144ae0e88342a25314742ac46438a22190a893c5d5224b1c3c2d55123a2360a9a890c081010e106a7a2c13105d13c0e24c8f0297230b643164b798c4618940804b218626285a46cc8d916412cee7a28b7917212b0e5618b3aa23f15b48864b8988960d8a579d0690c11235e57987c68e6f196c39b44f189e22e22390c72111ad2bce17e8af2a21f179c88d86089c6f146482a4947928e12fc4a84e359296251c1b389489bef17842ea48bd8cae22f2689ce351a2637da6fdc087221d345668a8e371a3e091c7014d159bf6090c1258d149bf734341228dfaa23b126486bc44921ad3e867d084f8a22b031c88a50c19646430288dc27104ee175288cc271047d3c860618f209e370cac78d51178c0e40da88ac0b50545444e2b491118c0e175280cc0232031443e1a9802895ef0d4c42783fc95e72bcc57b84bd15fd2bce25d8af29e830bfc7a0510d8026009c6be510b9312084c5b2510981d2047274fc29d04bd108e2118e9ea20b0d7c1fe40fb80c206b407d8789026925de197834291b3236425f8976a1c702c48714ded85ca051c1764b1f825e2dd4820827f04492b9e21983be95872c7c1888ae6958315a481b85d903be386255fc3fb206d2aee65b8e4f07963942555c12902bd25de55f8ac109762b0a4b8c659093218b24b2d1051575258e1898aaa92bf258c4b8831112ed1ce64b2873912bd32a670c9036994732a465187df1bd92bce25f8af2a20f29ac17e8afea20703ec316432b816602c41954f038cb622f270cc5d90bce08fa24cc2b51c31123624c848d0c59273617e89cc99670bdc093815e995332a46594e19856e00a24b2c315062e2592578c2810449000602d800095772bc418b8aba96f314545bc4cc39c4a38341168cc2995308c41158ca896a7196c22682b70c592be657c82fd14a12d3e286876e968f2d4c5a78b46897312e418187c696eb196c7814b4da2062c1a554cb1f05fa2aa259bc12f05c52c9631582e49647411426f4b21969a2b3a25ccb21164a2cbc25c8b3696432c8425e84bb16452d4e5a98b7509722e725a7c4bd09762d3a659ce190fbe32ca575c2b90ef52ade5758317156d441618a83131565440e17e8a74a20303cc07a862ca1ff069429f50fd89be057a87bc0f909492e5e4cf8213172d04ce292813309512e2631c8b88a1d70bf44b750e9842627f23b7c76f100d2cae1818b2a865b02cc058832ca1cf0d441e050e584ea0cb286fc36d21bd438e05a8540a1bf0dac59e4571896a2d6a1a7c6570c5a15c41a74b8389622e0a3bfc6370efd121e243876a93f727ec55450dd889615c477250d98a661a1a7a5c641087e145c7a5867c9e3b27dc1848a9e9cf739ec1848f1c9cf739ec4e050d38ac21d9a863c27d1de916461098590a16b3bd421b8816875b0eb41b1509d86da3d6c392857ea11b128c25284330a79421e05a853ea0ff031c13e907ea1070a2c349507f9ffa14e4346507d8ca21a2283cc44b19f1416e22583af06c5413e1b2882c8e6f112c316428985121a4a390c7370e423d6a826c5150c7d1d8e3a08762a0670d9c77047038a1a151a347c5db0d0d0dbe347870306dd40761779038a0070abc1654d55825e3552800c013004e0e42754c43d213927564ea8ea8968f2dac25f8b4693bb0c244ee4b4d95be12e45614b2d855e18f41644b2196422cb23e3c7c714a22a5425c8a728f8f2d343e384bf14852d3652484bd14d52c8625f8b2091b32b2425e8ac0902b2d3440a88d920012d3680e9003169940765ac8b69096e2d0a801c4b1097a2d225a6cb4d095e2e02800cb5f09662d12572c6370c7a18e45724ff9896a291251bcf5f0a1e28da7fac42f086237327f8c63d0c762812546cff1151a143c5414ff18a2a144453b4fe1886e3b127ebc44119f13efe1358cbe9f7b031c05a82a69f7310dc3444f31818e14e23aec0591e611b2e28b86ca8df31be43ae4fa78a2e201a7ced05b06513e2e2ee86009eff145425a81229d1f)))) (q (q (ReplayFast.packedGroup 6 0xb5e088862f021a1d4c22c8631058e164c16b8a95151e282431e8eb48a5714343178a950a5614b489c8a9710d20d0a16bc4ab0206057c3d1862f02ce0bdc22c80610c32187425d87cd025a127c3508bbd02ee14ac89c834305ae096a350c62f12b218c45da86a1183a3cec0258207188e07743c746a18c5e2564318804d030a301479d8207181207741178c068b2718bc44e84bb11490b1e08684ab020604440af87530c5e18cc3e3886314122a5431e8631151e0e6c3d1816705ee018408c91af236e04b41d883b522722a441a182130ac20c3c2c986a1058d218e3178923093a1f323c7c22f185d0b2e33886190c3a44e4784852b09ea10b424f420d9eee26744f7410d91621e3c25581110ea6218c08691bb0216083447e81f7236d08363178543097623f40fb886a821b18bc085810d09760bf4468410d821612ac106810d2376219a106c62f2376247a086c4ab0206057c09682af0c5e059c17b83310f4604340858061023218c430d86190c3a12f431e8db105960b34187820d04260d0c8dd88ff1236208c10283b519b246d489c486391621e3c3a9810b08b2218c5af91b90c7a07dc75a48b1820612ac088816705de057c09787530c5e22c456dc4bb06062cd2458c103095604440b382ef02be04bc33884ab0aba2cca3c7c753021604443c788b091ff2e9c6028f3f18351e3e317878f09760bf4559478f820612ac0b3810b0c5e0bdc3c786710aba115c22c86310c5e2b6c56f8b9f15c11e3e338862f0f1e356445c47538956040c088815f02ce1d4c47f8b430c660bf45564b438c6604bc5a148ff8c66299c0978a028ea712ac081811102ce057c3a980610232186431786330c3a0afc17b87a311fe299c539812d093e18f428686630ed62d9c37e8b6516b229d4780831714352d661a186330c6229b44a586190a661a2489c91cd16b12d96319862f14e618f418782cb0566286a47fc8ff0c5e18cc6694b598c6210dc89c89e1840a308a47fc2af0956040c088815f0ea6046431e86630ee61dac34e86fd059a0b2c18788fe926b27843188633239e24d24f0c6310c6634fa47fc30b061218bc0b382bf05ee0d0c10688ff13ba18cc8118935042627824eec6310c5e170a47fc2850c36186431985ab0bb6181c30188fe8ea7474425581030222057c030811902ce18c4317863307363c645ac812d025e0bdc3d1892316d22d8c5358ac90c7a0abc3a983bb1b620b2c1878343227227723a9cb65221615842c982cd0d431a843a94b598c66248c5ac4f198956040c088815f02ce18c431981af093a3c648ea8759026a1aa447b8c0502f22fea8eac63314ce2d0e1778b2a90630bf457e41118222116441883e318c920c625586710aba208e31786330f8e042c411891f097a2d0a088cc0f106220d478c84ab0c32187425283dd02213c663188633130e2d6c0fb8a6682232fcc3a8803b01d244ec3648f190222060c5e44831981e308c7d68631008a081c0ef81d5040a474c4184fad8c62011410381df040a33fe3a88fa504b520c61f18831106b050c62b483189561864319861d094a20c441a8c6518d22fcc01e834901d23eb467f51d387ba1d543a8825aa3a312ac8dd51cf83ee277a8e6c1f51361472e318863316c626240fb8a6aa39305ac50d4b9f8c6e3c9c5cf51c7857638728e2c3cf18c9470e0eb821984c208625a1cb4302162392491cc0f0a8a31ca207c40f072d23f6318862f11fa248a884c19b2211470653c8b3386062cca5afc62f16bd46e631891b914f52d7e540862f0c662d7c085890ca37f14cc7ee51bd8c6218cc35b41a18c3218740d281a1094546ee338855c91fb18c431988fd097624628dcc10b121146de4a8810b10cd46d621b849ea36719c48d8c1cd0ab946be319890714f2042c5ac4c6d88fe11f463651ad8cb20bb28d5c4a90946131487951a999b20ed42e551a78ade17522c8c6470b2146962b785ef0ba9468e1f49006a3434404014519fa09640b28cec62d0b56079c8ce4ca7994e0f34709519d84fe0b74111519b804e088a8ccc5ef0d753c0e7818028a25f10dc89751978ca614d43454777862e18f46bd8777065134d61b38d34a32b10dc2179006a29b11248824d7b842645320ccc195031a06646bd50ed81aa035c6504c8d832a0634646503183ba404a778d167063a43b419e81cb204937de2208daf8cb604bc2524d538c661f0a403c511100d353e31d850f1dcd352626984769a8313fc7844cf1888240c237acedf08763bc2372c12f02c51b8e2b78df68d2b35046d78cf083f71b8c37286950dea07ea35ec4410d7935162f090069a83060c6784cef830605e46774b258c462c92170c1dd05c23a4a67fc47f22752fe6066806e977f44b43454bbd977e2fe40c18bbc977f05fc0bc8bbe99c735046714cdd99fe3372673cce71a8a05ec6a94d419a9e05ec6a04cff9a7205ec6a44cf199fe05e46784daf82fe36ba8c9c9a112b207e449e519183e607d454e49c7a322282c0f989c6a32307dc0fa89a6a30b00c48c2518f806201b28c6c6dd0ded462e17787d8823b03b408e4fe38a0a3f8a847d08f047d0e4e21790ee86af0d5c1c95189a11e3bb28c3c65f0b954616118806a874b0d2c21083a4a30700b4036517d802245f24e7c2fd139d46060d58170a2ff134c2ae517d804a0e4a575c027004a2baa78ac18f1e2a) (q (ReplayFast.packedGroup 6 0x52c07880ef024a01fc08f8bff17de3cb476a86ab238a463a092c0d3181d047e14e862f18ae0bdc15f801702a6052c077875501ce19c403f83cf231e1a94363855d030203de08f8bf280ff315c00b815318e1005e14b8023002e187c30e8125020206a430c829d0c5e1d54033819f02ba0bdc17682250356163433886330ab2168c59182970046005c30f861d024a04040d48619053a18bc3aa8067033e057417b82ed0b6a089200bc58d0eaa18c43548023052e005c0938141028e03dc1118c0b17fa30645ed8c2b02f208b415d8856802f18c43548c230eaa00c4073858d052e005c00e8f8116ca0094008802317e62e5435286c7173e0f64634808d18e610bc2da8c6f044a01fc1a5908518692e7e20f80570c6218bc319839518ca181c2e38c750b16192c634842d0866168c6378c73186a06741369080972b1d5401280110c6218bc319918f0dd20f1c61a83950b8e168c5c2cc6516d30f2c6344b6581a6303c0ac8c568b1b16346384b5f857e029c052819b197e318c16a8c368f9318bc3e4458d8eaa0a7c14b829d0956005c00e86710b1a15742aa90750866315c09f8be316b3002c634847f17e51636033858d0c621aa430f861d101a040409f8c1917b62d0e0c0800a8b1b12ac31886a90c5e16340c08cb318311d56008829f176a01dc3aa83e518ae18c43548671029e05540a18f8d166731c456dc58d03022fa423f8c1e830318bc319818115b612b425a8a7295b706043178adb23950606318862f0302472c2588b9503ee267a0c0c6310c5e18cc25684b5030116360058be28033186430e84a50c6230646298c5d18b22fb462a8c2b069211fc2c6801914fa07dc5c24b2b88fe11ec5fb4b2197e231ac5f08c6d00152b8631782f717592b6e2588a94874701348de400980120e8a548c1c70ab528d60e3855689d706ac2758172942b03f40b84963862a258a4f7cad1160e0c445984973928a24cc4b949e1887e12124cec04700ed24d620684e9072523fe2208ee491fb0c3c59640b9817202b404080850552096a471c43b09621172248c49119cd23662848387224122c605d80b7010e020c7d0489f84d21a5a433d0bf0405218e66d8d36908b33ec6d5817f1a8d20de0bf8cfc9027204c6714831810e02142ec446b88d60e52411c44909f91e3e013802505711d4e284838718fa40ea3a4c025089e405c8c084f48ddf02140438fba8dcf0e3441b452b84ba037404e44b98ada07fc81d44578a5a3cba16bc6711f1d0b2e7b3874883430fbc2e941118c6218bc2e5410f810a020412d87d4821b42f43ea410784f246a2030c01f010a003c04090a70fa9002e62b811100c212ac005810703421a9a083c06100160cec0888633020e2cac088810700c2002c19d862f15b60444030800b06764702083c62f0c66041a005c1110c5e18cc00582d7020f043c533400b8596043425586190c3a002c08382c787621292083c111020e46bc25d8b5e820f18cc418400b85ae01840aa82cb001604343198bb5005e139c03686a50d8e0b1c1eb810710610b1e005802f09ce01b435286c70e0a002c086811100c231a45f9915b01d202348068c6f18e630042798ec4820f01843178459020e2fbc08f9109057e0b1c62f42d780c205545da862f0c620b2c255810d0c3a186425283b50b8617fc304800b005e139c03686a50d8e0b5c15f845717e50b5e030862f05ee0a04198833709720b5a273c0d5189912e635286c722122fca16bcc45185a035411786ef04c2001c14942cb80160444319862f0f8e208c18588e2858f0cdc17b400b821a0f1c31781110c6612ac40a86190c3a129431885c70b4630d408683c700c2002c31781110c661f1c25588150342186430e84a3094a10cc16382d7059612e417783370676236441184e7045e263c25f898889cf31141618bf289730f1c31781110c6612e222bc0e9023d0b2e255861d0c3218cc088862f102a129431885c70b3a168c2c5806102aa2e8c5d48bbb176203a413682cb1da60bdc02982bf174e047c0eb86e685af05541e78bb485970554317863305de0cdc46c82c3175d0b1e25581030c6218bc0b180df0ea23eb403b85cb1832003c0238c5308b2211449a418196da07dc4c74111822201840e787d2822304342558061039e186430e81110946148c28c861909561874251850d0c5e18cc0c08a31147a28fc4488a3508ae0ca43b68f55142906063178c790c3212ac30e84a30a1a18cc0c08459058d060630c84ab0c3a128c286863303020b1e53a8c850626286a0c0c61909561874251850d094a18c425e8181076a0c1c51d801b113d06065298b211909044603081cf14660c1c44c410d80c204fc62b4061895619c42ae810d0ea612ac081811102be18bc030812f021f1f3453c40618ea6043416b878f058e12ac081811102be1e8c317816705ee1d4c08682d70f1e115c03086190c3a043c25d8a79141204b424f852b150a143485c876d0e6a139c0c0889c821f12ac317810d0c661f1c088810302be1e8c0b3875305ae1e3c1e38061150225645da8129025a08c431782f7181e313408782cb18011e3e318862f0f1e12ec54e895903ea26fa3c7c6310d43254454781f5136d0b5e0868753020612ac088815f0c621a8416b89e08d4312ac338862f025e1f342ae8a7885af12ac338855d05ad164e0298fb30729) (ReplayFast.packedGroup 6 0xb9a3c5caf10ba91e0e14e833e86af40dc1ab85d28ec3132481e475787f6174a3aac4b11a051c668d382590bb6331a376c2ff14411ba60d8853e8d9f0fd42ec46c9850641da078c0f11e111afe0268dfa8d4f17f421885d887df0fbc80342a5849e0a92111c0b3044509c60ee887284db09c4136469584f23c3c12e41e783ce0892020c0770f060102348c5690b110d762ce8fd505d617041ae858883b30d440ec45a98d02173c316458d8d0e18842e9451b845e454a07fc0ff2339144e06a918487c3168c11243a98da21c041d443db83561a2a16dced702410b5624083a884db093c1534269835a04d2128c1dd0f0d08e60718f96846f0f742d18783077d082e02f80e1019107a6737807683b30f5c175419fa04a18220a4ce8d079633520a0c441235504f634a8cde826f2b8c59c83111631033e0678ab9062e2bb2067c31506262ac203fc495091618b2032c9651585018e59788dd021628f200bc02703d244341cb400d801a005c0318ba5019e052c0ac813f17422edc5d1800b08fe11f45d98bb900ca01fa067c00d175a018e00b862f053a033c17b8c0b00c6055c3e44063853a18bc06782f7002e302c09e8bed00c62f6c02f800b08fe11f462a8c5b00ff069403f40cf80c6017c00b86190c3e033c0aa815b02862f446088be7026e002c23f847d05da303460981b100fd033e00b8c0b019e055c62c40cf80c62f6c00b8c0b00be002c09e80171816186430f8bed05ce11fc23e81a318aa316c03fc43300fd01f66128be9183e146c5e94063802e053c0a48c0a802f0a743178017057e00ee17b8c56802f00345da814102a2005c0cf814102b6033c03182791eae2fb460c8bdb04ba30ec0ea805901d21d5c01d875100fa1b241ed83e10d2231541a48c5280c7005c0a0815b019e018c0d986190c3e0a7c14b82e71fd2004c11285a307ca07640d8919500fd0766338862f0c6618742ac8b22833f011409240cf828200340a280ce8283315c0068bb5029e2f8c00b81b318e204de0a7829d0c5e0bdc16d800b08f219c431786330aba2054039812507ba2b6a00cc435003104963188f94803344f42d480270789005e0068241002e2ea400c8c371856053c0a18bd517d6002c805847f178630c41ee87508033056c6154017802e0062067c1471759005e00b813902862f6c0d98017053a05148dd8143052e31641208b4318323d641278bc51876033c0c180350471046e0c7847f024100660068bb4802f00345da801718ae053c00c4041802a0efa00cc24117922f8c8058bf2802f005c303825504a2003430c861f053a0ba457087510d7e0f947fb8041078e006200bc2510c0e09540068bb51fee005c020c04123a5005e0d986710c62186c30c862f0b56171c7c68017176a0f945994017829e054c1f3400d8c5e0a74092800d04a2315c17b82bf002e0b5408d80d30c0e30d465f826704da310208dc11b181d005e08d8c0f18ae005c0a38bf318ae005c0a98be3031e034c09281370c3e186414e862f18ae0bdc00b814705da0afc018863101d21d5c76a86ab00da0f1c2e386070b46318463a8c690852067a09bc00d04a230f200bc00d00ce18bc14e8c570236049412882f7026e05040af8633002e047a0e9c55d0301050615f813b05b62f445eb8bdd17aa034c1348cbe826f046c14e862f18ae0bdc15f800d04a2049403386710206057c16d81370aba2d0a09bcc11187e30dc0698267197d046e14e862f18ae0bdc00682510102049400b86710c32187c14f82970482052c0ac813f0236071c09b814105da3df42aa843316b231c20cfc07d113d050630c863305aa1ee40a085130f22149c7ee4141845a30d209bcbd7179a04dc7f78bce826f076415f8f2d0d921b3c376820b046e050208dcc570c5e0a7409f815902960bdc15f800d04a2049414f824102362f945eb8bcd0302076409b414197ba0b5438c8bd4826f1a9c406818b03462f3c0908bdd0d921bb411b411b98ae18bc14e813f02b20bdc15f800d04a2049414f8241168630fc5fa81d901d22d7c08d86c90dda1a9c40681a3180608dc631400d8b1a04940f8825d002e18cc14f829d0482067c006811700a22f24066909b0ec2460c352813720f6303c0bd8c00826f033403c805718c2303c0a0819102f630042e880bf18ea31cc137842b0d7100360a6814b026e1ba43198117001a01440e946e98c32187c173827917da2f146288c2b019a0b0c7df41d38ce2068c76681d317921554066909b085e05020cfcbe30b1a04940f8825d002e0a7c14e8241033d146e23f800a833f02145e48761030605fc6078c0120f6067c784880d18ae19c430c861f0c5e0bdc0ac813f05da146c7be458d824a07c412e80170ce218c43178633078e181c2e3858b179231d42c68c3500c6168c0f2827918d20afc1e583cd18ca31c41c783ff083237ec0288be318ae0b6c0ac8bf30f16303a2c6c0cd045a1ba437090f8881f014c1cb42bb819a426a092c12518450506637840118c90496127861b2221047e024811681cf0134318863301cd03de028811681cf0d4c207407f8c620a7c7c08f830102429200bc6310d52308c00b8c5702961d5409286330c62047c0088025072a19c400b862f053a315c0a9814b0aba0f1c17b82bf01de1d54073807f231e060435286c701ed047e3aa829d0c5e315c17b82bf002e))) (q (q (ReplayFast.packedGroup 6 0xb746b08df7016a1d4410385870b5e137c76191050ba533a6132826f1a32374c726900b02a2356a3d8cde50482029c7d28d8d04de09946d887b105c2051472647b1808a379403b80b32116017c05681dd0446166432c8fa519f61d440928d8b1b0e35dc674815105ba46741038d331ac2111c2d780350306137c2a187b09b633634132826f008a379403b80b32116077411185990cb23e9467d8125095636c46c386cd05ba05846eec35f0ba536c6132826f1bca3e941708e4a9b1b37947d28db11b1a050c7234db184c636a417081431cbd1d762ad881485b73abc8ce42d5833a120416d82d48337063c0cd8ddc80f701ec3ae435f810e18b41af8db09d5f020c7578df701e1245649589150a2e2432746c16b1e953a260c79004874f3a6c1d38e909093196c25288490c56358256bc63b15ad3a1e22384749baf0d247374d618e6e3c0a68fcd1f1bae402c6b04e839d06120423e8e809d073a0c23f8e869cdf01742148f349c2331642394de583ba37945789091008a456410340bf804a02fa6f2c0451bc937de316844f88a2113c0144de583ba3caa6dcc4a1089214f20ccc119031e06640ce8db89abb402c6ae4dcf8d1215024c9c4b10976264a6e5cdcb08fe0ccc72843a988520ea40904dcb9b2e11fc73f4d0b8482185a665c045040d324e2ae81a50aa932362b48ccb1771322e2de80f70b11117638f845c9737104c80a4b8b8096081a46acd0b060623525b9c30105fa229210ac2150d192d765ae8b9b171612b45b94bf9991a324c0c78c8a91bf15dc11e85d4846f01bc5fc802f19c901061ee82370b46009c02080b304491c2604287089157237c45588d29b930cfc1a281cb0d912a5e54b851714f1371e2ba857718b1334e6698ec68447088c03b4db180be010c8d04dab86160c247a14d958a3a436a6bdc8d105fe22225c8c4991721192e214864a9ab31a24897868a9a8f11ec23e8d949a7f10c48774d378ac2433269ac3f5200d07be11e857703dd34ae1be85c88de309948bb86f099b71104264846f188234ac67840f3899a04bc0b08cdb0046113407988ff163d34ae1a88ae69a0711043b084c9188231641a8846e95f7258c57d4cfd89763be267dc0df1f21339e1be869099c70bdc0b04cdf88620ff2476c903097a23b208bc025002a045a66dc12f02c245c4021811699a72b9c4244ccb8be6401a110c221166d2c1e51588d302162c1a46fc8ab1f1122ee0748f14915722ec45588de998f3b7407b48ab862e22aa65fc0cd1f6932ce220905691770c4c18888ba993b18a40f348d586162352513cb03119e042c51345df889214b42ef86531ffe128a64dc62509493266224852d0bbe194c3458cf903522852642d0cf026f124c7ff9054819f033c09b4c7d8bc6115a40cc81905fa0c2c4674c6d8a660b3a635c30b060228724bdc97b09f52c2e53d82fd1615317662e8c5f943a0c0444c4c5d86160bf44624ad78c7a18dc56b4a8196220bf45404b35966a0c0c5404c5b8a2221d25c9cb3b17253166089811500512b8e2578e1091ff195c57142d5884e0b523a4c63311fd0fc61f887489827030c6094bef89aa2fba0f4c0e103d131560669182988f0a7412c4bf9805a2fe2620c4c91bed30fe26c91b2987711ec8ae4c2f85de459a278c65f09e130ae28390ae9837140481341a78ca646fa0bbc1a702ed304e18f907e89e318dc27841338cb604ca606c5071f1920f615a8f72812b025441e4c099d9e1062603c0db2029027606d809c9807013c77e411d832a0472600c1c506792ffe283855c8cd7188c335414997fe05241e683c919952ffe74b8e89079e333242ac36d0976467a2b2c8550ccd0dbe2b0856506dd1be61a182850df1191e3238d7a97fb17a435d47e19ea21f825fbc52f1fb92fd60e5902297e33d7c0be916e97df04541c1847297d71a743004be7843e07ba5f0c5dd16fd2f768b983448e5b12f43b84725839e156a33cc4cb094119061b68d030e4a15ea242c64108761214396867897b712f469a4bd79d763da25eac10b08c107ee1c78395009a3b2201bc22b03ae092c068803703f52f4632b84a48eff064c0c8877e96632cc408588de979f14c42c64bcd819214bc2fa858c89f33fac27c4bc5978603242988bbe978714bc7e74bbd8bde401a5ddc0f905712ee62ec85d304fa17f25d2c50908dd11ae028846a974740642de4b9f8ace3b92173c78f1fbd079e17382e904fe079a4c1c9830d152e7615987668f2f140c3cb42f385e6424a5cac4b50fc125b617e896c92d70bf44b54b65a25a465c81242818b3e0a025afc6510a4e17e62fc868693070d0419f912f0d1125ee0b88175035613d2241c48312f6260a122c089048a344a525ca4b12fb29041b68a4292f725ec241836712f9120e241897a96b3178c35d4b398ca21a2a593c311062e2c9a599c2311ed91e26807915a80af015c11782611e2503d607a8788965f37946e3817b1a552c6606d8aed80920272571c4cd1f252b6e2f18ffc958745242d54ab98bb2097421890f095632cec5ce4a3d87ea3f32361c4b50d851b3e2bb86ce92cb259451e8c9d045a373a51ec2310456326a4b2cdcb193208bc6e4457d8e8e1bec86a857c91bb178c344489f8bce3f0a439c36d0af507f61c481fc901b013c022816288bb183422e47c9863a3f423dcc087085e41ba3c8c6230c56) (ReplayFast.packedGroup 6 0x28d62948a348e9b12d43a64ceb8ca614b43454ce98caa0bbc4c14cb1a362032227bc52d09ed32be29980c89937039448844019a4239cc2008e62990b1f544884c598a521a2a2fcc6530a6617e2601c68b1fc21a225e7c3f517792f3606e82a8978b0c2c45648e5861623920bfc1a702fd238618588e0837f03740504139837e04e25dfc1bf1d0d1c260df8708810706fc0414ba9837e37da227c1bf089d2e960df8d60972306fc7084b65837e37225a8c1bf1b8d2d260df8d02968306fc6014a97837e3562542c1bf18b129760df8b90949b06fc5e24983837e260a3dcc1bf0f7103d60df80f4869f06fc1a7489f837e227a0bfc1bf02fd1afe0df86be949706fc8b046c9837e1b220cfc1bf033d25c60df8970947b06fc8144a17837e3bc24e5c1bf177d26f60df9138922306fc8964907837e44c2443c1bf2049218e0df8dfa90ab06fc88e4499837e1262426c1bf1f8d21260df90ca908b06fc83a4841837e3b32419c1bf1f011fd60df901a8fc306fc76547db837e3bba064c1bf019100a60df8028888f06fc22347b1851618123d3c57520f11d3628787e08d1f293418588e684f706fc2f18cf307ea1a3c13d8bcf196109ee2f183f5147a20140f6862104f62372366cecf0b551a5e15086088d1f06fc06380b5018a1a3a27bc653190a177a155c5e30a3a1a5c3668f9f0c4619548ab82ab09ed183618588be8c170db442a860b0c1a1d342bd479f9d6640b23c3c29d21291d8e6a285c68ebb15bc89347018e020bfc17e89ac8e03272c1848a168daf3acc5a040a38216322c672404b814639c402586908da32d1486f8b508d9b13fc28e86270c4213d42e686968d7318b4350c1bf1e2d1a5e28e86868d1f0fe45e64617896a3b9a2b1c7630c01151629684a28a7717bc86d447f86ea2e92216c3cb1c5510ae3158c9a88531dd43a087730d3a10962a386010a1a1a3a1d4c1b30a950e9e25a8d4e838708ac5d441bf837e1e9c3cf41bf86020c2c3ed40a5838602940df436f879637821afc50b0ce50d2627f867285c3140482342db8a32433a16ace831b350b4e25a87e084e314142aa426f8bde327a131c8050c4e40d2128c56306dd090e2588ede844708c4657420d9d0636620cec8831c7a26e20cdc887061626f20cac1cb068906462e985d904fa423a0c6c213165905fe5b2912d1ff904e676587b90ba5046e2658a9081ff0834350407980f2218a076c0ed02fe05ec6a840ed99ca05e468240a99222241c28b8920814f34b40c18de68107020c419407b949629b41b38a5c80f321140c1817919d9017e5468a9715090166216914d1d9d01061218d08800b01046f2804500ee0014059859f211500160ee80451bca088c03b80b3211633ec3a8812500be16640538251015204e402c86590b160afc06580051af2377c6828deb08fe0d241e4807908520b5473787f50335001605684ab109219642c582bf019602d4058807b01da03fc23f811b0da21c040c68429000a14ea0c6ce9107920e9a07fc58b1b5233ac6ce80790792375c0c8818d1b2e03fc6ba40ed8956156c076847b084e2d2442083c90a76367203dc2bf0a86151403d80ed9b4e3a94697847f085201e429d407b895601ea02cc05f008a07740928de5044601dc05680a9095602cc8458139109219642cc8251016a02c467d8de100b2150c2a28e9900f714e429f90531bee20541698ec080b301146f280771d3633ec6f08fa51ca2017c059908b015a077411180a90272367c09284ab1092166432c82bf019602d405880590856109474c8e9504e239fc6e7833309e63c540768dc480b3017c0228de500ee02cc84581dd044602a409c8d9f19f637840c787511a4e01e402c80a70b32196415f80cb1f4a049429d86b90d2e01ec36b80e91b8a21346b58dcb029e0b7416d4139895601146f281dd044601dc059908b0cb2166412880b5016202b467d812500be0b8409c82df024e04bc1038df7005216bc6e790f50eb902a60548263008a37940ee8223057e33ec3a88d271d2e37840a88d6b1a16402a054c263008a37943a881dd04460afc67d826f0152056c6f38d2d1ade080c120900a815337943a88d21008a379403b80b321160774111812519f6032c15f86590b32029c131826f00f202a46a88deb01d210a434b8195033a066e0cd8db501fe37a2054c0791bca33ec0ee804504460afc03b80cb0ea20d7c2148d0b01510d7e0c7869701d2359a137c14f02a239da131c26f02b6098c6c7426f9b4a098e0a181451ced029e0228de503ba088c15f8fa519f61d440538617048209bc1d4835f05c2051474082631ca50ea61d482651a523a746f1900b02a235b21d4ce531baa346c0a88d5c84df37947d280a7008a01dc059908b0b3212ac2e982711d3609bc1328e4886bf36841328d8884e307740228de5044601dc059908b0cb233ec09282e10d9a0b741af8160814f185c0228de503ba088c15f8cfb0ea209043d88271014e02a67518deb1a6205448058d72814f02a405382bf08fe0484368870121f61e1c74842718f6201146f280770166422c0ee8223014e162c15f8fa504ca33a423f83a9079209c47274ce984ca1ec40228de500ee02cc84581dd044609042cc8659057e3e9467d8751024a33a416e8d191bba347a68cc0451bca01dc05681dd00be02cc84582230b321964092919d088e)) (q (ReplayFast.packedGroup 6 0x247c48084ad1219326e64d83428ac7158c2a54e1b9826417a556c44919f11b4655686d09b5b178c6d688dc946b136451a4e198bb2174c2fb905e87b745ac34340f582e606a41ed40ef805203d407784a29c230fdc6fdc5f50ba536b67e486868eaf227c2ea46a19b5a02143508757005137e627486868c2f204430b4b09886e2ee257ecafd096212ec58446178d42185a1b7cca106de377a6fbc3991e72174a6fac4370a812d56257890083db0e640f6802716a937c67428e7d079239fa6f5c13502b90ede1db8bb886c7188c310836296af02cc05a85fc96ab15d44314ab790120c42295c52b04b12ab65aa8b5716d927be03284bd13de2adc189831515592d5e1b3836b16ad2d561b4836b16a92b9e1e08ae722d107b61df90f30732031c0f648639c32174a1abc8631c320d5a6f4c0250a020fec4bd4de58b3e17525c9c6530bea4362458c3f10a0622c40144b8d87e6176259dcd2909412ac659d8ab11726143c5c64ae595ca198a021c0431d7d208604380810802208245ece691179378e2c385c69bc3363c72d82c31c45373e058832e995b32b47194cb79caa32dc1e78e4e9993373c3b44ae99cfa33241e58e7e917b15bc45e8ae9005137761cc90f3206d35ae8778bb89ad335a41e58d6a999b109c6664dd78ade1d226eac0250729374e0d28f469b9f01e411688369b3f068c197481f903e39da6cececf20da40da648c279050245624c0cd9d1b3e32423afc75f1301372e4048c829b931a444318fba995b32b41e78e2a927f24f449c89371efe24fa662ce0f198a08b471346a78d4e17526e3cecf0b3a40da6e2c0e3224536c613e823e9b5b17542eb80870d411f467ab8e930685088e3e88e1f044637d26d4c0510729369e2c3814880d709840354da5995a0f34716406b81aa08bc149800700d5364e72e8d930586389a216ccad085a38b26d0c02f005a33926cfc3cb1b3d33063418342901339ac4048cc0903f207c66046698cd241b46e64d9b818e3cf26ccc1870815365e51e84990f2536361f884989b1712fc2a58ee31d55362621a84a09b0f0c2443845458892194c2a24d818ea2097a6bcc4d5070235de2c4862708e515ee3a3871f0af6184422f4bbf8976152a3cfc6010a96151c302917704ca064c791475389621e7a25cc753070e12e41008bbe8bbf140c2ef4d75897a293a6aec5b114a503ee07d84a099bb13342e34a43948612f425b8a66948729142588a42995f299c52183a114dd2bbe3a88ff704bd29ae5778a67096a29aa636c22f19b9216e185885a926724cc4b981f5135514d629a8cae8b4b31b42d245a78c42169a16fc62505bd182e25d860a802f077400b4d01835205ca08dc525023531b63298c6c87e3140c1f8403784c200da55ccab90ba9015e06a805686bb10d41ae4b3380622cca122c2850489005e009801691ef340425d84b511ed30363bd8051072d1196316877b08ca44ca299cffd0a662442569d0f70c592b260e78c0c85ff357417f886e958f2b1c5698ac8958f12ec25a8ac69ae7282425d8a0285ff0bfc4474d6d861636026b0c1cf02cd2bbe25d84b114f122d618588b494772bbc51d4d199f0a0e9246dc16701de0592183c3071be2236a443c441110d33be262903e99bb09841474b838a6a3cba577c2fd06062bba569c4b115a52d865b084bb17052dee68c8c46910f1314443865301923f4c29a84a2906f337467788371b59221e8cb88871ff911de5bd8476973318f470d4b7196e212ec5cc49d19e822742096c12d11fd06b60d881ad0941357618689a9860226a26adc4d520a531660948c589857346412c476181b6096a23fc4c90882142423f8a850ec1273e7e88523185624420cdc19b139e0c344514d59811635460858ce48fb70cfc1a081c50fb505360a681530681353e0618f309a8b45647dd85f507f9264e84889929a8326f48954a35946a149c2aa4679825e19e2698c3791a61273e18489ce992f19943b6871f0df6325c15e4d33839e0d825b5c0c301620a9a4b6c96d12ad264e5b5822488e3264c2384d318ace0e342544b779dfe1db438f91431eb62dda2cac447150a165268dc6bd098a140468d84a296a718c42b48b529a5306c429e478ba1221e2a693c5e521dd347e46682fd1141346e0d8908c858f13341634b6b84e6096257fc22515e24312095c2ef063604ac1714afd95fa12d457f4b6196d612d45b04d019a0223ea68ccd7104b5342e318835e9303260419f4c598ad6334a191c6550646316258ec1cf1f1927e64fc82ff163907b60f685d696c7134c839493196c60bf4184893090473ffc4114b6392860bfc4964989816202d429e49878162421a30bc633088618b22b8c5150c2d12a6319844712e111de2b88b6288e3261c25a898885bf18ac16f84a8871314241c4847108de0dd454243898a1211142238a85071211da682c8c50a2e231a681cd410ab12e2e12c8b8b04b533b60068f208b4f189c2d384a897af110c5eb4ce9a1a210dc35d4cb3839a1b22658c5191bf128d626c8a3519612d2e5a58a9e97ff0c746744bd78c662f5a183c307061628e2593c31b01912bee1da8c4095d3112c1a744c3898632ca562c1cf17fd2ad62ed91a892c717c42f980c886230c4455a8311164e2ba2188cafb0622258c56246cd8d9a401a3b2cfdf0ec9285e32a90d105de2fdc29887db142d) (ReplayFast.packedGroup 6 0x90c2308f5b03060f4484484048ddb197c0cd80570f8e1a4431e86630ee61c4c1b28c910d1e1bfc3d9468f90ae0c044a1419b8d22015c1b2863103360d2434787eb06160bf425e88be8d1f18f4331876d0e3e0c2c3f582fd1eb6231a0dfcf5b10fd066e31e86630ee61a7432f85c9192215a402b863103360d2472581bf1aea290c89a8cd8837f1a4402b863d0cc61db438f8365037e1a3c5138a708d1f18f433186ed0ed906fe52a8f5b14b1066e02b869106ca198c3b6819b036b1c0425e8d6c83371c7c31883491ada3d6c0c6c9b5061a226a02bc0570702063402b83810b1235e42b5856d0faa2a120c6c5890c4e15ac2b68bef1bf205f626a8b9080af06343e28fe30336015c0be85ad1d3e0a740da84ab0de20d0c18781bf0c7a198c3b586fd165a084c185868f097e45ea378cc07163235da0dac7c5031a05f462382791d3e1d440cd829d0182088a0bec0571fc605f40da81bf837e12fc5e241bf861622ca0dac17d00ae3f8c0da86f1097e23820dac63d0cc61db438d817d031a015c7f181b5097e0c2c0df88e8836b18f4331876d0e3606fc0da417d82fa199c3b98713031a197c416838d0a5609e41b2805703361e7437f88e08f3b0c2c47946ff87aa1a4c118822f1be51bc618588ee82fb199c3b6871b031a1f1432f882d06ca015c0cd8fe306621bc40be8bc50cce1dd43a087730e261db438d82410dfd05f632f817d15b91bc6333876d0e36197c0c6882d06ca015c0cd87c504820cc43788799061605f447447998cce1dd43a087730e261db438d86ff9b16151c1ea840b032601a4185809e8de33f8c0c680570cce1db40da863d0ddb1c6c0dfc1bf05430a1483841bf8cbe06fa0dac30b1239015e0cd87c5031a3f8c02b8a01141227fc75584bf0eda1c6c0da8e9f188e0a746a9875104f2281c11183a7099228120dac65f141e05f60be869280af3f8c3e2818d0c7a198c3b6871b00ae12ac52481b51d3e42f46238751205615a4348823d0dce0de4603846d155600a20daca5b0cbe3944838817d850a06fa02bc19b0f8a06340da80571d3e311c14e8d530ea209e41118ca30992054c0ac8965204634040be889b074e22620bec17d030a34ec69c40c18c6203043484057836a18f433187750e821dcc34e87c50662015c126c8a30f421e743cf4057831a197c416838d0a5609e41b281b50c7a198c3ba87410ee61c4c0cd824d14c21f9c52086ff0e2a152c1ea8193084e01a43498057046237ca126c65f105a0d940da863d0cc61dd43a0876d0e3636642a541bf84be0224827840a836b3f8c3fc419b833606d40dbc2fd10b106d6185819b9fc6063412087c50662251c4a887bb0f7e215c4a086670c7a1dd43a0854b036a06dc0cd8957053a354c4a78c5b074e256c3cc894c8337199c3ba87410d261bc4786418d9fc6391c12681bf031a3f8c0cd8e650f8a0a843ea830b1aa621f443f817f18b6222a0cdcfe3037e1f14198819a849b0c240df42338bc645620dfc18d037e3f8c4988233135a26dc43789a71b1621c42d689bb0d5e084c0c38d0e846739847f1818d12621bb433387730dd606fc14288710b5a1abc18688a11aa6084c44d8233074e093444c84c91a2121c660d8cd48f3712fc504418d9fc6391c0c647998d22178c81b8c7d15ed063638087990f361f1449889a91cca199c3b586fd0b5a362c0d9830b068621c4442830f031926a64d4886e8f370c2417f479992623f8c3e283310f36397c723819b8612066c33387750e821dcc34e87991399397e7238cd58cce1dcc3ba819b0d3a1d0472f86051c2a0a242a5823110de061c66a8f371a591e6e7f189310f8a306c1848e65033612ac33383090eea1d043b9869d06621e6618587990f361e7a732cfe31399306e25586670eea1d043b687350e36066c72f854b0a8e0a24286886f135e061c20383e90992306c4d98bf11369397e5498289136d324e304855d192639560e8889e9b5736ac17f4e538c6241626b6cd6d1d1535d66ba8a709ca32a4c25f8a4e94b7296c25f8a409c8f1c0425f8cf9997e2204184889c997f0c3418589b69493292425f8ff8977307140e58dda89f30fd44028503177210dc06284f885970b2c65f4a79847a237c7dd85f107f921962268864949329e425b8a4890cb194c87b8cf8838f071c0e6889e90c321947ad88609513178c7234a2788c23d6c51382fd1511393e1ef84de9c9b100c30089ef87d227ba725c59d094e40da05ec147017927be2ed9036862327bc1884e49a0020d5a723d0370c1244548774e45a122328a68ac4bd1eb52ae688c91129277456481b823f018e43ba49cc23d15711bd61b386f4890f18ec243456388e2345449d8563127138962b785ef235137e6042852a9bb71bbc71e4d918bc637e47e64d23844624c22ebc39921e6175a24fc4c9207d03ee07d849e996b21ac4c2808b127932ae1608cab045632d2366c56f0d9921f6440887f074e21f258ace451cda376c7328e751c4a348c6c8826100ba10847444b1186ee20b2582cb15160a12b45884e3d8bee17d40644e338a6a272a2fdc31f0bf538b60e585349c570a5c3044e278ca217bc7138bbc885f19442f78bbd0a761a2421783210a712f760d98bdc9c4f37e43394dc79b8e172a683c5b11b8d2db66838b6c9a5734ac3484e1f887e434a238c471133e265c256898e923f))))) (q (q (q (ReplayFast.packedGroup 6 0x306097816080af015c31886ef0d2215a4095838106f20e3424c80c109560bbc10e8ff70f8606fc2d686590952119453c8dc502cd06fe09586910702197c2e4812b0d2206fc1c080c1043a0a74723421d80ae06fc348812b0702030417786771c8d030609580c100ae0bbc73b412b837e18c41af821d0d22197c02b81bf02563fdc16685b10b760b22166c4ab102a331c17786e4843b08740df8d0a843b04ac25581bf0d22015c32f821d04be0eac60382cd102a0bbc8b842cd85de0b3210ec65f00ae06fc095821d09561a4416485b120023b7466382ef08090b262b486ef0c62197c2e4838506e6215411cc8f706022bf210ec4ab0d221bbc2dd8815198e0bbc617812f0dfe0582095c1bf0c620d7c348812b070a1bbc02b8373093218c42b4821d0a5608f42d8909107c60f7c2dd8365175218d411c82ef198508e61648660843b1a4409585bb0ad2117c10e8dc505990876348812b07c616c41ef8569043a008c3c58d22843b015c348812b0dde0f8c2d883df0b7621345ff856900ae24c4111870f043a1a9a095c057025616443488aef08be06fc2b486ef0c6213b414d901504ba0d7c14d8cc70cbe172418d82391c9e112459b85a30b3e19cc8a090448473197c11c85c886370c6c2b188408473446c0b38163038a08e42b1c96307f2174a276c6770d2104ae318812b0ce510162b486590d221bbc617840503963af44b181630ba62afc3ae812f07f20ef2202c691067a059c77680471b9104ae09585ad00961a44663845f200206fc2b480570cbe142c2028dc51fee44642ec9159126a13b40ec8b2302cd10162b485ad0d223b74800833f068a3bb40d985d922b2372449a84ed0bb607642cf8047164643042b1412b8d22331c0df845f1dba40042b486ef00ae197c2e4878b080a392455c8863008e2bdc09586ff02ce057409b8e4e8dff072c3bd4405837e142c32f85c900ae15a434890010f1637dc76e81bf1c92218c023893509da2c8c20245f98bb6180c40c45638446158a202cab91a4506fe72981bf09561a4402b840508be17e433b8ff70dfe16c46638d608dff197c37f85c88bf340ac02b856908be197c20286910dde13fc2fc85b10c2a13fc6b58fbd1a9510162c882ef08091dee44f8608837f394c0df46ff839e0b32202d11f080906fe02b81bf0d22197c22f86ff07be39da37fc6910c6219dc14d856906921bbc3218591198e172457786591c9642ec18d833912c616ac3c0815c8cef097c60383448c870c7435d8ce90646350471e45918ad21a443188e9f180e01343a290231afa0b4416c877a837f117c2c886310dde015c1a481bf0c2b0c7432a8982837f197c34885f90b6215a46b580c70d4e1c3c0df89308bf315a42e49001127617c42f990ef047e17622c8d11f080a117e1778056880b2ae46a5426f8ad2392c13742c9880a25b417e82c8880b255c0c68948859306344b342a18bf238ca113c2fd15f906fe2e48d6b07be0f8c7de822283370c5c321418d8ee61a743b6871b1c99015e0cd8057031a1f1434882271ad906360df8057031a066c2d687c50d2216ec1b28cc7044e39c415084bd115a2af46ac89c285430a843b686610c720c2c45b42a18e3e2f546c341bf8336063444687c50d22089c150418d80ae06fc31e819b0b5a1f14202845f0cc21db43b9876b0eea1c7c3a586fd0e821a442dd8365044e118476f845b1eb6184430a818d0dfe227445088571132151c109859118fa0b2433b88a68dff1c0465f81851b15117e32f85bb0f8d101602b81bf0c7a066c3e286310d2216ec1b28227036a19843b6871f1eb60d240c64227853a3a7c623823b202a301c058909512ed06fe0cd87c5066206fc2dd822706160bf442c830905fa1a441b2830b100622fc3cc88c0844f12f425d88e4837f1f140cd8057223e117c2dd85ad044e06fc202445f8466425414e9118844f12f418588e710ba23b43bb88be837f1f1402b819b0b7618f4330876d06161dac37e871f0b5a447c1138631069206fc14e8e9f0ea2117c11184cb0dfe073c10988fd20451bfe47888e706ce2dda22fc85f10ba0d9c43041bf861221dc0df836710f1101631e866106161dac37e886d124e084c1848b2d1116073c1879022861b073c7fd42ff85fa2332166c3e307be059c46d80f683370b340cd86f0859b066c12142a1861a269a0cdc81900ae0a8431e86630eea1d043b586fd0ee61a743e2833103360abc8ba87eb0616202c3d484bb0f3d066e02b82a10c7a198c3b9869d0d22066c1ef83e319221f8c40584bb0d1e45cc11142a1903218f4331876b0dfa1db438f869103360f7c2d883e306ca015c3e2863105420abc1a487eb06160bf446388cd10b210f4109845f059a073c0818efa837f35b41858309069206fa150c63d0d22066c1eb83df0b620e142b486ef00ae1f1431882a105fe14ac1a4823d109a1f8c2588c5f10ca35ac290872485431a440cd83df07c6324434782a10445066e202819b0de30c2c376c2fd115110160cd8243911a0c044fe419b8cbe172434880571dba40042b487c50c62066c15c82430dda101440c46ed8cbe205432b862d08920d7a202c63d0cc61dac37e82af22ea1dd43a087730d3a0cc4185880b0f521e7a121c057033618f433187730e261db438f871b0cbe17242c5869106ca1f1c3768a93149e228c5308a711b16) (q (ReplayFast.packedGroup 6 0x66e47d88f90336230a364c91b116e244c0cd88cc8afb0dac68a457183923952191d0bd20421e0c3a285e503a21b22186c323061a1f521b6c2fd11810c8e3d0830d861a0c0c3e5830d8f8a15f4185830d0afa203c0f8865f060215c41b686330dda320c3b48a2b0dae17ec29d85ef1c4e0c8c2174769901e07c42da86d68ddb0da42bf87310ee6198c333863d0f351b5e70e8a2486db203c0f886d71ae618f475a836d0fc51b5e36b87e28ae3203c0f885710cc61db43a3857f06da1bb22b8c63d13f90c3631b857d101e07c41858329060238743b687470afe0d941b683690dda0c343b49187144a2134405857118d51da651285b50f651bb67f187e28afb1f1440781f10ed21ea43768fe30de2387431e86630eda1dcc3ba857d226e1a743a0810306ca0da41708c8319de1ed4217891b12160e9c48947b59242249c48785b5096a1ed2376c6ed0c7a1efc33147698f52229c448888d0c7a203c0f887690c66387433188a10eda1d1c2bf836506d2210c641884d1c4e10ba3b4c80f03e21da444b47a9901e07c431b83291d6e1db430987470df615fc1b2836d06d2215c17e82bd02061fac1708fe3190633bc19488c90eea1d044628d050f51215e0f883290eda1d1c2bf836906da0d9431b8e1d1142225c4498843113a21342b88898909b375c67781e12025210e1b68fe3112d1de62f187788ea718ec3a948218ade25c2407c01b0f891fe613c91a68d6725344d986b314f9163629783f90b191ede48c830b151d1ed649487b50f6e1e7a079cc5f0c761ecc52186610eda43243f1404381e6010c6a547f7875640541f341379fe60e6409b4573888637a2166c57305991fce3198fd68fe315d470847c38aea2e323e0c4411a351d560d38886815b02b46a0471989fe157234dc29d16f518462b38c58880f031c64641b5836a0672191c56f177a46a48cd916a820f0c840cf401b8036041c19181b70f822ffa191c01b020e1aec203832303ee0bf470e830b0bde2332191c01b0f86041c35d83230bb60c74308880b0d36199c5ca8db31d5612ac6418c5f05de2ffc09787f30f2242da308c7f717fd0c8e203801b020e1aec2ed8ce9063a1f0c6d583230f9218440fb82fd1c3a0c2c46687ab0bf62082308c84d0c76317a203c01b020e015c3ce87f117fd041e34784070de2006c6d587c30eaa1fe420381f70cbe015c31e86631c3a3adc3b687730abe1bec30891370d3a0bf465c83650616206408188cd05c217bc38c8107085d101e00d8dab0f86197c02b8843101e237c74984071fe238945cc440780ae197c331876d0ee61c6c3d0869d10321814142825f0112101c8d185c29087215c31a88431731215e32f80570cc61dcc34e88190c02176c42586888ef726f43bd47558ff21d5442b86630eda3f8c30848578c7a1bc2426c6630ee62fac40c4837860222323aac65f00361f0c3aa8057101d1d5600d87f90ef23f8c7f886630eda1c7c3f18c5f0eaa1e82410cd410191203e2f785c28ff3015c3f3c79d0f9d1a3e0db868e8f87006c2f190211b5506de18581b68ef7072c1a1401b8ef6006c3ddc30b05fa234a3d4c4b50a8d1dee19487750e821dcc34e876d0e8e006c19880570fce1dec3e1879d06160bf440588190f5221640fb857f0afa0d9408187a50f3e12d424f88c48ef71f9c00d87bb06521dd43a087730e261db438d874706160bf4405885911821dec0fb88bf1c3a16d446646118c221f523ddc7bb00351f9e00d805716c61f0e3ce87c30fab0bf43e3c30b11811f0e19487bf8eda18463a3830b05fa1fac42c86db06da18423ddc0570f3b0bf418588ca8f0318f4568401b803615ee453830114550e7e059839e881342dc2e1439f9b9e0d0a00dc7811b56006c3d083290ee61a743b6871b103218043028f8b0bb60a1412f8089080e0fa480380dba0c2289200dce9f0756006c1cf80db10ad0e7e18080db1285006e1cf8d5300360ca43b58b6710161024180888d0336226a204c29d143e368c403439f80361e84186c7e30c16202a00dcfe300361e84194876d0e3e1f8c3aa8bdb18be03cc3d9401b8f3a015c3d083290eda1c7c3a3865f0fc60db44398755003615ec2af8c5f230e0c340448189073e097c446888f11423d5c55a90b2861b0ca43b6871b08120fa42e985db0ede1434186479d9fc60a740b3879d0f4322541808a188f3b1f8c5ed836d1906006c2da8a0d204228942ed90b28b330fa420340db85de3a7c623829d0f061d1465180db109242442cc884e8f330a740b3478180ae1f3a3bdcd37097e151c1b485110a2a100c84483d08c231844793476986da3ad2380c36d0afd06d6194876d036a35b486487008dff12fc2a346e58cbe171a13fc22904fe0cfa33bc78f1b09164625e880e8ac704bc6d7904309962622291c04d04bd13b6404882089532044221897085bf168c16f44658a461de42ce867883cf04c40f3445f8bb64542202ca8505c10e1622084c9172106fe2b485d91a4e456209bc65b09fe06fc09b8cb080af015c3e24373966228fa160c2c1195632921afc62719390c6e33087730d3a181440c40f385de073c07942db85de1e0a0b2c38d06f2365a095d101191501e603c8ce10ed23efc41b4043839e04bc09584cb00860592166c2b517cd0b2629f84370c11087629690d0837f13fc16d416785de352a095c1cf0996) (ReplayFast.packedGroup 6 0x73469f855b180e23f440780090792203c2dd85bf03b2239c70943c98ab63a840e68c0711fa1652004c3c70a8611ec260872f0e0a00248ad83c90b2b181c12f43c98b7616fc4738d7f1c1107362ad81cd15223a8447e880f0a8616ec2ca85bf07ce1fdc0aa860704be239c7038e0f1c0a383423d83c88b2b073421a8d33215a20cc064827d0b2923f62ad85bb0e17428c0e346df9652298a1e4c3c918761c2c36f84c091f713cc8b548f789c214da477c851137d239e473919291d3298c5398a8b213a2a72473c8e723223d3c4df48e7934246444fa46158cbe2c4402b42f185e21852470c8ef0f051b368d382790d99236e52282fd15e91ece6538e148eaf037c75e460d8b761d5c30682fd0eaf16ec3d9404b809623e43e288e7111d134e574814915760564199836e80972184057916b07fa012c21880b5018e182417782a2809702d42b48087018a1d5c063889d0b72012c3188b2520be08fc84780570d22447c32d8ebd11b6134c13848db91b62ac46624861810e23842c188e91e160ff406380b5018a2182474c5b911ee0bdc47788e891e72adc47948f98c0e093c8ac48f78f061f12479ce571c42396465d8e3f006609841e5822f051d23c60328e5a91df2fd417b48e98d36239e14e88e58ba21822470c5b900ae201246dc99f196a26944cd85111a5d23460918f62919b08040ff8028919723dc48f48c983c22eea45bc501205522ce875895888fb333c23e8c8e915b38bc23e8d82862725d44b7831313492276119889d20d2425244ec5691f3e18c42c489350ce522462dd88910b123fdc30448919f4a1822447c595204500de0eb8037045608623e1c7c312e628e40f989d2911b277c4c58a6c90bf081400d83608973217c49d437583fe14241ba8a850971101e7dd840720bd22261c08690910f2acc17e8a10910b27241848a10864b093c10240b3816602c4192445f8eda1dac39a8b6708bd02362ce906c80131b1c3828481084e002404641a38346069440b487f818621fa16acd4705a921fe05882a88e731ce44af487d8bde1b3243cc0c71ef121de7588d8506920ff2439c0111ba921c66c283fc90df03b44554447888e11ca436d02f1eba096a2c0c5f122b10e2e29c868681db03b46da80ed19ee350a1bbc63106ee0e2c2c084991749209e7e5815c8ec30ce42ca46d78a221b5a0f3c65b0932079c01441e583fe07922b6c56d03fe162237ac6270dce111a2cac761185511be32d882686f30e8437a42258a0a134c2ca844706f211ba0b7c50522fd005e0b7801704490d5e2b4911f1afa16240128356832311240c846a78ad21a9a431c50307ea25ea430d05f0ead064631885690321217e2e785d11951217622186331d763a3a31fc5110c7d216628a863f8a8e419431f41dd83ba1e2a387c56f0e1e379242bc925153e042c5b7404396c6010a428c9e302162222426c09701c9211e3ad8bdd0a95210e220883d1691209e15b8f4487ef35a464443ad99d214e4868437187ee0dc41d6481d9b1a2ea2403c36b14a920165b98a29061623423f1c57519a506461fa81908f9b2a543e68a7282f305e47af47cb825e1aec18e8f07166e1e4489e8dae8f8715e449947b58ea201dc023841c8837112c01442cd9f8a142466d41ef8e8a072c34d41e5859a0ad40f281ee87e7003c010839522410dd628487c306ea0fcc129841a8f2b18ac5d2476985863c523b3cb090ba50c361f9802885f71d9c25d882705f60c323b3c81d108e0c32376c3d90b551b2621984350d190ece2e585c307660f9a33ec6371681068629e8f47034118de01388508bbb1dd43a087730d3a1db438d901f0f3d1596102801a89cb38f40d0430d944212ec50d42638bc62b6c5c18e2b064903ce07987c484871434131419b8f7615ea079c5dd1b5603cc0cd863d0485066e272819b061a198c3b6871f0aca0c2c40586f105fa1fac25d82af118e1da477c843d1906471c3b388cd0abe1e5421745658eda1d1c37683650afe07dc0db44e5861a066c858867d061a0c2c37882fd0fd618f4462866309621db486484e48337066c3dd42b38a060fd477b861d0c3613d480b88050356438444f40f39b561b2431b80f3061a202c12187e3097618f433385650eda1dd41b2836b0e6a1d043768c830f6a10bc62f82b317e21efe1808a1e8f6b44fc2b787958bde46941da8279193d1bb628183f51dee1e5485486190c36025c2ec823b14991b260cd857a81e70c34858819b0af619f456480f28cfb2e4c4e7463783361e1c2bd45dd9fca0c32272cac919050ace447888d1136228444c82b31c3d06d62ed900683370c34194876b16ce1db439a81b50dda13943da819b06160c0450f880b100e20642ee8a250ade117c21f843d143a3f143f1419b8f6a139437681b5061a0ca43b58b670eda1cd431b87bf0f96201c288867d1032090c2ee83170d9215bc22f843f087a23147e2819a8f97226c17e88c68f7f06d440547b58f3613966d590bd2042176c5bf830f204607140e5889e88bf201c22f84e48ddb1bb418641b5861a2b240da879b8af2461a3b4c8c70afa230a0dac30d1fca15e43b48ac90369090e37882428ed31e6c3b447a999fa1ea475446ed9dee187430d86ec8f5305e4828479b8bc240823b4d0b10a0e197c14e8c9309b2171a376c805206a176c5a7430d8af20c3236bc5151209))) (q (q (ReplayFast.packedGroup 6 0xc0258015002e213c1fe80911581012e00b86ef0c12071c02580170b7616b42b4884f0786000c2dc805700261e2c1158589008e04cc304804d00a2024437780e50116227c0d4834313a9024600180170ad2080429185888117332448988128007005c2dd85ad009615a43188003075601dc44890950162037c04580a3044615640ad8151028a13fc12d834510da05cc84882e310de396a045c003002e16ec03b80df02de42542b48891075616b4025884f0116024427880570bb604dc3628ba309fe1c647dd8559095602fc286812301da243c49388f506f2240a048c003002e16ec03b90950c62012c04880a38692438a048c003002e16ec03b80df02de15a484a85b90122322c2d6822b1122176c05883ab0096088c2ac8d030956056c27f813d120224344958851122a1212045c0030b7601dc06f816f0b720eac2b4811b167a275c475808b168a02440518a508237005c00190950b7601dc06f85691122176c4278057026e13fc38c85590956143409188d114a5000e30685b9002e16ec2d6804b0ad2213c1e1811b205613fc2828553212a000c02b8589223e08ac3c5835704be2e6c0ba834302ce3c420bac175058221ac4cb899b134a0c4c746896e82eb0e8459a4003802e046c81585bb0096154c2a684ff0b5a15a442783c30b0e2aec1b78cd721da064c00181379e161b1434f4003802e16ec2d6804b0ad2213c1e185871576077421682610bfe150c1208003066204da001c241002e16b42b481dd0b76012c42783c30b0e10b455d85b90c62150c404815305ee051c15f898100063224074900b1e2a3204269825305b20b4443b8fba826f07048c68290826721ac42882c08237005c08d902b0a9e088c304411ba056005c304850509fe005c2dd85ad009615a442783c30bc6088c2a081af02be331c0a440178b76005c14e86070236456400991188237445c14e80af0ad218c408d90591af9005e88b8569002e046c2c483531fc60e4208dc60722b223e436240178096445c7678013222e15a488d86310266181c00b8349042a046a099c5690b1223e455c40178b5a16e40088013222e15a488d804b0c62292c35f804700a20e3402b8017157208ac1a4867302360e4c0ba80c510da183454083a118f603b42a9881f0f6604fc1068313026633441168e30826722b4116847c823715a41fe90ef015e23e42c440918022009480c8d7c80c74454427404b8ad2018c2c4804b15e64562025c5bb0b7216b4048813716a605d403184c30ad2322c2c486ef0c62181c0258ddd03da129c1ad87370bb23dc408d85db09861de40e384cb1bde143409980ed18f504ce3b7813301da23b2099c49112f2229a08dc57106860b44191404b8ad2018c30385e70bca16ec3bc85ad012204dc5a9865b0b1207743778631023645342e883fd026618b405780c900960cac3b082d10689046e2b485890dde2b045c488cc812315a403185890b5a077426187790b7216ec37786310bfe024417b8327069221842ec9037158241a47b885db0482100436f81bf1712046c4668cfb0252132c58a83111be22dfc59f41bf8bca16b43188ddd0f1e17f424d822282370c9c4794091923215a4887811b0ad2018c2c487790dde0cbc430903715821794056889e80c73f8c2b485871232443c0df80570b5a16ec6fb87790b721bbc88f84b915de018c2928521072620cc064903704be01346be83550ac60cbc470806505ee1f7c65d4063923206fc2c3911f097215a42dd87790b5a37dc031860701220a7481b90ef018a21b433c886080c7161c02b86090996018a48cc6310691244e1158997074225fa459c631173d1f7e14086071c461f7c45941f9938e250449781f912c1242e73d89a313ee07cc54f421191ce30620dcc21101fe06e43e1490597a6002c61241d197422e9c5a18bb6839307440e485fb16be032247dc1b1065d02fe05f88fa91fb197c695805691d3339c02b404385de010a45cc43d08bd1fce31986530fe644045ff82b8844b07fc11248a58426388a428c90d074223aa3fbd0c317fd1f3608589188ecb3ef43b241f5929a07d44d945078a0e203a3ded04917291d9615389111fb11d5e49e830912b114ce2998f2e86db0db444a472f94d61f32392c43701911c2e7f690531db50b2e12582ca8cfb428c33e45fd87b212542458764891f060c792913a811b123c04644c18c9237347e4868888ab0d9422a43c99bb617f216ad11b18550a1e2828d48842b03142938214845708ac58d42718bc61a5a115c2fd1545088e115855b1d42088c004880f19f609c40e3800f00420e441758148845700242ad81cf0f79088e2ad8063044616e438541cd9172042c567406380c60734111c72518f1073600481cd1905083616a820c839b156c00481cd1d4209c41c7814901be01dc548800f113d073604682eb21321934225813f0945018e2dc8ea104e2447c2d68af10012156c3038af90d22301c6638f390eae097c3d98063039a256445289bf044632ac04583cd190107360e6898f10d632d46a841cd8f66088c0f98da510a208ac6af4063930a298c0f989da8013018c0048ea1039a156c60388fd101e181c2dd825f0b7e239c70b40638ab6155475081cd180e073c47e84ff04e2181c40785bb04be3e6c2df80f711ce23a46868d571c0632d4031828710a10026750855509fe) (ReplayFast.packedGroup 6 0x8ac1868cf90e9a2a1a186c6510c9208ac4f8874d13d90c2609b830d13d20c2453e430d9c460c3449b830912990c3610989c50612281217cc2f9061a06cc328863506222df41af8f4c8623388c32a8311140a084c4a6431185fa2abc4528968861b195417c81b30ca20c341698ad9133222945c7430d83660be43a6880a85f31e0c324865105a21724815829501c619543d182e303fe093c79d8587061a020c7cb8ec51b26397471d8dc105f22aca186c7a30c461b2473c87b905e70d8c20b817d0a150b8e32486510c4240ac2c485c9070220fc28542d18c92212a167c4dd06f10a5e1af866684c7136c1bc41c7848236aa0bac4ab06b6050617787ca82030c6459340f987721722049c2e7077d01263e28fe51aa608dc024841b053603e404982d081f318cc00e8173062204c46a98fe507fa2ef408080f91a8a3f342e040f982ea01247f28d53046e0c44098801d07fa00a45de80f9206e0b3a07cc70d088218cc30785a901f205020bac04908360c448cb877a8093003c02441019fca354c11b86330ce600742638379038e04c413180b90b8a05d4080829685a300544148384859f1324012831307090a5e3198029057228f483c414b9eea097a098c4410262356c6778bef098a3f1400e8237029616ec2df90c316a20e141d782d1059e0b8c14b829f10661d5417b8207035a203c47842e3826233bc7e28d5b046e052c2dd90c316a20e1482d83af0d7a130c17185d104b611fc61542e39f8a04c46ad82370c12052a167c13119de3f146ad8237029616ec8618b51070a416c14e88e5171508de0138236829704c4677844117de1f140248b511ab6130c2628fc5003a0e141d782d1059e16c434887f305aa08ec1278389029604ec59d8342859f04c42628cef08821f141bc82cf02761022167c637059d012600f86ef00910b3e0988f0519de044c2208bef1f8a00743198691215a14ac11e8385057243742e142378aee08f40b24131898a3f14098880f0f8a0de44024131870211045f786331f5e193400e8381022a201208fc29d111d045607987e681df36dc1034085853a172a024c20721590076024801d056e0ad4042808700520d64620408581de18cc042846d0ce50216024801d056a0adc31485d9010a00a42e980ef0cb6110431984c317120ee40978cf1022a183c08f813115fe0b8c0fec2ef0f8904c632d867c823f007431485d9010a012415a82b70052416c179865b01de04546788b890772130c2e981310ece262408f85948263178c1ae4051810e0c32024c0ef00a201240988509083904c609884c703cf0de43e2413181de013c09840ef9aa6310400e80ef0c5211040fe84a70ba6076400e80ef002a003c15a838482cb175466f85d881df007415a82b701de42b4014849f06a23102098c80f100903be00e86291062127c00e82b5056e0594103401d803a1e4c2b485770cb61104319812f093e132416780ef0706081c85686b8803b196c3c9801d0aea15a42bb84410c6619f48568a84803b1e4c2b485771bae196c098801d08d60b3c3e281e70cb60c7411b446b8c6611a433941e785da40c44c940ef8262196c26683d722c90076011801d004a2a14098865b01de054c8b283d716a621ca077c1e7026211bc01280110046007432d916501de10cc8af41e7856e008c00e8025089a0044266846b0c6222cc0f344a18a5a208c8a3449b96b21f12248c31d0f8912162668dae88ff036428584c507cd106e1888653139614cc2fb853487630ec48b2841b094911f60d2872486af11e4054851506ad111618588c684f309e4357825887df0bf44b4437985ea0de21cac52307290f3e8748a248137096404d43c3889a2b4a1c9c56f0b3a129c2e941f585fa2c320f9c1f303ea29ea0f9c1f703e50e46175902086270c4c8be43898d4e41a41a28d9f067d0dee18582fe86f30dec33743718fc20d0a1afc35b1fc6317425887ee844f089c39741f383e6279a1adc80b096a31721abc50f122d0b2e11882ca86ab379c65083cf1bbd0b562b485d50d4e2d5c16a43279a4a34b41e78c80864740440688c808627008c00e838910e5047e040811f08fe2bb2188c0b5017617d4299417982f245ba08ac115022615cc24c861685b318f480142d1888a0dc2167c56f0fc50ace85e82b28447188411141a9835238a2160c5f107dd0aae1418e2a84ff371c2e4423789861f02111c61b06bd085631984a8841b0c0c42d40ad816202b20f6c29d1d3e311c3a88e4483bb2e5c56f41cd8b0e2e6c74f41c78bde469411d84c0837f178c119902b206e103484a90690d2105d62b48015071a1b9c6a2869120be386406383fc8283194c319814102e71e3c3d341298f722ef2060c4cd0181040628084410c6200943088113025204043128ae722c9040601281010c5a13ac0b984a1018a3b620b7c8251441059e284902a827b084c71181378d5e09fa01ec51d026e2ce45af8d950ff632cc89440359b42322401a803d18fd03360668ee9046d04de09e8137055504f648c851d027a205c2e1413d92321fec28e84ff02ce0a0c2aa8a350279059e27f851d1b9a24642aa84d90b8104f626d85c0826f073c8944133a076015a08dc3ff101d037e21982ce817f007c0078866814737d430440919f4a369a045c29d0f89012e0e68a10802f05240ac8808800718c475889190ad2)) (q (ReplayFast.packedGroup 6 0xeda144d021217a08040ff844f04771e1c08f8f49055623ec2e884fc846704fc6c480c8823f1e0c17786311dee047c8118783053a42f417a88e1038a15a4427823b019107d60df8a1d129a191c50241eb8616234a0dfc1f514f9010e33a9163008506b60d381ac81571b7405540af90221012031c0030ad208cc1448063015e1624362905f1d76304a057c5690bc6018c4488b590512451405782330c620e341c3916d113a3bb401181eb04d241ec0df8af7073a1a0c30b41bf86720cd4339846d02b9018e1448063070e22dc54440638512451405782330ad2162403186c51d7606fc1fe4289a28a08cc2b482890b12077c776889c851316e48a285bb0b5a18c46f1909515720d3488f4225860626e44d889b30ea626ba10dc4df02910726370821a804f07242d8802701ee1db438f828905fa1f1c3f78c8306ce0892144c1c90b62009c07b876d0e3e1dd417e830b0fa61fbc6418c5d0f56065c471880b15c62ffc58342258fde320c7708c5c839336ac01382fd0dde0724282850110160c2c62e8215874e231a0e4c567026607fc0f8802701ee1db437d86f50ace18c432c8d310c5a18ac15687d708e902fe1778360804f16c42d68819042a009c1828a33145a12dc1448944804f009c2d68819042a26ac4d989ad096e02fa013c6ef004e07242b381330dce089210ac02716c607260e48567004e04cc32c80f70eea1d044058a49052e202c52480f70eea1d042a38567004e1b9c40581c90a1a2a342808443042a0fec27a429790ba2a342a341c981ee1dcc34e87c50d762ff42ed8601103102fe841892c804f009c05f85b11016197c40a80f70eea1d040e481b30a92143486887c48393009c0fe87c5063a0d020c6c54b1015009e05f85b10cbe205426f8e7705de063431881c90046009c41e8ef708a507262d880f70eea02fc40581c90fda1fa43ff8ae30fc907260c685b1017e197c40a85670cb20d84405863101ee1dd43a081750392207454641c98a8e202a0c6c5ad103202fc0c68659101629ac21480f6831b02fc4058a6b01ee1db438f81c9031a16b440c418d8eea1d047008a6714ae06341b385b111b502fe0cb80bf01ee1dac5b3876d0e6a1c7c48c81c905f6295c14b8a5885f703dc3b6871f017e065c48c81c90ed62d9c39a82fb14ce29dc2d88a430ee2236a17dc29714d240cc2d88a46852f145c7d389ef1d4d07265418a7514ca40cc6ae40bf832e000c40c80f70ee61a74248907d0bb6180c14280570f8a0d0c05f81c88087010c331863b06522a0c19480430cc618ec58940f7852e010e02180f70e1a007419489d081ef010c00e8cf905f603dc021801d0cce0ca425f8afb08610bee07b8043003a198c31c832913f103de07b86670956050207bc043003a0d82021c66701ee010c17d40f78766119407b43b38086198c31c8a3a841312fc8834175840220e402b40f78812010e09782ef008605d433384ab0cc618e431a83290cbe05045a38b71076a42dc2d886b522ca112422587910cd634a410f8ed100e6058c07b83b282eb0a5c1df81750cce1e6410443bf877e1026194883a877f05d433387c50f920d7a0bac6670f8a05d41df835b0ccd0efe1df801d0cce198c31c8329081212fc21885b513f110c60e389d88813071c4f943bf8cce198c31c83290cbe2d1c2da8b70841312ac00181cf05de2b148b8880f000a01145ba81e10411038e2b385890ca218c47fb80e3077e17bc34486870d760cd4204846d08ce118c282815d0e164672204c12b1dba1ebc0ae40e38672038c54b8689215a3e621dfc5670b1210345de412b8c6204aa1dbc0f721f90ebe30f86730c4a2ef42f791990d9a389c5c9840d21dd0e663ee879e87131f747d442518fba0942000c7dd00010e0e3ee86d481571f7405543638fba1b021aec4370d0a1ba21a8ce630b0e382a18dcdbd1b760f2c64a43138b8e000c2e442798d4609e2188c5c3059e1712186cb6b18010c264be8369100d0be626b8378835b20cc84a4093834e465c04981ac85e70bcc17e844485e71efc44d42e38ad20e646ee83b720d90b4e33b83fc85a3174420b42459a2609141238dfc854f052c6654007800e01c212ac5c3107e17220eec2fd160904de18588ca8097186431a804b03ba206409b816c83bb012c168416d81061a3209bc5db17721be2041d03709d219ca025c04b204636aa025c04b0f460cec0e581c5033d012e3d1862306820cfc07182550142012c14c889d05a61a3427e85eb0105012e05082550ca2195409b8e2306820cfc815803d050a06cc32486550ca218d428082a700962b1c18d404b83ba2b540258acf20c612b40b642a7850a1944153821306f6194432a9061079d0a9e280803d0c9225b423886931009028612a86510caa04dc7118341067e038c3248619054e19cc28180a10f060b42050c0a1040a006c11588e7042632d468442d38a5e2112153c6550c92221c07988b5141509561a081cf054e1e0c328864905a60d0419f86190ce6170c286868d0ca21e8c0e289bd08621b243c1864905c607fc12a86230b92161c17942a785a60cfc286868d04ee0d0407187a3054e17ac3ed42d38ca2195409b8341067e192417c82d30eae194432a8649026e388c169834103660cfc17c8309061a084c44242d38caa19441a081b3067e04dc17c830905a6202a186c6490ca2) (ReplayFast.packedGroup 6 0xf941ee856901be05cc43288cc809302c46d580b70476038c02481cd0c6215a437780df02e63e9467d88cd068a08e4226815b10160a4425140e381c6012401e86670ee61dd434e874105fa05bc185821502de01240e680b11b56000c2128b0e81c702c46d5880b000620640e6804904763fc4214866480930d6c05886ef016e36ac32f8049083601d446b40df9b5602c42b48175000618c401e88fd0d2223a449c842f075e22f205bc1cd047602c46d580b70272038c0ff820102ce12ac1af87a305360c8418f89bd0a6a037c07d4167816236ac001881902720a1434940e3816236ac09c81cd007a015c07180b7064242b44de80df0cbe000c41683e709560bcc0b386670eda1c7c0c38103047e202a0c3c0b11b56000c05b81cd047604e419090ad137a037c01e80e30cbe20b41f384ab0cce1dac37e873b066a061c1798339061e209c08c824d0a1a09540fa843f090d095616c86f0849b02c432f8dab000604e40e680e3105a02dc19090ad137a037c1f384ab0cce1dcc34e82850bf21a1a0c3c0b7039a04e46d58321016242b44de80df01c6197c001882d099a0f9a071c0b100ae36ac815800306fa038c47e4139816236ac815813900ae097c2098690827336ac05890bf016e0c840e6902b007a04e42b4824d0a1621340c3424d816215a411d8dab027242fc0e68631007a059c0af82d31f76094c64d423f99fa1fba0afc5f50fe20f6c6fd4139839a02dc6d590bf016215a418f81cb177204e434340b7839a36ac01e868b016e0d0c0d98c03009214340a0880b09761fba0a0c801101502de0a080b7016236ac00184ab0cce1dcc34e81cd050a17e434441419b560a6c14a81cd0d121a2c0a080b10476000c8cb85350792008404080870fb242b42d882eb0b0e105c27640b79b560734344868b028208ec058902b0c6200f46018539016e06bc0af823f15d611b41268057082604ac2e7825c849b18c42c29101119908fe0e6803d180602c46d5868b028214e40d7815f016e15b46d5829b039a08ec05880030c6200f42b4842f11fa05d4880826d005219dc7dd41cd8ca60d7c0e642278956197c0a78473044d07360588dab0ca2073414d80030c4208fc136865f04aa1724126865304d20cd433387730dd61a7414483e722f23eea148c6670eea1d0438142898c42194411f826d050a07c4033823512da0a2433f85d485130a1434685db0c0509a673b824d816236ac00186510c42095401e82f3047e073479d865304d2093420b4269816236ac001865f0ca2172426a803d1a1509560588dab000618843288587047d073601e86530c420bcc0e685d3049b0fa440586c318b908fe32f825500ad08ee05886ef17fd08e64649102843b1b140b241cd8d0207340584187883638f4272838a82833ee434540b1830e04540a08187022a02c45648b59063a00f41d682ef0fee0c32058c0b102290506266814083333ae41ca4195937a0a6c0ca4187830e04520cac5291395061e372865f17fa172a025c6890d2e244201ec03d1b561fdc02540b1901e428c5ff404b822a00f645b803d0cbe02c40c384df0b7636ac05881870f4606540ac819900960d0c3458bc30a6226f20ccc0b10f4600f48158195028e054c25581990cce015c40587750e821dcc34e8569040207fc10e84251031087634085d30d4213bc5bc4195830e087418f832104721a042c689bd032a244211ccbc3149a26f40ca421d8096260a0c3c0b10c620874266845719d60c8411c81870a0613dc2b38c98830f061c02b42398ca635342508a150b4a2ab20c3c6530c6219dc2e685d10bde2ab42eb88c9228d02c631880b1043a115c2a2852d1046177c02b85cd11922ab2058c65f0162061c02b88e9179e17220c3c0b10cbe061c11c8c910b92194443e40b18162018a11cc6ef0cbe285c01385c883df08e41b681ef05fa05bc46188c5117e0d9c3de41ef9126225c44c83670b21061e01e88b704720cc42dd8667030e1dcc3ba869d0e8207bc126880a83df199c3ba87410ee61a7417e88cf007a0cc440187a50731061e2dd803d116e161c77582390ad2199c3b687730eea1c6c34e8741101620640f786010a96176c0c385990ba507be180830b143107365dc8342833318c477b4023847e008c43140a986ae02a436b890e80bf0c2c02f411f90161bfc529403981ee2b9200bc7c50007005c14e8609000642f41778b64802f0a742f2860880074084318867300061e1c2dc81cd1e222382001c5bb0476047c2e880b1217a000c318856d002e056c0a787511d3e105c1008673088e142a00bc5bb0b7208ec306829d0f0e047c2d685d104fa424400180b1066217fc3188241002e41b417581ef0ad6340419b858904a60cbc173818b092a32b41aa8cb721da098414886f30dee1ac436e832703762cbc0bd80391b85005e14e83310bfe090421681491576005c02d814721da098481189811a02183c0cc8cd708460d8a11dc787023e09f43c18d9f0e8908ce3a88e9e83df42f481188e11ba607140ac8232823f1e1c14e8c4704b6047c6b88f11111d047e14e825b0c6219cc2088fba816316ec318811f05563bdc3c390bd0476311c0f7869b040207fc2c180b1089e3eec19783fb14b908ee810823b053a42f42f28b6484770bbc08f83372042354c00182f505123a7c11d87510c4e1124228858904d2)))) (q (q (ReplayFast.packedGroup 6 0x2dc3a88bc8816f09040448bb5012b2f24047c0790c6218bc2e3801f0ce218cc611808f1d9e168c1d18415186a31941168482811f037403c8c8318d20f2c0478c648113090404a808900f218bc3198631016e0e3c40788e70da2307205bc0790c6218bc2e586070b8e007c338861b0c3230248924095987a091c6114079812a01e41778c56812b04e405b8095045216d440c8285003e018c56b9070816f02dc03c8631062200346d540b798ae01e43388b1d00f20bbc00f86310c5e18cc05c83d918e21cbc05b82fd01e62c1205cc079066a037c00f861b0c3216ac2ed80b901d603ec1e383e7029a051c6078bb5186a31845f18bf30586193a07dc62f0c66393c63840eb8b6a007c14286310c5e18cc25580d316ba02dc22a83e681733fdc1f28c71003e18bc319861d0e5e089c0ee40b788ee2db204ac07901be007c33886310c36186431786330186031c14c827504e609dc18886ed0d123d4c638853f0e5e248c40140838ce23e3203cc0df0ce23e3403c8273078e19c4318863301720aa40758c23024a025404180b681d70d841398bcd0912007c069801f048207c43178c790ce218bc319811b101e10747278bcb05762eda05cc00d06c101e603c8063016d01e607d83c70c6218bc090800d0912170c5e6858b00f203ac5da862f18ae30d461e8bc905ee076c1338c55057e072203ccc2301f6048400682a9187e2f34244810701be0f1c00f832b00f202e2090c0fb020e037c1e3801f0c62081409482a31ede038461f807981960afc30c861f0c5e18cc19582e51bda0bb4093813b03a205c40428079119503ee30d911a81bf037c3e240f58c32187c78f40df8676315a069c6310c5e18cc3978471030207dc23b8b86816f18bc63c40618c6218bc0328c50803f0184097801e810b304461b8c63184a034c13580b6803f021403080fb003e186430f82e9066a46b2042c061025e007c2d1806101f618745e880df01ea02141778bac810b19c4318862f1fee0f94042875111ce10742b240f5803e168c03080fb0c3a0bbc2428c191f4a2eb206fc61f01f6018407f801f0b4618c4317861d00ce037c177848502ba30640428f6a81bf187c07d806101fe037c07a40ff86760ce482040f580c203ec1778c0a81bf018407d80df05de2fb206fc0d30062007c2d181bd0a1a018407d859f0d760afc23c86310c3e18bc0c781211daa1aac03683c7010a239c48588692039033e318862f040a0842030c63100c2081406f80cf01f6007c31786330c3a04f407a88e70aca03cc44681111ba22b2428680ff097621d207ac0f5183104f6318862f099a172a030c061027318bc402412d8ce21ed2030c0fb0c6218bc042801f0c3a04b407d8139003601844de82c1003d04e607980df019e007c14286310c3618bc78791a90bb62dfc09c8a0b062e288a09cc0f30c620bf47ce8b1681bf03ec03080df003e0a5414d813d027203cc3188b4a827b186415041398c5e2aa207ac4790c6218bc30e85cb11fe133409d890481bf03ec06786310c5e081406f88e718320cd419d89fb0c62081431788e7180a03ec030861919d61d9406e8bc101ea35ec0bd8bfa81bf18c403180f31e39033e318862f001a081461180df11cd019603280f3019d03ee07d862f007502e631782f718a204a400688790172041c30d911b04162f3439c8ae10d2a08b47114129820e18bc17b8631040a306447387c303f2018c872890b062a3142083cced10fd03ee30f80fb04ea09cc6aa40fb81f600347798c0f0c6208146118ef305ae18c40dc40fb803e187408883b50909007e318862f003e170a075c631064902de0eb822d042e3f9a00fc631001a081400f862f016e003406fc0f30c62067200fc01f001a18c430f862f16ea355410282ef1e36018c05bc8e71845007e006801f016e1334068c6310c5e171a00fc2730c32187407580e10026007c03b8229054604bc78382c7020102de139800d045202fc30f91711fb640e202cc3c70221004602b8583010e18c40318c83094e3b3c1ac80590b4216742d18e5b1166078c8ac9069002225c40148f71220203f471b80a10cce1dd43a0880b067e359c84b88aa8023004459b82b88163162c09e40ad81a2092c14640a1897a0822041c80b060e206c30588d480c700f43e240498092072c29d85fb0251010668982450082345a024c08300c601242e18cf304e205fc0508cf316b2417408340a181422372041c06300920cec84a85c280c7012403185e30621018e02486bb1dea417484a8310809318c4024864917721aec81b8dcd1fea020c16940498092172400180628093072c01e80491bb6068c4024049839e012481b86ef2056431446f87b90d0e1a34311891107f21fc4285838102f901260e7863100921634642816c8093456431886731c362224285403d816e02c46d5902b0092141c0ff8197007a02b406f87d104dd038e05581c081bf02c402487c9004d02b605680490cbe0c4a05bc1cf009102b602481cf015a02dc7fd8048816f02c437785691b5640ac02485070a4e14a42a789bd19360d0c12986850ba902b605886ef009236ac81581970756073c7fd85270a5215344de8cc101621bbc0248dab0c8615a40cb8631007a057c0ca82d304b640dc13e80b70d160d0c056847c816f241c342855a809302c46d58631047602dc07180490f46) (q (ReplayFast.packedGroup 6 0x3400086090bb62ed402c805500320f1c004850d0bfe008c6248c31183e0984018828f04820092011c00d0056000484a8009035601e4304870904fa10dc5da84e707be19c430d861d005a1fd4026855d03422134011402d80b2015400083c700120224016834b00dd00b60168031178101be210806f0f121a9423c871721c613841f6408980b2015400083c7005617fc0068c4b186630845e382610062092c147404d801a00ac0009095001206ac03c86090e120f7c1e386710c6218cc026809d072e15741a38987131211e42708c6f08421c1c8ad40858c6e3dc420c840e80f300240d5807900b201540068259126101e633886310c3a1aa44bd8f0880db133400040658c6218bc032405980020024286802b001a18242da8f870bb6424412c8c23004b18c431788e700c601b200cc0191769008617b8c50803300041ec8c71003211e400083d70c6218cc00580210066007c5ef86a90b79008600c84790016003427386310c66016435286c700421aa42de8be280430094010802b001a18242ed80090a1a18c431785e30ba20964473806d8ede242a010c025003211e4005802100122f4c5f4811d17f606ac27980f080b300041e3806c804b00041eb8025000200ac2da861b21221762012c00100560f1c2ff8631004a0814120805900663192038c001078e00ac2ff805980f231b461a40198002003401583d70c1218c402c80190c6e009600f8001078e00ac2ff8079186a308c1248c6c804300242198001078e00ac00686310c5e18cc0d7849d0c120f6402c80190c6e00840128055026a0afc038835d08e203d40424071810632cc07a40018056320c0008bb500e200046418bb5079a31a2038c00d0c1207648e24001976a0004004802b001a18240468c708003320c0008b690c6218cc1c78c648003320c5c28c690c6218cc33883f3001200ac0068c7100021544304807103f631bc1a38421011e0224611408f8c6218da044c00d189a0ffc28986a50e2e0faa038cc0f001a313400486310c660d4c0738da91d722f240728be318461f840c18b3318c10006319863118e20ffc004800d0c5e137c2498c4d17e60004637835301ce3ae45e482cb184500060068c4d0056182423c86310c6621cc1f4842101a2167c0388c3503160002038c009086e00ac338861d0bd225ec29e4053801a30b41178c44801300245f98053028e315a029c05318e1002608c802b001a182431886190c5e18740048d3d037a16742e3400980a600ac006860900123e1c03880890c5e2a02044c631161604642ed8063011219ec7b040898c32187c18782ed01e501c6006802b0c1218c4004863700b231cc2408c6880b310d47d8400980a600ac00686090bb618c43178059001201542cf90910032096403888e700c6242c0918481189208c45d94071984e120460f40098c5e18cc04480710012263c11585610c82261431780890456003431885c70c1219c40478c77184e0f7c47384150ba20962047c6450c6618bc4c7843b12b2003430485db09021d3c158896e8013003430485db011201c4319806309e219843b9874b001226344c88561024612042c74009801a18c404486090c5e171c4078009001a018c27886610eda1c7c30485db0ce218bc0e3893f1dbe09641b285d10829002626c800880e318c40384089801a1784304407192d6254a02cc02b001a18242f0805907de253202cc00d00aa424412c8c230c6207ca029c4ab0c3218740298119094618cc33885550c5e04dc39740538ce212ac2aa802b001a1824318862f0c662fcc639805317c6002c23c847b102a31a42da8435078a2d0c31b8c2280a704ec62b403f8962002a015c03f001a18c431789dd0b1600ac0298059175630e461484e700e233d202cc62f00a600ac4ee858b007e00343188059040a2e2c0ea8bb509ce30d410c80719e521a94047807080a700fc029807880570034626802b007e014e5da822f186900ae0448f7103be4024029804f005618c41028241007e003403c8323176a19c420e86310c6630d45e48c6504c2120c1e3806f019a1ab434c82c4811300346268059976a00fc61a89dd007e015461180310b16470c79486a500b2146a02ac05501122e9c1178c14811308c40e14055801a2eac60b822d185100fe318862f0b862ed42d1805900aa01e401f8088811f0f1c2e5403f8b3e18c41b08331040a162c63a8c69184609941188031007e1a9435687050d320e940568c6f01ce2f22044c5a30b16167c0448c6880ab2ed4634859f00f2162c318862f0b960f1c02a8089801a139c63a864b18c90156006805504be039c6118c6f0062346401f4079801a313202ac053024900fe1189152803f02dc5d8803f174d003600680790c6218bc30385ca801b01e4318862f0b8e015403c86310c36186431785cb001a02242d58bb50c62081403c801f0c5e038403b812d002a0ef461191150aca239a044c0790c6218bc2e5800d04e60224070812d03d20a8c2b282ef019d02265da8055803e01e402a80890ce218c431786330b960034102808f1812308c473801b044a1f0a02acc6900f2320c00f86710c6218bc31983cd079631c463285cb09be0e3c006854307fe0814047809518461064473835318ae018c6d4815912162f8c607877f00a902263188241040a022205bc03300623072044c08900f2) (ReplayFast.packedGroup 6 0x34842a3848e807739dc0a881450062055c2a180051f4a018c6b38f9101960d141968e5b1c8637646c78de1066622ea019ce770062045464180330b0e2022019c03103e2003c01d80330eda1bec3b586fd009a0c2c0278cb91036040c85d81cf02ba0c3c08c82d8809f003c457404d8736197c007802500c600ec01987750e821dcc3a5876d0df600c40f88115220e137c24b848b009a184c15682af11662b3456887ad1595013615e810307520572023c393094e0b8c81b403b8f8a00c40f886670eda00ec08a80310b06003c02386670eea1d0432f84df1016152c000810303660574464848c808f0cc41858063006207c42a181cf09962b5c17e8c97020605743ac8dd9022a00c42c381f100c62b5c64b8c83014a1b643698f65006e0c6a01fc3670e5a40cc01f90890e2900fe1b384028077117464b400f8062003c0228fa519f601dc01f803b0f8900fe32f82f7007a0e7a01dccfb2141003e0078031022a23641ba8daa801f00c408a8587001d00b60008672801f3f8c3e28115190600f40078ad70cc61dd43a0902b0a0200ec0a48469005900ee32f802504fd003e00780250cbe320c26480f90291003e012800f0062045432f8c830076110424f84c9022600fc00090ab040617240f0834e807f414c0a484a7119a02048c58e77080212fc417403b8cbe00f4018803f007500b629b814907ee335c255802d015100fe0008c830886414c17080af03c6054c0f0865d0b2e202201dc1150076320a007c031022a320c009800f002a0e3475d804f070a0a1c3e2803d007714dc01d803719ad00ee02f80a8806f341c6ce403380c60ca43c086628063045464180310ad204cc348836500ae1fbc84f8197097a199c405876d0ee61dd438f87130d3a1d045df86010c0a0f44230802d0a8e064c06b81bb22ee099402e80aa8063009440c402d830a0632015c50305e500966d580170229008e3a888088043064c1c4401f8bc61a1a00cc0011ded003614087f880170004758400986d6320a003c8df00a1000600c800b001212ac0038001001a19c4318861b0c3218bc30e8c5702aa053c304855d07ba170c25285ab01a6001403e4019906a0002005c007001a002a004c00918e1002e3048110800f000462b815b18e2315c000815b029e050c005801f07ba2c8430e86191a7a05543388557000e18bc4918b2b1701002e0008c57001618c410280452012053c006814b028603648518155000a007c30c861f0fc20bb4011400b98ae00040ad801f00020f7400c8c710016040c62b80010ce205540a181d300f9006662b80210002056c00c4021803e315c00086190c3a12ac1ee81550286053c04184a501a62f4a00fc001001a00846c0801e80433eb4000401f80021d440008c57029e050c0ad801f1906001c3178633004200940158c05178230940c18b55001500ae00386310c5e239a012c00d17a62f641258ce48043320c00086310c3218bc319861d13ea278c477836b17ca2f7c25780470d6e12944f5401f98ae0554000400798ae00040aa861b1062001c00f81030042008c62b82ef000201d40ad85db0a1a1dbc31980630fc20dcc012803f169900960068c63189e0ccc6084023800201d462b814302b600343178ce3021e0dc2010c01f1906008462b8001001a18c4317815b189e171c3a88fad0b16167c5e58c25006e30da010c4b70015007e62b80010ce218cc00f8c8302b6053c5f2855d0141007e62b80010286002462b802317ca001c286863300c6176c00086710c3218743b783dd0aba12945b040098012315a00cc14f17c9001e62b800102b6315c0118019000e007c0108c710c66116449191068043008c5f289231015007e319801f1246441c010803f17bd008e0a7800080430f8c000401f80020f8c6334019800e18cc62b8c83014231c4004c15b0001001e62b80010ce2056c2ab4001805600343048009000e06c43428283065e187400f8019090a0002003c023003e016430f862f000e35540104007801a008c6228059185a09845d780d500a600041e3802b0bfe0cc400382928047007c015800d00463ff42f680250686007c004800d021e38b2012c01f00b2187c3178d550075008e00f80590c3e355400f8019001a186430e806506860cfc0ac813f0949007e00f800900560034338861d0c12009427d8022804b0024015800d0c1210dc0438025005a17b43428531019200c402c862f01ea072c01d4031801a0004015802d0c1200243428087086e009429885ed0192016400c85ff0c32187c31780e50686039c1f38ded15c20bdc6298c4318a2388c6058033066601aa016c087005600343048001001200b41ae8c3f0fc100b6016800900560034304843700b2186430f862f21fe0b241a181af05da0bdc030402d800230fc00480250a3e00ac0068609010e227a012c009005600343048023886e000433880230a6e3e8c7c640238056003484a401f801200ac00681ab003e13cc01190950145008e004801f09e6186400c861d00da05dc252401f976a00ac000807900460164012801f001a01c400481ab0c121c2400c83e7005a11e461f9095130d00b601580010c62016402a85b50c5e01b40df8997129a38e44ca402580f2008c00481ab1ee2006400080090056003430483e7086e1c240729095099a1e32011c0790ce218c431980850056))) (q (q (ReplayFast.packedGroup 6 0x6cc002858710123ccc2ce8e43054a4562019c0010b62320c0078063014200c42c380331dd60bcc4058c5b033500ce0188dab040207fc120833100021a3c2d88c83001e018c05086670eea1d043b987130b5a00342b780330736341c2d0859d008e01d409591590d423dc4127880b01fa0f4c2a3854b00d206cc0c980ed013e343c1178d1c806700042d8865f001a00c40078dab040207fc2c38c8300c6028433387750e8215bc019865700ea04ac3158035011220241fb80bd0a1a2b0c08f82fd160d00d667d8fa51f223c4415c833d02b601f2019c5871906003c03180a10cbe137c10d80910ea233ec7c88f1103de0cf40a780a71add0086274802c800300c42b780212236000482f8036800315bc0cb802d049e13fc8ac8fbb02ca166c0004021806215bc00685b11906003c34780330b0e073c198854300c600840cb8345005a13fc1a18e4b007617c42f9859b025600d47dd8c2b19fe01fc06581a901120dbc2168abb028e153402d8261045e335c5fc8ccd01c500d61208c831ee23c441978f91031600d201dc241190640dc8ac90c51ee2366c788832f07fa3e440c58117006b0fdc1b7842d157600d4107822f19010086018800d0b62003c01990191e162e8c01b8f710d8a01140cb803103be161c0e783311906150c031803b206e008482f8eed0186031c2ac83fd0a323edc1fb836f085a2aec57481350efa260407487688043150c27f83431c960ff48b58d01083e0dbc2168abb01da335c02d877d04c2008201dc1cf0ade16742cd8343061e3ab44e8403780623c2c7dd8581032e01c41fe40338b6200cc0078c83097a206a019c65f05ee39dc018868f0b5a16c4641865f05ee161c00786670ee61bac3b6871f0e3600cc40c806303e2162c265803715ae20240338751007608d4761803f051628ba018c5b100610106031819a807b160c32f85c921563c2c02780268037002c3f3401989763bfc3ba87410eda1cd438f87a880171f1401e80f301ee1db439a80190016110c17984410c4e10e47f1880b08be1eec032400b81e61f146d5800b0032006c02080f70eda1d1c0f8857f06ca0da464184d100c200742bc80431016140417983a718b901866ad8236808703bc00d404180161f5400587a0803303cc3f7800b003203dc3b680410faa2862020c7470c161c040b781f10a0e00b200cc7ef01ee1db43a3800b00321c040f8880e8033002c17e83011129002e00c865f0af2172c6d580f3008203dc3b681f1226e0d940058253049e0b44304400b81e6002c02080f70eda07c43a386e320d60dea020c7c5003236ac2bc865f00823a7c01684110ec501063cd801980c603cc6d5801901020264021806107ea010422783f1202e40d403b8fff0ece1f14177822280c301e43e240439b56006404b808101e6022c3e280610c110066039801901e603dc3b6800b00da010c7614079959201b2039cac9003201b61798fe5001603cc07b80630eda1d1c0db87bb0fd6200c36d855f11710186617889e80870d9410691368017002c3e24041847a1b3a005c0f30016202c01e80f70ee61a7402088190af6010c06d856f00c244d469a406185e622e47f287ee808303cc6d5800b10160acc7f282f30082018418782da8083202c01e80f70eda1cd438f857914ea01942be8cfd1906040c1778041018101964538a2b229e2a0a030c0f70ed62d9c5bf8f0110a6176c04a4041814a026c03c8115025e06cc3e28061008201940368dff0cd645a447f850d0146320a036c1c5013601e408a8e77043e0b74097865b0142024c64180bb07760ec403983e702c60dfc036406580c204bc80e8f0701562cda030c31904410106266815709561f140e281cb014a026c03c8063022a04bc0d980ad008214340a04041990606cc02080651bfe169c03080a300a60bcc19c8c8301520664404404186720b7441583bb02021fd442490a30082328c12b40ad899a320c255809b00f204540d9901d166e02b428682de815b03dc3b68801220e43243db40ab87c210aa052c1fd0229026e3e280a5022a04bc17781cb0156004c15a8b7501fe42447ca809b04bd02ae08a82ef014a04bc32f80ab015a337440640ad85de203c04c899304be0ce459b40ab822a0bbc05582b7163d02ae0e281150156018c097865b0cbe00a42258207101e22c466e908c8157430c052c07900c6045442f80a50a1a1e5c17980a981ee1db438f81c719f2144444589c113ca042c67e40a580f2045407b87750e8206cc0e380a9197e02946b640a990f62204052c4bb0a91028e050814080f3018c08a812f0cb6132400e8cf108820694846881100f22f5c166880e813b1ddc511409584860bca049c0630956028464190b7076a36e2047d0c3035902361b38c8280f3140403c408982920f9c641408781922104863408589b6079a000c0010ced020e000809280ff0004438407d80020f0a03cc001108501de000882080eb000445e407180020d22037c0011c4d01b60008c0c80cb000486e4061800201fa02fc00115d50166000918880ab000439b40538002435a027c00110a9013600086270f2900ee4a58a31051608d2019c031006633ec00780330076199c3ba87410ee61c4c018865f000b019c64183d31cee05140a88d67020600147118fa502c2137c23c8dd91c86363c06b826101d2063c1c18751084e) (ReplayFast.packedGroup 6 0x22a4167800b0b5e0dec05881b68017002c01380090f3a003600687ee801700d4000400980020b3c000826310160bd4004802906f212ac00c85b90b5e002c0078015011a298452f801110b239ac3348a64802b0004005800f0032098c2dc880b05ea16bc013802906f212ac5378a71002e2164735866914e9003e0048029004e299c0468a568017000417a8019001600242dc800f00520de42558351003a295c53f80150e36102c0c48898802b1c443ad80150462181200ec00105ea00642d782630b72202c0148e6321ce39ac00b805d001e0de425583311dbe0044391871f15421a7439e854b030a0e6200bc029004e32ba005c0010016009c4a58029129a0de425585af002e255200cc00105ea00240138018801f000417a8009004e003c00cc38f1cc60024013830900f5003e00082f50b5e359c000837902a20bd40048029004e045c6638024801700240138e3480130004167800b0012008c3e7400b800200a41bc84ab0016007400f8021032e3eac405802b001e2a0c31f81be801f00041bc84ab0032003c450816b14490086000801f003a00240148379095629ec54c8a9f10b200d200fc001003a36ac0048029003e29ec54d8a9f04c6000440582f50061007e000801d001600a41bc84ab0b72065c53f88a315422a9c7d5880b0c8a1454015801f0e521cac38f87350e7e05e4831401d800200a4042880b1b5600740058021114206fc512816b001d0086000802906f2021417a880b003a12ac00c87ed05e209e450288a512990066287864500221c9c8a5400b800200240148027112e299c53681971f56202c01591c9001d00260008fab0002098c40582f5005a00cc004800b000e00a401588f7003200847334019800200cc1bc84ab005a00240158f5b0e3a1ccc39187310016001c014826311ee202c17a85b30af2009c2c9840d08263a7c3598f5f02d20062019c001001600cc01ac263101500ce0008027000e29d40148a6705ea35b4018c00106f212ac3a2878303660c3c833402d859e0002005c001059e000417a82631016002c00680270fdd0036000837909560024825873d108d002e00082631016009c0148379095629fc538843b0012116c38e8b67005a3eac005802b154e1b2c00681b4805b15e418840298e860002013c2f9000100961e08dca804716bc00040218a1e1444541401f80222782006c3e90e42003200bcedf22aa004400b401d805600b2009c0131ac5003e0078a36803300647394013990e004c6b2401b84c6000200cce7909c636fa00bc3d1190500561ea8c8280270f2c64140118742320a007c4b3190500361fa82f2801701bc21740078936001c00085bf0c92002c2678083002216e40478360800f004400780010c92001c006401180020de426b80010c920de408685b9002216fc3368c83002602d40628ff5034e3f7485a8433033e417400a8023082d00564ce805f1b5221cc6f540138002192408683790cda012c3038b648023003c003850b0059003e00086490bc6007c00780210ba5003e0008649003e14c446e8cf317ee189c007808700b202cc14f827b00922572007c0010c923644016400d9b5a353c00f400b8b660002003c0850001000e001800b04650006402800d003636ac00b8dab0002006c0088063001e203c00382d5049e066c3e9837b10322f841878f7a802336ac00881311032018c00382fd02de1eec003800100720bf43b58b670616000468f904d11890046007800700021a3c03187ef00721dcc34e82fd02de0c2c25d87a51182233c3d885dc801f006c2b48007000200342dd8fe506fa018c77582f3001e00e417e816f03d622e42888b010f0a2c0a007c1970035003600d8dab0002197c00b85c880171d447d282a6800f002c3f380071b5600043e280031032010407b87730d3a3e2c06d400780820004003880f0d4636ac347865f001a003c1e78a251c4636cc17b877300061a747c58818801f000434790610eee20da006c0010d1e002c54c809d1415001e000868f0016018c003800d1532282c04e8a9e801b018c0008569004a13e2003c115032e0bcc08a85691fca018c000880b000e22844538897117236ca003c80b000236ac179811519223f9403183ff17321a3c32f800714262a943fe8a75042636cc21e84bb1c461db417b871f000633f422d85c9020a042458383c704a22e72003c2f3003200043478a0314361ddc53740059212042c5ad4001803615bc3778001004e2d4c2d88005000e015c006874900aa014c7e088cd02ca392c362804509960222006c001004e0014377856f0c56003424c83b9099636ba006c1751b55001e0cb80058b5a000401385b10cb2001c02b80050402003475d844900c6101c007859d22b2016405f8010801f112432f8021218100360038057000a080400a8013000219642b78e4b02ca36c43ae4005800e015c00085b10b5a15bc0068005007a0872006c0570dde009c2d88c8301ee1dd43a08b530cbe00740ff88cd1016028402683b90e064302003c001004e2d4c2b7800d02ea001c2ce81e516a61bbc014837700a22e22003c007206d0036000802700c60b0432c800d03221c3c5ba8b37025e18ac6948059105616748ac400d817e0002002cf0b0c2900062d6868f0cbe003401885b11906003c00080a10cce1dcc3ba87130e8200cc17b880b0a96)) (q (ReplayFast.packedGroup 3 0x4002800700120de425582fd119e2164469400580160bfc004400380020034167800b0622000c00888830011000e000800b0622009c1678007040a1aa42c98637000616f41c88013000a003c0188856801b0004167800b0012009c19881f7062200342ff8015040a1aa42c98003053a16f46b18cbd0ebe3904017806b1c45005600481f71c1500361b2800d1c15004600581ec801b00040058311059e081431b80030722372a005c00b000216bc00687e6801f006c00480270f9a441a006c001004e006c2db800d101500160008009004e1d0c002400b800216cc40c400780120c2c00388190002002417e87ab05e2) (ReplayFast.packedGroup 0 0x1f1400082f5001206dc00080030b720024185800104c6202c000874318ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26161 : (runProg 6 (evenMask 217) (s26161,get4 s26161 0) p26161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26161 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R Z5316 u90 90),Z909,Z909⟩,⟨Z1931,(R (R Z6274 u40 40) u104 104),Z1931,Z1931⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7517 u40 40) u104 104),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4930 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5388 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R (R Z6726 u40 40) u104 104),Z2207,Z2207⟩,⟨Z3255,Z7778,Z3255,Z3255⟩⟩,⟨⟨Z436,(R Z5019 u78 78),Z436,Z436⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5546 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2380 126),Z6937,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3613⟩,⟨⟨(R u30 Z658 30),(R Z5138 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1752,Z5800,Z1752,Z1752⟩,⟨(R u116 Z2589 116),(R (R Z7210 u40 40) u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R Z5333 u90 90) u93 93),Z961,Z961⟩,⟨(R u7 Z1990 7),Z6378,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z7588 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4947 u78 78) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1228,(R Z5409 u90 90),Z1228,Z1228⟩,⟨Z2237,(R (R Z6788 u40 40) u104 104),Z2237,Z2237⟩,⟨Z3339,(R (R Z7843 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z518 u12 12),(R Z5041 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1589,Z5588,Z1589,Z1589⟩,⟨Z2432,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2432,Z2432⟩,Z3710⟩,⟨⟨(R u71 Z736 71),(R Z5181 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,Z5958,Z1773,Z1773⟩,⟨(R u116 Z2647 116),Z7277,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5352 u90 90),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6490,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3030 57),(R Z7689 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4968 u78 78) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,Z5447,Z1355,Z1355⟩,⟨(R Z2267 u12 12),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3388⟩,⟨⟨(R u76 Z579 76),(R (R Z5073 u84 84) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5663,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2453,Z7061,Z2453,Z2453⟩,Z3762⟩,⟨⟨(R Z783 u12 12),(R Z5207 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1815,Z6046,Z1815,Z1815⟩,⟨(R u116 Z2713 116),(R Z7359 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4911 u78 78) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5370 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6582 u40 40) u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7741 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4991 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,Z5493,Z1384,Z1384⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,Z3498⟩,⟨⟨(R u76 Z595 76),(R Z5096 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1704 65),Z5760,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z7124,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩,⟨⟨(R u65 Z845 65),Z5272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1859,Z6142,Z1859,Z1859⟩,⟨(R u117 Z2852 117),(R (R Z7469 u40 40) u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4342,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R Z5320 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6306,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7525 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z247,(R Z4935 u78 78),Z247,Z247⟩,⟨Z1195,(R Z5394 u90 90),Z1195,Z1195⟩,⟨Z2216,(R (R Z6743 u40 40) u104 104),Z2216,Z2216⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7798 u40 40) u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z458,(R Z5023 u78 78),Z458,Z458⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5552 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2391 126),(R Z6949 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3645⟩,⟨⟨(R u30 Z669 30),(R Z5150 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1756,Z5810,Z1756,Z1756⟩,⟨(R Z2611 u118 118),Z7241,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4490,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R Z5338 u90 90) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z7596 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4952 u78 78) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),(R Z5417 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2241,(R Z6808 u28 28),Z2241,Z2241⟩,Z3353⟩,⟨⟨(R u76 Z523 76),(R Z5055 u78 78),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1602 u93 93),Z5606,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2437,Z7021,Z2437,Z2437⟩,Z3718⟩,⟨⟨(R u71 Z745 71),(R (R Z5194 u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,Z5978,Z1790,Z1790⟩,⟨Z2658,(R (R Z7286 u40 40) u104 104),Z2658,Z2658⟩,(R (R Z4067 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4650,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1087 30),(R Z5356 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2121 121),Z6506,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3045 121),Z7698,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4972 u78 78) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),Z5466,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2272 76),(R (R Z6851 u40 40) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3424⟩,⟨⟨(R u76 Z583 76),(R (R Z5077 u84 84) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1663 1),Z5673,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7069,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3778⟩,⟨⟨Z794,Z5220,Z794,Z794⟩,⟨Z1820,(R (R Z6082 u40 40) u104 104),Z1820,Z1820⟩,⟨(R u116 (R Z2717 u84 84) 116),Z7398,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z157,(R (R Z4915 u78 78) u84 84),Z157,Z157⟩,⟨(R u7 Z1143 7),(R Z5374 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,(R (R Z6634 u40 40) u104 104),Z2175,Z2175⟩,⟨(R u116 Z3105 116),(R Z7747 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4999 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5509 u93 93),Z1391,Z1391⟩,⟨Z2323,Z6906,Z2323,Z2323⟩,Z3505⟩,⟨⟨Z599,(R (R Z5106 u84 84) u93 93),Z599,Z599⟩,⟨Z1724,Z5772,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7147 u40 40) u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3854⟩,⟨⟨(R u65 Z853 65),Z5280,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨Z2856,(R (R Z7480 u40 40) u104 104),Z2856,Z2856⟩,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4416 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z5325 u90 90),Z922,Z922⟩,⟨Z1959,Z6334,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z7532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R (R Z4939 u78 78) u90 90),Z270,Z270⟩,⟨Z1206,(R Z5398 u90 90),Z1206,Z1206⟩,⟨Z2221,(R (R Z6759 u40 40) u104 104),Z2221,Z2221⟩,⟨Z3319,(R (R Z7811 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),(R Z5029 u78 78),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1554,(R Z5557 u93 93),Z1554,Z1554⟩,⟨Z2404,Z6967,Z2404,Z2404⟩,Z3653⟩,⟨⟨(R u7 Z713 7),(R Z5156 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1760,Z5821,Z1760,Z1760⟩,⟨(R Z2635 u52 52),(R Z7253 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z3919 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4553,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5342 u90 90),Z982,Z982⟩,⟨(R u71 Z2019 71),Z6422,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7615,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4957 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R Z5425 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R (R Z6824 u40 40) u104 104),Z2245,Z2245⟩,Z3373⟩,⟨⟨Z535,(R (R Z5059 u84 84) u93 93),Z535,Z535⟩,⟨Z1606,Z5616,Z1606,Z1606⟩,⟨Z2443,(R (R Z7030 u40 40) u104 104),Z2443,Z2443⟩,Z3729⟩,⟨⟨(R u71 Z751 71),(R Z5198 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1796,Z5998,Z1796,Z1796⟩,⟨(R u116 Z2695 116),Z7298,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4674,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5361 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z6534 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),(R (R Z7713 u40 40) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4977 u78 78) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,Z5472,Z1368,Z1368⟩,⟨Z2279,Z6866,Z2279,Z2279⟩,Z3430⟩,⟨⟨(R u76 Z587 76),(R (R Z5081 u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R (R Z7077 u40 40) u104 104),Z2487,Z2487⟩,Z3789⟩,⟨⟨Z804,(R Z5234 u93 93),Z804,Z804⟩,⟨(R (R Z1839 u40 40) u52 52),Z6110,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u117 Z2761 117),(R (R Z7418 u40 40) u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4922 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1158 71),(R Z5379 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2185,(R (R Z6674 u40 40) u104 104),Z2185,Z2185⟩,⟨(R u126 Z3205 126),(R Z7753 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5007 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R Z5519 u93 93),Z1427,Z1427⟩,⟨Z2334,(R Z6922 u28 28),Z2334,Z2334⟩,Z3545⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5114 u84 84) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1740,Z5782,Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R (R Z7164 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨Z864,Z5293,Z864,Z864⟩,⟨Z1902,Z6206,Z1902,Z1902⟩,⟨(R u117 Z2863 117),Z7494,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4442,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R Z5329 u90 90) u93 93),Z940,Z940⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6362 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2949 121),(R Z7578 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R (R Z4943 u78 78) u90 90),Z292,Z292⟩,⟨Z1217,(R Z5403 u90 90),Z1217,Z1217⟩,⟨Z2225,Z6779,Z2225,Z2225⟩,⟨Z3326,(R (R Z7824 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z5036 u78 78),Z493,Z493⟩,⟨Z1584,(R Z5576 u93 93),Z1584,Z1584⟩,⟨Z2428,Z6983,Z2428,Z2428⟩,Z3663⟩,⟨⟨(R u7 Z720 7),(R Z5165 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,Z5846,Z1764,Z1764⟩,⟨(R u116 Z2643 116),Z7261,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4053 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4570,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R Z5346 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2083,Z6450,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4964 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5437,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2253,Z6835,Z2253,Z2253⟩,Z3382⟩,⟨⟨(R u76 Z574 76),(R Z5066 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1640,Z5642,Z1640,Z1640⟩,⟨Z2449,Z7055,Z2449,Z2449⟩,Z3756⟩,⟨⟨Z774,(R Z5202 u90 90),Z774,Z774⟩,⟨Z1805,Z6018,Z1805,Z1805⟩,⟨(R u116 Z2703 116),Z7304,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4907 u78 78) u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5365 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2151,(R Z6554 u28 28),Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R Z7734 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4984 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1374,Z5481,Z1374,Z1374⟩,⟨(R u76 Z2286 76),(R (R Z6877 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3470⟩,⟨⟨(R u76 Z591 76),(R (R Z5086 u84 84) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1698 65),Z5754,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7102 u40 40) u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3826⟩,⟨⟨(R u1 Z817 1),Z5257,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1852 116),Z6126,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z7448 u28 28) u40 40) u104 104),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4926 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5383 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7760 u28 28) u40 40) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5013 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5530 u93 93),Z1461,Z1461⟩,⟨(R Z2345 u125 125),Z6928,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3550⟩,⟨⟨Z653,(R Z5127 u84 84),Z653,Z653⟩,⟨Z1746,Z5794,Z1746,Z1746⟩,⟨Z2560,(R (R Z7197 u40 40) u104 104),Z2560,Z2560⟩,Z3866⟩,⟨⟨Z882,Z5306,Z882,Z882⟩,⟨(R u117 Z1911 117),Z6234,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2868,Z7505,Z2868,Z2868⟩,(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4322,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5317 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6278,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7518,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4931 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5389 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,Z6732,Z2209,Z2209⟩,⟨Z3256,Z7779,Z3256,Z3256⟩⟩,⟨⟨Z440,(R Z5020 u78 78),Z440,Z440⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5548 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2382 126),Z6939,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3632⟩,⟨⟨Z663,(R Z5142 u84 84),Z663,Z663⟩,⟨Z1753,Z5801,Z1753,Z1753⟩,⟨(R u116 Z2590 116),Z7220,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4474,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z5334 u90 90) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z6382 u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4949 u78 78) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1229 u84 84),(R Z5410 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2238,(R Z6796 u28 28),Z2238,Z2238⟩,⟨Z3341,(R (R Z7845 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z519,(R Z5045 u78 78),Z519,Z519⟩,⟨Z1598,Z5591,Z1598,Z1598⟩,⟨Z2433,(R Z6997 u28 28),Z2433,Z2433⟩,Z3712⟩,⟨⟨(R u71 Z739 71),(R Z5182 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,Z5962,Z1787,Z1787⟩,⟨(R u116 Z2649 116),(R (R Z7278 u40 40) u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z5353 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R Z6494 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4969 u78 78) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨Z2269,(R Z6844 u28 28),Z2269,Z2269⟩,Z3412⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5665,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2454,(R (R Z7063 u40 40) u104 104),Z2454,Z2454⟩,Z3763⟩,⟨⟨(R Z784 u12 12),Z5210,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1816,Z6050,Z1816,Z1816⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z7372 u40 40) u104 104),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4912 u78 78) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5371 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2167,Z6586,Z2167,Z2167⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7743 u28 28) u40 40) u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4992 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,Z5498,Z1388,Z1388⟩,⟨Z2310,Z6894,Z2310,Z2310⟩,Z3500⟩,⟨⟨(R u76 Z596 76),(R Z5101 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1706,Z5768,Z1706,Z1706⟩,⟨(R u57 Z2521 57),(R Z7129 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3831⟩,⟨⟨(R u65 Z847 65),Z5275,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1860 116),(R (R Z6150 u40 40) u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u117 Z2853 117),Z7473,(R u117 Z2853 117),(R u117 Z2853 117)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4358,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5321 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6310 u28 28),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R Z4936 u78 78),Z267,Z267⟩,⟨Z1200,(R Z5395 u90 90),Z1200,Z1200⟩,⟨Z2217,Z6748,Z2217,Z2217⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7803 u40 40) u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z459,(R Z5024 u78 78),Z459,Z459⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5553 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2396 u78 78),(R (R Z6954 u40 40) u104 104),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3647⟩,⟨⟨Z705,(R Z5151 u84 84),Z705,Z705⟩,⟨Z1757,Z5814,Z1757,Z1757⟩,⟨Z2613,Z7244,Z2613,Z2613⟩,(R Z3899 u78 78)⟩⟩,⟨⟨⟨Z35,Z4494,Z35,Z35⟩,⟨Z971,(R (R Z5339 u90 90) u93 93),Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R (R Z7607 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4953 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1234 u84 84),(R Z5419 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2242,Z6811,Z2242,Z2242⟩,Z3355⟩,⟨⟨(R u76 Z525 76),(R Z5056 u78 78),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1603 u93 93),Z5608,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2438,(R (R Z7022 u40 40) u104 104),Z2438,Z2438⟩,Z3719⟩,⟨⟨(R u71 Z746 71),(R Z5195 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,Z5986,Z1791,Z1791⟩,⟨Z2665,Z7293,Z2665,Z2665⟩,(R (R Z4068 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4654,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z5357 u90 90),Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6510,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),(R (R Z7700 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R (R Z4973 u78 78) u93 93),Z334,Z334⟩,⟨(R Z1364 u28 28),Z5468,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2275 76),(R (R Z6858 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3425⟩,⟨⟨(R u76 Z584 76),(R (R Z5078 u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1672 1),Z5678,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7072 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R u76 Z801 76),(R Z5223 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1822,Z6086,Z1822,Z1822⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7400,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4919 u78 78) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5375 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6638,Z2177,Z2177⟩,⟨(R u116 Z3106 116),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5000 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5511 u93 93),Z1392,Z1392⟩,⟨Z2325,(R (R Z6912 u40 40) u104 104),Z2325,Z2325⟩,Z3512⟩,⟨⟨Z609,(R (R Z5109 u84 84) u93 93),Z609,Z609⟩,⟨Z1726,Z5773,Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R (R Z7153 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩,⟨⟨(R u65 Z854 65),Z5283,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),Z6182,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2859,(R (R Z7482 u40 40) u104 104),Z2859,Z2859⟩,(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5326 u90 90),Z926,Z926⟩,⟨Z1968,Z6338,Z1968,Z1968⟩,⟨(R u57 Z2946 57),(R (R Z7547 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z285,(R (R Z4940 u78 78) u90 90),Z285,Z285⟩,⟨Z1207,(R Z5400 u90 90),Z1207,Z1207⟩,⟨Z2222,Z6764,Z2222,Z2222⟩,⟨Z3321,Z7812,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z470 76),(R Z5031 u78 78),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1557,(R Z5558 u93 93),Z1557,Z1557⟩,⟨Z2406,(R Z6972 u28 28),Z2406,Z2406⟩,Z3656⟩,⟨⟨(R u7 Z714 7),(R Z5158 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1761,Z5837,Z1761,Z1761⟩,⟨(R Z2637 u52 52),(R Z7254 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4554,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5343 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z6426,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7623 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4959 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z5429 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,(R Z6829 u28 28),Z2247,Z2247⟩,Z3375⟩,⟨⟨Z538,(R Z5060 u84 84),Z538,Z538⟩,⟨Z1614,Z5618,Z1614,Z1614⟩,⟨Z2444,Z7042,Z2444,Z2444⟩,Z3733⟩,⟨⟨Z758,(R Z5199 u90 90),Z758,Z758⟩,⟨Z1797,Z6002,Z1797,Z1797⟩,⟨(R u116 Z2697 116),Z7300,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4698,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5362 u90 90),Z1108,Z1108⟩,⟨Z2131,(R Z6538 u28 28),Z2131,Z2131⟩,⟨(R u121 Z3056 121),Z7714,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4978 u78 78) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨(R u76 Z2281 76),(R (R Z6869 u40 40) u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3443⟩,⟨⟨(R u76 Z588 76),(R (R Z5082 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1692 65),Z5707,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z7078,Z2493,Z2493⟩,Z3792⟩,⟨⟨(R Z808 u78 78),Z5241,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6114,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7435,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4923 u78 78) u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1161 71),(R Z5380 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,(R (R Z6678 u40 40) u104 104),Z2186,Z2186⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R (R Z7754 u28 28) u40 40) u104 104),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5009 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1430 76),(R Z5522 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2336,Z6923,Z2336,Z2336⟩,Z3546⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5121 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1741,Z5786,Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R (R Z7166 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨Z875,Z5297,Z875,Z875⟩,⟨(R u117 Z1903 117),(R (R Z6214 u40 40) u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),(R (R Z7496 u40 40) u104 104),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R Z5330 u90 90) u93 93),Z943,Z943⟩,⟨(R Z1975 u118 118),Z6366,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),Z7581,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4944 u78 78) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1222,(R Z5405 u90 90),Z1222,Z1222⟩,⟨Z2232,Z6780,Z2232,Z2232⟩,⟨Z3333,(R (R Z7826 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z514 u12 12),(R Z5037 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1585,(R Z5579 u93 93),Z1585,Z1585⟩,⟨Z2429,Z6985,Z2429,Z2429⟩,Z3672⟩,⟨⟨(R u7 Z722 7),(R Z5170 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z5850,Z1765,Z1765⟩,⟨(R u116 Z2644 116),Z7262,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4055 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1053 117),(R Z5347 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),(R Z6454 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z7649 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4965 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1305 30),Z5441,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2254,(R Z6839 u28 28),Z2254,Z2254⟩,Z3384⟩,⟨⟨(R u76 Z575 76),(R Z5070 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1649,Z5652,Z1649,Z1649⟩,⟨Z2450,Z7057,Z2450,Z2450⟩,Z3758⟩,⟨⟨(R Z779 u12 12),(R Z5203 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1808,Z6026,Z1808,Z1808⟩,⟨(R u116 Z2704 116),(R Z7354 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4908 u78 78) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5366 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6558 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4985 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,Z5488,Z1375,Z1375⟩,⟨(R u76 Z2287 76),Z6887,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3471⟩,⟨⟨(R u76 Z592 76),(R (R Z5087 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1700 65),Z5755,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7119,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3827⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R Z6130 u28 28),Z1853,Z1853⟩,⟨Z2825,(R Z7449 u28 28),Z2825,Z2825⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4927 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5384 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6715,Z2194,Z2194⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7763 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5014 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5531 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2346 u125 125),Z6932,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3564⟩,⟨⟨Z654,(R Z5128 u84 84),Z654,Z654⟩,⟨Z1749,Z5796,Z1749,Z1749⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7199,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3868⟩,⟨⟨Z885,Z5312,Z885,Z885⟩,⟨(R u117 Z1914 117),Z6238,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2869,Z7508,Z2869,Z2869⟩,(R Z4308 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4330,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5318 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6294,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z7523 u28 28),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4932 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5390 u90 90),Z1182,Z1182⟩,⟨Z2210,Z6733,Z2210,Z2210⟩,⟨Z3257,(R (R Z7787 u40 40) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z447,(R Z5021 u78 78),Z447,Z447⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5549 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2386 126),(R (R Z6941 u40 40) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3642⟩,⟨⟨(R u30 Z664 30),(R Z5146 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1754,Z5802,Z1754,Z1754⟩,⟨Z2596,(R (R Z7222 u40 40) u104 104),Z2596,Z2596⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4478,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z5335 u90 90) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z6386,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z7593 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4950 u78 78) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1230 u84 84),(R Z5411 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2239,Z6799,Z2239,Z2239⟩,⟨Z3351,(R (R Z7847 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z520 76),(R Z5046 u78 78),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1600 u93 93),Z5596,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2434,(R (R Z7011 u40 40) u104 104),Z2434,Z2434⟩,Z3713⟩,⟨⟨(R u71 Z740 71),(R Z5192 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z5970,Z1788,Z1788⟩,⟨Z2651,(R (R Z7283 u40 40) u104 104),Z2651,Z2651⟩,(R (R Z4065 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5354 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6498,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),(R Z7693 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4970 u78 78) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,Z5453,Z1361,Z1361⟩,⟨Z2270,(R Z6845 u28 28),Z2270,Z2270⟩,Z3413⟩,⟨⟨(R u76 Z581 76),(R (R Z5075 u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5670,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2461,Z7064,Z2461,Z2461⟩,Z3775⟩,⟨⟨(R u76 Z790 76),Z5213,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1817,(R Z6062 u28 28),Z1817,Z1817⟩,⟨(R u116 (R Z2715 u84 84) 116),(R (R Z7378 u40 40) u104 104),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4913 u78 78) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5372 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R (R Z6610 u40 40) u104 104),Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7744 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4995 u78 78),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1389,Z5502,Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6896 u40 40) u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R u76 Z597 76),(R (R Z5102 u84 84) u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1712,Z5769,Z1712,Z1712⟩,⟨(R u57 Z2522 57),(R Z7130 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3833⟩,⟨⟨(R u65 Z849 65),Z5276,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1864 116),Z6154,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u117 Z2854 117),(R (R Z7474 u40 40) u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4362,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5322 u90 90),Z917,Z917⟩,⟨Z1955,Z6322,Z1955,Z1955⟩,⟨(R u57 Z2940 57),(R Z7527 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R (R Z4937 u78 78) u90 90),Z268,Z268⟩,⟨Z1203,(R Z5396 u90 90),Z1203,Z1203⟩,⟨Z2219,Z6749,Z2219,Z2219⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7808 u40 40) u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z460,(R Z5027 u78 78),Z460,Z460⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5554 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2401,Z6955,Z2401,Z2401⟩,Z3649⟩,⟨⟨(R u7 Z707 7),(R Z5152 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5816,Z1758,Z1758⟩,⟨Z2632,Z7247,Z2632,Z2632⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4502,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5340 u90 90),Z973,Z973⟩,⟨(R u71 Z2016 71),Z6414,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7613 u40 40) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4954 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5421 u93 93),Z1235,Z1235⟩,⟨Z2243,(R (R Z6813 u40 40) u104 104),Z2243,Z2243⟩,Z3357⟩,⟨⟨(R u76 Z526 76),(R (R Z5057 u84 84) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1604,Z5610,Z1604,Z1604⟩,⟨Z2439,(R (R Z7027 u40 40) u104 104),Z2439,Z2439⟩,Z3722⟩,⟨⟨(R u71 Z748 71),(R Z5196 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1792,(R Z5990 u28 28),Z1792,Z1792⟩,⟨(R u116 Z2693 116),Z7294,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4662,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1093 30),(R Z5358 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2125 121),(R (R Z6514 u40 40) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z7701,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4974 u78 78) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),Z5470,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2277 76),(R (R Z6864 u40 40) u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3427⟩,⟨⟨(R u76 Z585 76),(R (R Z5079 u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1674 1),Z5691,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2481,Z7073,Z2481,Z2481⟩,Z3782⟩,⟨⟨(R u76 Z802 76),(R Z5228 u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1827,Z6102,Z1827,Z1827⟩,⟨(R u117 Z2757 117),(R (R Z7406 u40 40) u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4920 u78 78) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5376 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z6642,Z2180,Z2180⟩,⟨(R u116 Z3117 116),(R Z7750 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5001 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5515 u93 93),Z1393,Z1393⟩,⟨Z2326,Z6918,Z2326,Z2326⟩,Z3519⟩,⟨⟨Z620,(R (R Z5112 u84 84) u93 93),Z620,Z620⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7157,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩,⟨⟨(R u65 Z856 65),Z5287,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u53 53),(R Z6194 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2860,(R Z7491 u28 28),Z2860,Z2860⟩,(R Z4280 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4430,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,(R (R Z5327 u90 90) u93 93),Z928,Z928⟩,⟨(R (R Z1971 u104 104) u118 118),Z6350,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),(R (R Z7557 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z286,(R (R Z4941 u78 78) u90 90),Z286,Z286⟩,⟨Z1210,(R Z5401 u90 90),Z1210,Z1210⟩,⟨Z2223,(R Z6769 u28 28),Z2223,Z2223⟩,⟨Z3323,(R (R Z7818 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z481 76),(R Z5034 u78 78),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1560,(R Z5570 u93 93),Z1560,Z1560⟩,⟨Z2407,Z6978,Z2407,Z2407⟩,Z3658⟩,⟨⟨(R u7 Z716 7),(R Z5159 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,Z5841,Z1762,Z1762⟩,⟨(R u116 Z2640 116),Z7258,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3963⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4555,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5344 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R (R Z6430 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z7633 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),(R Z4960 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5431,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,Z6832,Z2248,Z2248⟩,Z3376⟩,⟨⟨Z545,(R Z5063 u84 84),Z545,Z545⟩,⟨Z1637,Z5623,Z1637,Z1637⟩,⟨Z2446,(R (R Z7048 u40 40) u104 104),Z2446,Z2446⟩,Z3735⟩,⟨⟨Z762,(R Z5200 u90 90),Z762,Z762⟩,⟨Z1799,(R (R Z6010 u40 40) u104 104),Z1799,Z1799⟩,⟨(R u116 Z2698 116),(R (R Z7302 u40 40) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,(R Z4117 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4904 u78 78) u84 84),Z88,Z88⟩,⟨Z1114,(R Z5363 u90 90),Z1114,Z1114⟩,⟨Z2136,(R Z6542 u28 28),Z2136,Z2136⟩,⟨(R u121 Z3057 121),(R (R Z7723 u40 40) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4980 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z5479,Z1372,Z1372⟩,⟨(R u76 Z2283 76),(R (R Z6874 u40 40) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3445⟩,⟨⟨(R u76 Z589 76),(R (R Z5083 u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1694 65),Z5715,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z7090 u40 40) u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3821⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨(R (R Z1844 u40 40) u52 52),Z6118,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7437,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4924 u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1163 71),(R Z5381 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,(R (R Z6686 u40 40) u104 104),Z2187,Z2187⟩,⟨Z3211,(R Z7755 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R Z5011 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1439 76),(R Z5523 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2342 u125 125),Z6925,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3547⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5125 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1743,Z5788,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7183 u40 40) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3863⟩,⟨⟨Z877,Z5301,Z877,Z877⟩,⟨(R u117 Z1905 117),Z6218,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2865 117),Z7497,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4302 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4450,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z954,(R (R Z5331 u90 90) u93 93),Z954,Z954⟩,⟨(R (R Z1976 u104 104) u118 118),Z6370,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2952 121),(R (R Z7583 u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4945 u78 78) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1223,(R Z5406 u90 90),Z1223,Z1223⟩,⟨Z2233,Z6782,Z2233,Z2233⟩,⟨Z3335,Z7829,Z3335,Z3335⟩⟩,⟨⟨(R Z515 u12 12),(R Z5039 u78 78),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1586,(R Z5580 u93 93),Z1586,Z1586⟩,⟨Z2430,(R (R Z6987 u40 40) u104 104),Z2430,Z2430⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R Z5172 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,Z5852,Z1767,Z1767⟩,⟨(R u116 Z2645 116),(R (R Z7267 u40 40) u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4057 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4590,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),(R Z5350 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),(R (R Z6474 u40 40) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R (R Z7668 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4966 u78 78) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5443,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2256,(R Z6840 u28 28),Z2256,Z2256⟩,Z3385⟩,⟨⟨(R u76 Z577 76),(R Z5071 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1653 u94 94),Z5661,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2451,(R Z7058 u28 28),Z2451,Z2451⟩,Z3759⟩,⟨⟨(R Z780 u12 12),(R Z5205 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1813,Z6038,Z1813,Z1813⟩,⟨(R u116 Z2706 116),(R Z7355 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4909 u78 78) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5367 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6566 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3069,(R Z7738 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u71 Z363 71),(R Z4989 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,Z5491,Z1378,Z1378⟩,⟨(R u76 Z2288 76),Z6888,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3472⟩,⟨⟨(R u76 Z593 76),(R (R Z5088 u84 84) u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1701 65),Z5758,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7121,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3828⟩,⟨⟨(R u65 Z840 65),Z5270,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1854 116),Z6134,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2830,(R (R Z7456 u40 40) u104 104),Z2830,Z2830⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4928 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5385 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z6716,Z2196,Z2196⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7771 u40 40) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5015 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5542 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2347 u125 125),Z6933,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3572⟩,⟨⟨(R u30 Z655 30),(R Z5132 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1750,Z5797,Z1750,Z1750⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7208,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3875⟩,⟨⟨Z887,(R (R Z5313 u90 90) u93 93),Z887,Z887⟩,⟨Z1919,(R Z6254 u28 28),Z1919,Z1919⟩,⟨Z2876,(R Z7512 u28 28),Z2876,Z2876⟩,(R Z4309 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4334,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5319 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6298,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u116 Z2911 116),(R Z7524 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4934 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,(R Z5392 u90 90),Z1193,Z1193⟩,⟨Z2212,(R Z6738 u28 28),Z2212,Z2212⟩,⟨(R (R Z3258 u125 125) u128 128),Z7791,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z450,(R Z5022 u78 78),Z450,Z450⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5550 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2388 126),Z6942,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3644⟩,⟨⟨(R u30 Z666 30),(R Z5148 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1755,Z5805,Z1755,Z1755⟩,⟨(R u116 Z2602 116),Z7239,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4486,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R Z5337 u90 90) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6390,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7594 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4951 u78 78) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),(R Z5416 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2240,(R (R Z6801 u40 40) u104 104),Z2240,Z2240⟩,Z3352⟩,⟨⟨(R u76 Z522 76),(R Z5050 u78 78),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1601 u93 93),Z5597,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2435,(R (R Z7017 u40 40) u104 104),Z2435,Z2435⟩,Z3716⟩,⟨⟨(R u71 Z742 71),(R Z5193 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1789,Z5974,Z1789,Z1789⟩,⟨Z2655,(R (R Z7284 u40 40) u104 104),Z2655,Z2655⟩,(R (R Z4066 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5355 u90 90),Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6502,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z7696 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4971 u78 78) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1362 u28 28),Z5464,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2271,(R Z6847 u28 28),Z2271,Z2271⟩,Z3422⟩,⟨⟨(R u76 Z582 76),(R (R Z5076 u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1659,Z5671,Z1659,Z1659⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7068,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R u76 Z791 76),Z5216,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7383 u40 40) u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4914 u78 78) u84 84),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5373 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,Z6614,Z2173,Z2173⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7745 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4997 u78 78),Z387,Z387⟩,⟨Z1390,Z5508,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),Z6897,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R u76 Z598 76),(R (R Z5104 u84 84) u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1723,Z5771,Z1723,Z1723⟩,⟨(R u121 Z2535 121),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3835⟩,⟨⟨(R u65 Z851 65),Z5279,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u104 104),Z6174,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u117 Z2855 117),(R (R Z7479 u40 40) u104 104),(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4394 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z919,(R Z5324 u90 90),Z919,Z919⟩,⟨Z1957,(R (R Z6330 u40 40) u104 104),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z7528 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R (R (R Z4938 u78 78) u90 90) u93 93),Z269,Z269⟩,⟨Z1205,(R Z5397 u90 90),Z1205,Z1205⟩,⟨Z2220,Z6757,Z2220,Z2220⟩,⟨Z3317,(R (R Z7809 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z461 u12 12),(R Z5028 u78 78),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1553,(R Z5556 u93 93),Z1553,Z1553⟩,⟨Z2402,(R (R Z6966 u40 40) u104 104),Z2402,Z2402⟩,Z3651⟩,⟨⟨(R u7 Z710 7),(R Z5155 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1759,Z5818,Z1759,Z1759⟩,⟨(R Z2634 u52 52),(R (R (R Z7252 u28 28) u40 40) u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z3911 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R Z5341 u90 90),Z976,Z976⟩,⟨(R u71 Z2018 71),Z6418,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7614,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4956 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R Z5422 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2244,Z6814,Z2244,Z2244⟩,Z3372⟩,⟨⟨(R u76 Z529 76),(R Z5058 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1605 u93 93),Z5615,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2441,(R (R Z7028 u40 40) u104 104),Z2441,Z2441⟩,Z3725⟩,⟨⟨(R u71 Z749 71),(R Z5197 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1793,Z5994,Z1793,Z1793⟩,⟨(R u116 Z2694 116),(R Z7297 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5360 u90 90),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6518,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),(R (R Z7707 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4976 u78 78) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),Z5471,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2278 76),Z6865,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3428⟩,⟨⟨(R u76 Z586 76),(R (R Z5080 u84 84) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1675 1),Z5692,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2484,Z7075,Z2484,Z2484⟩,Z3786⟩,⟨⟨(R u76 Z803 76),(R Z5232 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1833,Z6106,Z1833,Z1833⟩,⟨(R u117 Z2758 117),Z7412,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4921 u78 78) u90 90),Z164,Z164⟩,⟨(R u7 Z1149 7),(R Z5377 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,(R (R Z6654 u40 40) u104 104),Z2183,Z2183⟩,⟨(R Z3120 u128 128),(R Z7751 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5005 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1426 76),(R Z5516 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2330,Z6919,Z2330,Z2330⟩,Z3524⟩,⟨⟨Z621,(R (R Z5113 u84 84) u93 93),Z621,Z621⟩,⟨Z1735,Z5778,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7163 u40 40) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3860⟩,⟨⟨Z859,Z5292,Z859,Z859⟩,⟨(R u117 Z1900 117),Z6202,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2862 117),Z7493,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R (R Z5328 u90 90) u93 93),Z938,Z938⟩,⟨(R (R Z1973 u104 104) u118 118),Z6358,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7558 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z289,(R (R Z4942 u78 78) u90 90),Z289,Z289⟩,⟨Z1212,(R Z5402 u90 90),Z1212,Z1212⟩,⟨Z2224,(R (R Z6774 u40 40) u104 104),Z2224,Z2224⟩,⟨Z3324,(R (R Z7823 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5035 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1566,(R Z5574 u93 93),Z1566,Z1566⟩,⟨Z2413,(R Z6982 u28 28),Z2413,Z2413⟩,Z3661⟩,⟨⟨(R u7 Z719 7),(R Z5163 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,Z5845,Z1763,Z1763⟩,⟨(R u116 Z2642 116),(R (R Z7260 u40 40) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4050 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4562,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5345 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z6434,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z7639,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4961 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5433,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R (R Z6834 u40 40) u104 104),Z2250,Z2250⟩,Z3378⟩,⟨⟨(R u76 Z573 76),(R Z5064 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1638,Z5636,Z1638,Z1638⟩,⟨Z2448,Z7054,Z2448,Z2448⟩,Z3737⟩,⟨⟨Z773,(R Z5201 u90 90),Z773,Z773⟩,⟨Z1802,Z6014,Z1802,Z1802⟩,⟨(R u116 Z2700 116),Z7303,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5364 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2140,(R (R (R Z6550 u28 28) u40 40) u104 104),Z2140,Z2140⟩,⟨(R u121 Z3058 121),(R Z7733 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4981 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1373,Z5480,Z1373,Z1373⟩,⟨(R u76 Z2284 76),(R (R Z6875 u40 40) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3469⟩,⟨⟨(R u76 Z590 76),(R (R Z5085 u84 84) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1695 65),Z5741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u128 128),Z7091,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3823⟩,⟨⟨(R u1 Z814 1),Z5256,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1847 116),Z6122,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7440,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4925 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),(R Z5382 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2188,Z6690,Z2188,Z2188⟩,⟨Z3231,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R Z5012 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5525 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R (R Z6927 u40 40) u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3548⟩,⟨⟨(R Z651 u93 93),(R Z5126 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1744,Z5791,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7191,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3864⟩,⟨⟨Z879,Z5302,Z879,Z879⟩,⟨(R u117 Z1909 117),Z6222,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2866 117),(R Z7502 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4304 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4458,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5332 u90 90) u93 93),Z958,Z958⟩,⟨Z1977,Z6374,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z7584,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R (R Z4946 u78 78) u90 90),Z296,Z296⟩,⟨Z1224,(R Z5407 u90 90),Z1224,Z1224⟩,⟨Z2236,Z6786,Z2236,Z2236⟩,⟨Z3337,(R (R Z7834 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z517 u12 12),(R Z5040 u78 78),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1588,(R Z5586 u93 93),Z1588,Z1588⟩,⟨Z2431,Z6988,Z2431,Z2431⟩,Z3708⟩,⟨⟨(R u71 Z733 71),(R Z5176 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1770,Z5868,Z1770,Z1770⟩,⟨(R u116 Z2646 116),(R (R Z7273 u40 40) u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4058 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u93 93),(R Z5351 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2095 57),Z6478,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),(R Z7688 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4967 u78 78) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z5444,Z1341,Z1341⟩,⟨Z2259,(R Z6841 u28 28),Z2259,Z2259⟩,Z3386⟩,⟨⟨(R u76 Z578 76),(R Z5072 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5662,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2452,Z7059,Z2452,Z2452⟩,Z3760⟩,⟨⟨(R Z781 u12 12),(R Z5206 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1814,Z6042,Z1814,Z1814⟩,⟨(R u116 Z2709 116),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4910 u78 78) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5368 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6570,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,(R Z7740 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),(R Z4990 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1381,Z5492,Z1381,Z1381⟩,⟨Z2289,(R Z6891 u28 28),Z2289,Z2289⟩,Z3489⟩,⟨⟨(R u76 Z594 76),(R Z5089 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1703 65),Z5759,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R (R Z7123 u40 40) u104 104),Z2507,Z2507⟩,Z3829⟩,⟨⟨(R u65 Z843 65),Z5271,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1858 116),Z6138,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2850,(R (R Z7463 u40 40) u104 104),Z2850,Z2850⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4929 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5387 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z6723,Z2198,Z2198⟩,⟨Z3254,(R (R Z7777 u40 40) u104 104),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R Z5018 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5544 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2377 126),(R Z6936 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3579⟩,⟨⟨Z657,(R Z5136 u84 84),Z657,Z657⟩,⟨Z1751,Z5799,Z1751,Z1751⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7209,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3880⟩,⟨⟨Z897,(R Z5315 u90 90),Z897,Z897⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,⟨Z2878,Z7515,Z2878,Z2878⟩,(R Z4312 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26161 ok26161)
